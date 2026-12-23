-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

/-! Definitions used in the statements, followed by the statements. Only Mathlib is imported. The source keys are explained in WHAT_TO_READ.md. [GoelCoc], [GoelNEC] and [GoelNonCoc] are preprints by the same author. -/

namespace BridsonSeifertProfinite
open scoped BigOperators Classical Matrix

/-- Residual finiteness: every nonidentity element survives in some finite quotient. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), φ g ≠ 1
/-- Grothendieck homomorphism: precomposition by `φ` induces a bijection `(D →* Q) ≃ (G →* Q)` for
every finite group `Q` (equivalent to `φ̂` being an isomorphism of profinite completions). -/
def IsGrothendieckHom {G D : Type} [Group G] [Group D] (φ : G →* D) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], Function.Bijective (fun ψ : D →* Q => ψ.comp φ)
/-- Equality of sets of finite quotients for two groups `G, H`. -/
def HasSameFiniteQuotientSet (G H : Type) [Group G] [Group H] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (∃ f : G →* Q, Function.Surjective f) ↔ (∃ g : H →* Q, Function.Surjective g)
/-- `K̂ → Ĝ` is injective: every finite quotient of `K` is detected by a finite quotient of `G`. -/
def ProfiniteSubgroupInjective {G : Type} [Group G] (K : Subgroup G) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (φ : K →* Q),
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (ψ : G →* F), ∀ x : K, ψ x.1 = 1 → φ x = 1
/-- Augmentation homomorphism `ε : ℚ[G] →ₐ[ℚ] ℚ` sending every group element to `1`. -/
noncomputable def augmentationMap (G : Type*) [Group G] : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)
/-- Standard Stallings-Bieri sum `∏_{i=1}^s F_2 → ℤ` sending every free generator to `1`. -/
def stallingsBieriSum (s : ℕ) : (Fin s → FreeGroup (Fin 2)) →* (Fin 1 → Multiplicative ℤ) :=
  { toFun := fun x _ =>
      ∏ i : Fin s, FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)) (x i)
    map_one' := by funext _; simp
    map_mul' := fun x y => by funext _; simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }

/-! #### Surfaces, Seifert symbols and presented groups -/
/-- Closed surface `Σ` (orientable of genus `g ≥ 0`, or nonorientable with `g ≥ 1` crosscaps). -/
inductive BaseSurface where
  | orientable (genus : ℕ) | nonorientable (crosscaps : ℕ) (hpos : 1 ≤ crosscaps)
  deriving DecidableEq
/-- Euler characteristic of the surface. -/
def BaseSurface.eulerChar : BaseSurface → ℤ
  | .orientable g => 2 - 2 * (g : ℤ) | .nonorientable g _ => 2 - (g : ℤ)
/-- Whether the surface is orientable. -/
def BaseSurface.isOrientable : BaseSurface → Bool
  | .orientable _ => true | .nonorientable _ _ => false
/-- Genus of an orientable surface, and `0` for a nonorientable one. -/
def BaseSurface.orientGenus : BaseSurface → ℕ | .orientable g => g | .nonorientable _ _ => 0
/-- Number of crosscaps of a nonorientable surface, and `0` for an orientable one. -/
def BaseSurface.crosscapCount : BaseSurface → ℕ | .orientable _ => 0 | .nonorientable g _ => g
/-- Normalized cone datum `(p, q)` with `p > 1`, `0 < q < p`, `gcd(p, q) = 1`. -/
structure ConeData where
  (p : ℕ) (q : ℕ) (hp : 1 < p) (hq_pos : 0 < q) (hq_lt : q < p) (hcoprime : Nat.Coprime p q)
  deriving DecidableEq
/-- The cone datum `(p, p - q)`. -/
def ConeData.negate (c : ConeData) : ConeData where
  p := c.p; q := c.p - c.q; hp := c.hp; hq_pos := Nat.sub_pos_of_lt c.hq_lt
  hq_lt := Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one c.hp) c.hq_pos
  hcoprime := (Nat.coprime_self_sub_right (Nat.le_of_lt c.hq_lt)).2 c.hcoprime
/-- Normalized Seifert symbol `(b, Σ; (p_1, q_1), ..., (p_r, q_r))`. -/
structure SeifertSymbol where
  (b : ℤ) (base : BaseSurface) (cones : List ConeData) deriving DecidableEq
/-- Euler number `-(b + ∑ q_i / p_i)`. -/
def SeifertSymbol.eulerNumber (S : SeifertSymbol) : ℚ :=
  -((S.b : ℚ) + (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum)
/-- Euler characteristic `χ(Σ) - ∑ (1 - 1 / p_i)` of the base orbifold. -/
def SeifertSymbol.orbifoldEulerChar (S : SeifertSymbol) : ℚ :=
  (S.base.eulerChar : ℚ) - (S.cones.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ))).sum
/-- Least common multiple of the cone orders `p_i`. -/
def SeifertSymbol.lcmOrders (S : SeifertSymbol) : ℕ :=
  S.cones.foldr (fun c acc => Nat.lcm c.p acc) 1
/-- The base orbifold has negative Euler characteristic. -/
def SeifertSymbol.isHyperbolicBase (S : SeifertSymbol) : Prop := S.orbifoldEulerChar < 0
/-- The base orbifold has Euler characteristic zero. -/
def SeifertSymbol.isEuclideanBase (S : SeifertSymbol) : Prop := S.orbifoldEulerChar = 0
/-- The base orbifold has positive Euler characteristic. -/
def SeifertSymbol.isSphericalBase (S : SeifertSymbol) : Prop := 0 < S.orbifoldEulerChar
/-- The list of the pairs `(p_i, q_i)`. -/
def SeifertSymbol.conePairs (S : SeifertSymbol) : List (ℕ × ℕ) := S.cones.map (fun c => (c.p, c.q))
/-- The symbol `(-b - r, Σ; (p_1, p_1 - q_1), ..., (p_r, p_r - q_r))`. -/
def SeifertSymbol.negate (S : SeifertSymbol) : SeifertSymbol where
  b := -S.b - (S.cones.length : ℤ); base := S.base; cones := S.cones.map ConeData.negate
/-- Same base, and same `b` and same cone pairs up to order, for `S₁` or for `S₁.negate`. -/
def SeifertSymbol.DiscreteEquiv (S₁ S₂ : SeifertSymbol) : Prop :=
  S₁.base = S₂.base ∧ ((S₁.b = S₂.b ∧ List.Perm S₁.conePairs S₂.conePairs) ∨
   (S₁.negate.b = S₂.b ∧ List.Perm S₁.negate.conePairs S₂.conePairs))
/-- Same base, both Euler numbers zero, and the cone pairs of `S₂` are, up to order, the pairs
`(p_i, u * q_i mod p_i)` of `S₁` for one `u` coprime to all `p_i`. -/
def SeifertSymbol.CommonUnitRelated (S₁ S₂ : SeifertSymbol) : Prop :=
  S₁.base = S₂.base ∧ S₁.eulerNumber = 0 ∧ S₂.eulerNumber = 0 ∧
    ∃ u : ℕ, Nat.Coprime u S₁.lcmOrders ∧
    List.Perm S₂.conePairs (S₁.cones.map (fun c => (c.p, (u * c.q) % c.p)))
/-- First concrete symbol of Proposition 4.3: `(-1, ℝP²; (5, 1), (5, 4))`. -/
def seifertRP2_14 : SeifertSymbol where
  b := -1; base := .nonorientable 1 (Nat.le_refl 1)
  cones := [⟨5, 1, by decide, by decide, by decide, by decide⟩,
    ⟨5, 4, by decide, by decide, by decide, by decide⟩]
/-- Second concrete symbol of Proposition 4.3: `(-1, ℝP²; (5, 2), (5, 3))`. -/
def seifertRP2_23 : SeifertSymbol where
  b := -1; base := .nonorientable 1 (Nat.le_refl 1)
  cones := [⟨5, 2, by decide, by decide, by decide, by decide⟩,
    ⟨5, 3, by decide, by decide, by decide, by decide⟩]
/-- Generators of the standard closed orientable Seifert presentation. -/
inductive SeifertGen (S : SeifertSymbol) where
  | h | a (i : Fin S.cones.length) | surfU (j : Fin S.base.orientGenus)
  | surfV (j : Fin S.base.orientGenus) | crosscap (j : Fin S.base.crosscapCount)
  deriving DecidableEq
/-- The word `∏_j [surfU_j, surfV_j] * ∏_j crosscap_j ^ 2` of the base surface. -/
def seifertSurfaceWord (S : SeifertSymbol) : FreeGroup (SeifertGen S) :=
  (List.ofFn fun j : Fin S.base.orientGenus => FreeGroup.of (.surfU j) * FreeGroup.of (.surfV j) *
      (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of (.surfV j))⁻¹).prod *
  (List.ofFn fun j : Fin S.base.crosscapCount => (FreeGroup.of (.crosscap j)) ^ 2).prod
/-- Defining relators of the standard closed orientable Seifert presentation `[Wilkes Prop 4.3]`. -/
inductive SeifertRel (S : SeifertSymbol) : FreeGroup (SeifertGen S) → Prop
  | coneComm (i : Fin S.cones.length) : SeifertRel S
      (FreeGroup.of (.a i) * FreeGroup.of .h * (FreeGroup.of (.a i))⁻¹ * (FreeGroup.of .h)⁻¹)
  | conePow (i : Fin S.cones.length) : SeifertRel S
      ((FreeGroup.of (.a i)) ^ (S.cones.get i).p * (FreeGroup.of .h) ^ ((S.cones.get i).q : ℤ))
  | surfUComm (j : Fin S.base.orientGenus) : SeifertRel S (FreeGroup.of (.surfU j) *
      FreeGroup.of .h * (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of .h)⁻¹)
  | surfVComm (j : Fin S.base.orientGenus) : SeifertRel S (FreeGroup.of (.surfV j) *
      FreeGroup.of .h * (FreeGroup.of (.surfV j))⁻¹ * (FreeGroup.of .h)⁻¹)
  | crosscapInv (j : Fin S.base.crosscapCount) : SeifertRel S (FreeGroup.of (.crosscap j) *
      FreeGroup.of .h * (FreeGroup.of (.crosscap j))⁻¹ * FreeGroup.of .h)
  | surfRel : SeifertRel S ((List.ofFn fun i : Fin S.cones.length => FreeGroup.of (.a i)).prod *
      seifertSurfaceWord S * (FreeGroup.of .h) ^ (-S.b))
/-- Concrete fundamental group `π₁(S)` of a closed orientable Seifert 3-manifold. -/
abbrev SeifertGroup (S : SeifertSymbol) : Type :=
  PresentedGroup { r : FreeGroup (SeifertGen S) | SeifertRel S r }
/-- Generators `a_j, b_j` of the closed orientable surface group. -/
inductive OrientableSurfaceGen (g : ℕ) where | a (j : Fin g) | b (j : Fin g) deriving DecidableEq
/-- The relator `∏_j [a_j, b_j]`. -/
def orientableSurfaceRelator (g : ℕ) : FreeGroup (OrientableSurfaceGen g) :=
  (List.ofFn fun j : Fin g => FreeGroup.of (.a j) * FreeGroup.of (.b j) *
      (FreeGroup.of (.a j))⁻¹ * (FreeGroup.of (.b j))⁻¹).prod
/-- Concrete closed orientable surface group `π₁(Σ_g) = ⟨a_j, b_j | ∏_j [a_j, b_j] = 1⟩`. -/
abbrev OrientableSurfaceGroup (g : ℕ) : Type :=
  PresentedGroup ({ orientableSurfaceRelator g } : Set (FreeGroup (OrientableSurfaceGen g)))
/-- Elements `a, b` with `b a b⁻¹ = a⁻¹` such that every element of `G` is `a ^ m * b ^ n` for
exactly one pair `(m, n)` of integers. -/
structure IsSplitInversionZByZ (G : Type*) [Group G] where
  (a : G) (b : G) (hconj : b * a * b⁻¹ = a⁻¹)
  hbij : Function.Bijective (fun p : ℤ × ℤ => a ^ p.1 * b ^ p.2)

open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion
/-- Underlying `MonoidHom` of a morphism in `ProfiniteGrp`. -/
def profHom {A B : ProfiniteGrp.{0}} (f : A ⟶ B) : A →* B :=
  ((CategoryTheory.forget₂ ProfiniteGrp GrpCat).map f).hom

end BridsonSeifertProfinite

namespace BridsonSeifertProfinite.Proofs
open scoped BigOperators
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-- Wrapper for `ℚ` with the trivial `ℚ[G]`-module structure `a • q = (augmentationMap G a) * q`. -/
structure TrivialRat (_G : Type*) where val : ℚ
@[ext] theorem TrivialRat.ext {G : Type*} {x y : TrivialRat G} (h : x.val = y.val) : x = y :=
  congrArg TrivialRat.mk h
instance instAddCommGroupTrivialRat (G : Type*) : AddCommGroup (TrivialRat G) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := TrivialRat.ext (add_assoc a.val b.val c.val)
  zero_add a := TrivialRat.ext (zero_add a.val); add_zero a := TrivialRat.ext (add_zero a.val)
  nsmul_zero a := TrivialRat.ext (zero_nsmul a.val)
  nsmul_succ n a := TrivialRat.ext (succ_nsmul a.val n)
  zsmul_zero' a := TrivialRat.ext (zero_zsmul a.val)
  zsmul_succ' n a := TrivialRat.ext (by
    change ((n.succ : ℤ) • a.val) = (n : ℤ) • a.val + a.val
    rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  zsmul_neg' n a := TrivialRat.ext (by
    change (Int.negSucc n • a.val) = -((n.succ : ℤ) • a.val)
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.negSucc_eq]; push_cast; ring)
  sub_eq_add_neg a b := TrivialRat.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := TrivialRat.ext (neg_add_cancel a.val)
  add_comm a b := TrivialRat.ext (add_comm a.val b.val)
noncomputable instance instModuleTrivialRat (G : Type*) [Group G] :
    Module (MonoidAlgebra ℚ G) (TrivialRat G) where
  smul a q := ⟨augmentationMap G a * q.val⟩
  one_smul q := TrivialRat.ext (by change augmentationMap G 1 * _ = _; rw [map_one, one_mul])
  mul_smul a b q := TrivialRat.ext (by
    change augmentationMap G (a * b) * q.val = augmentationMap G a * (augmentationMap G b * q.val)
    rw [map_mul, mul_assoc])
  smul_zero a := TrivialRat.ext (mul_zero (augmentationMap G a))
  smul_add a q₁ q₂ := TrivialRat.ext (mul_add (augmentationMap G a) q₁.val q₂.val)
  add_smul a b q := TrivialRat.ext (by
    change augmentationMap G (a + b) * _ = augmentationMap G a * _ + augmentationMap G b * _
    rw [map_add, add_mul])
  zero_smul q := TrivialRat.ext (by change augmentationMap G 0 * _ = 0; rw [map_zero, zero_mul])
/-- The canonical homomorphism `X → X̂`. -/
def etaHom (X : Type) [Group X] : X →* completion (GrpCat.of X) := (eta (GrpCat.of X)).hom
/-- Lemma 4.2: `X` is free of finite rank or a closed orientable surface group of genus `g ≥ 1`. -/
def IsFreeOrPosGenusSurface (X : Type) [Group X] : Prop :=
  (∃ r : ℕ, Nonempty (X ≃* FreeGroup (Fin r))) ∨
  (∃ g : ℕ, 1 ≤ g ∧ Nonempty (X ≃* OrientableSurfaceGroup g))
/-- Finitely generated Grothendieck subgroups of `FreeGroup (Fin r) × FreeGroup (Fin r)`. -/
abbrev GrothSquareSubgroup (r : ℕ) : Type :=
  { H : Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)) // H.FG ∧ IsGrothendieckHom H.subtype }
/-- Isomorphism equivalence relation on `GrothSquareSubgroup r`. -/
def grothSquareSetoid (r : ℕ) : Setoid (GrothSquareSubgroup r) where
  r H K := Nonempty (H.1 ≃* K.1)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩
/-- Actual isomorphism classes of f.g. Grothendieck subgroups of `F_r × F_r`. -/
abbrev GrothSquareIsoClass (r : ℕ) : Type := Quotient (grothSquareSetoid r)

open scoped Classical Matrix
open Filter
/-- `ℚ`-vector space `Hom(N, ℚ)`. For finitely generated `N` its dimension is the rational first Betti number `b₁(N; ℚ)`. -/
abbrev HomToRat (N : Type*) [Group N] := Additive (N →* Multiplicative ℚ)
noncomputable instance instModuleRatHomToRat (N : Type*) [Group N] : Module ℚ (HomToRat N) where
  smul c f := Additive.ofMul
    { toFun := fun n => Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul f n))
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul, toAdd_mul, mul_add, ofAdd_add] }
  one_smul f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd (1 * Multiplicative.toAdd (Additive.toMul f n)) = Additive.toMul f n
    simp
  mul_smul c d f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n; change
      Multiplicative.ofAdd ((c * d) * Multiplicative.toAdd (Additive.toMul f n)) =
        Multiplicative.ofAdd (c * (d * Multiplicative.toAdd (Additive.toMul f n))); rw [mul_assoc]
  smul_zero c := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd (c * 0) = 1; simp
  smul_add c f g := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n; change
      Multiplicative.ofAdd (c * (Multiplicative.toAdd (Additive.toMul f n) +
      Multiplicative.toAdd (Additive.toMul g n))) =
      Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul f n)) *
      Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul g n)); rw [mul_add, ofAdd_add]
  add_smul c d f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n; change
      Multiplicative.ofAdd ((c + d) * Multiplicative.toAdd (Additive.toMul f n)) =
      Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul f n)) *
      Multiplicative.ofAdd (d * Multiplicative.toAdd (Additive.toMul f n)); rw [add_mul, ofAdd_add]
  zero_smul f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n; change
      Multiplicative.ofAdd (0 * Multiplicative.toAdd (Additive.toMul f n)) = 1; simp
/-- `Module.finrank` of `Hom(N, ℚ)` over `ℚ`. For finitely generated `N` this is the dimension, the rational first Betti number `b₁(N; ℚ)`. -/
noncomputable def rationalB1 (N : Type*) [Group N] : ℕ := Module.finrank ℚ (HomToRat N)
/-- A discrete model `M` is either a nonabelian free group `FreeGroup (Fin r)` (`r ≥ 2`)
or a closed orientable surface group `OrientableSurfaceGroup g` (`g ≥ 2`). -/
inductive FuchsianBaseModel where | free (r : ℕ) (hr : 2 ≤ r) | surface (g : ℕ) (hg : 2 ≤ g)
/-- The group of a discrete model. -/
def FuchsianBaseModel.grp : FuchsianBaseModel → Type
  | .free r _ => FreeGroup (Fin r) | .surface g _ => OrientableSurfaceGroup g
instance instGroupFuchsianBaseModel (M : FuchsianBaseModel) : Group M.grp := by
  cases M <;> unfold FuchsianBaseModel.grp <;> infer_instance
/-- **Pro-2 detection statement (printed Lemma 2.2).** Let `M` be a discrete model, `G` a finitely
generated group and `f : Ĝ → M̂` a continuous surjection with topologically finitely generated
kernel, and let `A` (finitely generated) be the image of `G` in `M̂`. Then every nonidentity `a ∈ A`
survives in a finite continuous 2-group quotient of `M̂`, so `A` injects into the pro-2 quotient. -/
def ProTwoDetectionStmt : Prop :=
  ∀ (M : FuchsianBaseModel) (A : Subgroup (completion (GrpCat.of M.grp))) [Group.FG A],
    (∃ (G : Type) (_ : Group G) (_ : Group.FG G)
      (f : completion (GrpCat.of G) ⟶ completion (GrpCat.of M.grp)),
      Function.Surjective (profHom f) ∧
      (∃ S : Finset (completion (GrpCat.of G)), (∀ s ∈ S, s ∈ (profHom f).ker) ∧
        Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker) ∧
      ((profHom f).comp (eta (GrpCat.of G)).hom).range = A) →
    ∀ a : A, a ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (t : ℕ), Nat.card Q = 2 ^ t ∧
        ∃ (q : completion (GrpCat.of M.grp) →* Q),
          IsOpen (q.ker : Set (completion (GrpCat.of M.grp))) ∧ q a.1 ≠ 1
/-- **Textbook classification of finite covers:** for `g ≥ 2`, every finite-index subgroup `H` of
`OrientableSurfaceGroup g` is isomorphic to `OrientableSurfaceGroup (1 + H.index * (g - 1))`. -/
def SurfaceFiniteCoverInput : Prop :=
  ∀ (g : ℕ) (_ : 2 ≤ g) (H : Subgroup (OrientableSurfaceGroup g)) [H.FiniteIndex],
    Nonempty (H ≃* OrientableSurfaceGroup (1 + H.index * (g - 1)))
/-- **Textbook affine Lang–Weil lower bound and upper bound over `𝔽₂` (`[LW, TaoLW Thm 9.0.3]`):**
1. For any prime ideal `p` of a finitely generated `𝔽₂`-algebra `S` with `ringKrullDim (S ⧸ p) = c`,
   there is `e ≥ 1` such that for all `ε > 0` and all large `a`, with `q = 2 ^ (e * (a + 1))`,
   `1 - ε ≤ #(S ⧸ p →ₐ[ZMod 2] GaloisField 2 (e * (a + 1))) / q ^ c`.
2. For any finitely generated `𝔽₂`-algebra `S'` with `ringKrullDim S' ≤ c` there is `C ≥ 0` such
   that `#(S' →ₐ[ZMod 2] GaloisField 2 (a + 1)) ≤ C * (2 ^ (a + 1)) ^ c` for all `a`. -/
def AffineLangWeilInput : Prop :=
  (∀ (S : Type) [CommRing S] [Algebra (ZMod 2) S] [Algebra.FiniteType (ZMod 2) S]
    (p : Ideal S) [p.IsPrime] (c : ℕ), ringKrullDim (S ⧸ p) = (c : WithBot ℕ∞) →
    ∃ e : ℕ, 1 ≤ e ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop,
      1 - ε ≤ (Nat.card ((S ⧸ p) →ₐ[ZMod 2] GaloisField 2 (e * (a + 1))) : ℝ) /
        ((2 : ℝ) ^ (e * (a + 1))) ^ c) ∧
  (∀ (S' : Type) [CommRing S'] [Algebra (ZMod 2) S'] [Algebra.FiniteType (ZMod 2) S'] (c : ℕ),
    ringKrullDim S' ≤ (c : WithBot ℕ∞) → ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ,
      (Nat.card (S' →ₐ[ZMod 2] GaloisField 2 (a + 1)) : ℝ) ≤ C * ((2 : ℝ) ^ (a + 1)) ^ c)
/-- `Gamma` is determined by its profinite completion: every finitely generated residually finite
group `A` whose completion is isomorphic to that of `Gamma` is isomorphic to `Gamma`. -/
def IndividualProfiniteRigid (Gamma : Type) [Group Gamma] : Prop :=
  ∀ (A : Type) [Group A] [Group.FG A], IsResiduallyFinite A →
    Nonempty (completion (GrpCat.of A) ≅ completion (GrpCat.of Gamma)) → Nonempty (A ≃* Gamma)
/-- Type `FP₂(ℚ)` (Bieri): the trivial `ℚ[G]`-module `TrivialRat G` admits an exact sequence
`P₂ → P₁ → P₀ → TrivialRat G → 0` of finitely generated projective left `ℚ[G]`-modules. -/
def IsFP2Q (G : Type) [Group G] : Prop :=
  ∃ (P₂ P₁ P₀ : Type) (_ : AddCommGroup P₂) (_ : AddCommGroup P₁) (_ : AddCommGroup P₀)
    (_ : Module (MonoidAlgebra ℚ G) P₂) (_ : Module (MonoidAlgebra ℚ G) P₁)
    (_ : Module (MonoidAlgebra ℚ G) P₀) (_ : Module.Finite (MonoidAlgebra ℚ G) P₂)
    (_ : Module.Finite (MonoidAlgebra ℚ G) P₁) (_ : Module.Finite (MonoidAlgebra ℚ G) P₀)
    (_ : Module.Projective (MonoidAlgebra ℚ G) P₂) (_ : Module.Projective (MonoidAlgebra ℚ G) P₁)
    (_ : Module.Projective (MonoidAlgebra ℚ G) P₀) (f₂ : P₂ →ₗ[MonoidAlgebra ℚ G] P₁)
    (f₁ : P₁ →ₗ[MonoidAlgebra ℚ G] P₀) (f₀ : P₀ →ₗ[MonoidAlgebra ℚ G] TrivialRat G),
    Function.Surjective f₀ ∧ LinearMap.range f₁ = LinearMap.ker f₀ ∧
    LinearMap.range f₂ = LinearMap.ker f₁
/-- Residually free: every nonidentity element survives in some finitely generated free group. -/
def IsResiduallyFree (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (n : ℕ) (φ : G →* FreeGroup (Fin n)), φ g ≠ 1
/-- `G` is isomorphic to a `PresentedGroup` with finitely many generators and relators. -/
def IsFinitelyPresented (G : Type) [Group G] : Prop :=
  ∃ (n m : ℕ) (rels : Fin m → FreeGroup (Fin n)), Nonempty (G ≃* PresentedGroup (Set.range rels))
/-- A subgroup `H ≤ D` is closed (separable) in the profinite topology of `D` if every
`x ∈ D \ H` is separated from `H` by a homomorphism to a finite group. -/
def IsProfiniteClosed {D : Type} [Group D] (H : Subgroup D) : Prop :=
  ∀ x : D, x ∉ H → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : D →* Q), ∀ y ∈ H, q y ≠ q x
/-- Pair projection `p_{ij} : (∀ k, Γ k) →* Γ i × Γ j`. -/
def piPairProj {s : ℕ} (Γ : Fin s → Type) [∀ k, Group (Γ k)] (i j : Fin s) :
    (∀ k : Fin s, Γ k) →* Γ i × Γ j := (Pi.evalMonoidHom Γ i).prod (Pi.evalMonoidHom Γ j)
/-- Virtual surjection to pairs (VSP): `H` has finite-index image in `Γ i × Γ j` for all `i ≠ j`. -/
def IsVSP {s : ℕ} {Γ : Fin s → Type} [∀ k, Group (Γ k)] (H : Subgroup (∀ k : Fin s, Γ k)) : Prop :=
  ∀ i j : Fin s, i ≠ j → (H.map (piPairProj Γ i j)).FiniteIndex
/-- **`[BHMS Thm A]` (Bridson–Howie–Miller–Short, arXiv:1205.6175, Theorem A):** every VSP subgroup
of a direct product of `s ≥ 2` finitely presented groups is finitely presented. -/
def BHMSThmAInput : Prop :=
  ∀ {s : ℕ}, 2 ≤ s → ∀ (Γ : Fin s → Type) [∀ i, Group (Γ i)], (∀ i, IsFinitelyPresented (Γ i)) →
    ∀ (H : Subgroup (∀ i : Fin s, Γ i)), IsVSP H → IsFinitelyPresented H
/-- **`[BHMS Prop 3.2(3)]` (same paper):** if `H` is a VSP subgroup of a direct product of `s ≥ 2`
finitely generated groups `Γ i`, then each projection `H → Γ i` has finitely generated kernel. -/
def BHMSProp32_3Input : Prop :=
  ∀ {s : ℕ}, 2 ≤ s → ∀ (Γ : Fin s → Type) [∀ i, Group (Γ i)] [∀ i, Group.FG (Γ i)],
    ∀ (H : Subgroup (∀ i : Fin s, Γ i)), IsVSP H →
      ∀ i : Fin s, Group.FG ((Pi.evalMonoidHom Γ i).comp H.subtype).ker
/-- **`[BHMS Thm D]` (same paper):** every finitely generated residually free group of
type `FP₂(ℚ)` is finitely presented. -/
def BHMSThmDInput : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFree G → IsFP2Q G → IsFinitelyPresented G
/-- **`[BW Thm B]` (Bridson–Wilton, arXiv:0706.4247, Theorem B):** Every finitely presented subgroup
of a finitely generated residually free group is closed (separable) in the profinite topology. -/
def BWThmBInput : Prop :=
  ∀ (D : Type) [Group D] [Group.FG D], IsResiduallyFree D →
    ∀ (H : Subgroup D), IsFinitelyPresented H → IsProfiniteClosed H
/-- **`[BW pp. 1–2]` (Bridson–Wilton, arXiv:0706.4247, pp. 1–2; Baumslag 1962):**
Every closed orientable surface group of genus `g ≥ 2` is residually free. -/
def SurfaceResiduallyFreeInput : Prop :=
  ∀ g : ℕ, 2 ≤ g → IsResiduallyFree (OrientableSurfaceGroup g)
/-- Generators of the group of a closed 2-orbifold with base surface `base` and `k` cone points. -/
inductive OrbifoldGen (base : BaseSurface) (k : ℕ) where
  | a (i : Fin k) | surfU (j : Fin base.orientGenus) | surfV (j : Fin base.orientGenus)
  | crosscap (j : Fin base.crosscapCount) deriving DecidableEq
/-- The word `∏_j [surfU_j, surfV_j] * ∏_j crosscap_j ^ 2` of the base surface. -/
def orbifoldSurfaceWord (base : BaseSurface) (k : ℕ) : FreeGroup (OrbifoldGen base k) :=
  (List.ofFn fun j : Fin base.orientGenus => FreeGroup.of (.surfU j) * FreeGroup.of (.surfV j) *
      (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of (.surfV j))⁻¹).prod *
  (List.ofFn fun j : Fin base.crosscapCount => (FreeGroup.of (.crosscap j)) ^ 2).prod
/-- The relators `a_i ^ p_i` and `(∏ a_i) * orbifoldSurfaceWord`. -/
inductive OrbifoldRel (base : BaseSurface) (orders : List ℕ) :
    FreeGroup (OrbifoldGen base orders.length) → Prop
  | conePow (i : Fin orders.length) :
      OrbifoldRel base orders ((FreeGroup.of (.a i)) ^ (orders.get i))
  | surfRel : OrbifoldRel base orders ((List.ofFn fun i : Fin orders.length =>
      FreeGroup.of (.a i)).prod * orbifoldSurfaceWord base orders.length)
/-- Concrete standard 2-orbifold group (no mirror boundary) for a base surface `base` and cone
orders `orders : List ℕ` (the statements take each `> 1`):
`⟨a_i, surfU_j, surfV_j, crosscap_j | a_i^{p_i} = 1, (∏ a_i) * orbifoldSurfaceWord = 1⟩`. -/
abbrev OrbifoldGroup (base : BaseSurface) (orders : List ℕ) : Type :=
  PresentedGroup { r : FreeGroup (OrbifoldGen base orders.length) | OrbifoldRel base orders r }
/-- A homeomorphism `h : ℝ ≃ₜ ℝ` lifting a homeomorphism of `ℝ / ℤ`: either orientation-preserving
(`Monotone`, `h (x + 1) = h x + 1`) or orientation-reversing (`Antitone`, `h (x + 1) = h x - 1`). -/
structure CircleHomeoLift where
  (toHomeomorph : ℝ ≃ₜ ℝ) (isOriPres : Bool)
  mono_or_anti : if isOriPres then Monotone toHomeomorph else Antitone toHomeomorph
  map_add_one' : ∀ x : ℝ,
    toHomeomorph (x + 1) = if isOriPres then toHomeomorph x + 1 else toHomeomorph x - 1
@[ext] theorem CircleHomeoLift.ext {f g : CircleHomeoLift}
    (h₁ : f.toHomeomorph = g.toHomeomorph) (h₂ : f.isOriPres = g.isOriPres) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl
/-- Orientation sign `+1` or `-1` of a lifted circle homeomorphism. -/
def CircleHomeoLift.sign (h : CircleHomeoLift) : ℤˣ := if h.isOriPres then 1 else -1
/-- Convert an orientation-preserving `CircleHomeoLift` to a `CircleDeg1Lift`. -/
def CircleHomeoLift.toDeg1Lift (h : CircleHomeoLift) (hpos : h.isOriPres = true) :
    CircleDeg1Lift where
  toFun := h.toHomeomorph; monotone' := by simpa [hpos] using h.mono_or_anti
  map_add_one' := fun x => by simpa [hpos] using h.map_add_one' x
/-- Rotation number in `AddCircle (1 : ℝ)` of an orientation-preserving lifted homeomorphism. -/
noncomputable def CircleHomeoLift.rotationNumber (h : CircleHomeoLift) (hpos : h.isOriPres = true) :
    AddCircle (1 : ℝ) := ((h.toDeg1Lift hpos).translationNumber : AddCircle (1 : ℝ))
/-- Group structure on `CircleHomeoLift` (composition of homeomorphisms of `ℝ`). -/
instance instGroupCircleHomeoLift : Group CircleHomeoLift where
  mul f g :=
    { toHomeomorph := g.toHomeomorph.trans f.toHomeomorph, isOriPres := (f.isOriPres == g.isOriPres)
      mono_or_anti := by
        rcases f with ⟨f, _ | _, hf, _⟩ <;> rcases g with ⟨g, _ | _, hg, _⟩ <;>
          exact fun _ _ h => hf (hg h)
      map_add_one' := fun x => by
        rcases f with ⟨f, _ | _, _, hf⟩ <;> rcases g with ⟨g, _ | _, _, hg⟩ <;>
          refine (congrArg f (hg x)).trans ?_
        · exact eq_add_of_sub_eq ((hf (g x - 1)).symm.trans (congrArg f (sub_add_cancel _ _)))
        · exact hf (g x)
        · exact eq_sub_of_add_eq ((hf (g x - 1)).symm.trans (congrArg f (sub_add_cancel _ _)))
        · exact hf (g x) }
  one := ⟨Homeomorph.refl ℝ, true, monotone_id, fun _ => rfl⟩
  inv f :=
    { toHomeomorph := f.toHomeomorph.symm, isOriPres := f.isOriPres
      mono_or_anti := by
        rcases f with ⟨f, _ | _, hf, _⟩ <;> intro x y hxy
        · exact (Antitone.strictAnti_of_injective hf f.injective).le_iff_ge.mp
            (by rwa [f.apply_symm_apply, f.apply_symm_apply])
        · exact (Monotone.strictMono_of_injective hf f.injective).le_iff_le.mp
            (by rwa [f.apply_symm_apply, f.apply_symm_apply])
      map_add_one' := fun y => by
        rcases f with ⟨f, _ | _, _, hf⟩ <;> refine f.symm_apply_eq.mpr (Eq.symm ?_)
        · have h := hf (f.symm y - 1)
          rw [sub_add_cancel, f.apply_symm_apply] at h
          exact eq_add_of_sub_eq h.symm
        · exact (hf (f.symm y)).trans (congrArg (· + 1) (f.apply_symm_apply y)) }
  mul_assoc _ _ _ := CircleHomeoLift.ext rfl
    ((by decide : ∀ p q r : Bool, ((p == q) == r) = (p == (q == r))) _ _ _)
  one_mul a := CircleHomeoLift.ext rfl (Bool.true_beq a.isOriPres)
  mul_one a := CircleHomeoLift.ext rfl (beq_true a.isOriPres)
  inv_mul_cancel a := CircleHomeoLift.ext (Homeomorph.ext a.toHomeomorph.symm_apply_apply)
    (beq_self_eq_true a.isOriPres)
/-- Integer translations inside `CircleHomeoLift` (`x ↦ x + n`). -/
def circleIntTrans (n : ℤ) : CircleHomeoLift where
  toHomeomorph := Homeomorph.addRight (n : ℝ); isOriPres := true
  mono_or_anti := by
    simp only [↓reduceIte]; intro x y hxy; change x + (n : ℝ) ≤ y + (n : ℝ); linarith
  map_add_one' := fun x => by
    simp only [↓reduceIte]; change (x + 1) + (n : ℝ) = (x + (n : ℝ)) + 1; ring
/-- Base orbifold group of a Seifert symbol `S`. -/
abbrev SeifertBaseGroup (S : SeifertSymbol) : Type := OrbifoldGroup S.base (S.cones.map (·.p))
/-- Regular fibre generator `h` in `SeifertGroup S`. -/
def seifertFibreGen (S : SeifertSymbol) : SeifertGroup S := PresentedGroup.of (.h : SeifertGen S)
/-- `i`-th cone generator `a_i` in `SeifertBaseGroup S`. -/
def seifertBaseConeGen (S : SeifertSymbol) (i : Fin S.cones.length) : SeifertBaseGroup S :=
  PresentedGroup.of (.a (i.cast (List.length_map _).symm))
/-- The generator map of `orbifoldOrientationChar` sends every relator to `1`. -/
theorem orbifoldOrientationChar_rel (base : BaseSurface) (orders : List ℕ) :
    ∀ r ∈ {r | OrbifoldRel base orders r}, FreeGroup.lift (fun g : OrbifoldGen base orders.length =>
      match g with | .crosscap _ => (-1 : ℤˣ) | _ => 1) r = 1 := by
  have h1 : ∀ {G : Type} [Group G] (φ : G →* ℤˣ) {n : ℕ} (w : Fin n → G),
      (∀ i, φ (w i) = 1) → φ (List.ofFn w).prod = 1 := by
    intro G _ φ n w hw; rw [map_list_prod, List.map_ofFn]
    exact List.prod_eq_one fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hw i
  intro r hr; cases hr with
  | conePow i => rw [map_pow, FreeGroup.lift_apply_of]; exact one_pow _
  | surfRel => rw [orbifoldSurfaceWord, map_mul, map_mul, h1 _ _ fun _ => rfl,
      h1 _ _ fun _ => rfl, h1 _ _ fun _ => rfl, one_mul, one_mul]
/-- Orientation character `ε : OrbifoldGroup base orders →* ℤˣ` sending crosscap generators to `-1`
and all cone / orientable surface generators to `+1`. -/
def orbifoldOrientationChar (base : BaseSurface) (orders : List ℕ) :
    OrbifoldGroup base orders →* ℤˣ :=
  PresentedGroup.toGroup (f := fun g : OrbifoldGen base orders.length =>
    match g with | .crosscap _ => -1 | _ => 1) (orbifoldOrientationChar_rel base orders)
/-- Orbifold action on `S¹` via lifted circle homeomorphisms modulo `ℤ`-translations: every element
acts with orientation sign equal to `orbifoldOrientationChar`, and each cone generator `a_i` has
rotation number `1 / p_i (mod 1)`. -/
structure OrbifoldCircleAction (S : SeifertSymbol) where
  liftAct : SeifertBaseGroup S → CircleHomeoLift
  hmul : ∀ x y, ∃ n : ℤ, liftAct (x * y) = liftAct x * liftAct y * circleIntTrans n
  hsign : ∀ x, (liftAct x).sign = orbifoldOrientationChar S.base (S.cones.map (·.p)) x
  hcone_rot : ∀ i : Fin S.cones.length,
    ∃ (hpos : (liftAct (seifertBaseConeGen S i)).isOriPres = true),
      (liftAct (seifertBaseConeGen S i)).rotationNumber hpos =
        (((1 : ℝ) / ((S.cones.get i).p : ℝ)) : AddCircle (1 : ℝ))
/-- Conjugation automorphism on a normal subgroup `N ⊴ A` by `a : A`. -/
def conjOnNormal {A : Type} [Group A] (N : Subgroup A) [N.Normal] (a : A) : N ≃* N where
  toFun y := ⟨a * y.1 * a⁻¹, ‹N.Normal›.conj_mem y.1 y.2 a⟩
  invFun y := ⟨a⁻¹ * y.1 * a, by simpa using ‹N.Normal›.conj_mem y.1 y.2 a⁻¹⟩
  left_inv y := Subtype.ext (by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one])
  right_inv y := Subtype.ext (by
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one])
  map_mul' _ _ := Subtype.ext conj_mul.symm
/-- Conjugation action `(G ⧸ L) →* MulAut L` induced on a normal lattice `L ≃* ℤ^d`. -/
def flatLatticeConjAct {G : Type} [Group G] {d : ℕ}
    (L : Subgroup G) [L.Normal] (eL : L ≃* (Fin d → Multiplicative ℤ)) : (G ⧸ L) →* MulAut L :=
  QuotientGroup.lift L
    { toFun := fun g => conjOnNormal L g
      map_one' := MulEquiv.ext fun x => Subtype.ext (by
        change 1 * x.1 * 1⁻¹ = x.1; rw [one_mul, inv_one, mul_one])
      map_mul' := fun a b => MulEquiv.ext fun x => Subtype.ext (by
        change a * b * x.1 * (a * b)⁻¹ = a * (b * x.1 * b⁻¹) * a⁻¹
        simp only [mul_inv_rev, mul_assoc]) }
    (by
      intro x hx; refine MulEquiv.ext fun y => Subtype.ext ?_; change x * y.1 * x⁻¹ = y.1
      have hcomm : (⟨x, hx⟩ : L) * y = y * ⟨x, hx⟩ := by
        apply eL.injective; rw [map_mul, map_mul, mul_comm]
      have hval : x * y.1 = y.1 * x := congrArg Subtype.val hcomm
      rw [hval, mul_inv_cancel_right])
/-- Matrix over `ℤ` of a group automorphism `α` of `Fin d → Multiplicative ℤ`. -/
def mulAutZPowMatrix {d : ℕ} (α : (Fin d → Multiplicative ℤ) ≃* (Fin d → Multiplicative ℤ)) :
    Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => Multiplicative.toAdd (α (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ))) i)
/-- **Concrete crystallographic predicate:** a finitely generated group `G` admitting a concrete
**free** orientation-preserving affine crystallographic action `v ↦ M(g) v + t(g)` on `ℝ³`, with
`M : G →* SL₃(ℤ)` having finite-index translation lattice `L = ker M ≃* ℤ³` acting by lattice
translations `t(l) = eL(l)`. -/
def IsOrientableClosedFlat3ManifoldGroup (G : Type) [Group G] : Prop :=
  Group.FG G ∧
  ∃ (L : Subgroup G) (_ : L.Normal) (_ : L.FiniteIndex) (eL : L ≃* (Fin 3 → Multiplicative ℤ))
    (M : G →* Matrix.SpecialLinearGroup (Fin 3) ℤ) (t : G → (Fin 3 → ℝ)), L = M.ker ∧
    (∀ g₁ g₂, t (g₁ * g₂) = t g₁ + ((M g₁).1.map (Int.cast : ℤ → ℝ)).mulVec (t g₂)) ∧
    (∀ l : L, t l.1 = fun i => ((eL l i).toAdd : ℝ)) ∧
    (∀ (g : G) (v : Fin 3 → ℝ), ((M g).1.map (Int.cast : ℤ → ℝ)).mulVec v + t g = v → g = 1)
/-- Orbifold Euler characteristic of a closed 2-orbifold `(base; orders)`. -/
def orbChi (base : BaseSurface) (orders : List ℕ) : ℚ :=
  (base.eulerChar : ℚ) - (orders.map (fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ))).sum
lemma orbifoldConeGen_mem_oriChar_ker (base : BaseSurface) (orders : List ℕ)
    (i : Fin orders.length) : (PresentedGroup.of (.a i) : OrbifoldGroup base orders) ∈
      (orbifoldOrientationChar base orders).ker :=
  MonoidHom.mem_ker.mpr (PresentedGroup.toGroup.of _)
/-- Continuous extension of `orbifoldOrientationChar base orders` to the profinite completion. -/
noncomputable def orbifoldProfOriChar (base : BaseSurface) (orders : List ℕ) :
    completion (GrpCat.of (OrbifoldGroup base orders)) →* ℤˣ :=
  let _ : TopologicalSpace ℤˣ := ⊥; have _ : DiscreteTopology ℤˣ := ⟨rfl⟩
  have _ : IsTopologicalGroup ℤˣ := {}; have _ : CompactSpace ℤˣ := Finite.compactSpace
  have _ : TotallyDisconnectedSpace ℤˣ :=
    @TotallySeparatedSpace.totallyDisconnectedSpace _ _ (TotallySeparatedSpace.of_discrete _)
  profHom (lift (P := ProfiniteGrp.of ℤˣ) (GrpCat.ofHom (orbifoldOrientationChar base orders)))
/-- Continuous extension of the base orientation character of `S` to the completed base group. -/
noncomputable def baseProfOriChar (S : SeifertSymbol) :
    completion (GrpCat.of (SeifertBaseGroup S)) →* ℤˣ :=
  orbifoldProfOriChar S.base (S.cones.map (·.p))

/-! #### The published and textbook inputs of Sections 4 and 5 -/
/-- **2-orbifold base facts:** for every closed 2-orbifold `(base; orders)` with all `p > 1` and
`orbChi ≤ 0`, and `B = OrbifoldGroup base orders`:
1. `B` is residually finite,
2. each cone generator `a_i` has exact order `orders.get i`,
3. there is a finite-index orientable surface subgroup of genus `g ≥ 1` (`g ≥ 2` when `orbChi < 0`),
4. when `orbChi < 0`, in the orientation-preserving index-`≤ 2` subgroup `P = ker ε`, each `⟨a_i⟩`
   is maximal finite, every nontrivial maximal finite subgroup of `P` is `B`-conjugate to some
   `⟨a_i⟩`, and `⟨a_i⟩, ⟨a_j⟩` with `i ≠ j` are not `B`-conjugate.
(Sources for 4: orientable bases — Davis–Pearson, arXiv:math/0201091, Introduction; Katok, *Fuchsian
Groups* (1992), Thm. 3.5.2; Broughton–Wootton, arXiv:1003.3262, Thm. 2(3); nonorientable bases —
`[GoelNEC, Lem. 8.4]`.) -/
def OrbifoldBaseFactsInput : Prop :=
  ∀ (base : BaseSurface) (orders : List ℕ), (∀ p ∈ orders, 1 < p) → orbChi base orders ≤ 0 →
    let B := OrbifoldGroup base orders
    let P := (orbifoldOrientationChar base orders).ker
    IsResiduallyFinite B ∧
    (∀ i : Fin orders.length, orderOf (PresentedGroup.of (.a i) : B) = orders.get i) ∧
    (∃ (U : Subgroup B) (_ : U.FiniteIndex) (g : ℕ), 1 ≤ g ∧ (orbChi base orders < 0 → 2 ≤ g) ∧
      Nonempty (U ≃* OrientableSurfaceGroup g)) ∧
    (orbChi base orders < 0 →
      (∀ i : Fin orders.length,
        let ai : P := ⟨PresentedGroup.of (.a i), orbifoldConeGen_mem_oriChar_ker base orders i⟩
        Maximal (fun D : Subgroup P => Finite D) (Subgroup.zpowers ai)) ∧
      (∀ C : Subgroup P, C ≠ ⊥ → Maximal (fun D : Subgroup P => Finite D) C →
        ∃ (i : Fin orders.length) (b : B), (C.map P.subtype).map (MulAut.conj b).toMonoidHom =
            Subgroup.zpowers (PresentedGroup.of (.a i) : B)) ∧
      (∀ i₁ i₂ : Fin orders.length, (∃ b : B,
          (Subgroup.zpowers (PresentedGroup.of (.a i₁) : B)).map (MulAut.conj b).toMonoidHom =
            Subgroup.zpowers (PresentedGroup.of (.a i₂) : B)) → i₁ = i₂))
/-- **Hyperbolic 2-orbifold boundary action (`[BoundarySurvey, Props. 2.20, 2.23]` + textbook):**
Torsion classification (Davis–Pearson, arXiv:math/0201091, intro; `[GoelNEC, Lem. 8.4]`).
Circle actions: every hyperbolic base has an `OrbifoldCircleAction`, and these can be chosen so that
every isomorphism of hyperbolic base groups is conjugation by a lifted circle homeomorphism, up to
integer translations. Only the existence of such actions is assumed. The definition does not require
them to be faithful or the canonical ones. Source: the canonical action on `∂ℍ² ≅ S¹`, with rotation
numbers by Geiges–Gonzalo Pérez, arXiv:1004.1979, §2 p. 3, and Mann, arXiv:1510.00728, Prop. 5.3
(orientable bases), and by the analogous polygon presentation (nonorientable bases). -/
def HyperbolicActionInput : Prop :=
  (∀ S : SeifertSymbol, S.isHyperbolicBase →
    (∀ x : SeifertBaseGroup S, x ≠ 1 → IsOfFinOrder x →
      ∃ (i : Fin S.cones.length) (g : SeifertBaseGroup S) (k : ℤ),
        x = g * (seifertBaseConeGen S i) ^ k * g⁻¹) ∧
    (∀ (i₁ i₂ : Fin S.cones.length) (g : SeifertBaseGroup S) (k : ℤ),
      seifertBaseConeGen S i₁ = g * (seifertBaseConeGen S i₂) ^ k * g⁻¹ → i₁ = i₂)) ∧
  (∃ act : ∀ (S : SeifertSymbol), S.isHyperbolicBase → OrbifoldCircleAction S,
    ∀ (S S' : SeifertSymbol) (hS : S.isHyperbolicBase) (hS' : S'.isHyperbolicBase)
      (φ : SeifertBaseGroup S ≃* SeifertBaseGroup S'), ∃ h : CircleHomeoLift, ∀ x, ∃ n : ℤ,
        (act S' hS').liftAct (φ x) = h * (act S hS).liftAct x * h⁻¹ * circleIntTrans n)
/-- **`[BCR, Theorem 5.1]` (finite subgroups of profinite completions of Fuchsian groups):**
For every hyperbolic Seifert base `S` and `P = ker ε`: every finite subgroup of `P̂` is conjugate
into `P`, maximal finite subgroups of `P` stay maximal finite in `P̂`, and two of them that are
conjugate in `P̂` are conjugate in `P`. -/
def BCRFiniteSubgroupInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase →
    let P : Subgroup (SeifertBaseGroup S) :=
      (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
    let j : P →* completion (GrpCat.of P) := (eta (GrpCat.of P)).hom
    (∀ C : Subgroup (completion (GrpCat.of P)), Finite C →
      ∃ u : completion (GrpCat.of P), ∀ c ∈ C, ∃ b : P, u * c * u⁻¹ = j b) ∧
    (∀ C : Subgroup P, Maximal (fun D : Subgroup P => Finite D) C →
      Maximal (fun D : Subgroup (completion (GrpCat.of P)) => Finite D) (C.map j)) ∧
    (∀ C₁ C₂ : Subgroup P, Maximal (fun D : Subgroup P => Finite D) C₁ →
      Maximal (fun D : Subgroup P => Finite D) C₂ → (∃ u : completion (GrpCat.of P),
        (C₁.map j).map (MulAut.conj u).toMonoidHom = C₂.map j) →
      ∃ b : P, C₁.map (MulAut.conj b).toMonoidHom = C₂)
/-- **`[BCR, Corollary 5.2]`:** for every hyperbolic Seifert base `S` and `P = ker ε`, the
completion of `P` has no nontrivial finite normal subgroup. -/
def BCRNoFiniteNormalInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase →
    let P : Subgroup (SeifertBaseGroup S) :=
      (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
    ∀ N : Subgroup (completion (GrpCat.of P)), N.Normal → Finite N → N = ⊥
/-- **`[GoelCoc, Theorem 1.1]`:** profinite rigidity of the orientable hyperbolic base groups. -/
def OrientableHypRecognitionInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase → S.base.isOrientable = true →
    IndividualProfiniteRigid (SeifertBaseGroup S)
/-- **`[GoelNEC, Theorem A and Proposition 8.3(1)-(3)]` (nonorientable hyperbolic recognition):**
A finitely generated residually finite `A` with the same profinite completion as a nonorientable
hyperbolic base `SeifertBaseGroup S` and no orientation-reversing involution (`χA x = -1 → x^2 ≠ 1`)
is isomorphic to a reflection-free nonorientable orbifold group with matching orientation character
and equal orbifold Euler characteristic. Here `χA` is the pullback of the orientation character of the base
along the given isomorphism of the profinite completions. -/
def NECRecognitionInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase → S.base.isOrientable = false →
  ∀ (A : Type) [Group A] [Group.FG A], IsResiduallyFinite A →
  ∀ (Φ : completion (GrpCat.of A) ≅ completion (GrpCat.of (SeifertBaseGroup S))) (χA : A →* ℤˣ),
    (∀ x : A, χA x = baseProfOriChar S ((profHom Φ.hom) ((eta (GrpCat.of A)).hom x))) →
    (∀ x : A, χA x = -1 → x ^ 2 ≠ 1) →
    ∃ (g' : ℕ) (hg' : 1 ≤ g') (orders' : List ℕ), (∀ p ∈ orders', 1 < p) ∧
      orbChi (.nonorientable g' hg') orders' = S.orbifoldEulerChar ∧
      ∃ eA : A ≃* OrbifoldGroup (.nonorientable g' hg') orders',
        ∀ x : A, orbifoldOrientationChar (.nonorientable g' hg') orders' (eA x) = χA x
/-- **Textbook Euclidean 2-orbifold lattice (`orbChi = 0`):** every closed Euclidean 2-orbifold group
`B` without mirrors has a normal finite-index translation lattice `L ≃* ℤ²` inside `P = ker ε` such
that `B ⧸ L` acts faithfully on `L` with determinant `ε`, `P ⧸ L` is cyclic, and no element of `P \ L`
fixes a nontrivial element of `L`. -/
def EuclideanLatticeInput : Prop :=
  ∀ (base : BaseSurface) (orders : List ℕ), (∀ p ∈ orders, 1 < p) → orbChi base orders = 0 →
    let B := OrbifoldGroup base orders
    let ε := orbifoldOrientationChar base orders
    let P := ε.ker
    ∃ (L : Subgroup B) (_ : L.Normal) (_ : L.FiniteIndex) (eL : L ≃* (Fin 2 → Multiplicative ℤ)),
      L ≤ P ∧ Function.Injective (flatLatticeConjAct L eL) ∧
      (∀ b : B, (mulAutZPowMatrix ((eL.symm.trans
          (flatLatticeConjAct L eL (QuotientGroup.mk b))).trans eL)).det = (ε b : ℤ)) ∧
      IsCyclic (P ⧸ L.subgroupOf P) ∧
      (∀ x : P, x.1 ∉ L → ∀ v ∈ L, x.1 * v * x.1⁻¹ = v → v = 1)
/-- **Textbook classification of concrete reflection-free plane crystallographic actions:** given a
concrete affine crystallographic action `v ↦ M(x) v + t(x)` of a finitely generated group `A` on
`ℝ²` with finite-index translation lattice `L' = ker M ≃* ℤ²` acting by integer translations and no
mirror reflection (`det M(x) = -1 → x ^ 2 ≠ 1`), `A` is isomorphic to a reflection-free Euclidean
2-orbifold group `OrbifoldGroup base' orders'` with `orbChi = 0` and orientation character equal to
`det ∘ M`. -/
def PlaneCrystallographicActionInput : Prop :=
  ∀ (A : Type) [Group A] [Group.FG A] (L' : Subgroup A) [L'.Normal] [L'.FiniteIndex]
    (eL' : L' ≃* (Fin 2 → Multiplicative ℤ)) (M : A →* Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (t : A → (Fin 2 → ℝ)), L' = M.ker →
    (∀ x y, t (x * y) = t x + ((M x).1.map (Int.cast : ℤ → ℝ)).mulVec (t y)) →
    (∀ l : L', t l.1 = fun i => ((eL' l i).toAdd : ℝ)) →
    (∀ x : A, (M x).1.det = -1 → x ^ 2 ≠ 1) →
    ∃ (base' : BaseSurface) (orders' : List ℕ),
      (∀ p ∈ orders', 1 < p) ∧ orbChi base' orders' = 0 ∧ ∃ eA : A ≃* OrbifoldGroup base' orders',
        ∀ x : A, (orbifoldOrientationChar base' orders' (eA x) : ℤ) = (M x).1.det
/-- **`[Wilkes, Table 1, Propositions 4.5, 4.6, proof of Theorem 5.2]`:** consequences of the
geometry for `SeifertGroup S`:
1. `χ > 0, e ≠ 0`: `SeifertGroup S` is finite (`[Wilkes, Table 1, Prop. 4.6]`).
2. `χ ≤ 0`: `h` has infinite order (`[Wilkes, Prop. 4.5]`), and `SeifertGroup S` is torsion-free.
   (The universal cover is contractible, `[Wilkes, Prop. 4.6, proof of Thm. 5.2]` and Scott (1983),
   Thm. 5.3(ii), and the group of a finite-dimensional aspherical space is torsion-free.)
3. Flat (`χ = 0, e = 0`): `SeifertGroup S` is a concrete orientable closed flat 3-manifold group
   (`[Wilkes, Table 1, Prop. 4.6]` + Bieberbach's theorem). -/
def WilkesSeifertGeometryInput : Prop :=
  (∀ S : SeifertSymbol, S.isSphericalBase → S.eulerNumber ≠ 0 → Finite (SeifertGroup S)) ∧
  (∀ S : SeifertSymbol, S.orbifoldEulerChar ≤ 0 → (∀ k : ℤ, (seifertFibreGen S) ^ k = 1 → k = 0) ∧
    (∀ (x : SeifertGroup S) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)) ∧
  (∀ S : SeifertSymbol, S.isEuclideanBase → S.eulerNumber = 0 →
    IsOrientableClosedFlat3ManifoldGroup (SeifertGroup S))
/-- **`[Platycosms, Table 6]`:** the six orientable closed flat 3-manifold groups are distinguished
by their abelianizations. -/
def PlatycosmsInput : Prop :=
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂],
    IsOrientableClosedFlat3ManifoldGroup G₁ → IsOrientableClosedFlat3ManifoldGroup G₂ →
    Nonempty (Abelianization G₁ ≃* Abelianization G₂) → Nonempty (G₁ ≃* G₂)
/-- Generators `c_1, ..., c_a, x_1, ..., x_ℓ` of `BoundaryBaseGroup`. -/
inductive BoundaryBaseGen (a ℓ : ℕ) where | c (i : Fin a) | x (j : Fin ℓ) deriving DecidableEq
/-- The relators `c_i ^ p_i`. -/
inductive BoundaryBaseRel {a ℓ : ℕ} (p : Fin a → ℕ) : FreeGroup (BoundaryBaseGen a ℓ) → Prop
  | conePow (i : Fin a) : BoundaryBaseRel p ((FreeGroup.of (.c i)) ^ (p i))
/-- Concrete free-product base orbifold group `B = F_ℓ * C_{p_1} * ⋯ * C_{p_a}`
(the statements take `p_i ≥ 2`): `⟨c_1, ..., c_a, x_1, ..., x_ℓ | c_i^{p_i} = 1⟩`. -/
abbrev BoundaryBaseGroup {a : ℕ} (ℓ : ℕ) (p : Fin a → ℕ) : Type :=
  PresentedGroup { r : FreeGroup (BoundaryBaseGen a ℓ) | BoundaryBaseRel p r }
/-- The three-case classification of fundamental groups of compact connected orientable Seifert
fibred 3-manifolds with nonempty boundary (`[Xu §8.1, Cor 8.3]`):
1. Solid torus (`ℤ`) or thickened torus (`ℤ²`),
2. Twisted interval bundle over the Klein bottle (`IsSplitInversionZByZ`),
3. Extension `1 → ⟨h⟩ ≅ ℤ → Π → B → 1` with sign action over a virtually nonabelian free boundary
   base `B = F_ℓ * C_{p_1} * ⋯ * C_{p_a}` (`p_i ≥ 2`), where `Π` is torsion-free. This is assumed
   (the manifold is aspherical, and the group of a finite-dimensional aspherical space has this). -/
def IsBoundarySeifertGroup (Pi : Type) [Group Pi] : Prop :=
  (∃ r : ℕ, (r = 1 ∨ r = 2) ∧ Nonempty (Pi ≃* (Fin r → Multiplicative ℤ))) ∨
  Nonempty (IsSplitInversionZByZ Pi) ∨
  (Group.FG Pi ∧ ∃ (a ℓ : ℕ) (p : Fin a → ℕ) (_ : ∀ i, 2 ≤ p i)
      (U : Subgroup (BoundaryBaseGroup ℓ p)) (_ : U.FiniteIndex)
      (r : ℕ) (_ : 2 ≤ r) (_ : Nonempty (U ≃* FreeGroup (Fin r)))
      (πPi : Pi →* BoundaryBaseGroup ℓ p) (_ : Function.Surjective πPi)
      (hPi : Pi) (_ : hPi ∈ πPi.ker) (_ : ∀ y ∈ πPi.ker, ∃ k : ℤ, y = hPi ^ k)
      (_ : ∀ k : ℤ, hPi ^ k = 1 → k = 0)
      (_ : ∀ x : Pi, x * hPi * x⁻¹ = hPi ∨ x * hPi * x⁻¹ = hPi⁻¹),
      ∀ (x : Pi) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
/-- Finite subgroups of the completion of a free product of a free group and finite cyclic groups
are conjugate into the discrete group (`[GoelNonCoc, Proposition 4.2(1)]`, going back to Herfort and
Ribes (1985)). -/
def FreeProductFiniteSubgroupInput : Prop :=
  ∀ {a ℓ : ℕ} (p : Fin a → ℕ), (∀ i, 2 ≤ p i) →
    ∀ C : Subgroup (completion (GrpCat.of (BoundaryBaseGroup ℓ p))), Finite C →
      ∃ u : completion (GrpCat.of (BoundaryBaseGroup ℓ p)), ∀ c ∈ C,
        ∃ b : BoundaryBaseGroup ℓ p, u * c * u⁻¹ = etaHom (BoundaryBaseGroup ℓ p) b

end BridsonSeifertProfinite.Proofs

namespace BridsonSeifertProfinite

open scoped BigOperators Classical
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion
open BridsonSeifertProfinite.Proofs

/-! ### Part I: Printed main theorems (15 declarations) -/

theorem paper_lem_2_2_pro_two_detection
    (hLW : AffineLangWeilInput) : ProTwoDetectionStmt := by
  sorry

theorem paper_lem_2_3_compare_towers
    (J : Type) [Group J] [Group.IsFinitelyPresented J]
    {Tower : Type}
    (J_seq : Tower → ℕ → Subgroup J)
    [∀ T i, (J_seq T i).Normal]
    [∀ T i, (J_seq T i).FiniteIndex]
    (hdesc : ∀ T i, J_seq T (i + 1) ≤ J_seq T i) :
    (∀ T : Tower, ∃ L : ℝ,
      Tendsto (fun i => (rationalB1 (J_seq T i) : ℝ) / ((J_seq T i).index : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : Tower, (⨅ i, J_seq T₁ i) = (⨅ i, J_seq T₂ i) →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (rationalB1 (J_seq T₁ i) : ℝ) / ((J_seq T₁ i).index : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (rationalB1 (J_seq T₂ i) : ℝ) / ((J_seq T₂ i).index : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) := by
  sorry

theorem paper_thm_2_1_kernel_density
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (G : Type) [Group G] [Group.FG G]
    (P : ProfiniteGrp.{0})
    (f : completion (GrpCat.of G) ⟶ P)
    (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker)
    (M : FuchsianBaseModel)
    (P_open : Subgroup P) (hP_open : IsOpen (P_open : Set P))
    (hP_model : Nonempty (ContinuousMulEquiv P_open (completion (GrpCat.of M.grp)))) :
    let discreteHom : G →* P := (profHom f).comp (eta (GrpCat.of G)).hom
    let naturalMap : completion (GrpCat.of discreteHom.range) ⟶ P :=
      lift (GrpCat.ofHom discreteHom.range.subtype)
    (profHom naturalMap).ker = ⊥ ∧
    CategoryTheory.IsIso naturalMap ∧
    closure (etaFn (GrpCat.of G) '' (discreteHom.ker : Set G)) =
      ((profHom f).ker : Set (completion (GrpCat.of G))) := by
  sorry

theorem paper_cor_2_4_fuchsian_recovery
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (G Gamma : Type) [Group G] [Group.FG G] [Group Gamma]
    (M : FuchsianBaseModel)
    (H : Subgroup Gamma) [H.FiniteIndex] (hH_iso : Nonempty (H ≃* M.grp))
    (hRigid : IndividualProfiniteRigid Gamma)
    (f : completion (GrpCat.of G) ⟶ completion (GrpCat.of Gamma))
    (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker) :
    ∃ (u : G →* Gamma)
      (α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma)),
      Function.Surjective u ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom = f ∧
      closure (etaFn (GrpCat.of G) '' (u.ker : Set G)) =
        ((profHom f).ker : Set (completion (GrpCat.of G))) := by
  sorry

theorem paper_thm_3_1_products
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hSurfRF : SurfaceResiduallyFreeInput)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s b : ℕ}
    (Γ : Fin s → Type) [∀ j, Group (Γ j)] [∀ j, Group.FG (Γ j)]
    (M : Fin s → FuchsianBaseModel)
    (H : ∀ j : Fin s, Subgroup (Γ j)) [∀ j, (H j).FiniteIndex]
    (hH_iso : ∀ j : Fin s, Nonempty (H j ≃* (M j).grp))
    (hRigid : ∀ j : Fin s, IndividualProfiniteRigid (Γ j))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ₀ : completion (GrpCat.of G) ≅
      completion (GrpCat.of ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)))) :
    ∃ φ : G →* ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)),
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (b = 0 → ∀ j : Fin s,
        ∃ α : completion (GrpCat.of (Γ j)) ≅ completion (GrpCat.of (Γ j)),
          ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp ((MonoidHom.fst _ _).comp φ))) ≫ α.hom =
          Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp (MonoidHom.fst _ _)))) ∧
      (IsFP2Q G → Function.Surjective φ) := by
  sorry

theorem paper_cor_3_2a_bridson_conjecture
    (hLW : AffineLangWeilInput)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {n : ℕ} (r : Fin n → ℕ)
    (hFreeRigid : ∀ i : Fin n, 2 ≤ r i → IndividualProfiniteRigid (FreeGroup (Fin (r i))))
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (hsame : HasSameFiniteQuotientSet G (∀ i : Fin n, FreeGroup (Fin (r i)))) :
    Nonempty (G ≃* (∀ i : Fin n, FreeGroup (Fin (r i)))) := by
  sorry

theorem paper_cor_3_2bc_square_genus
    (hLW : AffineLangWeilInput)
    (r : ℕ) (hr : 2 ≤ r)
    (hFreeRigid : IndividualProfiniteRigid (FreeGroup (Fin r)))
    (bridsonFamily : ℕ → Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)))
    (hfg : ∀ n, (bridsonFamily n).FG)
    (hgroth : ∀ n, IsGrothendieckHom (bridsonFamily n).subtype)
    (hnoniso : ∀ m n, m ≠ n → ¬ Nonempty (bridsonFamily m ≃* bridsonFamily n)) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      HasSameFiniteQuotientSet G (FreeGroup (Fin r) × FreeGroup (Fin r)) →
      ∃ φ : G →* (FreeGroup (Fin r) × FreeGroup (Fin r)),
        Function.Injective φ ∧ IsGrothendieckHom φ ∧
        ∃ H : GrothSquareSubgroup r, Nonempty (G ≃* H.1)) ∧
    Countable (GrothSquareIsoClass r) ∧
    Infinite (GrothSquareIsoClass r) ∧
    (∀ H : GrothSquareSubgroup r,
      IsResiduallyFinite H.1 ∧
      HasSameFiniteQuotientSet H.1 (FreeGroup (Fin r) × FreeGroup (Fin r))) := by
  sorry

theorem paper_abstract_stallings_embedding
    (hLW : AffineLangWeilInput)
    (hBHMS_A : BHMSThmAInput)
    (hBHMS_P32 : BHMSProp32_3Input)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G χ.ker) :
    ∃ φ : G →* χ.ker,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (BHMSThmDInput → IsFP2Q G → Function.Surjective φ) := by
  sorry

theorem paper_thm_3_3_stallings
    (hLW : AffineLangWeilInput)
    (hBHMS_A : BHMSThmAInput)
    (hBHMS_P32 : BHMSProp32_3Input)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (hsame : HasSameFiniteQuotientSet G χ.ker) :
    Nonempty (G ≃* χ.ker) := by
  sorry

theorem paper_lem_4_2_cyclic_kernel
    {G B : Type} [Group G] [Group.FG G] [Group B] [Group.IsFinitelyPresented B]
    (π : G →* B) (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (U : Subgroup B) [U.FiniteIndex] (hU : IsFreeOrPosGenusSurface U) :
    π.ker.FG ∧
    ProfiniteSubgroupInjective π.ker ∧
    Function.Injective (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom π.ker.subtype)) ∧
    (Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (π.ker.map (eta (GrpCat.of G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ)))) →
      Nonempty (π.ker ≃* Multiplicative ℤ)) := by
  sorry

theorem paper_prop_4_3_nonorientable_example
    (hOrb : OrbifoldBaseFactsInput)
    (hHypAct : HyperbolicActionInput)
    (hBCR52 : BCRNoFiniteNormalInput)
    (hWilkes : WilkesSeifertGeometryInput) :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    ¬ Nonempty (SeifertGroup seifertRP2_23 ≃* SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    (∀ φ : SeifertGroup seifertRP2_14 →* Multiplicative ℤ, ∀ x, φ x = 1) ∧
    (∀ φ : SeifertGroup seifertRP2_23 →* Multiplicative ℤ, ∀ x, φ x = 1) := by
  sorry

theorem paper_thm_4_1a_rigid
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hOrb : OrbifoldBaseFactsInput)
    (hBCR : BCRFiniteSubgroupInput)
    (hGoelCoc : OrientableHypRecognitionInput)
    (hGoelNEC : NECRecognitionInput)
    (hEuc : EuclideanLatticeInput)
    (hCryst : PlaneCrystallographicActionInput)
    (hWilkes : WilkesSeifertGeometryInput)
    (hPlatycosms : PlatycosmsInput)
    (S : SeifertSymbol) (hnot : ¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G (SeifertGroup S)) :
    Nonempty (G ≃* SeifertGroup S) := by
  sorry

theorem paper_thm_4_1b_genus
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hOrb : OrbifoldBaseFactsInput)
    (hHypAct : HyperbolicActionInput)
    (hBCR : BCRFiniteSubgroupInput)
    (hBCR52 : BCRNoFiniteNormalInput)
    (hGoelCoc : OrientableHypRecognitionInput)
    (hGoelNEC : NECRecognitionInput)
    (hWilkes : WilkesSeifertGeometryInput)
    (S : SeifertSymbol) (hhyp : S.isHyperbolicBase) (he0 : S.eulerNumber = 0) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      (HasSameFiniteQuotientSet G (SeifertGroup S) ↔
        ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧ Nonempty (G ≃* SeifertGroup S'))) ∧
    (∀ u : ℕ, Nat.Coprime u S.lcmOrders →
      ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧
        S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) ∧
        IsResiduallyFinite (SeifertGroup S')) ∧
    (∀ S₁ S₂ : SeifertSymbol, S.CommonUnitRelated S₁ → S.CommonUnitRelated S₂ →
      (Nonempty (SeifertGroup S₁ ≃* SeifertGroup S₂) ↔ S₁.DiscreteEquiv S₂)) := by
  sorry

theorem paper_cor_4_4_prescribed
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hOrb : OrbifoldBaseFactsInput)
    (hHypAct : HyperbolicActionInput)
    (hBCR : BCRFiniteSubgroupInput)
    (hBCR52 : BCRNoFiniteNormalInput)
    (hGoelCoc : OrientableHypRecognitionInput)
    (hGoelNEC : NECRecognitionInput)
    (hWilkes : WilkesSeifertGeometryInput)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : SeifertSymbol,
      S.isHyperbolicBase ∧ S.eulerNumber = 0 ∧
      Finite (Abelianization (SeifertGroup S)) ∧
      ∃ reps : Fin m → SeifertSymbol,
        (∀ i, IsResiduallyFinite (SeifertGroup (reps i)) ∧
          HasSameFiniteQuotientSet (SeifertGroup (reps i)) (SeifertGroup S)) ∧
        (∀ i j, Nonempty (SeifertGroup (reps i) ≃* SeifertGroup (reps j)) → i = j) ∧
        (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
          HasSameFiniteQuotientSet G (SeifertGroup S) →
          ∃ i, Nonempty (G ≃* SeifertGroup (reps i))) := by
  sorry

theorem paper_thm_5_1_boundary
    (hLW : AffineLangWeilInput)
    (hB_rigid : ∀ {a ℓ : ℕ} (p : Fin a → ℕ), (∀ i, 2 ≤ p i) →
      (∃ (U : Subgroup (BoundaryBaseGroup ℓ p)) (_ : U.FiniteIndex)
        (r : ℕ), 2 ≤ r ∧ Nonempty (U ≃* FreeGroup (Fin r))) →
      IndividualProfiniteRigid (BoundaryBaseGroup ℓ p))
    (hFP_fin : FreeProductFiniteSubgroupInput)
    (Pi : Type) [Group Pi] (hPi_bnd : IsBoundarySeifertGroup Pi)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G Pi) :
    Nonempty (G ≃* Pi) := by
  sorry

/-! ### Part II: Standalone declarations with no outside input (4 declarations) -/

theorem stallings_bieri_factor_surj (s : ℕ) (i : Fin s) :
    Function.Surjective (fun x : FreeGroup (Fin 2) => stallingsBieriSum s (Pi.mulSingle i x)) := by
  sorry

theorem prop_nonorientable_example_unconditional :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    (∀ φ : SeifertGroup seifertRP2_14 →* Multiplicative ℤ, ∀ x, φ x = 1) ∧
    (∀ φ : SeifertGroup seifertRP2_23 →* Multiplicative ℤ, ∀ x, φ x = 1) := by
  sorry

theorem group_fg_of_augmentation_ideal_fg (G : Type*) [Group G]
    (S : Finset (MonoidAlgebra ℚ G))
    (hS_aug : ∀ a ∈ S, augmentationMap G a = 0)
    (hS_gen : ∀ x : MonoidAlgebra ℚ G, augmentationMap G x = 0 →
      ∃ c : S → MonoidAlgebra ℚ G, x = ∑ a : S, c a * a.1) :
    Group.FG G := by
  sorry

theorem isGrothendieckHom_iff_profiniteCompletion_isIso {G D : Type} [Group G] [Group D]
    (φ : G →* D) :
    IsGrothendieckHom φ ↔
      CategoryTheory.IsIso (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ)) := by
  sorry

end BridsonSeifertProfinite
