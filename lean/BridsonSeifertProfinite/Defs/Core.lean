-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation

@[expose] public section

namespace BridsonSeifertProfinite

open scoped BigOperators Classical Matrix

/-! ### Concrete Profinite, Residual-Finiteness, and Abelianization Definitions -/

/-- Residual finiteness: every nonidentity element survives in some finite quotient. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), φ g ≠ 1

/-- Concrete Grothendieck homomorphism: precomposition by `φ` induces a bijection
`(D →* Q) ≃ (G →* Q)` for every finite group `Q` (equivalent to `φ̂` being an isomorphism
of profinite completions). -/
def IsGrothendieckHom {G D : Type} [Group G] [Group D] (φ : G →* D) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], Function.Bijective (fun ψ : D →* Q => ψ.comp φ)

/-- Equality of sets of finite quotients for two groups `G, H`. -/
def HasSameFiniteQuotientSet (G H : Type) [Group G] [Group H] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (∃ f : G →* Q, Function.Surjective f) ↔ (∃ g : H →* Q, Function.Surjective g)

/-- Profinite injectivity of a subgroup `K ≤ G` (`K̂ → Ĝ` injective): every finite quotient
of `K` is detected by some finite quotient of `G`. -/
def ProfiniteSubgroupInjective {G : Type} [Group G] (K : Subgroup G) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (φ : K →* Q),
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (ψ : G →* F),
      ∀ x : K, ψ x.1 = 1 → φ x = 1

/-- Augmentation homomorphism `ε : ℚ[G] →ₐ[ℚ] ℚ` sending every group element to `1`. -/
noncomputable def augmentationMap (G : Type*) [Group G] : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)

/-- Standard Stallings-Bieri sum `∏_{i=1}^s F_2 → ℤ` sending every free generator to `1`. -/
def stallingsBieriSum (s : ℕ) : (Fin s → FreeGroup (Fin 2)) →* (Fin 1 → Multiplicative ℤ) :=
  { toFun := fun x _ =>
      ∏ i : Fin s, FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)) (x i)
    map_one' := by funext _; simp
    map_mul' := fun x y => by
      funext _
      simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }

/-- Induced additive homomorphism on abelianizations `Ab(A) →+ Ab(B)`. -/
def abMapAdd {A B : Type*} [Group A] [Group B] (u : A →* B) :
    Additive (Abelianization A) →+ Additive (Abelianization B) where
  toFun x := Additive.ofMul (Abelianization.map u (Additive.toMul x))
  map_zero' := by simp
  map_add' x y := by simp

/-- Lift an integral retraction `r : Ab(G) →+ ker(u_ab)` with `eK : ker(u_ab) ≃+ ℤ^b`
to a group homomorphism `G →* (Fin b → Multiplicative ℤ)`. -/
def abRetractHom {G H : Type*} [Group G] [Group H] {u : G →* H} {b : ℕ}
    (eK : (abMapAdd u).ker ≃+ (Fin b → ℤ))
    (r : Additive (Abelianization G) →+ (abMapAdd u).ker) :
    G →* (Fin b → Multiplicative ℤ) where
  toFun g i := Multiplicative.ofAdd (eK (r (Additive.ofMul (Abelianization.of g))) i)
  map_one' := by funext i; simp
  map_mul' g₁ g₂ := by funext i; simp

/-! ### Section 2 Concrete Definitions: Spectral Towers and `ℤ[J]` Cellular Matrices -/

/-- Nonnegative real eigenvalue sequence for Lück approximation on covers of index `N i`. -/
structure EigenvalueSequence where
  s : ℕ
  L : ℝ
  hL : 1 < L
  N : ℕ → ℕ
  hN : ∀ i, 0 < N i
  vals : ∀ i, Fin (s * N i) → ℝ
  hnonneg : ∀ i j, 0 ≤ vals i j
  hle : ∀ i j, vals i j ≤ L
  hprod_pos : ∀ i,
    (1 : ℝ) ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin (s * N i) => 0 < vals i j), vals i j

noncomputable def EigenvalueSequence.moment (E : EigenvalueSequence) (i k : ℕ) : ℝ :=
  (∑ j : Fin (E.s * E.N i), (E.vals i j) ^ k) / (E.N i : ℝ)

noncomputable def EigenvalueSequence.normalizedNullity (E : EigenvalueSequence) (i : ℕ) : ℝ :=
  ((Finset.univ.filter (fun j : Fin (E.s * E.N i) => E.vals i j = 0)).card : ℝ) / (E.N i : ℝ)

noncomputable def EigenvalueSequence.normalizedMassIn (E : EigenvalueSequence) (i : ℕ) (ε : ℝ) : ℝ :=
  ((Finset.univ.filter (fun j : Fin (E.s * E.N i) => 0 < E.vals i j ∧ E.vals i j ≤ ε)).card : ℝ) /
    (E.N i : ℝ)

noncomputable def EigenvalueSequence.normalizedEval (E : EigenvalueSequence) (i : ℕ)
    (f : ℝ → ℝ) : ℝ :=
  (∑ j : Fin (E.s * E.N i), f (E.vals i j)) / (E.N i : ℝ)

/-- Involution `∑ c_g g ↦ ∑ c_g g⁻¹` on `ℤ[J]`. -/
noncomputable def groupRingStar {J : Type*} [Group J] (x : MonoidAlgebra ℤ J) :
    MonoidAlgebra ℤ J :=
  MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (Equiv.inv J) x.coeff)

/-- Conjugate transpose of a matrix over `ℤ[J]`. -/
noncomputable def groupRingConjTranspose {J : Type*} [Group J] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J)) :
    Matrix (Fin s) (Fin r) (MonoidAlgebra ℤ J) :=
  Matrix.of fun b a => groupRingStar (M a b)

/-- Finite-cover integer boundary matrix induced on `J ⧸ N` by a `ℤ[J]`-matrix `M`. -/
noncomputable def inducedIntMatrix {J : Type*} [Group J] (N : Subgroup J) [N.Normal]
    {r s : ℕ} (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J)) :
    Matrix (Fin r × (J ⧸ N)) (Fin s × (J ⧸ N)) ℤ :=
  Matrix.of fun p q =>
    ∑ g ∈ (M p.1 q.1).coeff.support,
      if (QuotientGroup.mk g : J ⧸ N) * q.2 = p.2 then (M p.1 q.1).coeff g else 0

/-- Real rank of the finite-cover matrix `inducedIntMatrix N M` on `J ⧸ N`. -/
noncomputable def inducedRealRank {J : Type*} [Group J] (N : Subgroup J) [N.Normal]
    [N.FiniteIndex] {r s : ℕ} (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J)) : ℕ :=
  letI : Fintype (J ⧸ N) := Fintype.ofFinite (J ⧸ N)
  ((inducedIntMatrix N M).map (Int.cast : ℤ → ℝ)).rank

/-! ### Section 4 Concrete Definitions: Surfaces, Seifert Symbols, and Presented Groups -/

/-- Closed surface `Σ` (orientable of genus `g ≥ 0`, or nonorientable with `g ≥ 1` crosscaps). -/
inductive BaseSurface where
  | orientable (genus : ℕ)
  | nonorientable (crosscaps : ℕ) (hpos : 1 ≤ crosscaps)
  deriving DecidableEq

def BaseSurface.eulerChar : BaseSurface → ℤ
  | .orientable g => 2 - 2 * (g : ℤ)
  | .nonorientable g _ => 2 - (g : ℤ)
def BaseSurface.isOrientable : BaseSurface → Bool
  | .orientable _ => true
  | .nonorientable _ _ => false
def BaseSurface.orientGenus : BaseSurface → ℕ
  | .orientable g => g
  | .nonorientable _ _ => 0
def BaseSurface.crosscapCount : BaseSurface → ℕ
  | .orientable _ => 0
  | .nonorientable g _ => g
def BaseSurface.orientationCover : BaseSurface → BaseSurface
  | .orientable g => .orientable g
  | .nonorientable g _ => .orientable (g - 1)

/-- Normalized cone datum `(p, q)` with `p > 1`, `0 < q < p`, `gcd(p, q) = 1`. -/
structure ConeData where
  p : ℕ
  q : ℕ
  hp : 1 < p
  hq_pos : 0 < q
  hq_lt : q < p
  hcoprime : Nat.Coprime p q
  deriving DecidableEq

def ConeData.negate (c : ConeData) : ConeData where
  p := c.p
  q := c.p - c.q
  hp := c.hp
  hq_pos := Nat.sub_pos_of_lt c.hq_lt
  hq_lt := Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one c.hp) c.hq_pos
  hcoprime := (Nat.coprime_self_sub_right (Nat.le_of_lt c.hq_lt)).2 c.hcoprime

/-- Normalized Seifert symbol `(b, Σ; (p_1, q_1), ..., (p_r, q_r))`. -/
structure SeifertSymbol where
  b : ℤ
  base : BaseSurface
  cones : List ConeData
  deriving DecidableEq

def SeifertSymbol.eulerNumber (S : SeifertSymbol) : ℚ :=
  -((S.b : ℚ) + (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum)

def SeifertSymbol.orbifoldEulerChar (S : SeifertSymbol) : ℚ :=
  (S.base.eulerChar : ℚ) - (S.cones.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ))).sum

def SeifertSymbol.lcmOrders (S : SeifertSymbol) : ℕ :=
  S.cones.foldr (fun c acc => Nat.lcm c.p acc) 1

def SeifertSymbol.isHyperbolicBase (S : SeifertSymbol) : Prop := S.orbifoldEulerChar < 0
def SeifertSymbol.isEuclideanBase (S : SeifertSymbol) : Prop := S.orbifoldEulerChar = 0
def SeifertSymbol.isSphericalBase (S : SeifertSymbol) : Prop := 0 < S.orbifoldEulerChar
def SeifertSymbol.orientationCover (S : SeifertSymbol) : SeifertSymbol :=
  match S.base with
  | .orientable _ => S
  | .nonorientable g _ => { b := 2 * S.b, base := .orientable (g - 1), cones := S.cones ++ S.cones }
def SeifertSymbol.conePairs (S : SeifertSymbol) : List (ℕ × ℕ) := S.cones.map (fun c => (c.p, c.q))
def SeifertSymbol.negate (S : SeifertSymbol) : SeifertSymbol where
  b := -S.b - (S.cones.length : ℤ)
  base := S.base
  cones := S.cones.map ConeData.negate
def SeifertSymbol.DiscreteEquiv (S₁ S₂ : SeifertSymbol) : Prop :=
  S₁.base = S₂.base ∧
  ((S₁.b = S₂.b ∧ List.Perm S₁.conePairs S₂.conePairs) ∨
   (S₁.negate.b = S₂.b ∧ List.Perm S₁.negate.conePairs S₂.conePairs))
def SeifertSymbol.CommonUnitRelated (S₁ S₂ : SeifertSymbol) : Prop :=
  S₁.base = S₂.base ∧ S₁.eulerNumber = 0 ∧ S₂.eulerNumber = 0 ∧
  ∃ u : ℕ, Nat.Coprime u S₁.lcmOrders ∧
    List.Perm S₂.conePairs (S₁.cones.map (fun c => (c.p, (u * c.q) % c.p)))

/-- First concrete symbol of Proposition 4.3: `(-1, ℝP²; (5, 1), (5, 4))`. -/
def seifertRP2_14 : SeifertSymbol where
  b := -1
  base := .nonorientable 1 (Nat.le_refl 1)
  cones :=
    [ ⟨5, 1, by decide, by decide, by decide, by decide⟩,
      ⟨5, 4, by decide, by decide, by decide, by decide⟩ ]

/-- Second concrete symbol of Proposition 4.3: `(-1, ℝP²; (5, 2), (5, 3))`. -/
def seifertRP2_23 : SeifertSymbol where
  b := -1
  base := .nonorientable 1 (Nat.le_refl 1)
  cones :=
    [ ⟨5, 2, by decide, by decide, by decide, by decide⟩,
      ⟨5, 3, by decide, by decide, by decide, by decide⟩ ]

/-- Generators of the standard closed orientable Seifert presentation. -/
inductive SeifertGen (S : SeifertSymbol) where
  | h | a (i : Fin S.cones.length)
  | surfU (j : Fin S.base.orientGenus) | surfV (j : Fin S.base.orientGenus)
  | crosscap (j : Fin S.base.crosscapCount)
  deriving DecidableEq

def seifertSurfaceWord (S : SeifertSymbol) : FreeGroup (SeifertGen S) :=
  (List.ofFn fun j : Fin S.base.orientGenus =>
    FreeGroup.of (.surfU j) * FreeGroup.of (.surfV j) *
      (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of (.surfV j))⁻¹).prod *
  (List.ofFn fun j : Fin S.base.crosscapCount => (FreeGroup.of (.crosscap j)) ^ 2).prod

/-- Defining relators of the standard closed orientable Seifert presentation `[Wilkes Prop 4.3]`. -/
inductive SeifertRel (S : SeifertSymbol) : FreeGroup (SeifertGen S) → Prop
  | coneComm (i : Fin S.cones.length) :
      SeifertRel S (FreeGroup.of (.a i) * FreeGroup.of .h * (FreeGroup.of (.a i))⁻¹ * (FreeGroup.of .h)⁻¹)
  | conePow (i : Fin S.cones.length) :
      SeifertRel S ((FreeGroup.of (.a i)) ^ (S.cones.get i).p * (FreeGroup.of .h) ^ ((S.cones.get i).q : ℤ))
  | surfUComm (j : Fin S.base.orientGenus) :
      SeifertRel S (FreeGroup.of (.surfU j) * FreeGroup.of .h * (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of .h)⁻¹)
  | surfVComm (j : Fin S.base.orientGenus) :
      SeifertRel S (FreeGroup.of (.surfV j) * FreeGroup.of .h * (FreeGroup.of (.surfV j))⁻¹ * (FreeGroup.of .h)⁻¹)
  | crosscapInv (j : Fin S.base.crosscapCount) :
      SeifertRel S (FreeGroup.of (.crosscap j) * FreeGroup.of .h * (FreeGroup.of (.crosscap j))⁻¹ * FreeGroup.of .h)
  | surfRel :
      SeifertRel S ((List.ofFn fun i : Fin S.cones.length => FreeGroup.of (.a i)).prod *
        seifertSurfaceWord S * (FreeGroup.of .h) ^ (-S.b))

/-- Concrete fundamental group `π₁(S)` of a closed orientable Seifert 3-manifold. -/
abbrev SeifertGroup (S : SeifertSymbol) : Type :=
  PresentedGroup { r : FreeGroup (SeifertGen S) | SeifertRel S r }

/-- Concrete closed orientable surface group `π₁(Σ_g) = ⟨a_j, b_j | ∏_j [a_j, b_j] = 1⟩`. -/
inductive OrientableSurfaceGen (g : ℕ) where
  | a (j : Fin g) | b (j : Fin g)
  deriving DecidableEq

def orientableSurfaceRelator (g : ℕ) : FreeGroup (OrientableSurfaceGen g) :=
  (List.ofFn fun j : Fin g =>
    FreeGroup.of (.a j) * FreeGroup.of (.b j) *
      (FreeGroup.of (.a j))⁻¹ * (FreeGroup.of (.b j))⁻¹).prod

abbrev OrientableSurfaceGroup (g : ℕ) : Type :=
  PresentedGroup ({ orientableSurfaceRelator g } : Set (FreeGroup (OrientableSurfaceGen g)))

/-- Elements of `G` that generate it and satisfy the relations of the Seifert presentation of `S`
over `ℝP²`, except one: the structure does not ask that the cone generators commute with `h`. It
also does not say that these relations present `G`, that `S.base` is `ℝP²`, or that `h` has
infinite order. For a symbol `S` over `ℝP²` the group `SeifertGroup S` has this structure
(`SeifertGroup.rp2Presentation`). -/
structure IsRP2SeifertPresentation (G : Type*) [Group G] (S : SeifertSymbol) where
  h : G
  c : G
  a : Fin S.cones.length → G
  hgen : Subgroup.closure ({h, c} ∪ Set.range a) = ⊤
  hconj : c * h * c⁻¹ = h⁻¹
  hcone : ∀ i : Fin S.cones.length, (a i) ^ (S.cones.get i).p = h ^ (-((S.cones.get i).q : ℤ))
  hsurf : (List.ofFn a).prod * c ^ 2 = h ^ S.b

inductive SeifertGeometry where
  | spherical | s2xR | flat | nil | hyperbolicNonZeroEuler | hyperbolicZeroEuler
  deriving DecidableEq

inductive BoundarySeifertCase where
  | solidOrThickenedTorus | kleinBottleBundle | hyperbolicVirtuallyFree
  deriving DecidableEq

/-! ### Section 5 Concrete Definitions: Boundary Seifert Presentations, Signs, and Models -/

abbrev SignVector (ℓ : ℕ) := Fin ℓ → Bool

inductive SignNielsenStep {ℓ : ℕ} : SignVector ℓ → SignVector ℓ → Prop
  | swap (ε : SignVector ℓ) (i j : Fin ℓ) : SignNielsenStep ε (fun k => ε (Equiv.swap i j k))
  | mul (ε : SignVector ℓ) (i j : Fin ℓ) (hij : i ≠ j) :
      SignNielsenStep ε (fun k => if k = j then (ε i == ε j) else ε k)

def SignNielsenEquiv {ℓ : ℕ} (ε₁ ε₂ : SignVector ℓ) : Prop :=
  Relation.ReflTransGen SignNielsenStep ε₁ ε₂

def canonicalSignVector (ℓ : ℕ) (hasNeg : Bool) : SignVector ℓ :=
  fun k => if hasNeg && k.1 == 0 then false else true

inductive BoundarySeifertGen (a ℓ : ℕ) where
  | h | z (i : Fin a) | x (j : Fin ℓ)
  deriving DecidableEq

inductive BoundarySeifertRel {a ℓ : ℕ} (p : Fin a → ℕ) (ε : SignVector ℓ) :
    FreeGroup (BoundarySeifertGen a ℓ) → Prop
  | coneRoot (i : Fin a) :
      BoundarySeifertRel p ε ((FreeGroup.of (.z i)) ^ (p i) * (FreeGroup.of .h)⁻¹)
  | freeSign (j : Fin ℓ) :
      BoundarySeifertRel p ε (FreeGroup.of (.x j) * FreeGroup.of .h * (FreeGroup.of (.x j))⁻¹ *
        (FreeGroup.of .h) ^ (if ε j then (-1 : ℤ) else 1))

/-- Group with the presentation `⟨h, z_i, x_j | z_i^{p_i} = h, x_j h x_j⁻¹ = h^{ε_j}⟩` of a
Seifert piece with nonempty boundary. The quotient by `⟨h⟩` is virtually free, the group itself in
general is not. The definition allows every `p`. Cone orders have `p i ≥ 2`. -/
abbrev BoundarySeifertGroup {a ℓ : ℕ} (p : Fin a → ℕ) (ε : SignVector ℓ) : Type :=
  PresentedGroup { r : FreeGroup (BoundarySeifertGen a ℓ) | BoundarySeifertRel p ε r }

def intSignAct (n k : ℤ) : ℤ := if n % 2 = 0 then k else -k

@[ext]
structure KleinBottleGroup where
  fibre : ℤ
  base : ℤ
  deriving DecidableEq

structure IsSplitInversionZByZ (G : Type*) [Group G] where
  a : G
  b : G
  hconj : b * a * b⁻¹ = a⁻¹
  hbij : Function.Bijective (fun p : ℤ × ℤ => a ^ p.1 * b ^ p.2)

structure IsInfiniteDihedral (G : Type*) [Group G] where
  t : G
  s : G
  hs_sq : s ^ 2 = 1
  hconj : s * t * s⁻¹ = t⁻¹
  hbij : Function.Bijective (fun p : ℤ × Bool => t ^ p.1 * if p.2 then s else 1)

structure IntegerLiftData (S S' : SeifertSymbol) where
  hbase : S.base = S'.base
  he0 : S.eulerNumber = 0
  he'0 : S'.eulerNumber = 0
  permCones : List ConeData
  hperm : List.Perm S'.conePairs (permCones.map (fun c => (c.p, c.q)))
  hlen : permCones.length = S.cones.length
  horders : ∀ i : Fin S.cones.length, (permCones.get (i.cast hlen.symm)).p = (S.cones.get i).p
  u : ℕ
  hu_coprime : Nat.Coprime u S.lcmOrders
  shifts : Fin S.cones.length → ℤ
  hshift_cone : ∀ i : Fin S.cones.length,
    ((permCones.get (i.cast hlen.symm)).q : ℤ) - (u : ℤ) * ((S.cones.get i).q : ℤ) =
      ((S.cones.get i).p : ℤ) * shifts i
  hshift_sum : (∑ i : Fin S.cones.length, shifts i) = (u : ℤ) * S.b - S'.b

end BridsonSeifertProfinite
