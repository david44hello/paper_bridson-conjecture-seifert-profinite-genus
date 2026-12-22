-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace BridsonSeifertProfinite

open scoped BigOperators
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion

/-- Underlying `MonoidHom` of a morphism in `ProfiniteGrp`. -/
def profHom {A B : ProfiniteGrp.{0}} (f : A ⟶ B) : A →* B :=
  ((CategoryTheory.forget₂ ProfiniteGrp GrpCat).map f).hom

/-! **Note.** The structures below are interfaces, and some of their fields assume steps of the
paper. The older declarations in `Paper/Statements.lean` take them as hypotheses. No statement in
`Paper/MainTheorems.lean` does. The proofs of Lemma 2.3, Theorem 2.1 and Corollary 2.4 construct
`TowerComparisonModel`, `KernelDensitySystem` and `FuchsianRecoverySystem` from their own
hypotheses. -/

/-! ### Section 2 Interfaces: Pro-2 Detection, Tower Comparison, Kernel Density, Fuchsian Recovery -/

/-- Interface of the older declaration of Lemma 2.2. The field `hpro_two_contradiction` assumes
the counting step: if `ProTwoInj` fails, there are real sequences with the listed identities and
bounds. In the paper `trivialCount` and `detectCount` count points of two disjoint loci over
finite fields. The structure asks only for the inequality `trivialCount + detectCount ≤ Ycount`.
Lemma 2.2 itself is proved from `AffineLangWeilInput` in `Helper12_Lemma22FinalAssembly.lean`,
without this structure. -/
structure ProTwoModel where
  δ : ℕ
  hδ_le : δ ≤ 1
  r : ℕ
  hr_pos : 1 + δ < r
  d : ℕ
  ProTwoInj : Prop
  hpro_two_contradiction : ¬ ProTwoInj →
    ∃ (k : ℕ), 1 ≤ k ∧
      let n := 2 ^ k
      let m := n ^ 2 - 1
      ∃ (r₀ : ℕ), (d + 1) * m + 2 < r₀ ∧
        ∃ (Ycount factoringCount nontrivialCCount trivialCount detectCount : ℕ → ℝ) (C_err : ℝ),
          0 ≤ C_err ∧
          let SLnCard : ℕ → ℝ := fun a =>
            (Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ)
          (∀ a, Ycount a = factoringCount a + nontrivialCCount a) ∧
          (∀ a, 0 ≤ nontrivialCCount a ∧
            nontrivialCCount a ≤ C_err * ((2 : ℝ) ^ (a + 1)) ^ (d * m + (m - 1) * r₀)) ∧
          ((δ = 0 ∧ ∀ a, factoringCount a = (SLnCard a) ^ r₀) ∨
           (δ = 1 ∧ ∃ surfErr : ℕ → ℝ,
             (∀ a, factoringCount a = (SLnCard a) ^ (r₀ - 1) * (1 + surfErr a)) ∧
             (∀ a, |surfErr a| ≤ SLnCard a / (((2 : ℝ) ^ (a + 1) - 1) ^ (r₀ - 2))))) ∧
          (∀ a, trivialCount a + detectCount a ≤ Ycount a) ∧
          (∃ seq : ℕ → ℕ, Tendsto seq atTop atTop ∧
            (∀ᶠ j in atTop,
              (3 / 4 : ℝ) ≤ trivialCount (seq j) / ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - δ) * m)) ∧
            (∀ᶠ j in atTop,
              (3 / 4 : ℝ) ≤ detectCount (seq j) / ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - δ) * m)))

/-- Data for the limit argument of Lemma 2.3: two matrices `M1, M2` over `MonoidAlgebra ℤ J`,
descending towers `J_seq T i` of normal subgroups of finite index, and numbers `towerB1Q` with the
rank identity `hb1Q_cellular`. The structure does not require that the matrices are boundary
matrices of a complex or that `towerB1Q` is a Betti number. The proof of Lemma 2.3 in
`FoxShapiroCore.lean` constructs it with the Fox–Shapiro boundary matrices and `rationalB1`. -/
structure TowerComparisonModel where
  J : Type
  [instGroupJ : Group J]
  r1 : ℕ
  s1 : ℕ
  r2 : ℕ
  s2 : ℕ
  d1 : ℕ
  M1 : Matrix (Fin r1) (Fin s1) (MonoidAlgebra ℤ J)
  M2 : Matrix (Fin r2) (Fin s2) (MonoidAlgebra ℤ J)
  Tower : Type
  J_seq : Tower → ℕ → Subgroup J
  [instNormal : ∀ T i, (J_seq T i).Normal]
  [instFinIdx : ∀ T i, (J_seq T i).FiniteIndex]
  hdesc : ∀ T i, J_seq T (i + 1) ≤ J_seq T i
  towerB1Q : Tower → ℕ → ℕ
  hb1Q_cellular : ∀ T i,
    (towerB1Q T i : ℝ) =
      (d1 : ℝ) * ((J_seq T i).index : ℝ) -
        (inducedRealRank (J_seq T i) M1 : ℝ) - (inducedRealRank (J_seq T i) M2 : ℝ)

attribute [instance]
  TowerComparisonModel.instGroupJ
  TowerComparisonModel.instNormal
  TowerComparisonModel.instFinIdx

noncomputable abbrev TowerComparisonModel.towerIndex (TC : TowerComparisonModel)
    (T : TC.Tower) (i : ℕ) : ℕ :=
  (TC.J_seq T i).index

abbrev TowerComparisonModel.towerIntersection (TC : TowerComparisonModel) (T : TC.Tower) :
    Subgroup TC.J :=
  ⨅ i, TC.J_seq T i

/-- Concrete interface for Theorem 2.1 on an actual continuous epimorphism
`f : completion (GrpCat.of G) ⟶ P`. Lean proves `ker(naturalMap) = ⊥`, `IsIso naturalMap`,
and `closure (etaFn '' ker(G → P)) = ker f` directly in `ProfiniteGrp`. The field
`hcover_and_presentation` is an assumption of this structure: if the natural map is not injective,
it supplies the models and towers that lead to the contradiction. The proof of Theorem 2.1 shows
injectivity first. -/
structure KernelDensitySystem (G : Type) [Group G] [Group.FG G] (P : ProfiniteGrp.{0}) where
  f : completion (GrpCat.of G) ⟶ P
  hf_surj : Function.Surjective (profHom f)
  δ : ℕ
  hδ_le : δ ≤ 1
  r : ℕ
  hr_pos : 1 + δ < r
  hcover_and_presentation :
    let discreteHom : G →* P := (profHom f).comp (eta (GrpCat.of G)).hom
    let naturalMap : completion (GrpCat.of discreteHom.range) ⟶ P :=
      lift (GrpCat.ofHom discreteHom.range.subtype)
    (profHom naturalMap).ker ≠ ⊥ →
      ∃ e dU : ℕ, 2 ≤ e ∧
        ∀ K₀ : ℕ, ∃ (k : ℕ) (M_P0 : ProTwoModel),
          K₀ ≤ k ∧
          (M_P0.ProTwoInj →
            let r₀ := 1 + δ + k * (r - 1 - δ)
            let c₀ := k * (r - 1 - δ)
            ∃ (b1F2_B : ℕ) (TC : TowerComparisonModel) (T_A T_B : TC.Tower),
              b1F2_B ≤ r₀ + dU ∧
              TC.towerIntersection T_A = TC.towerIntersection T_B ∧
              Tendsto (fun i => (TC.towerIndex T_A i : ℝ)) atTop atTop ∧
              (∀ i, TC.towerIndex T_B i = e * TC.towerIndex T_A i) ∧
              (∀ i, (1 + δ : ℝ) + (c₀ : ℝ) * (TC.towerIndex T_A i : ℝ) ≤ (TC.towerB1Q T_A i : ℝ)) ∧
              (∀ i, (TC.towerB1Q T_B i : ℝ) ≤ (TC.towerIndex T_A i : ℝ) * (b1F2_B : ℝ)))

def KernelDensitySystem.discreteHom {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) : G →* P :=
  (profHom K.f).comp (eta (GrpCat.of G)).hom

abbrev KernelDensitySystem.discreteImage {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) : Subgroup P :=
  K.discreteHom.range

noncomputable def KernelDensitySystem.naturalMap {G : Type} [Group G] [Group.FG G]
    {P : ProfiniteGrp.{0}} (K : KernelDensitySystem G P) :
    completion (GrpCat.of K.discreteImage) ⟶ P :=
  lift (GrpCat.ofHom K.discreteImage.subtype)

/-- Interface for Corollary 2.4 on `ProfiniteGrp.profiniteCompletion`: a `KernelDensitySystem`
for a map onto the completion of `Gamma`, and the recognition of its discrete image
(`hrecognize_iso`, in the paper `[GoelCoc Thm 1.1, GoelNonCoc Cor B]`). The proof of Corollary 2.4
constructs both from its own hypotheses. -/
structure FuchsianRecoverySystem (G Gamma : Type) [Group G] [Group.FG G] [Group Gamma] where
  kd : KernelDensitySystem G (completion (GrpCat.of Gamma))
  isCocompact : Bool
  hδ_match : kd.δ = if isCocompact then 1 else 0
  hrecognize_iso : CategoryTheory.IsIso kd.naturalMap → Nonempty (kd.discreteImage ≃* Gamma)

/-! ### Section 3 Interfaces: Products, Bridson's Conjecture, and Subdirect Kernels -/

/-- Concrete interface for Theorem 3.1(a),(b),(c) using `IsGrothendieckHom`, coordinate
`FuchsianRecoverySystem`, Mathlib integral abelian retraction from mod-`N` retractions,
unconditional injectivity/density, and `[BHMS Thm D, BW Thm B]` for `FP₂(ℚ)`. -/
structure ProductProfiniteSystem where
  s : ℕ
  b : ℕ
  G : Type
  [instGroupG : Group G]
  [instFGG : Group.FG G]
  hG_RF : IsResiduallyFinite G
  Gamma : Fin s → Type
  [instGroupGamma : ∀ j, Group (Gamma j)]
  [instCountableGamma : ∀ j, Countable (Gamma j)]
  coordRecovery : ∀ j : Fin s, FuchsianRecoverySystem G (Gamma j)
  G_isFP2Q : Prop
  D₀ : Subgroup ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ))
  [instD0FinIdx : D₀.FiniteIndex]
  habelian_retraction :
    ∀ (u : G →* (∀ j : Fin s, Gamma j)),
      (∀ j : Fin s,
        let uj := (Pi.evalMonoidHom Gamma j).comp u
        Function.Surjective uj ∧
        (∃ α : completion (GrpCat.of (Gamma j)) ≅ completion (GrpCat.of (Gamma j)),
          ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uj) ≫ α.hom =
            (coordRecovery j).kd.f) ∧
        closure (etaFn (GrpCat.of G) '' (uj.ker : Set G)) =
          ((profHom (coordRecovery j).kd.f).ker : Set _)) →
      Function.Surjective (abMapAdd u) ∧
      ∃ eK : (abMapAdd u).ker ≃+ (Fin b → ℤ),
        (∀ N : ℕ, 0 < N →
          ∃ rN : Additive (Abelianization G) →+
              ((abMapAdd u).ker ⧸ AddSubgroup.map (nsmulAddMonoidHom N) ⊤),
            ∀ x : (abMapAdd u).ker, rN x.1 = QuotientAddGroup.mk x) ∧
        (∀ r : Additive (Abelianization G) →+ (abMapAdd u).ker,
          (∀ x : (abMapAdd u).ker, r x.1 = x) →
          IsGrothendieckHom (u.prod (abRetractHom eK r)))
  hD0_closed_fp2 :
    ∀ φ : G →* ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)),
      Function.Injective φ → IsGrothendieckHom φ → G_isFP2Q →
      ∀ x : D₀, (x : (∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)) ∉ φ.range →
        ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : D₀ →* Q),
          ∀ y : D₀, (y : (∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)) ∈ φ.range →
            q y ≠ q x

attribute [instance]
  ProductProfiniteSystem.instGroupG
  ProductProfiniteSystem.instFGG
  ProductProfiniteSystem.instGroupGamma
  ProductProfiniteSystem.instCountableGamma
  ProductProfiniteSystem.instD0FinIdx

abbrev ProductProfiniteSystem.D (P : ProductProfiniteSystem) : Type :=
  (∀ j : Fin P.s, P.Gamma j) × (Fin P.b → Multiplicative ℤ)

/-- Concrete `b = 0` factor-automorphism realization: every factor projection of `φ̂` equals
the prescribed map `(P.coordRecovery j).kd.f` up to a continuous automorphism of `Γ̂_j`. -/
def ProductProfiniteSystem.RealizesUpToFactorAuts (P : ProductProfiniteSystem)
    (φ : P.G →* P.D) : Prop :=
  ∀ j : Fin P.s,
    ∃ α : completion (GrpCat.of (P.Gamma j)) ≅ completion (GrpCat.of (P.Gamma j)),
      ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom ((Pi.evalMonoidHom P.Gamma j).comp ((MonoidHom.fst _ _).comp φ))) ≫ α.hom =
      (P.coordRecovery j).kd.f

/-- Concrete interface for Corollary 3.2 on `FreeGroup (Fin r) × FreeGroup (Fin r)` (`r ≥ 2`).
Does NOT carry any infinitude assumption: `Countable` and embeddings hold unconditionally
from this interface, and `[Bridson Thm 4.3]` is separated into `BridsonLowerBound`. -/
structure BridsonConjectureSystem where
  prodFP2 : ProductProfiniteSystem
  hG_FP2 : prodFP2.G_isFP2Q
  r : ℕ
  hr : 2 ≤ r
  GenusClass : Type
  memberSys : GenusClass → ProductProfiniteSystem
  hmember_s : ∀ c, (memberSys c).s = 2
  hmember_b : ∀ c, (memberSys c).b = 0
  hmember_D : ∀ c, (memberSys c).D ≃* (FreeGroup (Fin r) × FreeGroup (Fin r))
  hclass_noniso : ∀ c₁ c₂ : GenusClass, c₁ ≠ c₂ →
    ¬ Nonempty ((memberSys c₁).G ≃* (memberSys c₂).G)

/-- Separated external lower bound `[Bridson Thm 4.3]` for Corollary 3.2(b) ONLY: an infinite
family of pairwise nonisomorphic f.g. Grothendieck subgroups of `F_r × F_r` covered by
`B.GenusClass`. -/
structure BridsonLowerBound (B : BridsonConjectureSystem) where
  bridsonFamily : ℕ → Subgroup (FreeGroup (Fin B.r) × FreeGroup (Fin B.r))
  hbridson_fg : ∀ n, (bridsonFamily n).FG
  hbridson_groth : ∀ n, IsGrothendieckHom (bridsonFamily n).subtype
  hbridson_noniso : ∀ m n, m ≠ n → ¬ Nonempty (bridsonFamily m ≃* bridsonFamily n)
  hgenus_covers_bridson : ∀ n, ∃ c : B.GenusClass, Nonempty ((B.memberSys c).G ≃* bridsonFamily n)

/-- Concrete interface for Theorem 3.3 and Public Abstract (3.3 embedding) on
`D = ∏_{i=1}^s FreeGroup (Fin (rank i))` (`s ≥ 3`, `rank i ≥ 2`). Lean constructs the
factorwise Nielsen automorphism carrying `lam.ker` onto `χ.ker` unconditionally. -/
structure StallingsSubdirectSystem where
  s : ℕ
  hs : 3 ≤ s
  m : ℕ
  rank : Fin s → ℕ
  hrank : ∀ i, 2 ≤ rank i
  χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ)
  hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x))
  G : Type
  [instGroupG : Group G]
  [instFGG : Group.FG G]
  hG_RF : IsResiduallyFinite G
  G_isFP2Q : Prop
  coordRecovery : ∀ i : Fin s, FuchsianRecoverySystem G (FreeGroup (Fin (rank i)))
  hcoabelian :
    ∀ (u : G →* (∀ i : Fin s, FreeGroup (Fin (rank i)))),
      (∀ i : Fin s,
        let ui := (Pi.evalMonoidHom (fun i => FreeGroup (Fin (rank i))) i).comp u
        Function.Surjective ui ∧
        (∃ α : completion (GrpCat.of (FreeGroup (Fin (rank i)))) ≅
            completion (GrpCat.of (FreeGroup (Fin (rank i)))),
          ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom ui) ≫ α.hom =
            (coordRecovery i).kd.f) ∧
        closure (etaFn (GrpCat.of G) '' (ui.ker : Set G)) =
          ((profHom (coordRecovery i).kd.f).ker : Set _)) →
      ∃ (lam : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ)),
        (∀ i : Fin s, Function.Surjective (fun x => lam (Pi.mulSingle i x))) ∧
        (∃ hsub : u.range ≤ lam.ker,
          IsGrothendieckHom (u.codRestrict lam.ker (fun g => hsub ⟨g, rfl⟩))) ∧
        (G_isFP2Q → lam.ker ≤ u.range)

attribute [instance]
  StallingsSubdirectSystem.instGroupG
  StallingsSubdirectSystem.instFGG

/-! ### Section 4 Interfaces: Cyclic Kernel and Closed Orientable Seifert 3-Manifolds -/

/-- Interface for Lemma 4.2 carrying the finite normal generators and finite-index central
free-or-surface subgroup; Lean proves `K.FG`, `ProfiniteSubgroupInjective K` (via split free
extensions and finite Heisenberg groups `HeisMod`), and `K̂ ≅ ℤ̂ → K ≃* ℤ` purely in Mathlib. -/
structure CyclicKernelSystem where
  G : Type
  [instGroupG : Group G]
  K : Subgroup G
  hK_normal : K.Normal
  hK_comm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x
  hK_sign : ∀ g : G, (∀ x ∈ K, g * x * g⁻¹ = x) ∨ (∀ x ∈ K, g * x * g⁻¹ = x⁻¹)
  relators : Finset G
  hrelators_sub : (relators : Set G) ⊆ K
  hK_normGen : ∀ x ∈ K, x ∈ Subgroup.normalClosure (relators : Set G)
  hvirtual_free_or_surface :
    ∃ (H : Subgroup G), H.FiniteIndex ∧ K ≤ H ∧
      (∀ h ∈ H, ∀ x ∈ K, h * x * h⁻¹ = x) ∧
      ((∃ r : ℕ, Nonempty ((H ⧸ K.subgroupOf H) ≃* FreeGroup (Fin r))) ∨
       (∃ g : ℕ, 1 ≤ g ∧ Nonempty ((H ⧸ K.subgroupOf H) ≃* OrientableSurfaceGroup g)))

attribute [instance] CyclicKernelSystem.instGroupG

/-- Interface of the older declarations: numerical consequences of the comparison
`(eq:seifert-scale)` for two symbols `O₁, O₂`. The paper applies it to orientation covers. The
structure does not require `O₁, O₂` to be such covers. For each modulus `n > 0` separately,
`heuler_mod_two_way` asks for two relations between `E₁` and `E₂` in `ZMod n`, with units
`lam_n, lam'_n` and arbitrary `kap_n, kap'_n`. They are not linked to `lam` and `kap` or to
other moduli. -/
structure RawSeifertScaling (O₁ O₂ : SeifertSymbol) where
  R : Type
  [instCommRingR : CommRing R]
  hcanc_int : ∀ (n : ℤ) (x : R), n ≠ 0 → (n : R) * x = 0 → x = 0
  permCones : List ConeData
  hperm : List.Perm O₂.conePairs (permCones.map (fun c => (c.p, c.q)))
  hlen : permCones.length = O₁.cones.length
  horders : ∀ i : Fin O₁.cones.length, (permCones.get (i.cast hlen.symm)).p = (O₁.cones.get i).p
  lam : R
  kap : R
  m : Fin O₁.cones.length → R
  k : Fin O₁.cones.length → R
  t : Fin O₁.cones.length → R
  hcone_rel : ∀ i : Fin O₁.cones.length,
    ((O₁.cones.get i).p : R) * m i =
      k i * ((permCones.get (i.cast hlen.symm)).q : R) - lam * ((O₁.cones.get i).q : R)
  hk_rel : ∀ i : Fin O₁.cones.length, k i = kap + ((O₁.cones.get i).p : R) * t i
  hsurf_rel :
    (∑ i : Fin O₁.cones.length, m i) - lam * (O₁.b : R) =
      -kap * (O₂.b : R) + ∑ i : Fin O₁.cones.length, t i * ((permCones.get (i.cast hlen.symm)).q : R)
  heuler_mod_two_way :
    let d : ℤ := (O₁.lcmOrders : ℤ)
    let E₁ : ℤ := d * O₁.b + ∑ i : Fin O₁.cones.length, ((O₁.lcmOrders / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₁.cones.get i).q : ℤ)
    let E₂ : ℤ := d * O₂.b + ∑ i : Fin O₁.cones.length, ((O₁.lcmOrders / (O₁.cones.get i).p : ℕ) : ℤ) * ((permCones.get (i.cast hlen.symm)).q : ℤ)
    ∀ n : ℕ, 0 < n →
      (∃ (lam_n : (ZMod n)ˣ) (kap_n : ZMod n), (lam_n : ZMod n) * (E₁ : ZMod n) = kap_n * (E₂ : ZMod n)) ∧
      (∃ (lam'_n : (ZMod n)ˣ) (kap'_n : ZMod n), (lam'_n : ZMod n) * (E₂ : ZMod n) = kap'_n * (E₁ : ZMod n))
  u : ℕ
  hu_coprime : Nat.Coprime u O₁.lcmOrders
  hu_cong : ∀ i : Fin O₁.cones.length,
    (∀ s : R, lam * ((O₁.cones.get i).q : R) - kap * ((permCones.get (i.cast hlen.symm)).q : R) =
      ((O₁.cones.get i).p : R) * s →
      (permCones.get (i.cast hlen.symm)).q = (u * (O₁.cones.get i).q) % (O₁.cones.get i).p)
  hu_of_eq : lam = kap → ∀ i : Fin O₁.cones.length,
    (permCones.get (i.cast hlen.symm)).q = (O₁.cones.get i).q
  hu_of_neg : lam = -kap → ∀ i : Fin O₁.cones.length,
    (permCones.get (i.cast hlen.symm)).q = (O₁.cones.get i).p - (O₁.cones.get i).q

attribute [instance] RawSeifertScaling.instCommRingR

/-- Concrete interface for Section 4 directly on `SeifertGroup S` and `HasSameFiniteQuotientSet`. -/
structure ClosedSeifertSystem where
  hSeifert_RF : ∀ S, IsResiduallyFinite (SeifertGroup S)
  geometry : SeifertSymbol → SeifertGeometry
  hgeom_hyp_zero : ∀ S, geometry S = .hyperbolicZeroEuler ↔ (S.isHyperbolicBase ∧ S.eulerNumber = 0)
  hgeom_nil_nonzero : ∀ S, geometry S = .nil → S.eulerNumber ≠ 0
  hgeom_hyp_nonzero : ∀ S, geometry S = .hyperbolicNonZeroEuler →
    S.isHyperbolicBase ∧ S.eulerNumber ≠ 0
  hspherical_finite : ∀ S, geometry S = .spherical → Finite (SeifertGroup S)
  hs2xR_models :
    ∀ (S : SeifertSymbol) (G : Type) [Group G] [Group.FG G],
      IsResiduallyFinite G → geometry S = .s2xR →
      HasSameFiniteQuotientSet G (SeifertGroup S) →
      Nonempty (SeifertGroup S ≃* Multiplicative ℤ) ∨
      (Nonempty (IsInfiniteDihedral (SeifertGroup S)) ∧ Nonempty (IsInfiniteDihedral G))
  IsFlat3ManifoldGroup : ∀ {A : Type} [Group A], Prop
  hflat_recognition :
    ∀ (S : SeifertSymbol) (G : Type) [Group G] [Group.FG G],
      IsResiduallyFinite G → geometry S = .flat →
      HasSameFiniteQuotientSet G (SeifertGroup S) →
      @IsFlat3ManifoldGroup (SeifertGroup S) _ ∧ @IsFlat3ManifoldGroup G _ ∧
      Nonempty (Abelianization G ≃* Abelianization (SeifertGroup S))
  hflat_ab_separates :
    ∀ (A B : Type) [Group A] [Group B],
      @IsFlat3ManifoldGroup A _ → @IsFlat3ManifoldGroup B _ →
      Nonempty (Abelianization A ≃* Abelianization B) → Nonempty (A ≃* B)
  hrecognize_nil_or_hyp :
    ∀ (S : SeifertSymbol) (G : Type) [Group G] [Group.FG G],
      IsResiduallyFinite G →
      (geometry S = .nil ∨ geometry S = .hyperbolicNonZeroEuler ∨
       geometry S = .hyperbolicZeroEuler) →
      HasSameFiniteQuotientSet G (SeifertGroup S) →
      ∃ S' : SeifertSymbol,
        Nonempty (G ≃* SeifertGroup S') ∧
        S.base.isOrientable = S'.base.isOrientable ∧
        S.orientationCover.base = S'.orientationCover.base ∧
        Nonempty (RawSeifertScaling S.orientationCover S'.orientationCover)
  hdiscrete_iso_rotation_sign :
    ∀ S S' : SeifertSymbol, S.isHyperbolicBase → S.eulerNumber = 0 → S'.eulerNumber = 0 →
      Nonempty (SeifertGroup S' ≃* SeifertGroup S) →
      S.base = S'.base ∧
      (List.Perm S.orientationCover.conePairs S'.orientationCover.conePairs ∨
       List.Perm S.orientationCover.negate.conePairs S'.orientationCover.conePairs)
  FibresOverCircle : SeifertSymbol → Prop
  hfibres_surj_int : ∀ S, FibresOverCircle S →
    ∃ φ : SeifertGroup S →* Multiplicative ℤ, Function.Surjective φ
  IsRationalHomologySphere : SeifertSymbol → Prop
  hrhs_of_no_hom_int : ∀ S,
    (∀ φ : SeifertGroup S →* Multiplicative ℤ, ∀ x, φ x = 1) → IsRationalHomologySphere S

/-! ### Section 5 Interface: Compact Orientable Seifert 3-Manifolds with Nonempty Boundary -/

/-- Concrete interface for Theorem 5.1 on `HasSameFiniteQuotientSet` and `BoundarySeifertGroup`. -/
structure BoundarySeifertSystem where
  case : BoundarySeifertCase
  Pi : Type
  [instGroupPi : Group Pi]
  G : Type
  [instGroupG : Group G]
  [instFGG : Group.FG G]
  hG_RF : IsResiduallyFinite G
  hsame_quot : HasSameFiniteQuotientSet G Pi
  hcase_torus : case = .solidOrThickenedTorus →
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ Nonempty (Pi ≃* (Fin r → Multiplicative ℤ))
  hcase_klein : case = .kleinBottleBundle →
    Nonempty (IsSplitInversionZByZ Pi) ∧ Nonempty (IsSplitInversionZByZ G)
  hcase_virtually_free : case = .hyperbolicVirtuallyFree →
    ∃ (a ℓ : ℕ) (p : Fin a → ℕ) (ε_G ε_Pi : SignVector ℓ),
      Nonempty (G ≃* BoundarySeifertGroup p ε_G) ∧
      Nonempty (Pi ≃* BoundarySeifertGroup p ε_Pi) ∧
      ((∀ j, ε_G j = true) ↔ (∀ j, ε_Pi j = true))

attribute [instance]
  BoundarySeifertSystem.instGroupPi
  BoundarySeifertSystem.instGroupG
  BoundarySeifertSystem.instFGG

end BridsonSeifertProfinite
