-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Helper19_Section4FlatConcrete
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Inputs of Section 4

Shared definitions for the Section 4 assembly (`Helper21_Section4Compare`, `Helper22_Section4NilAndHypCompetitors`, and
`Section4PrintedTheorems`), each stated on concrete groups with its sources. -/

/-- Orbifold Euler characteristic of a closed 2-orbifold `(base; orders)`. -/
def orbChi (base : BaseSurface) (orders : List ℕ) : ℚ :=
  (base.eulerChar : ℚ) - (orders.map (fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ))).sum

lemma orbChi_seifertSymbol (S : SeifertSymbol) :
    orbChi S.base (S.cones.map (·.p)) = S.orbifoldEulerChar := by
  simp only [orbChi, SeifertSymbol.orbifoldEulerChar, List.map_map]
  rfl

lemma orbifoldConeGen_mem_oriChar_ker (base : BaseSurface) (orders : List ℕ)
    (i : Fin orders.length) :
    (PresentedGroup.of (.a i) : OrbifoldGroup base orders) ∈
      (orbifoldOrientationChar base orders).ker :=
  MonoidHom.mem_ker.mpr (PresentedGroup.toGroup.of _)

/-- Continuous extension of `orbifoldOrientationChar base orders` to the profinite completion. -/
noncomputable def orbifoldProfOriChar (base : BaseSurface) (orders : List ℕ) :
    completion (GrpCat.of (OrbifoldGroup base orders)) →* ℤˣ :=
  let _ : TopologicalSpace ℤˣ := ⊥
  have _ : DiscreteTopology ℤˣ := ⟨rfl⟩
  have _ : IsTopologicalGroup ℤˣ := {}
  have _ : CompactSpace ℤˣ := Finite.compactSpace
  have _ : TotallyDisconnectedSpace ℤˣ :=
    @TotallySeparatedSpace.totallyDisconnectedSpace _ _ (TotallySeparatedSpace.of_discrete _)
  profHom (lift (P := ProfiniteGrp.of ℤˣ) (GrpCat.ofHom (orbifoldOrientationChar base orders)))

/-- Continuous extension of the base orientation character of `S` to `completion (SeifertBaseGroup S)`. -/
noncomputable def baseProfOriChar (S : SeifertSymbol) :
    completion (GrpCat.of (SeifertBaseGroup S)) →* ℤˣ :=
  orbifoldProfOriChar S.base (S.cones.map (·.p))

lemma orbifoldProfOriChar_spec (base : BaseSurface) (orders : List ℕ) :
    (∀ x : OrbifoldGroup base orders,
      orbifoldProfOriChar base orders (etaHom (OrbifoldGroup base orders) x) =
        orbifoldOrientationChar base orders x) ∧
    IsLocallyConstant (orbifoldProfOriChar base orders) := by
  let _ : TopologicalSpace ℤˣ := ⊥
  have _ : DiscreteTopology ℤˣ := ⟨rfl⟩
  have _ : IsTopologicalGroup ℤˣ := {}
  have _ : CompactSpace ℤˣ := Finite.compactSpace
  have _ : TotallyDisconnectedSpace ℤˣ := inferInstance
  refine ⟨fun x => ConcreteCategory.congr_hom
    (lift_eta (G := GrpCat.of (OrbifoldGroup base orders)) (P := ProfiniteGrp.of ℤˣ)
      (GrpCat.ofHom (orbifoldOrientationChar base orders))) x,
    fun s => (isOpen_discrete s).preimage
      (lift (P := ProfiniteGrp.of ℤˣ)
        (GrpCat.ofHom (orbifoldOrientationChar base orders))).hom.continuous_toFun⟩

/-- **2-Orbifold Base Facts (`orbChi ≤ 0`, cone clauses restricted to hyperbolic `orbChi < 0`):**
For every closed 2-orbifold `(base; orders)` with all `p > 1` and `orbChi ≤ 0`:
1. `OrbifoldGroup base orders` is residually finite,
2. each cone generator `a_i` has exact order `orders.get i`,
3. there is a finite-index orientable surface subgroup of genus `g ≥ 1` (and `g ≥ 2` when `orbChi < 0`),
4. when `orbChi base orders < 0` (hyperbolic case only), in the orientation-preserving index-`≤ 2`
   subgroup `P = ker ε`, each `⟨a_i⟩` is maximal finite, every nontrivial maximal finite subgroup
   of `P` is `B`-conjugate to some `⟨a_i⟩`, and distinct `⟨a_i⟩, ⟨a_j⟩` are not `B`-conjugate.
(Sources for clause 4 in the hyperbolic case: orientable bases — Davis–Pearson, Proc. AMS 131
(2003), arXiv:math/0201091, Introduction; Katok, *Fuchsian Groups* (1992), Thm. 3.5.2;
Broughton–Wootton, arXiv:1003.3262, Thm. 2(3); nonorientable bases — `[GoelNEC, Lem. 8.4]`.
The Euclidean case `orbChi = 0` is proved directly in Lean in
`Helper25_EuclideanConeClauses.euclidean_cone_clauses` from `EuclideanLatticeInput`.) -/
def OrbifoldBaseFactsInput : Prop :=
  ∀ (base : BaseSurface) (orders : List ℕ),
    (∀ p ∈ orders, 1 < p) → orbChi base orders ≤ 0 →
    let B := OrbifoldGroup base orders
    let P := (orbifoldOrientationChar base orders).ker
    IsResiduallyFinite B ∧
    (∀ i : Fin orders.length, orderOf (PresentedGroup.of (.a i) : B) = orders.get i) ∧
    (∃ (U : Subgroup B) (_ : U.FiniteIndex) (g : ℕ),
      1 ≤ g ∧ (orbChi base orders < 0 → 2 ≤ g) ∧
      Nonempty (U ≃* OrientableSurfaceGroup g)) ∧
    (orbChi base orders < 0 →
      (∀ i : Fin orders.length,
        let ai : P := ⟨PresentedGroup.of (.a i), orbifoldConeGen_mem_oriChar_ker base orders i⟩
        Maximal (fun D : Subgroup P => Finite D) (Subgroup.zpowers ai)) ∧
      (∀ C : Subgroup P, C ≠ ⊥ → Maximal (fun D : Subgroup P => Finite D) C →
        ∃ (i : Fin orders.length) (b : B),
          (C.map P.subtype).map (MulAut.conj b).toMonoidHom =
            Subgroup.zpowers (PresentedGroup.of (.a i) : B)) ∧
      (∀ i₁ i₂ : Fin orders.length,
        (∃ b : B,
          (Subgroup.zpowers (PresentedGroup.of (.a i₁) : B)).map (MulAut.conj b).toMonoidHom =
            Subgroup.zpowers (PresentedGroup.of (.a i₂) : B)) →
        i₁ = i₂))

/-- **Hyperbolic 2-Orbifold Boundary Action (`[BoundarySurvey, Props. 2.20, 2.23]` + published/textbook):**
Torsion classification (Davis–Pearson, arXiv:math/0201091, intro; `[GoelNEC, Lem. 8.4]`).
Circle actions: every hyperbolic base has an `OrbifoldCircleAction` (multiplicative up to integer
translations, with the orientation character as sign and rotation number `1/p_i` at each cone
generator), and these can be chosen so that every isomorphism of hyperbolic base groups is
conjugation by a lifted circle homeomorphism, up to integer translations. Only the existence of
such actions is assumed. The source is the canonical action on `∂ℍ² ≅ S¹`: rotation numbers by
Geiges–Gonzalo Pérez, arXiv:1004.1979, §2 p. 3, and Mann, arXiv:1510.00728, Prop. 5.3, for
orientable bases, and by the analogous polygon presentation for nonorientable bases; conjugation
by `[BoundarySurvey, Props. 2.20, 2.23]`. The definition does not require the action to be this
one or to be faithful. -/
def HyperbolicActionInput : Prop :=
  (∀ S : SeifertSymbol, S.isHyperbolicBase →
    (∀ x : SeifertBaseGroup S, x ≠ 1 → IsOfFinOrder x →
      ∃ (i : Fin S.cones.length) (g : SeifertBaseGroup S) (k : ℤ),
        x = g * (seifertBaseConeGen S i) ^ k * g⁻¹) ∧
    (∀ (i₁ i₂ : Fin S.cones.length) (g : SeifertBaseGroup S) (k : ℤ),
      seifertBaseConeGen S i₁ = g * (seifertBaseConeGen S i₂) ^ k * g⁻¹ → i₁ = i₂)) ∧
  (∃ act : ∀ (S : SeifertSymbol), S.isHyperbolicBase → OrbifoldCircleAction S,
    ∀ (S S' : SeifertSymbol) (hS : S.isHyperbolicBase) (hS' : S'.isHyperbolicBase)
      (φ : SeifertBaseGroup S ≃* SeifertBaseGroup S'),
      ∃ h : CircleHomeoLift, ∀ x, ∃ n : ℤ,
        (act S' hS').liftAct (φ x) = h * (act S hS).liftAct x * h⁻¹ * circleIntTrans n)

/-- **`[BCR, Theorem 5.1]` (Finite Subgroups of Profinite Completions of Fuchsian Groups):**
For every hyperbolic Seifert base `S`, the orientation-preserving Fuchsian subgroup `P = ker ε`
satisfies all three maximal-finite-subgroup clauses in `completion P`. -/
def BCRFiniteSubgroupInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase →
    let P : Subgroup (SeifertBaseGroup S) :=
      (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
    let j : P →* completion (GrpCat.of P) := (eta (GrpCat.of P)).hom
    (∀ C : Subgroup (completion (GrpCat.of P)), Finite C →
      ∃ u : completion (GrpCat.of P), ∀ c ∈ C, ∃ b : P, u * c * u⁻¹ = j b) ∧
    (∀ C : Subgroup P, Maximal (fun D : Subgroup P => Finite D) C →
      Maximal (fun D : Subgroup (completion (GrpCat.of P)) => Finite D) (C.map j)) ∧
    (∀ C₁ C₂ : Subgroup P,
      Maximal (fun D : Subgroup P => Finite D) C₁ →
      Maximal (fun D : Subgroup P => Finite D) C₂ →
      (∃ u : completion (GrpCat.of P),
        (C₁.map j).map (MulAut.conj u).toMonoidHom = C₂.map j) →
      ∃ b : P, C₁.map (MulAut.conj b).toMonoidHom = C₂)

/-- **`[GoelCoc, Theorem 1.1]` (Profinite Rigidity of Orientable Cocompact Fuchsian Groups):** -/
def OrientableHypRecognitionInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase → S.base.isOrientable = true →
    IndividualProfiniteRigid (SeifertBaseGroup S)

/-- **`[GoelNEC, Theorem A and Proposition 8.3(1)-(3)]` (Nonorientable Hyperbolic Base Recognition):**
A finitely generated residually finite `A` with the same profinite completion as a nonorientable
hyperbolic base `SeifertBaseGroup S` and no orientation-reversing involution (`χA x = -1 → x^2 ≠ 1`)
is isomorphic to a reflection-free nonorientable orbifold group with matching orientation character
and equal orbifold Euler characteristic (`GoelNEC 8.3(3)`). Here `χA` is the pullback of the orientation character of the base
along the given isomorphism of the profinite completions. -/
def NECRecognitionInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase → S.base.isOrientable = false →
  ∀ (A : Type) [Group A] [Group.FG A], IsResiduallyFinite A →
  ∀ (Φ : completion (GrpCat.of A) ≅ completion (GrpCat.of (SeifertBaseGroup S)))
    (χA : A →* ℤˣ),
    (∀ x : A, χA x = baseProfOriChar S ((profHom Φ.hom) ((eta (GrpCat.of A)).hom x))) →
    (∀ x : A, χA x = -1 → x ^ 2 ≠ 1) →
    ∃ (g' : ℕ) (hg' : 1 ≤ g') (orders' : List ℕ),
      (∀ p ∈ orders', 1 < p) ∧
      orbChi (.nonorientable g' hg') orders' = S.orbifoldEulerChar ∧
      ∃ eA : A ≃* OrbifoldGroup (.nonorientable g' hg') orders',
        ∀ x : A, orbifoldOrientationChar (.nonorientable g' hg') orders' (eA x) = χA x

/-- **Textbook Euclidean 2-Orbifold Lattice (`orbChi = 0`):**
Every closed Euclidean 2-orbifold group without mirrors `B = OrbifoldGroup base orders` (`orbChi = 0`)
has a normal finite-index translation lattice `L ≃* ℤ²` inside `P = ker ε` such that `B ⧸ L` acts
faithfully on `L` with determinant `ε`, `P ⧸ L` is cyclic, and no element of `P \ L` fixes a
nontrivial element of `L`. -/
def EuclideanLatticeInput : Prop :=
  ∀ (base : BaseSurface) (orders : List ℕ),
    (∀ p ∈ orders, 1 < p) → orbChi base orders = 0 →
    let B := OrbifoldGroup base orders
    let ε := orbifoldOrientationChar base orders
    let P := ε.ker
    ∃ (L : Subgroup B) (_ : L.Normal) (_ : L.FiniteIndex)
      (eL : L ≃* (Fin 2 → Multiplicative ℤ)),
      L ≤ P ∧
      Function.Injective (flatLatticeConjAct L eL) ∧
      (∀ b : B,
        (mulAutZPowMatrix
          ((eL.symm.trans (flatLatticeConjAct L eL (QuotientGroup.mk b))).trans eL)).det =
          (ε b : ℤ)) ∧
      IsCyclic (P ⧸ L.subgroupOf P) ∧
      (∀ x : P, x.1 ∉ L → ∀ v ∈ L, x.1 * v * x.1⁻¹ = v → v = 1)

/-- **Intermediate Algebraic Plane Lattice Recognition (`orbChi = 0`):**
Derived from `PlaneCrystallographicActionInput` via 2D Bieberbach cocycle averaging in
`Helper24_Section4X1X2.planeCrystallographic_of_concrete_action` (not an external input). -/
def PlaneLatticeRecognition : Prop :=
  ∀ (A : Type) [Group A] [Group.FG A]
    (L' : Subgroup A) [L'.Normal] [L'.FiniteIndex]
    (eL' : L' ≃* (Fin 2 → Multiplicative ℤ)),
    Function.Injective (flatLatticeConjAct L' eL') →
    (∀ x : A,
      (mulAutZPowMatrix
        ((eL'.symm.trans (flatLatticeConjAct L' eL' (QuotientGroup.mk x))).trans eL')).det = -1 →
      x ^ 2 ≠ 1) →
    ∃ (base' : BaseSurface) (orders' : List ℕ),
      (∀ p ∈ orders', 1 < p) ∧
      orbChi base' orders' = 0 ∧
      ∃ eA : A ≃* OrbifoldGroup base' orders',
        ∀ x : A,
          (orbifoldOrientationChar base' orders' (eA x) : ℤ) =
            (mulAutZPowMatrix
              ((eL'.symm.trans (flatLatticeConjAct L' eL' (QuotientGroup.mk x))).trans eL')).det

/-- **`[Wilkes, Table 1, Propositions 4.5, 4.6, proof of Theorem 5.2]`:**
Geometry trichotomy consequences for `SeifertGroup S`:
1. `S³` (`χ > 0, e ≠ 0`): `SeifertGroup S` is finite (`[Wilkes, Table 1, Prop. 4.6]`).
2. `χ ≤ 0`: `h` has infinite order (`[Wilkes, Prop. 4.5]`), and `SeifertGroup S` is torsion-free.
   The universal cover is contractible (`[Wilkes, Prop. 4.6, proof of Thm. 5.2]` and Scott (1983),
   Thm. 5.3(ii)), and the fundamental group of a finite-dimensional aspherical space is
   torsion-free (textbook).
3. Flat (`χ = 0, e = 0`): `SeifertGroup S` is a concrete orientable closed flat 3-manifold group
   (`[Wilkes, Table 1, Prop. 4.6]` + Bieberbach's theorem).
(The Nil torus-bundle pullback `L.comap (seifertBaseProj S) ≃* SeifertGroup (b₀, Σ₁; ∅)` with
`b₀ ≠ 0` is proved directly in Lean in `Helper22_Section4NilAndHypCompetitors.nil_lattice_preimage_iso_torus_bundle` via a central
extension isomorphism and rational transfer, requiring no outside input beyond `[Wilkes, Prop. 4.5]`.) -/
def WilkesSeifertGeometryInput : Prop :=
  (∀ S : SeifertSymbol, S.isSphericalBase → S.eulerNumber ≠ 0 → Finite (SeifertGroup S)) ∧
  (∀ S : SeifertSymbol, S.orbifoldEulerChar ≤ 0 →
    (∀ k : ℤ, (seifertFibreGen S) ^ k = 1 → k = 0) ∧
    (∀ (x : SeifertGroup S) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)) ∧
  (∀ S : SeifertSymbol, S.isEuclideanBase → S.eulerNumber = 0 →
    IsOrientableClosedFlat3ManifoldGroup (SeifertGroup S))

/-- **`[Platycosms, Table 6]`:**
The six orientable closed flat 3-manifold groups are distinguished by their abelianizations. -/
def PlatycosmsInput : Prop :=
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂],
    IsOrientableClosedFlat3ManifoldGroup G₁ →
    IsOrientableClosedFlat3ManifoldGroup G₂ →
    Nonempty (Abelianization G₁ ≃* Abelianization G₂) →
    Nonempty (G₁ ≃* G₂)

end BridsonSeifertProfinite.Proofs
