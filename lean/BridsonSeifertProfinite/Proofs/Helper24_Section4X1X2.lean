-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper1_BettiCore
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Helper19_Section4FlatConcrete
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import all BridsonSeifertProfinite.Proofs.Helper19_Section4FlatConcrete
import BridsonSeifertProfinite.Proofs.Helper17_Section4ConeBijection
import BridsonSeifertProfinite.Proofs.Theorem21TowerCore
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 24: Pieces X1 & X2 (Eliminating the Last Two Paper Arguments from Section 4 Inputs)

1. **Piece X1 (`surfaceGroup_no_cyclic_normal`, `hyperbolic_base_no_cyclic_normal`):**
   Proves that a closed orientable surface group of genus `g ≥ 2` has no nontrivial cyclic normal
   subgroup (via Riemann–Hurwitz + Schreier Betti bounds), and deduces from `[BCR, Cor. 5.2]`
   that a hyperbolic 2-orbifold base group has no nontrivial cyclic normal subgroup (Subsection 4.3, distinctness).
2. **Piece X2 (`planeCrystallographic_of_concrete_action`):**
   Proves the Zassenhaus / Bieberbach cocycle-averaging step in dimension 2 (Subsection 4.1, crystallographic lattice),
   reducing `PlaneLatticeRecognition` to the textbook classification of concrete reflection-free
   affine crystallographic actions on `ℝ²` (`PlaneCrystallographicActionInput`). -/

/-- **`[BCR, Corollary 5.2]` (No Nontrivial Finite Normal Subgroup in Completed Fuchsian Group):** -/
def BCRNoFiniteNormalInput : Prop :=
  ∀ S : SeifertSymbol, S.isHyperbolicBase →
    let P : Subgroup (SeifertBaseGroup S) :=
      (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
    ∀ N : Subgroup (completion (GrpCat.of P)), N.Normal → Finite N → N = ⊥

/-! ### Pullbacks along injective homomorphisms -/

/-- Residual finiteness pulls back along injective homomorphisms. -/
private lemma isResiduallyFinite_of_injective {H G : Type*} [Group H] [Group G] (j : H →* G)
    (hj : Function.Injective j) (hG : IsResiduallyFinite G) : IsResiduallyFinite H := by
  intro x hx
  obtain ⟨Q, hQ, hQfin, φ, hφ⟩ := hG (j x) ((map_ne_one_iff j hj).mpr hx)
  exact ⟨Q, hQ, hQfin, φ.comp j, hφ⟩

/-- The preimage of a cyclic subgroup under an injective homomorphism is cyclic. -/
private lemma exists_zpow_of_mem_comap {H G : Type*} [Group H] [Group G] (j : H →* G)
    (hj : Function.Injective j) {N : Subgroup G} (hcyc : ∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) :
    ∃ z, ∀ y ∈ N.comap j, ∃ k : ℤ, y = z ^ k := by
  obtain ⟨x, hx⟩ := hcyc
  let f : N.comap j →* Subgroup.zpowers x :=
    (j.comp (N.comap j).subtype).codRestrict (Subgroup.zpowers x) fun y => by
      obtain ⟨k, hk⟩ := hx (j y.1) y.2
      exact ⟨k, hk.symm⟩
  have hf : Function.Injective f := fun y₁ y₂ h =>
    Subtype.ext (hj (congrArg Subtype.val h))
  have hcyclic : IsCyclic (N.comap j) := isCyclic_of_injective f hf
  obtain ⟨z, hz⟩ := hcyclic.exists_generator
  refine ⟨z.1, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := hz ⟨y, hy⟩
  exact ⟨k, (congrArg Subtype.val hk).symm⟩

/-! ### Betti numbers of extensions with cyclic kernel -/

/-- Killing a cyclic normal subgroup lowers the rational first Betti number by at most one. -/
private lemma rationalB1_le_add_one_of_cyclic_ker {V W : Type*} [Group V] [Group W] (f : V →* W)
    (hf : Function.Surjective f) (hcyc : ∃ z, ∀ y ∈ f.ker, ∃ k : ℤ, y = z ^ k)
    (hpos : 0 < rationalB1 V) : rationalB1 V ≤ rationalB1 W + 1 := by
  obtain ⟨z, hz⟩ := hcyc
  have hfin : Module.Finite ℚ (HomToRat V) := Module.finite_of_finrank_pos hpos
  let evalZ : HomToRat V →ₗ[ℚ] ℚ :=
    { toFun := fun φ => (Additive.toMul φ z).toAdd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let inflate : HomToRat W →ₗ[ℚ] HomToRat V :=
    { toFun := fun ψ => Additive.ofMul ((Additive.toMul ψ).comp f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective inflate := fun ψ₁ ψ₂ h =>
    Additive.toMul.injective ((MonoidHom.cancel_right hf).mp (Additive.ofMul.injective h))
  have hker : LinearMap.ker evalZ ≤ LinearMap.range inflate := fun φ hφ => by
    have hφz : Additive.toMul φ z = 1 := Multiplicative.toAdd.injective hφ
    have hle : f.ker ≤ (Additive.toMul φ).ker := fun y hy => by
      obtain ⟨k, rfl⟩ := hz y hy
      rw [MonoidHom.mem_ker, map_zpow, hφz, one_zpow]
    refine ⟨Additive.ofMul (f.liftOfSurjective hf ⟨Additive.toMul φ, hle⟩), ?_⟩
    apply Additive.toMul.injective
    ext y
    exact congrArg _ (f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf)
      ⟨Additive.toMul φ, hle⟩ y)
  have h1 := LinearMap.finrank_range_add_finrank_ker evalZ
  have h2 : Module.finrank ℚ (LinearMap.range evalZ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self ℚ)
  have h3 := Submodule.finrank_mono hker
  have h4 := LinearMap.finrank_range_of_inj hinj
  unfold rationalB1
  omega

/-- Every quotient of a genus `g` surface group is generated by `g + g` elements. -/
private lemma exists_generators_of_surfaceGroup_surjective {g : ℕ} {W : Type*} [Group W]
    (q : OrientableSurfaceGroup g →* W) (hq : Function.Surjective q) :
    ∃ gen : Fin (g + g) → W, Subgroup.closure (Set.range gen) = ⊤ := by
  let idx : Fin (g + g) → OrientableSurfaceGen g := fun k =>
    Sum.elim OrientableSurfaceGen.a OrientableSurfaceGen.b (finSumFinEquiv.symm k)
  have hidx : Function.Surjective idx := fun s => by
    cases s with
    | a j => exact ⟨finSumFinEquiv (Sum.inl j),
        congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply (Sum.inl j))⟩
    | b j => exact ⟨finSumFinEquiv (Sum.inr j),
        congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply (Sum.inr j))⟩
  refine ⟨fun k => q (PresentedGroup.of (idx k)), ?_⟩
  have hrange : Set.range (fun k => q (PresentedGroup.of (idx k))) =
      q '' Set.range (PresentedGroup.of (rels := {orientableSurfaceRelator g})) := by
    rw [← Set.range_comp]
    exact hidx.range_comp (fun s => q (PresentedGroup.of s))
  rw [hrange, ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
    Subgroup.map_top_of_surjective q hq]

/-- **Piece X1a:** A residually finite orientable surface group of genus `g ≥ 2` has no
nontrivial cyclic normal subgroup (Riemann–Hurwitz + Schreier Betti-number count). -/
theorem surfaceGroup_no_cyclic_normal
    {g : ℕ} (hg : 2 ≤ g) (hRF : IsResiduallyFinite (OrientableSurfaceGroup g))
    (N : Subgroup (OrientableSurfaceGroup g)) (hN : N.Normal)
    (hcyc : ∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) :
    N = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro n hn
  by_contra hne
  obtain ⟨Q, _, _, φ, hφ⟩ := hRF n hne
  -- A finite-index normal subgroup `V` missing `n`, and its image `V'` in the quotient by `N`.
  let V : Subgroup (OrientableSurfaceGroup g) := φ.ker
  have hVquot : Finite (OrientableSurfaceGroup g ⧸ V) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  have hVfin : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let q : OrientableSurfaceGroup g →* OrientableSurfaceGroup g ⧸ N := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hsup : (V ⊔ N).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have hV'idx : (V.map q).index = (V ⊔ N).index := by
    rw [Subgroup.index_map, QuotientGroup.ker_mk', MonoidHom.range_eq_top.mpr hq,
      Subgroup.index_top, mul_one]
  have hV'norm : (V.map q).Normal := (inferInstance : V.Normal).map q hq
  have hV'fin : (V.map q).FiniteIndex := ⟨hV'idx ▸ hsup.index_ne_zero⟩
  -- Index bookkeeping: `V.index = i₂ * i₁` with `2 ≤ i₂`.
  have hidx : V.relIndex N * (V ⊔ N).index = V.index := by
    rw [← Subgroup.relIndex_sup_left N V, Subgroup.relIndex_mul_index le_sup_left]
  have hrel_ne_one : V.relIndex N ≠ 1 := fun h =>
    hφ (MonoidHom.mem_ker.mp (Subgroup.relIndex_eq_one.mp h hn))
  have hrel_ne_zero : V.relIndex N ≠ 0 := fun h =>
    hVfin.index_ne_zero (by rw [← hidx, h, zero_mul])
  -- Riemann–Hurwitz from below, Schreier plus the cyclic kernel from above.
  have hlower := riemann_hurwitz_rationalB1_surface (by omega : 1 ≤ g) V
  obtain ⟨gen, hgen⟩ := exists_generators_of_surfaceGroup_surjective q hq
  have hschreier := schreier_rationalB1_upper_bound gen hgen (V.map q)
  have hker : ∃ z, ∀ y ∈ (q.subgroupMap V).ker, ∃ k : ℤ, y = z ^ k := by
    obtain ⟨z, hz⟩ := exists_zpow_of_mem_comap V.subtype V.subtype_injective hcyc
    refine ⟨z, fun y hy => hz y ?_⟩
    exact (QuotientGroup.eq_one_iff y.1).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hy))
  have hupper := rationalB1_le_add_one_of_cyclic_ker (q.subgroupMap V)
    (q.subgroupMap_surjective V) hker (by omega)
  rw [hV'idx] at hschreier
  have hi₁ : 1 ≤ (V ⊔ N).index := Nat.one_le_iff_ne_zero.mpr hsup.index_ne_zero
  have hi₂ : 2 * (V ⊔ N).index ≤ V.index := by
    rw [← hidx]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
  have hcoef : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  rw [hcoef] at hlower
  have hmul := Nat.mul_le_mul_left (2 * m + 2) hi₂
  nlinarith [Nat.zero_le (m * (V ⊔ N).index)]

/-! ### Finite normal subgroups of residually finite groups and their completions -/

/-- The image of a finite normal subgroup in the profinite completion is normal. -/
private lemma normal_map_etaHom_of_finite {X : Type} [Group X] (F : Subgroup X) [F.Normal]
    [Finite F] : (F.map (etaHom X)).Normal := by
  have hfin : ((F.map (etaHom X) : Subgroup _) : Set (completion (GrpCat.of X))).Finite :=
    (Set.toFinite (F : Set X)).image (etaHom X)
  refine ⟨fun y hy g => ?_⟩
  have hclosed : IsClosed {u : completion (GrpCat.of X) | u * y * u⁻¹ ∈ F.map (etaHom X)} :=
    hfin.isClosed.preimage (by fun_prop : Continuous fun u : completion (GrpCat.of X) =>
      u * y * u⁻¹)
  refine (denseRange_etaHom X).induction_on g hclosed fun x => ?_
  obtain ⟨f, hf, rfl⟩ := hy
  exact ⟨x * f * x⁻¹, (inferInstance : F.Normal).conj_mem f hf x, by simp⟩

/-- **Piece X1b:** Every hyperbolic 2-orbifold base group has no nontrivial cyclic normal
subgroup (from `OrbifoldBaseFactsInput`, `[BCR, Cor. 5.2]`, and finite-order classification). -/
theorem hyperbolic_base_no_cyclic_normal
    (hOrb : OrbifoldBaseFactsInput) (hBCR52 : BCRNoFiniteNormalInput)
    (S : SeifertSymbol) (hS : S.isHyperbolicBase)
    (htors : ∀ x : SeifertBaseGroup S, x ≠ 1 → IsOfFinOrder x →
      ∃ (i : Fin S.cones.length) (g : SeifertBaseGroup S) (k : ℤ),
        x = g * (seifertBaseConeGen S i) ^ k * g⁻¹)
    (N : Subgroup (SeifertBaseGroup S)) (hN : N.Normal)
    (hcyc : ∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) :
    N = ⊥ := by
  have hchi : orbChi S.base (S.cones.map (·.p)) < 0 := (orbChi_seifertSymbol S).trans_lt hS
  have horders : ∀ p ∈ S.cones.map (·.p), 1 < p := fun p hp => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
    exact c.hp
  obtain ⟨hRF, -, ⟨U, hUfin, g, -, hg, ⟨eU⟩⟩, -⟩ :=
    hOrb S.base (S.cones.map (·.p)) horders hchi.le
  -- `N` meets the surface subgroup `U` trivially, hence is finite.
  let j : OrientableSurfaceGroup g →* SeifertBaseGroup S := U.subtype.comp eU.symm.toMonoidHom
  have hj : Function.Injective j := U.subtype_injective.comp eU.symm.injective
  have hNj : N.comap j = ⊥ :=
    surfaceGroup_no_cyclic_normal (hg hchi) (isResiduallyFinite_of_injective j hj hRF)
      (N.comap j) (hN.comap j) (exists_zpow_of_mem_comap j hj hcyc)
  have hNU : ∀ y ∈ N, y ∈ U → y = 1 := fun y hyN hyU => by
    have hjy : j (eU ⟨y, hyU⟩) = y := congrArg Subtype.val (eU.symm_apply_apply ⟨y, hyU⟩)
    have hmem : eU ⟨y, hyU⟩ ∈ N.comap j := by
      rw [Subgroup.mem_comap, hjy]
      exact hyN
    rw [hNj, Subgroup.mem_bot] at hmem
    rw [← hjy, hmem, map_one]
  have hNfin : Finite N :=
    Finite.of_injective (fun y : N => (QuotientGroup.mk y.1 : SeifertBaseGroup S ⧸ U))
      fun y₁ y₂ h => Subtype.ext (inv_mul_eq_one.mp
        (hNU _ (N.mul_mem (N.inv_mem y₁.2) y₂.2) (QuotientGroup.eq.mp h)))
  -- `N` meets the orientation-preserving subgroup `P` trivially.
  let P : Subgroup (SeifertBaseGroup S) :=
    (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
  have hNPfin : Finite (N.subgroupOf P) :=
    Finite.of_injective (fun y : N.subgroupOf P => (⟨y.1.1, y.2⟩ : N)) fun y₁ y₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun u : N => u.1) h))
  have hη : Function.Injective (etaHom P) := etaHom_injective_of_residuallyFinite
    (isResiduallyFinite_of_injective P.subtype P.subtype_injective hRF)
  have hK : (N.subgroupOf P).map (etaHom P) = ⊥ :=
    hBCR52 S hS _ (normal_map_etaHom_of_finite _)
      ((Set.toFinite (N.subgroupOf P : Set P)).image (etaHom P)).to_subtype
  have hNP : N.subgroupOf P = ⊥ := (Subgroup.map_eq_bot_iff_of_injective _ hη).mp hK
  -- Every nontrivial torsion element is conjugate into a cone subgroup, hence lies in `P`.
  rw [Subgroup.eq_bot_iff_forall]
  intro n hn
  by_contra hne
  have hnfin : IsOfFinOrder n :=
    N.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨n, hn⟩ : N))
  have hnP : n ∈ P := by
    obtain ⟨i, u, k, rfl⟩ := htors n hne hnfin
    exact (inferInstance : P.Normal).conj_mem _
      (P.zpow_mem (seifertBaseConeGen_mem_oriChar_ker S i) k) u
  have hmem : (⟨n, hnP⟩ : P) ∈ N.subgroupOf P := hn
  rw [hNP, Subgroup.mem_bot] at hmem
  exact hne (congrArg Subtype.val hmem)

/-- **Textbook Classification of Concrete Reflection-Free Plane Crystallographic Actions (`orbChi = 0`):**
Given a concrete affine crystallographic action `v ↦ M(x) v + t(x)` of a finitely generated
group `A` on `ℝ²` with finite-index translation lattice `L' = ker M ≃* ℤ²` acting by integer
translations and no mirror reflection (`det M(x) = -1 → x ^ 2 ≠ 1`), `A` is isomorphic to a
reflection-free Euclidean 2-orbifold group `OrbifoldGroup base' orders'` with `orbChi = 0` and
orientation character equal to `det ∘ M`. -/
def PlaneCrystallographicActionInput : Prop :=
  ∀ (A : Type) [Group A] [Group.FG A]
    (L' : Subgroup A) [L'.Normal] [L'.FiniteIndex]
    (eL' : L' ≃* (Fin 2 → Multiplicative ℤ))
    (M : A →* Matrix.GeneralLinearGroup (Fin 2) ℤ) (t : A → (Fin 2 → ℝ)),
    L' = M.ker →
    (∀ x y, t (x * y) = t x + ((M x).1.map (Int.cast : ℤ → ℝ)).mulVec (t y)) →
    (∀ l : L', t l.1 = fun i => ((eL' l i).toAdd : ℝ)) →
    (∀ x : A, (M x).1.det = -1 → x ^ 2 ≠ 1) →
    ∃ (base' : BaseSurface) (orders' : List ℕ),
      (∀ p ∈ orders', 1 < p) ∧ orbChi base' orders' = 0 ∧
      ∃ eA : A ≃* OrbifoldGroup base' orders',
        ∀ x : A, (orbifoldOrientationChar base' orders' (eA x) : ℤ) = (M x).1.det

/-- **Piece X2 (2D Bieberbach / Zassenhaus Cocycle Averaging, Subsection 4.1):**
Constructs the concrete 2D affine crystallographic action `v ↦ M(x) v + t(x)` from algebraic
lattice data `(L', eL', hfaith)`, reducing `PlaneLatticeRecognition` to
`PlaneCrystallographicActionInput`. -/
theorem planeCrystallographic_of_concrete_action
    (h : PlaneCrystallographicActionInput) : PlaneLatticeRecognition := by
  intro A _ _ L' _ _ eL' hfaith hnorefl
  let hol : A →* Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := fun x => holonomyMatrix L' eL' (QuotientGroup.mk x)
      map_one' := (holonomyMatrix_eq_one_iff L' eL' _).mpr (map_one _)
      map_mul' := fun x y => holonomyMatrix_mul L' eL' (QuotientGroup.mk x) (QuotientGroup.mk y) }
  let M : A →* Matrix.GeneralLinearGroup (Fin 2) ℤ := hol.toHomUnits
  have hker : L' = M.ker := by
    ext x
    have hx : M x = 1 ↔ holonomyMatrix L' eL' (QuotientGroup.mk x) = 1 := Units.ext_iff
    rw [MonoidHom.mem_ker, hx, holonomyMatrix_eq_one_iff, map_eq_one_iff _ hfaith,
      QuotientGroup.eq_one_iff]
  obtain ⟨t, hcoc, htL⟩ := exists_translation_cocycle L' eL'
  exact h A L' eL' M t hker hcoc htL hnorefl

end BridsonSeifertProfinite.Proofs
