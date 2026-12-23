-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Helper15_Section4PieceT_CrossedHom
public import BridsonSeifertProfinite.Proofs.Helper17_Section4ConeBijection
public import BridsonSeifertProfinite.Proofs.Helper18_Section4CrossedMatchBridge
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import BridsonSeifertProfinite.Proofs.Section4NonorientableB1
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import BridsonSeifertProfinite.Proofs.Helper20_Section4P2AndP5
import BridsonSeifertProfinite.Proofs.Helper25_EuclideanConeClauses
import all BridsonSeifertProfinite.Proofs.Helper10_Section4GeometriesCore
import all BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore
import all BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
import all BridsonSeifertProfinite.Proofs.Helper15_Section4PieceT_CrossedHom

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Unified Seifert Comparison for All Bases with `χ ≤ 0`

Joins `Helper13_Section4AssemblyCore`, `Helper15_Section4PieceT_CrossedHom`, `Helper17_Section4ConeBijection`, `Helper18_Section4CrossedMatchBridge`, `Lemma42Main`, and
`Section4NonorientableB1` into a single theorem `seifert_compare_of_completed_fibre_iso`
comparing any two closed orientable Seifert symbols `S₁, S₂` with `χ ≤ 0` from a profinite
completion isomorphism `Φ` preserving the completed fibre. -/

/-! ### The completed base projection and the completed fibre -/

/-- The completed base projection is onto. -/
private lemma hatProj_surjective (S : SeifertSymbol) :
    Function.Surjective (profHom (hatMap (seifertBaseProj S))) :=
  hatMap_surjective _ (seifertBaseProj_surjective S)

/-- The kernel of the completed base projection is the completed fibre. -/
private lemma mem_hatProj_ker (S : SeifertSymbol) (x : completion (GrpCat.of (SeifertGroup S))) :
    profHom (hatMap (seifertBaseProj S)) x = 1 ↔ x ∈ seifertCompletedFibre S := by
  have h := closure_etaHom_ker (seifertBaseProj S) (seifertBaseProj_surjective S)
  rw [seifertBaseProj_ker] at h
  exact (Set.ext_iff.mp h x).symm

/-- The fibre is profinitely embedded, so its closure is a copy of the completion of `ℤ`. -/
private lemma exists_fibre_equiv (S : SeifertSymbol) (U : Subgroup (SeifertBaseGroup S))
    [U.FiniteIndex] (g : ℕ) (hg : 1 ≤ g) (hU : Nonempty (U ≃* OrientableSurfaceGroup g))
    (hh : ∀ k : ℤ, (seifertFibreGen S) ^ k = 1 → k = 0) :
    ∃ (eH : seifertCompletedFibre S ≃* completion (GrpCat.of (Multiplicative ℤ))),
      Continuous eH ∧
      Continuous eH.symm ∧
      eH ⟨(eta (GrpCat.of (SeifertGroup S))).hom (PresentedGroup.of .h),
          Subgroup.le_topologicalClosure _
            ⟨PresentedGroup.of .h, Subgroup.mem_zpowers _, rfl⟩⟩ =
        (eta (GrpCat.of (Multiplicative ℤ))).hom (Multiplicative.ofAdd (1 : ℤ)) := by
  have hker := seifertBaseProj_ker S
  have hG : Group.FG (SeifertGroup S) := SeifertGroup.fg S
  have hB : Group.IsFinitelyPresented (SeifertBaseGroup S) :=
    isFinitelyPresented_orbifoldGroup S.base (S.cones.map (·.p))
  have hcomm : ∀ x ∈ (seifertBaseProj S).ker, ∀ y ∈ (seifertBaseProj S).ker, x * y = y * x := by
    rw [hker]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact zpow_mul_comm (seifertFibreGen S) m n
  have hsign : ∀ y : SeifertGroup S, (∀ x ∈ (seifertBaseProj S).ker, y * x * y⁻¹ = x) ∨
      (∀ x ∈ (seifertBaseProj S).ker, y * x * y⁻¹ = x⁻¹) := by
    intro y
    rw [hker]
    rcases Int.units_eq_one_or
      (orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S y)) with hy | hy
    · refine Or.inl ?_
      rintro _ ⟨m, rfl⟩
      change y * seifertFibreGen S ^ m * y⁻¹ = seifertFibreGen S ^ m
      rw [seifertFibreGen_conj_zpow, hy, Units.val_one, one_mul]
    · refine Or.inr ?_
      rintro _ ⟨m, rfl⟩
      change y * seifertFibreGen S ^ m * y⁻¹ = (seifertFibreGen S ^ m)⁻¹
      rw [seifertFibreGen_conj_zpow, hy, Units.val_neg, Units.val_one, neg_one_mul, zpow_neg]
  have hinj : ProfiniteSubgroupInjective (seifertBaseProj S).ker :=
    (lem_cyclic_kernel_unconditional (seifertBaseProj S) (seifertBaseProj_surjective S) hcomm
      hsign U (Or.inr ⟨g, hg, hU⟩)).2.1
  rw [hker] at hinj
  exact seifertCompletedFibre_iso_completion_int S hh hinj

/-! ### Orientation characters -/

private lemma seifertProfOriChar_locConst (S : SeifertSymbol) :
    IsLocallyConstant (seifertProfOriChar S) := (seifertProfOriChar_spec S).2

/-- Conjugation on the completed fibre is given by the profinite orientation character. -/
private lemma completedFibre_conj (S : SeifertSymbol)
    (x z : completion (GrpCat.of (SeifertGroup S))) (hz : z ∈ seifertCompletedFibre S) :
    x * z * x⁻¹ = z ^ (seifertProfOriChar S x : ℤ) :=
  (seifertCompletedFibre_normal_and_conj S (seifertProfOriChar S) (seifertProfOriChar_locConst S)
    fun g => ((seifertProfOriChar_spec S).1 _).trans (by cases g <;> rfl)).1 x z hz

/-- The orientation character of the Seifert group is pulled back from the base. -/
private lemma baseProfOriChar_hatProj (S : SeifertSymbol)
    (x : completion (GrpCat.of (SeifertGroup S))) :
    baseProfOriChar S (profHom (hatMap (seifertBaseProj S)) x) = seifertProfOriChar S x := by
  have hspec := orbifoldProfOriChar_spec S.base (S.cones.map (·.p))
  have hchar : (orbifoldOrientationChar S.base (S.cones.map (·.p))).comp (seifertBaseProj S) =
      seifertOriChar S := by
    refine PresentedGroup.ext fun g => ?_
    cases g with
    | h => exact map_one (orbifoldOrientationChar S.base (S.cones.map (·.p)))
    | a i => rfl
    | surfU j => rfl
    | surfV j => rfl
    | crosscap j => rfl
  refine congrFun (locConst_completion_funext
    (hspec.2.comp_continuous (continuous_profHom (hatMap (seifertBaseProj S))))
    (seifertProfOriChar_locConst S) fun y => ?_) x
  change orbifoldProfOriChar S.base (S.cones.map (·.p))
    (profHom (hatMap (seifertBaseProj S)) (etaHom _ y)) = _
  rw [hatMap_eta, hspec.1]
  exact (DFunLike.congr_fun hchar y).trans ((seifertProfOriChar_spec S).1 y).symm

/-- A fibre-preserving isomorphism of completions respects the orientation characters, because the
image of the fibre is not an involution. -/
private lemma profOriChar_comp_iso (S₁ S₂ : SeifertSymbol)
    (hRF : IsResiduallyFinite (SeifertGroup S₁))
    (hh : ∀ k : ℤ, (seifertFibreGen S₁) ^ k = 1 → k = 0)
    (Φ : completion (GrpCat.of (SeifertGroup S₁)) ≅ completion (GrpCat.of (SeifertGroup S₂)))
    (hΦ : ∀ x, x ∈ seifertCompletedFibre S₁ ↔ (profHom Φ.hom) x ∈ seifertCompletedFibre S₂)
    (x : completion (GrpCat.of (SeifertGroup S₁))) :
    seifertProfOriChar S₂ ((profHom Φ.hom) x) = seifertProfOriChar S₁ x := by
  have hinj : Function.Injective (profHom Φ.hom) := (profIsoMulEquiv Φ).injective
  have hh₁ : etaHom _ (seifertFibreGen S₁) ∈ seifertCompletedFibre S₁ :=
    Subgroup.le_topologicalClosure _ ⟨_, Subgroup.mem_zpowers _, rfl⟩
  set u := profHom Φ.hom (etaHom _ (seifertFibreGen S₁)) with hu
  have hsq : u ≠ u⁻¹ := by
    intro h
    have h1 : profHom Φ.hom (etaHom _ (seifertFibreGen S₁ ^ (2 : ℤ))) = 1 := by
      rw [map_zpow, map_zpow, ← hu, zpow_two]
      exact mul_eq_one_iff_eq_inv.mpr h
    have h2 : seifertFibreGen S₁ ^ (2 : ℤ) = 1 :=
      etaHom_injective_of_residuallyFinite hRF
        ((hinj (h1.trans (map_one _).symm)).trans (map_one _).symm)
    exact absurd (hh 2 h2) (by decide)
  have h₁ : profHom Φ.hom x * u * (profHom Φ.hom x)⁻¹ = u ^ (seifertProfOriChar S₁ x : ℤ) := by
    rw [hu, ← map_zpow, ← completedFibre_conj S₁ x _ hh₁, map_mul, map_mul, map_inv]
  have h₂ := completedFibre_conj S₂ (profHom Φ.hom x) u ((hΦ _).mp hh₁)
  rw [h₁] at h₂
  rcases Int.units_eq_one_or (seifertProfOriChar S₁ x) with e₁ | e₁ <;>
    rcases Int.units_eq_one_or (seifertProfOriChar S₂ (profHom Φ.hom x)) with e₂ | e₂
  · rw [e₁, e₂]
  · rw [e₁, e₂, Units.val_neg, Units.val_one, zpow_one, zpow_neg_one] at h₂
    exact absurd h₂ hsq
  · rw [e₁, e₂, Units.val_neg, Units.val_one, zpow_one, zpow_neg_one] at h₂
    exact absurd h₂.symm hsq
  · rw [e₁, e₂]

/-! ### Descent to the base completions -/

/-- An isomorphism of profinite groups descends along surjections with matching kernels. -/
private lemma exists_descended_iso {A₁ A₂ B₁ B₂ : ProfiniteGrp.{0}} (p₁ : A₁ ⟶ B₁) (p₂ : A₂ ⟶ B₂)
    (h₁ : Function.Surjective (profHom p₁)) (h₂ : Function.Surjective (profHom p₂)) (Φ : A₁ ≅ A₂)
    (hker : ∀ x, profHom p₁ x = 1 ↔ profHom p₂ (profHom Φ.hom x) = 1) :
    ∃ ΦB : B₁ ≅ B₂, ∀ x, profHom ΦB.hom (profHom p₁ x) = profHom p₂ (profHom Φ.hom x) := by
  let q : A₁ →* B₂ := (profHom p₂).comp (profHom Φ.hom)
  let f : B₁ →* B₂ := (profHom p₁).liftOfSurjective h₁ ⟨q, fun x hx => (hker x).mp hx⟩
  have hf : ∀ x, f (profHom p₁ x) = profHom p₂ (profHom Φ.hom x) := fun x =>
    (profHom p₁).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h₁)
      ⟨q, fun x hx => (hker x).mp hx⟩ x
  have hquot : IsQuotientMap (profHom p₁) :=
    (continuous_profHom p₁).isClosedMap.isQuotientMap (continuous_profHom p₁) h₁
  have hcont : Continuous f := by
    rw [hquot.continuous_iff, show f ∘ profHom p₁ = profHom p₂ ∘ profHom Φ.hom from funext hf]
    exact (continuous_profHom p₂).comp (continuous_profHom Φ.hom)
  obtain ⟨ΦB, hΦB⟩ := exists_iso_of_bijective f hcont ⟨by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨x, rfl⟩ := h₁ y
    rw [hf] at hy
    exact (hker x).mpr hy, fun y => by
    obtain ⟨z, rfl⟩ := h₂ y
    exact ⟨profHom p₁ (profHom Φ.inv z), by rw [hf, profHom_hom_inv]⟩⟩
  exact ⟨ΦB, fun x => (hΦB _).trans (hf x)⟩

/-! ### Recovering the base surface -/

/-- The base is orientable exactly when its profinite orientation character is trivial. -/
private lemma isOrientable_iff (S : SeifertSymbol) :
    S.base.isOrientable = true ↔ ∀ y, baseProfOriChar S y = 1 := by
  obtain ⟨b, base, cones⟩ := S
  have hspec := orbifoldProfOriChar_spec base (cones.map (·.p))
  cases base with
  | orientable g =>
    refine iff_of_true rfl fun y => ?_
    have hchar : orbifoldOrientationChar (.orientable g) (cones.map (·.p)) = 1 := by
      refine PresentedGroup.ext fun x => ?_
      cases x with
      | a i => rfl
      | surfU j => rfl
      | surfV j => rfl
      | crosscap j => exact j.elim0
    exact congrFun (locConst_completion_funext hspec.2 (IsLocallyConstant.const 1) fun x =>
      (hspec.1 x).trans (DFunLike.congr_fun hchar x)) y
  | nonorientable g hg =>
    refine iff_of_false Bool.false_ne_true fun h => ?_
    have h1 := (hspec.1 (PresentedGroup.of (.crosscap ⟨0, hg⟩))).symm.trans (h _)
    exact absurd (show (-1 : ℤˣ) = 1 from h1) (by decide)

/-- Orientability and the first Betti number determine the base surface. -/
private lemma base_eq_of_invariants {base₁ base₂ : BaseSurface} {orders₁ orders₂ : List ℕ}
    (h₁ : ∀ p ∈ orders₁, 1 ≤ p) (h₂ : ∀ p ∈ orders₂, 1 ≤ p)
    (hori : base₁.isOrientable = base₂.isOrientable)
    (hb : rationalB1 (OrbifoldGroup base₁ orders₁) = rationalB1 (OrbifoldGroup base₂ orders₂)) :
    base₁ = base₂ := by
  cases base₁ with
  | orientable g₁ =>
    cases base₂ with
    | orientable g₂ =>
      rw [orbifoldGroup_orientable_rationalB1_eq_two_mul_genus g₁ orders₁ h₁,
        orbifoldGroup_orientable_rationalB1_eq_two_mul_genus g₂ orders₂ h₂] at hb
      rw [show g₁ = g₂ by omega]
    | nonorientable g₂ hg₂ => exact absurd hori.symm Bool.false_ne_true
  | nonorientable g₁ hg₁ =>
    cases base₂ with
    | orientable g₂ => exact absurd hori Bool.false_ne_true
    | nonorientable g₂ hg₂ =>
      rw [orbifoldGroup_nonorientable_rationalB1 g₁ hg₁ orders₁ h₁,
        orbifoldGroup_nonorientable_rationalB1 g₂ hg₂ orders₂ h₂] at hb
      obtain rfl : g₁ = g₂ := by omega
      rfl

private lemma cone_orders_gt_one (S : SeifertSymbol) : ∀ p ∈ S.cones.map (·.p), 1 < p := by
  intro p hp
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
  exact c.hp

/-- An isomorphism of base completions respecting the orientation characters identifies the
base surfaces. -/
private lemma base_eq_of_completion_iso (S₁ S₂ : SeifertSymbol)
    (ΦB : completion (GrpCat.of (SeifertBaseGroup S₁)) ≅
      completion (GrpCat.of (SeifertBaseGroup S₂)))
    (hori : ∀ y, baseProfOriChar S₂ (profHom ΦB.hom y) = baseProfOriChar S₁ y) :
    S₁.base = S₂.base := by
  have hfg : ∀ S : SeifertSymbol, Group.FG (SeifertBaseGroup S) := fun S =>
    have := SeifertGroup.fg S
    Group.fg_of_surjective (seifertBaseProj_surjective S)
  have := hfg S₁
  have := hfg S₂
  have hsurj : Function.Surjective (profHom ΦB.hom) := (profIsoMulEquiv ΦB).surjective
  have hsurj' : Function.Surjective (profHom ΦB.inv) := (profIsoMulEquiv ΦB).symm.surjective
  refine base_eq_of_invariants (fun p hp => (cone_orders_gt_one S₁ p hp).le)
    (fun p hp => (cone_orders_gt_one S₂ p hp).le) ?_ (le_antisymm
      (rationalB1_le_of_liftHom_surjective (X := SeifertBaseGroup S₂) (Y := SeifertBaseGroup S₁)
        (profHom ΦB.inv) (continuous_profHom _) hsurj')
      (rationalB1_le_of_liftHom_surjective (X := SeifertBaseGroup S₁) (Y := SeifertBaseGroup S₂)
        (profHom ΦB.hom) (continuous_profHom _) hsurj))
  rw [Bool.eq_iff_iff, isOrientable_iff, isOrientable_iff, hsurj.forall]
  exact forall_congr' fun y => by rw [hori]

/-! ### Cone generators -/

/-- Reversing a conjugacy `Ψ x ∼ y ^ k` between elements of the same finite order. -/
private lemma symm_conj_zpow {A B : Type*} [Group A] [Group B] (Ψ : A ≃* B) {x : A} {y g : B}
    {k : ℤ} (hpos : 0 < orderOf y) (hord : orderOf x = orderOf y)
    (h : Ψ x = g * y ^ k * g⁻¹) : ∃ (g' : A) (k' : ℤ), Ψ.symm y = g' * x ^ k' * g'⁻¹ := by
  have hyk : orderOf (y ^ k) = orderOf y := by
    rw [← MulEquiv.orderOf_eq (MulAut.conj g) (y ^ k), MulAut.conj_apply, ← h,
      MulEquiv.orderOf_eq, hord]
  have hfin : Finite (Subgroup.zpowers y) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hpos.ne')
  have heq : Subgroup.zpowers (y ^ k) = Subgroup.zpowers y :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ⟨k, rfl⟩)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hyk])
  obtain ⟨k', hk'⟩ := Subgroup.mem_zpowers_iff.mp (heq.ge (Subgroup.mem_zpowers y))
  refine ⟨(Ψ.symm g)⁻¹, k', Ψ.injective ?_⟩
  simp only [map_mul, map_inv, map_zpow, Ψ.apply_symm_apply, h, conj_zpow, hk']
  group

private lemma map_conj_mul_zpow_neg {K L : Type*} [Group K] [Group L] (p : K →* L) {a b g : K}
    {k : ℤ} (h : p a = p g * p b ^ k * (p g)⁻¹) : p (g⁻¹ * a * g * b ^ (-k)) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_zpow, h]
  group

/-- Base cone conjugacy, together with the fibre data, gives the crossed cone match. -/
private lemma crossed_match_of_base (S₁ S₂ : SeifertSymbol)
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (horders : ∀ i : Fin S₁.cones.length, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p)
    (Φ : completion (GrpCat.of (SeifertGroup S₁)) ≅ completion (GrpCat.of (SeifertGroup S₂)))
    (hΦ : ∀ x, x ∈ seifertCompletedFibre S₁ ↔ (profHom Φ.hom) x ∈ seifertCompletedFibre S₂)
    (hori : ∀ x, seifertProfOriChar S₂ ((profHom Φ.hom) x) = seifertProfOriChar S₁ x)
    (heH : ∃ (eH : seifertCompletedFibre S₂ ≃* completion (GrpCat.of (Multiplicative ℤ))),
      Continuous eH ∧
      Continuous eH.symm ∧
      eH ⟨(eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of .h),
          Subgroup.le_topologicalClosure _
            ⟨PresentedGroup.of .h, Subgroup.mem_zpowers _, rfl⟩⟩ =
        (eta (GrpCat.of (Multiplicative ℤ))).hom (Multiplicative.ofAdd (1 : ℤ)))
    (ΦB : completion (GrpCat.of (SeifertBaseGroup S₁)) ≅
      completion (GrpCat.of (SeifertBaseGroup S₂)))
    (hΦB : ∀ x, profHom ΦB.hom (profHom (hatMap (seifertBaseProj S₁)) x) =
      profHom (hatMap (seifertBaseProj S₂)) (profHom Φ.hom x))
    (hcone : ∀ i : Fin S₁.cones.length,
      ∃ (g : completion (GrpCat.of (SeifertBaseGroup S₂))) (k : ℤ),
        profHom ΦB.hom (etaHom (SeifertBaseGroup S₁) (seifertBaseConeGen S₁ i)) =
          g * (etaHom (SeifertBaseGroup S₂) (seifertBaseConeGen S₂ (σ i))) ^ k * g⁻¹) :
    HasCrossedCompletionConeMatch S₁ S₂ σ Φ := by
  obtain ⟨eH, heH₁, heH₂, heH₃⟩ := heH
  refine ⟨hori, crossed_completion_cone_match_of_base_conj S₁ S₂ σ horders Φ
    (seifertProfOriChar S₂) (completedFibre_conj S₂) eH heH₁ heH₂ heH₃ (fun x => (hΦ x).mp)
    (fun y hy => ?_) fun i => ?_⟩
  · have hy' : profHom Φ.hom (profHom Φ.inv y) = y := profHom_hom_inv Φ y
    exact ⟨profHom Φ.inv y, (hΦ _).mpr (by rwa [hy']), hy'⟩
  · obtain ⟨gB, k, hk⟩ := hcone i
    obtain ⟨g, rfl⟩ := hatProj_surjective S₂ gB
    refine ⟨g, k, (mem_hatProj_ker S₂ _).mp (map_conj_mul_zpow_neg _ ?_)⟩
    have ha₁ : profHom (hatMap (seifertBaseProj S₁))
        (etaHom (SeifertGroup S₁) (PresentedGroup.of (.a i))) =
          etaHom (SeifertBaseGroup S₁) (seifertBaseConeGen S₁ i) := hatMap_eta _ _
    have ha₂ : profHom (hatMap (seifertBaseProj S₂))
        (etaHom (SeifertGroup S₂) (PresentedGroup.of (.a (σ i)))) =
          etaHom (SeifertBaseGroup S₂) (seifertBaseConeGen S₂ (σ i)) := hatMap_eta _ _
    rw [← ha₁, ← ha₂, hΦB] at hk
    exact hk

/-- **Unified Completed-Fibre Comparison for `χ ≤ 0`, Subsection 4.3:**
Let `S₁, S₂` be Seifert symbols with `χ(S₁) ≤ 0`, `χ(S₂) ≤ 0`, infinite-order fibres `h₁, h₂`,
orbifold base facts (`OrbifoldBaseFactsInput`), and the three finite-subgroup clauses for both
orientation-preserving base subgroups `P₁, P₂` (from `[BCR 5.1]` when `χ < 0` or `Helper20_Section4P2AndP5`
when `χ = 0`).
If `Φ : completion (SeifertGroup S₁) ≅ completion (SeifertGroup S₂)` preserves the completed
fibre (`x ∈ seifertCompletedFibre S₁ ↔ Φ x ∈ seifertCompletedFibre S₂`), then:
1. `S₁.base = S₂.base`,
2. `S₁.eulerNumber ≠ 0 → S₁.DiscreteEquiv S₂`,
3. `S₁.eulerNumber = 0 → S₁.CommonUnitRelated S₂`. -/
theorem seifert_compare_of_completed_fibre_iso
    (hOrb : OrbifoldBaseFactsInput)
    (S₁ S₂ : SeifertSymbol)
    (hχ₁ : S₁.orbifoldEulerChar ≤ 0) (hχ₂ : S₂.orbifoldEulerChar ≤ 0)
    (hEuc : S₁.orbifoldEulerChar = 0 ∨ S₂.orbifoldEulerChar = 0 → EuclideanLatticeInput)
    (hh₁ : ∀ k : ℤ, (seifertFibreGen S₁) ^ k = 1 → k = 0)
    (hh₂ : ∀ k : ℤ, (seifertFibreGen S₂) ^ k = 1 → k = 0)
    (hbcr₁ : let P₁ := (orbifoldOrientationChar S₁.base (S₁.cones.map (·.p))).ker
      let j₁ : P₁ →* completion (GrpCat.of P₁) := (eta (GrpCat.of P₁)).hom
      (∀ C : Subgroup (completion (GrpCat.of P₁)), Finite C →
        ∃ u : completion (GrpCat.of P₁), ∀ c ∈ C, ∃ b : P₁, u * c * u⁻¹ = j₁ b) ∧
      (∀ C : Subgroup P₁, Maximal (fun D : Subgroup P₁ => Finite D) C →
        Maximal (fun D : Subgroup (completion (GrpCat.of P₁)) => Finite D) (C.map j₁)) ∧
      (∀ C₁ C₂ : Subgroup P₁,
        Maximal (fun D : Subgroup P₁ => Finite D) C₁ →
        Maximal (fun D : Subgroup P₁ => Finite D) C₂ →
        (∃ u : completion (GrpCat.of P₁),
          (C₁.map j₁).map (MulAut.conj u).toMonoidHom = C₂.map j₁) →
        ∃ b : P₁, C₁.map (MulAut.conj b).toMonoidHom = C₂))
    (hbcr₂ : let P₂ := (orbifoldOrientationChar S₂.base (S₂.cones.map (·.p))).ker
      let j₂ : P₂ →* completion (GrpCat.of P₂) := (eta (GrpCat.of P₂)).hom
      (∀ C : Subgroup (completion (GrpCat.of P₂)), Finite C →
        ∃ u : completion (GrpCat.of P₂), ∀ c ∈ C, ∃ b : P₂, u * c * u⁻¹ = j₂ b) ∧
      (∀ C : Subgroup P₂, Maximal (fun D : Subgroup P₂ => Finite D) C →
        Maximal (fun D : Subgroup (completion (GrpCat.of P₂)) => Finite D) (C.map j₂)) ∧
      (∀ C₁ C₂ : Subgroup P₂,
        Maximal (fun D : Subgroup P₂ => Finite D) C₁ →
        Maximal (fun D : Subgroup P₂ => Finite D) C₂ →
        (∃ u : completion (GrpCat.of P₂),
          (C₁.map j₂).map (MulAut.conj u).toMonoidHom = C₂.map j₂) →
        ∃ b : P₂, C₁.map (MulAut.conj b).toMonoidHom = C₂))
    (Φ : completion (GrpCat.of (SeifertGroup S₁)) ≅ completion (GrpCat.of (SeifertGroup S₂)))
    (hΦ : ∀ x, x ∈ seifertCompletedFibre S₁ ↔ (profHom Φ.hom) x ∈ seifertCompletedFibre S₂) :
    S₁.base = S₂.base ∧
    (S₁.eulerNumber ≠ 0 → S₁.DiscreteEquiv S₂) ∧
    (S₁.eulerNumber = 0 → S₁.CommonUnitRelated S₂) := by
  obtain ⟨hRF₁, hord₁, ⟨U₁, _, g₁, hg₁, -, hU₁⟩, hcones₁⟩ :=
    hOrb S₁.base (S₁.cones.map (·.p)) (cone_orders_gt_one S₁)
      ((orbChi_seifertSymbol S₁).trans_le hχ₁)
  obtain ⟨hmax₁, hexh₁, hdisj₁⟩ := (lt_or_eq_of_le hχ₁).elim
    (fun hlt => hcones₁ ((orbChi_seifertSymbol S₁).trans_lt hlt))
    (fun heq => euclidean_cone_clauses (hEuc (Or.inl heq)) S₁.base (S₁.cones.map (·.p))
      (cone_orders_gt_one S₁) ((orbChi_seifertSymbol S₁).trans heq) hord₁)
  obtain ⟨hRF₂, hord₂, ⟨U₂, _, g₂, hg₂, -, hU₂⟩, hcones₂⟩ :=
    hOrb S₂.base (S₂.cones.map (·.p)) (cone_orders_gt_one S₂)
      ((orbChi_seifertSymbol S₂).trans_le hχ₂)
  obtain ⟨hmax₂, hexh₂, hdisj₂⟩ := (lt_or_eq_of_le hχ₂).elim
    (fun hlt => hcones₂ ((orbChi_seifertSymbol S₂).trans_lt hlt))
    (fun heq => euclidean_cone_clauses (hEuc (Or.inr heq)) S₂.base (S₂.cones.map (·.p))
      (cone_orders_gt_one S₂) ((orbChi_seifertSymbol S₂).trans heq) hord₂)
  -- `Φ` respects the orientation characters and descends to the base completions.
  have hori := profOriChar_comp_iso S₁ S₂
    (seifertGroup_isResiduallyFinite_of_base_rf S₁ hRF₁ U₁ g₁ hg₁ hU₁ hh₁) hh₁ Φ hΦ
  obtain ⟨ΦB, hΦB⟩ := exists_descended_iso (hatMap (seifertBaseProj S₁))
    (hatMap (seifertBaseProj S₂)) (hatProj_surjective S₁) (hatProj_surjective S₂) Φ fun x => by
      rw [mem_hatProj_ker, mem_hatProj_ker, hΦ]
  have horiB : ∀ y, baseProfOriChar S₂ (profHom ΦB.hom y) = baseProfOriChar S₁ y := by
    intro y
    obtain ⟨x, rfl⟩ := hatProj_surjective S₁ y
    rw [hΦB, baseProfOriChar_hatProj, baseProfOriChar_hatProj, hori]
  have hbase := base_eq_of_completion_iso S₁ S₂ ΦB horiB
  -- Exact cone orders, indexed by the cones of the symbols.
  have hordS₁ : ∀ i, orderOf (seifertBaseConeGen S₁ i) = (S₁.cones.get i).p := fun i =>
    (hord₁ (i.cast (List.length_map _).symm)).trans (by simp)
  have hordS₂ : ∀ j, orderOf (seifertBaseConeGen S₂ j) = (S₂.cones.get j).p := fun j =>
    (hord₂ (j.cast (List.length_map _).symm)).trans (by simp)
  have hspec₁ := orbifoldProfOriChar_spec S₁.base (S₁.cones.map (·.p))
  have hspec₂ := orbifoldProfOriChar_spec S₂.base (S₂.cones.map (·.p))
  obtain ⟨σ, horders, hcone⟩ := cone_bijection_of_bcr_on_orient_sub S₁ S₂ ΦB
    (baseProfOriChar S₁) (baseProfOriChar S₂) hspec₁.2 hspec₂.2 hspec₁.1 hspec₂.1 horiB
    hRF₁ hRF₂ hordS₁ hordS₂ (fun i => hmax₁ (i.cast (List.length_map _).symm))
    (fun j => hmax₂ (j.cast (List.length_map _).symm))
    (fun C hC hCmax => by
      obtain ⟨i, b, hb⟩ := hexh₁ C hC hCmax
      exact ⟨i.cast (List.length_map _), b, hb⟩)
    (fun C hC hCmax => by
      obtain ⟨j, b, hb⟩ := hexh₂ C hC hCmax
      exact ⟨j.cast (List.length_map _), b, hb⟩)
    (fun i₁ i₂ h => Fin.cast_injective _ (hdisj₁ _ _ h))
    (fun j₁ j₂ h => Fin.cast_injective _ (hdisj₂ _ _ h)) hbcr₁ hbcr₂
  -- The crossed matches in both directions.
  have hfwd := crossed_match_of_base S₁ S₂ σ horders Φ hΦ hori
    (exists_fibre_equiv S₂ U₂ g₂ hg₂ hU₂ hh₂) ΦB hΦB hcone
  have hbwd : HasCrossedCompletionConeMatch S₂ S₁ σ.symm Φ.symm := by
    have hinv : ∀ y, profHom Φ.hom (profHom Φ.symm.hom y) = y := profHom_hom_inv Φ
    refine crossed_match_of_base S₂ S₁ σ.symm
      (fun j => by rw [← horders (σ.symm j), σ.apply_symm_apply]) Φ.symm
      (fun y => by rw [hΦ, hinv]) (fun y => by rw [← hori, hinv])
      (exists_fibre_equiv S₁ U₁ g₁ hg₁ hU₁ hh₁) ΦB.symm (fun y => ?_) fun j => ?_
    · refine (profIsoMulEquiv ΦB).injective ?_
      exact (profHom_hom_inv ΦB _).trans ((congrArg _ (hinv y).symm).trans (hΦB _).symm)
    · obtain ⟨g, k, hk⟩ := hcone (σ.symm j)
      rw [σ.apply_symm_apply] at hk
      have hη₁ := etaHom_injective_of_residuallyFinite hRF₁
      have hη₂ := etaHom_injective_of_residuallyFinite hRF₂
      have ho₁ := (orderOf_injective _ hη₁ (seifertBaseConeGen S₁ (σ.symm j))).trans
        (hordS₁ (σ.symm j))
      have ho₂ := (orderOf_injective _ hη₂ (seifertBaseConeGen S₂ j)).trans (hordS₂ j)
      refine symm_conj_zpow (profIsoMulEquiv ΦB) ?_ ?_ hk
      · rw [ho₂]
        exact Nat.zero_lt_one.trans (S₂.cones.get j).hp
      · rw [ho₁, ho₂, ← horders (σ.symm j), σ.apply_symm_apply]
  exact ⟨hbase, seifert_compare_via_crossed_hom S₁ S₂ hbase σ horders Φ hfwd hbwd⟩

end BridsonSeifertProfinite.Proofs
