-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
import BridsonSeifertProfinite.Proofs.Section2Core
import BridsonSeifertProfinite.Proofs.Section2Deep
import BridsonSeifertProfinite.Proofs.Section2Matrix
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Lemma 2.2: Pro-2 Detection -/

theorem lem_pro_two_detection (M : ProTwoModel) : M.ProTwoInj := by
  by_contra hnot
  obtain ⟨k, hk, r₀, hr₀, Ycount, factoringCount, nontrivialCCount, trivialCount, detectCount,
    C_err, hC_err, hsplit, hnt, hfac, hdisj, seq, hseq_inf, htriv, hdet⟩ :=
    M.hpro_two_contradiction hnot
  set n : ℕ := 2 ^ k
  set m : ℕ := n ^ 2 - 1
  have hn : 2 ≤ n := by
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa [n] using h1
  let SLnCard : ℕ → ℝ := fun a =>
    (Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_fin : ∀ a : ℕ, Finite (GaloisField 2 (a + 1)) := fun a =>
    Nat.finite_of_card_ne_zero (by rw [GaloisField.card 2 (a + 1) (Nat.succ_ne_zero a)]; positivity)
  let _ : ∀ a : ℕ, Fintype (GaloisField 2 (a + 1)) := fun a => Fintype.ofFinite _
  have hSL_pos : ∀ a : ℕ, 0 < SLnCard a := by
    intro a
    dsimp only [SLnCard]
    have : Nonempty (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) := ⟨1⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hSL_asymp : Tendsto (fun a : ℕ => SLnCard a / ((2 : ℝ) ^ (a + 1)) ^ m) atTop (nhds 1) := by
    have hK_card : ∀ a : ℕ, Fintype.card (GaloisField 2 (a + 1)) = 2 ^ (a + 1) := by
      intro a
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 (a + 1) (Nat.succ_ne_zero a)
    have hK_inf : Tendsto (fun a : ℕ => (Fintype.card (GaloisField 2 (a + 1)) : ℝ)) atTop atTop := by
      have hpow : Tendsto (fun a : ℕ => ((2 : ℝ) ^ (a + 1))) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 1)
      refine hpow.congr fun a => ?_
      rw [hK_card a]
      push_cast
      rfl
    have hraw := card_sl_div_pow_tendsto_one n hn (fun a => GaloisField 2 (a + 1)) hK_inf
    refine hraw.congr fun a => ?_
    dsimp only [SLnCard]
    let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, hK_card a]
    push_cast
    rfl
  -- Shift sequences by 1 (`a ↦ a + 1`) to invoke `pro_two_top_count_asymptotic` at `a ≥ 1`.
  let SLnCard' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => SLnCard a
  let Ycount' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => Ycount a
  let fac' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => factoringCount a
  let nt' : ℕ → ℝ := fun a => match a with | 0 => 0 | a + 1 => nontrivialCCount a
  have hSL_pos' : ∀ a, 0 < SLnCard' a := fun a => by cases a with | zero => norm_num | succ a => exact hSL_pos a
  have hSL_asymp' : Tendsto (fun a : ℕ => SLnCard' a / ((2 : ℝ) ^ a) ^ m) atTop (nhds 1) :=
    (tendsto_add_atTop_iff_nat 1).mp hSL_asymp
  have hsplit' : ∀ a, Ycount' a = fac' a + nt' a := fun a => by
    cases a with | zero => norm_num | succ a => exact hsplit a
  have hnt' : ∀ a, 0 ≤ nt' a ∧ nt' a ≤ C_err * ((2 : ℝ) ^ a) ^ (M.d * m + (n ^ 2 - 2) * r₀) := by
    intro a
    cases a with
    | zero => exact ⟨le_refl 0, by positivity⟩
    | succ a =>
      have hsub : m - 1 = n ^ 2 - 2 := by
        have : 4 ≤ n ^ 2 := by nlinarith
        omega
      simpa only [nt', hsub] using hnt a
  have hfac' : (M.δ = 0 ∧ ∀ a, fac' a = (SLnCard' a) ^ r₀) ∨
      (M.δ = 1 ∧ ∃ surfErr : ℕ → ℝ,
        (∀ a, fac' a = (SLnCard' a) ^ (r₀ - 1) * (1 + surfErr a)) ∧
        (∀ a, 1 ≤ a → |surfErr a| ≤ SLnCard' a / (((2 : ℝ) ^ a - 1) ^ (r₀ - 2)))) := by
    rcases hfac with ⟨hδ0, hf0⟩ | ⟨hδ1, surfErr, hf1, herr1⟩
    · left
      refine ⟨hδ0, fun a => ?_⟩
      cases a with | zero => simp [fac', SLnCard'] | succ a => exact hf0 a
    · right
      refine ⟨hδ1, fun a => match a with | 0 => 0 | a + 1 => surfErr a, ?_, ?_⟩
      · intro a
        cases a with | zero => simp [fac', SLnCard'] | succ a => exact hf1 a
      · intro a ha
        cases a with
        | zero => omega
        | succ a => exact herr1 a
  have hasymp' := (pro_two_top_count_asymptotic n M.d r₀ M.δ hn M.hδ_le hr₀
    Ycount' fac' nt' SLnCard' C_err hC_err hsplit' hnt' hSL_pos' hSL_asymp' hfac').2
  have hasymp : Tendsto (fun a : ℕ => Ycount a / ((2 : ℝ) ^ (a + 1)) ^ ((r₀ - M.δ) * m))
      atTop (nhds 1) := (tendsto_add_atTop_iff_nat 1).mpr hasymp'
  have hasymp_seq :
      Tendsto (fun j : ℕ => Ycount (seq j) / ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - M.δ) * m))
        atTop (nhds 1) := hasymp.comp hseq_inf
  have hlt : ∀ᶠ j in atTop,
      Ycount (seq j) / ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - M.δ) * m) < (5 / 4 : ℝ) :=
    hasymp_seq.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 5 / 4))
  obtain ⟨j, hj_lt, hj_triv, hj_det⟩ := (hlt.and (htriv.and hdet)).exists
  have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - M.δ) * m) := by positivity
  have hsum_le :
      trivialCount (seq j) / ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - M.δ) * m) +
      detectCount (seq j) / ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - M.δ) * m) ≤
      Ycount (seq j) / ((2 : ℝ) ^ (seq j + 1)) ^ ((r₀ - M.δ) * m) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hdisj (seq j)) (le_of_lt hden_pos)
  linarith

/-! ### Lemma 2.3: Comparing Two Towers of Covers -/

theorem lem_compare_towers (TC : TowerComparisonModel) :
    (∀ T : TC.Tower, ∃ L : ℝ,
      Tendsto (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : TC.Tower, TC.towerIntersection T₁ = TC.towerIntersection T₂ →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (TC.towerB1Q T₁ i : ℝ) / (TC.towerIndex T₁ i : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (TC.towerB1Q T₂ i : ℝ) / (TC.towerIndex T₂ i : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) := by
  have htower : ∀ T : TC.Tower,
      ∃ (E1 E2 : EigenvalueSequence) (ν₁ ν₂ : ℝ),
        (∀ k, Tendsto (fun i => E1.moment i k) atTop
          (nhds (groupRingIntersectionMoment TC.M1 (TC.towerIntersection T) k))) ∧
        (∀ k, Tendsto (fun i => E2.moment i k) atTop
          (nhds (groupRingIntersectionMoment TC.M2 (TC.towerIntersection T) k))) ∧
        Tendsto E1.normalizedNullity atTop (nhds ν₁) ∧
        Tendsto E2.normalizedNullity atTop (nhds ν₂) ∧
        Tendsto (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) atTop
          (nhds ((TC.d1 : ℝ) - ((TC.s1 : ℝ) - ν₁) - ((TC.s2 : ℝ) - ν₂))) := by
    intro T
    obtain ⟨E1, hE1s, hE1N, hE1rk, _, hE1m⟩ :=
      cellular_matrix_eigenvalue_sequence_and_moments TC.M1 (TC.J_seq T) (TC.hdesc T)
    obtain ⟨E2, hE2s, hE2N, hE2rk, _, hE2m⟩ :=
      cellular_matrix_eigenvalue_sequence_and_moments TC.M2 (TC.J_seq T) (TC.hdesc T)
    obtain ⟨ν₁, hν₁⟩ := (luck_eigenvalue_cutoff_limit E1
      (groupRingIntersectionMoment TC.M1 (TC.towerIntersection T)) hE1m).2.1
    obtain ⟨ν₂, hν₂⟩ := (luck_eigenvalue_cutoff_limit E2
      (groupRingIntersectionMoment TC.M2 (TC.towerIntersection T)) hE2m).2.1
    refine ⟨E1, E2, ν₁, ν₂, hE1m, hE2m, hν₁, hν₂, ?_⟩
    have hfun : (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) =
        (fun i => (TC.d1 : ℝ) - ((TC.s1 : ℝ) - E1.normalizedNullity i) -
          ((TC.s2 : ℝ) - E2.normalizedNullity i)) := by
      funext i
      have hidx_pos : (0 : ℝ) < (TC.towerIndex T i : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      have hcell := TC.hb1Q_cellular T i
      rw [hcell, sub_div, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hidx_pos),
        ← hE1rk i, ← hE2rk i]
    rw [hfun]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.sub hν₁)).sub (tendsto_const_nhds.sub hν₂)
  refine ⟨fun T => ?_, fun T₁ T₂ hinter L₁ L₂ hL₁ hL₂ => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hT⟩ := htower T
    exact ⟨_, hT⟩
  · obtain ⟨E1, E2, ν₁, ν₂, hE1m, hE2m, hν₁, hν₂, hT₁⟩ := htower T₁
    obtain ⟨E1', E2', ν₁', ν₂', hE1'm, hE2'm, hν₁', hν₂', hT₂⟩ := htower T₂
    have h1eq := tendsto_nhds_unique hL₁ hT₁
    have h2eq := tendsto_nhds_unique hL₂ hT₂
    rw [← hinter] at hE1'm hE2'm
    have hν₁_eq : ν₁ = ν₁' :=
      (luck_eigenvalue_cutoff_limit E1
        (groupRingIntersectionMoment TC.M1 (TC.towerIntersection T₁)) hE1m).2.2
        E1' hE1'm ν₁ ν₁' hν₁ hν₁'
    have hν₂_eq : ν₂ = ν₂' :=
      (luck_eigenvalue_cutoff_limit E2
        (groupRingIntersectionMoment TC.M2 (TC.towerIntersection T₁)) hE2m).2.2
        E2' hE2'm ν₂ ν₂' hν₂ hν₂'
    rw [h1eq, h2eq, hν₁_eq, hν₂_eq]

/-! ### Theorem 2.1: Kernel Density (Direct `ProfiniteGrp` Proof) -/

private lemma naturalMap_factor {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) :
    ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom K.discreteHom.rangeRestrict) ≫
      K.naturalMap = K.f := by
  apply lift_unique (G := GrpCat.of G)
  apply GrpCat.hom_ext
  ext g
  change K.naturalMap
      ((ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom K.discreteHom.rangeRestrict))
        (etaFn (GrpCat.of G) g)) = K.f (etaFn (GrpCat.of G) g)
  have h1 : (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom K.discreteHom.rangeRestrict))
      (etaFn (GrpCat.of G) g) =
      etaFn (GrpCat.of K.discreteImage) (K.discreteHom.rangeRestrict g) :=
    ConcreteCategory.congr_hom
      (lift_eta (G := GrpCat.of G)
        (P := completion (GrpCat.of K.discreteImage))
        (GrpCat.ofHom K.discreteHom.rangeRestrict ≫ eta (GrpCat.of K.discreteImage))) g
  rw [h1]
  have h2 := ConcreteCategory.congr_hom
    (lift_eta (G := GrpCat.of K.discreteImage) (P := P)
      (GrpCat.ofHom K.discreteImage.subtype)) (K.discreteHom.rangeRestrict g)
  exact h2

private lemma naturalMap_surjective {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) :
    Function.Surjective (profHom K.naturalMap) := by
  have hdense_im : Dense (Set.range (profHom K.naturalMap)) := by
    have hdense_G : DenseRange (etaFn (GrpCat.of G)) := denseRange (GrpCat.of G)
    have hdense_P : Dense (Set.range (fun g : G => K.f (etaFn (GrpCat.of G) g))) :=
      K.hf_surj.denseRange.comp hdense_G K.f.hom.continuous
    refine hdense_P.mono ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨etaFn (GrpCat.of K.discreteImage) (K.discreteHom.rangeRestrict g), ?_⟩
    exact ConcreteCategory.congr_hom
      (lift_eta (G := GrpCat.of K.discreteImage) (P := P)
        (GrpCat.ofHom K.discreteImage.subtype)) (K.discreteHom.rangeRestrict g)
  have hclosed_im : IsClosed (Set.range (profHom K.naturalMap)) :=
    (isCompact_range K.naturalMap.hom.continuous).isClosed
  rw [← Set.range_eq_univ, ← hclosed_im.closure_eq, hdense_im.closure_eq]

private lemma isIso_of_ker_eq_bot {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) (hker : (profHom K.naturalMap).ker = ⊥) :
    CategoryTheory.IsIso K.naturalMap := by
  have hinj : Function.Injective (profHom K.naturalMap) :=
    (MonoidHom.ker_eq_bot_iff _).mp hker
  have hbij : Function.Bijective (profHom K.naturalMap) := ⟨hinj, naturalMap_surjective K⟩
  let eMul := MulEquiv.ofBijective (profHom K.naturalMap) hbij
  let eTop := Continuous.homeoOfEquivCompactToT2 (f := eMul.toEquiv) K.naturalMap.hom.continuous
  let inv : P ⟶ completion (GrpCat.of K.discreteImage) :=
    ProfiniteGrp.ofHom ⟨eMul.symm.toMonoidHom, eTop.continuous_symm⟩
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x; exact eMul.symm_apply_apply x
  · ext y; exact eMul.apply_symm_apply y

private lemma profHom_comp {A B C : ProfiniteGrp.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    profHom (f ≫ g) = (profHom g).comp (profHom f) := by
  simp [profHom]

set_option backward.isDefEq.respectTransparency false in
private lemma kernel_dense_of_ker_eq_bot {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) (hker : (profHom K.naturalMap).ker = ⊥) :
    closure (etaFn (GrpCat.of G) '' (K.discreteHom.ker : Set G)) =
      ((profHom K.f).ker : Set _) := by
  have hinj : Function.Injective (profHom K.naturalMap) :=
    (MonoidHom.ker_eq_bot_iff _).mp hker
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact hg
    · exact isClosed_singleton.preimage K.f.hom.continuous
  · rintro ⟨spc, hspc⟩ hx
    have hfac := naturalMap_factor K
    set q : G →* K.discreteImage := K.discreteHom.rangeRestrict
    set qhat := ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom q)
    let x : completion (GrpCat.of G) := ⟨spc, hspc⟩
    have hqx : profHom qhat x = 1 := by
      apply hinj
      have h1 : profHom K.naturalMap (profHom qhat x) = profHom K.f x := by
        have hcomp := congrArg (fun m : completion (GrpCat.of G) →* P => m x)
          ((profHom_comp qhat K.naturalMap).symm.trans (congrArg profHom hfac))
        exact hcomp
      rw [h1, MonoidHom.mem_ker.mp hx, map_one]
    rw [mem_closure_iff]
    rintro U ⟨V, hVO, hVU⟩ hxU
    rw [← hVU, Set.mem_preimage] at hxU
    rcases (isOpen_pi_iff.mp hVO) _ hxU with ⟨J, fJ, hJ1, hJ2⟩
    let M : Subgroup G := ⨅ j : J, j.1.toSubgroup
    have hM_norm : M.Normal := Subgroup.normal_iInf_normal fun j => inferInstance
    have hM_fin : M.FiniteIndex := Subgroup.finiteIndex_iInf fun j => inferInstance
    let mFin : FiniteIndexNormalSubgroup G := { toSubgroup := M }
    -- Form the finite discrete quotient `Q = G ⧸ (ker q ⊔ M)`.
    let KM : Subgroup G := K.discreteHom.ker ⊔ M
    have hKM_norm : KM.Normal := Subgroup.sup_normal K.discreteHom.ker M
    have hKM_fin : KM.FiniteIndex := Subgroup.finiteIndex_of_le (le_sup_right : M ≤ KM)
    let Q := G ⧸ KM
    have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
    let ψ : G →* Q := QuotientGroup.mk' KM
    have hψ_ker : q.ker ≤ ψ.ker := by
      intro g hg
      have hg' : g ∈ K.discreteHom.ker := by
        simpa [q, MonoidHom.mem_ker, Subtype.ext_iff] using hg
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff g).mpr ((le_sup_left : K.discreteHom.ker ≤ KM) hg')
    -- Factor `ψ` through `q : G ↠ K.discreteImage`.
    let ψA : K.discreteImage →* Q :=
      { toFun := fun a => ψ (Classical.choose a.2)
        map_one' := by
          have hg := Classical.choose_spec (1 : K.discreteImage).2
          have hmem : Classical.choose (1 : K.discreteImage).2 ∈ q.ker := by
            simp [q, MonoidHom.mem_ker, hg]
          exact hψ_ker hmem
        map_mul' := fun a b => by
          have ha := Classical.choose_spec a.2
          have hb := Classical.choose_spec b.2
          have hab := Classical.choose_spec (a * b).2
          have hdiff : (Classical.choose (a * b).2)⁻¹ * (Classical.choose a.2 * Classical.choose b.2) ∈ q.ker := by
            simp only [q, MonoidHom.mem_ker, map_mul, map_inv, Subtype.ext_iff]
            change (K.discreteHom (Classical.choose (a * b).2))⁻¹ *
              (K.discreteHom (Classical.choose a.2) * K.discreteHom (Classical.choose b.2)) = 1
            rw [ha, hb, hab, Subgroup.coe_mul]; group
          have h1 : ψ ((Classical.choose (a * b).2)⁻¹ * (Classical.choose a.2 * Classical.choose b.2)) = 1 :=
            hψ_ker hdiff
          rw [map_mul, map_inv, map_mul] at h1
          exact inv_mul_eq_one.mp h1 }
    have hψA_comp : ψA.comp q = ψ := by
      ext g
      have hg := Classical.choose_spec (q g).2
      have hdiff : (Classical.choose (q g).2)⁻¹ * g ∈ q.ker := by
        simp only [q, MonoidHom.mem_ker, map_mul, map_inv, Subtype.ext_iff]
        change (K.discreteHom (Classical.choose (q g).2))⁻¹ * K.discreteHom g = 1
        rw [hg]; change (K.discreteHom g)⁻¹ * K.discreteHom g = 1; group
      have h1 : ψ ((Classical.choose (q g).2)⁻¹ * g) = 1 := hψ_ker hdiff
      rw [map_mul, map_inv] at h1
      exact inv_mul_eq_one.mp h1
    -- Factor `ψ` through `G ⧸ M`.
    let πM : (G ⧸ M) →* Q := QuotientGroup.lift M ψ
      (fun g hg => (QuotientGroup.eq_one_iff g).mpr ((le_sup_right : M ≤ KM) hg))
    let P_Q : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
    let ψhat : completion (GrpCat.of G) ⟶ P_Q := lift (GrpCat.ofHom ψ)
    let ψAhat : completion (GrpCat.of K.discreteImage) ⟶ P_Q := lift (GrpCat.ofHom ψA)
    have hqψ : qhat ≫ ψAhat = ψhat := by
      apply lift_unique (G := GrpCat.of G)
      apply GrpCat.hom_ext
      ext g
      have h1 : qhat (etaFn (GrpCat.of G) g) = etaFn (GrpCat.of K.discreteImage) (q g) :=
        ConcreteCategory.congr_hom
          (lift_eta (G := GrpCat.of G) (P := completion (GrpCat.of K.discreteImage))
            (GrpCat.ofHom q ≫ eta (GrpCat.of K.discreteImage))) g
      have h2 : profHom ψAhat (etaFn (GrpCat.of K.discreteImage) (q g)) = ψA (q g) :=
        ConcreteCategory.congr_hom
          (lift_eta (G := GrpCat.of K.discreteImage) (P := P_Q) (GrpCat.ofHom ψA)) (q g)
      have h3 : profHom ψhat (etaFn (GrpCat.of G) g) = ψ g :=
        ConcreteCategory.congr_hom
          (lift_eta (G := GrpCat.of G) (P := P_Q) (GrpCat.ofHom ψ)) g
      change profHom ψAhat (qhat (etaFn (GrpCat.of G) g)) = profHom ψhat (etaFn (GrpCat.of G) g)
      rw [h1, h2, h3]
      exact congrArg (fun m : G →* Q => m g) hψA_comp
    have hπM : (ProfiniteGrp.limitCone (diagram (GrpCat.of G))).π.app mFin ≫
        ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom πM) = ψhat := by
      apply lift_unique (G := GrpCat.of G)
      apply GrpCat.hom_ext
      ext g
      have h3 : profHom ψhat (etaFn (GrpCat.of G) g) = ψ g :=
        ConcreteCategory.congr_hom
          (lift_eta (G := GrpCat.of G) (P := P_Q) (GrpCat.ofHom ψ)) g
      change πM (QuotientGroup.mk g) = profHom ψhat (etaFn (GrpCat.of G) g)
      rw [h3]; rfl
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (x.val mFin)
    have hψg₀ : ψ g₀ = 1 := by
      have hstep1 : (πM (x.val mFin) : Q) = profHom ψhat x :=
        ConcreteCategory.congr_hom hπM x
      have hstep2 : profHom ψhat x = profHom ψAhat (profHom qhat x) :=
        (ConcreteCategory.congr_hom hqψ x).symm
      calc ψ g₀ = πM (QuotientGroup.mk g₀) := rfl
        _ = πM (x.val mFin) := by rw [hg₀]
        _ = profHom ψhat x := hstep1
        _ = profHom ψAhat (profHom qhat x) := hstep2
        _ = profHom ψAhat 1 := by rw [hqx]
        _ = 1 := map_one (profHom ψAhat)
    have hg₀_mem : g₀ ∈ (↑(K.discreteHom.ker ⊔ M) : Set G) := (QuotientGroup.eq_one_iff g₀).mp hψg₀
    rw [Subgroup.mul_normal K.discreteHom.ker M, Set.mem_mul] at hg₀_mem
    obtain ⟨k, hk, m, hm, rfl⟩ := hg₀_mem
    refine ⟨etaFn (GrpCat.of G) k, ?_, k, hk, rfl⟩
    rw [← hVU, Set.mem_preimage]
    apply hJ2
    intro j hj
    have hle : M ≤ j.toSubgroup := iInf_le (fun t : J => t.1.toSubgroup) ⟨j, hj⟩
    have hm_j : m ∈ j.toSubgroup := hle hm
    have hx_j : QuotientGroup.mk (k * m) = x.val j := by
      have hcompat := x.property (show mFin ≤ j from hle).hom
      change QuotientGroup.map M j.toSubgroup (MonoidHom.id G) hle (x.val mFin) = x.val j at hcompat
      rw [← hg₀] at hcompat
      exact hcompat
    have hkm_j : (QuotientGroup.mk k : G ⧸ j.toSubgroup) = QuotientGroup.mk (k * m) := by
      rw [QuotientGroup.eq]
      have : k⁻¹ * (k * m) = m := by group
      rw [this]; exact hm_j
    change (QuotientGroup.mk k : G ⧸ j.toSubgroup) ∈ _
    rw [hkm_j, hx_j]
    exact (hJ1 j hj).2

theorem thm_kernel_density {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) :
    (profHom K.naturalMap).ker = ⊥ ∧
    CategoryTheory.IsIso K.naturalMap ∧
    closure (etaFn (GrpCat.of G) '' (K.discreteHom.ker : Set G)) =
      ((profHom K.f).ker : Set _) := by
  have hC : (profHom K.naturalMap).ker = ⊥ := by
    by_contra hnot
    obtain ⟨e, dU, he, hcov⟩ := K.hcover_and_presentation hnot
    obtain ⟨k, M_P0, hk, htow⟩ := hcov (K.δ + dU + 2)
    have hpro2 : M_P0.ProTwoInj := lem_pro_two_detection M_P0
    obtain ⟨b1F2_B, TC, T_A, T_B, hb1_le, hinter, hs_inf, hidx_B, hlow, hupp⟩ := htow hpro2
    obtain ⟨L_A, hL_A⟩ := (lem_compare_towers TC).1 T_A
    obtain ⟨L_B, hL_B⟩ := (lem_compare_towers TC).1 T_B
    have hL_eq : L_A = L_B := (lem_compare_towers TC).2 T_A T_B hinter L_A L_B hL_A hL_B
    set r₀ : ℕ := 1 + K.δ + k * (K.r - 1 - K.δ)
    set c₀ : ℕ := k * (K.r - 1 - K.δ)
    have hc₀_ge : k ≤ c₀ := by
      have hr1 : 1 ≤ K.r - 1 - K.δ := by have := K.hr_pos; omega
      simpa [c₀] using Nat.mul_le_mul_left k hr1
    have hgap : (b1F2_B : ℝ) / (e : ℝ) < (c₀ : ℝ) := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
      rw [div_lt_iff₀ he_pos]
      have h1 : (b1F2_B : ℝ) ≤ (r₀ + dU : ℝ) := by exact_mod_cast hb1_le
      have h2 : (r₀ + dU : ℝ) = 1 + (K.δ : ℝ) + (dU : ℝ) + (c₀ : ℝ) := by
        simp only [r₀, c₀]; push_cast; ring
      have h3 : 1 + (K.δ : ℝ) + (dU : ℝ) < (c₀ : ℝ) := by
        have : 1 + K.δ + dU < c₀ := by omega
        exact_mod_cast this
      have he2 : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      have hc₀_nn : (0 : ℝ) ≤ (c₀ : ℝ) := by positivity
      nlinarith
    have hLA_ge : (c₀ : ℝ) ≤ L_A := by
      refine ge_of_tendsto hL_A (Eventually.of_forall fun i => ?_)
      have hsi_pos : (0 : ℝ) < (TC.towerIndex T_A i : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      rw [le_div_iff₀ hsi_pos]
      have hlow_i := hlow i
      have hδ_nn : (0 : ℝ) ≤ 1 + (K.δ : ℝ) := by positivity
      linarith
    have hLB_le : L_B ≤ (b1F2_B : ℝ) / (e : ℝ) := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
      refine le_of_tendsto hL_B (Eventually.of_forall fun i => ?_)
      have hsi_pos : (0 : ℝ) < (TC.towerIndex T_A i : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      have hB_idx : (TC.towerIndex T_B i : ℝ) = (e : ℝ) * (TC.towerIndex T_A i : ℝ) := by
        exact_mod_cast hidx_B i
      rw [hB_idx]
      have hden_pos : (0 : ℝ) < (e : ℝ) * (TC.towerIndex T_A i : ℝ) := mul_pos he_pos hsi_pos
      calc (TC.towerB1Q T_B i : ℝ) / ((e : ℝ) * (TC.towerIndex T_A i : ℝ))
          ≤ ((TC.towerIndex T_A i : ℝ) * (b1F2_B : ℝ)) /
              ((e : ℝ) * (TC.towerIndex T_A i : ℝ)) :=
            div_le_div_of_nonneg_right (hupp i) (le_of_lt hden_pos)
        _ = (b1F2_B : ℝ) / (e : ℝ) := by field_simp
    linarith
  exact ⟨hC, isIso_of_ker_eq_bot K hC, kernel_dense_of_ker_eq_bot K hC⟩

/-! ### Corollary 2.4: Fuchsian Quotient Recovery -/

theorem cor_fuchsian_recovery {G Gamma : Type} [Group G] [Group.FG G] [Group Gamma]
    (F : FuchsianRecoverySystem G Gamma) :
    ∃ (u : G →* Gamma)
      (α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma)),
      Function.Surjective u ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom = F.kd.f ∧
      closure (etaFn (GrpCat.of G) '' (u.ker : Set G)) =
        ((profHom F.kd.f).ker : Set _) := by
  have hkd := thm_kernel_density F.kd
  have hiso : CategoryTheory.IsIso F.kd.naturalMap := hkd.2.1
  obtain ⟨v⟩ := F.hrecognize_iso hiso
  let q : G →* F.kd.discreteImage := F.kd.discreteHom.rangeRestrict
  let u : G →* Gamma := v.toMonoidHom.comp q
  let vIso : GrpCat.of F.kd.discreteImage ≅ GrpCat.of Gamma :=
    { hom := GrpCat.ofHom v.toMonoidHom
      inv := GrpCat.ofHom v.symm.toMonoidHom
      hom_inv_id := by
        apply GrpCat.hom_ext
        ext x
        exact congrArg Subtype.val (v.symm_apply_apply x)
      inv_hom_id := by
        apply GrpCat.hom_ext
        ext y
        exact v.apply_symm_apply y }
  let α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma) :=
    (ProfiniteGrp.profiniteCompletion.mapIso vIso.symm).trans (@asIso _ _ _ _ F.kd.naturalMap hiso)
  have hu_surj : Function.Surjective u := v.surjective.comp F.kd.discreteHom.rangeRestrict_surjective
  have hcomp : ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom = F.kd.f := by
    apply lift_unique (G := GrpCat.of G)
    apply GrpCat.hom_ext
    ext g
    have h1 : (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) (etaFn (GrpCat.of G) g) =
        etaFn (GrpCat.of Gamma) (u g) :=
      ConcreteCategory.congr_hom
        (lift_eta (G := GrpCat.of G) (P := completion (GrpCat.of Gamma))
          (GrpCat.ofHom u ≫ eta (GrpCat.of Gamma))) g
    have h2 : (ProfiniteGrp.profiniteCompletion.map vIso.inv) (etaFn (GrpCat.of Gamma) (u g)) =
        etaFn (GrpCat.of F.kd.discreteImage) (q g) := by
      have h2' := ConcreteCategory.congr_hom
        (lift_eta (G := GrpCat.of Gamma) (P := completion (GrpCat.of F.kd.discreteImage))
          (vIso.inv ≫ eta (GrpCat.of F.kd.discreteImage))) (u g)
      change (ProfiniteGrp.profiniteCompletion.map vIso.inv) (etaFn (GrpCat.of Gamma) (u g)) =
        etaFn (GrpCat.of F.kd.discreteImage) (v.symm (v (q g))) at h2'
      simpa using h2'
    have h3 : F.kd.naturalMap (etaFn (GrpCat.of F.kd.discreteImage) (q g)) =
        F.kd.f (etaFn (GrpCat.of G) g) :=
      ConcreteCategory.congr_hom
        (lift_eta (G := GrpCat.of F.kd.discreteImage) (P := completion (GrpCat.of Gamma))
          (GrpCat.ofHom F.kd.discreteImage.subtype)) (q g)
    change F.kd.naturalMap
        ((ProfiniteGrp.profiniteCompletion.map vIso.inv)
          ((ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) (etaFn (GrpCat.of G) g))) =
      F.kd.f (etaFn (GrpCat.of G) g)
    rw [h1, h2, h3]
  have hker_eq : u.ker = F.kd.discreteHom.ker := by
    ext g
    simp [u, q, MonoidHom.mem_ker]
  refine ⟨u, α, hu_surj, hcomp, ?_⟩
  rw [hker_eq]
  exact hkd.2.2

end BridsonSeifertProfinite.Proofs
