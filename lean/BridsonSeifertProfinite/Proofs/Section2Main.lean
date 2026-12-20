-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
import BridsonSeifertProfinite.Proofs.Section2Core
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators
open Filter Topology

/-! ### Lemma 2.2: Pro-2 Detection -/

theorem lem_pro_two_detection (M : ProTwoModel) : M.ProTwoInj := by
  by_contra hnot
  obtain ⟨n, hn, r₀, hr₀, Ycount, factoringCount, nontrivialCCount, SLnCard, C_err,
    hC_err, hsplit, hnt, hSL_pos, hSL_asymp, hfac, hcontra⟩ := M.hpro_two_contradiction hnot
  have hasymp := (pro_two_top_count_asymptotic n M.d r₀ M.δ hn M.hδ_le hr₀
    Ycount factoringCount nontrivialCCount SLnCard C_err hC_err hsplit hnt hSL_pos
    hSL_asymp hfac).2
  exact hcontra hasymp

/-! ### Lemma 2.3: Comparing Two Towers of Covers -/

private lemma moment_zero_eq_s (E : EigenvalueSequence) (i : ℕ) :
    E.moment i 0 = (E.s : ℝ) := by
  unfold EigenvalueSequence.moment
  have hN_ne : (E.N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (E.hN i))
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_mul]
  field_simp

theorem lem_compare_towers (TC : TowerComparisonModel) :
    (∀ T : TC.Tower, ∃ L : ℝ,
      Tendsto (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : TC.Tower, TC.towerIntersection T₁ = TC.towerIntersection T₂ →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (TC.towerB1Q T₁ i : ℝ) / (TC.towerIndex T₁ i : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (TC.towerB1Q T₂ i : ℝ) / (TC.towerIndex T₂ i : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) := by
  have hex : ∀ T : TC.Tower,
      ∃ ν₁ ν₂ : ℝ,
        Tendsto (TC.E1 T).normalizedNullity atTop (nhds ν₁) ∧
        Tendsto (TC.E2 T).normalizedNullity atTop (nhds ν₂) ∧
        Tendsto (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) atTop
          (nhds ((TC.d1 : ℝ) - (((TC.E1 T).s : ℝ) - ν₁) - (((TC.E2 T).s : ℝ) - ν₂))) := by
    intro T
    obtain ⟨ν₁, hν₁⟩ := (luck_eigenvalue_cutoff_limit (TC.E1 T)
      (TC.momentLimit1 (TC.towerIntersection T)) (TC.hmoment1 T)).2.1
    obtain ⟨ν₂, hν₂⟩ := (luck_eigenvalue_cutoff_limit (TC.E2 T)
      (TC.momentLimit2 (TC.towerIntersection T)) (TC.hmoment2 T)).2.1
    refine ⟨ν₁, ν₂, hν₁, hν₂, ?_⟩
    have hfun : (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) =
        (fun i => (TC.d1 : ℝ) - (((TC.E1 T).s : ℝ) - (TC.E1 T).normalizedNullity i) -
          (((TC.E2 T).s : ℝ) - (TC.E2 T).normalizedNullity i)) := by
      funext i
      exact TC.hb1Q_cellular T i
    rw [hfun]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.sub hν₁)).sub (tendsto_const_nhds.sub hν₂)
  refine ⟨fun T => ?_, fun T₁ T₂ hinter L₁ L₂ hL₁ hL₂ => ?_⟩
  · obtain ⟨ν₁, ν₂, _, _, hT⟩ := hex T
    exact ⟨_, hT⟩
  · obtain ⟨ν₁, ν₂, hν₁, hν₂, hT₁⟩ := hex T₁
    obtain ⟨ν₁', ν₂', hν₁', hν₂', hT₂⟩ := hex T₂
    have h1eq : L₁ = (TC.d1 : ℝ) - (((TC.E1 T₁).s : ℝ) - ν₁) - (((TC.E2 T₁).s : ℝ) - ν₂) :=
      tendsto_nhds_unique hL₁ hT₁
    have h2eq : L₂ = (TC.d1 : ℝ) - (((TC.E1 T₂).s : ℝ) - ν₁') - (((TC.E2 T₂).s : ℝ) - ν₂') :=
      tendsto_nhds_unique hL₂ hT₂
    have hm1' : ∀ k : ℕ, Tendsto (fun i => (TC.E1 T₂).moment i k) atTop
        (nhds (TC.momentLimit1 (TC.towerIntersection T₁) k)) := by
      rw [hinter]
      exact TC.hmoment1 T₂
    have hm2' : ∀ k : ℕ, Tendsto (fun i => (TC.E2 T₂).moment i k) atTop
        (nhds (TC.momentLimit2 (TC.towerIntersection T₁) k)) := by
      rw [hinter]
      exact TC.hmoment2 T₂
    have hν₁_eq : ν₁ = ν₁' :=
      (luck_eigenvalue_cutoff_limit (TC.E1 T₁)
        (TC.momentLimit1 (TC.towerIntersection T₁)) (TC.hmoment1 T₁)).2.2
        (TC.E1 T₂) hm1' ν₁ ν₁' hν₁ hν₁'
    have hν₂_eq : ν₂ = ν₂' :=
      (luck_eigenvalue_cutoff_limit (TC.E2 T₁)
        (TC.momentLimit2 (TC.towerIntersection T₁)) (TC.hmoment2 T₁)).2.2
        (TC.E2 T₂) hm2' ν₂ ν₂' hν₂ hν₂'
    have hs1_eq : ((TC.E1 T₁).s : ℝ) = ((TC.E1 T₂).s : ℝ) := by
      have h10 : Tendsto (fun _ : ℕ => ((TC.E1 T₁).s : ℝ)) atTop
          (nhds (TC.momentLimit1 (TC.towerIntersection T₁) 0)) := by
        simpa [moment_zero_eq_s] using TC.hmoment1 T₁ 0
      have h20 : Tendsto (fun _ : ℕ => ((TC.E1 T₂).s : ℝ)) atTop
          (nhds (TC.momentLimit1 (TC.towerIntersection T₁) 0)) := by
        simpa [moment_zero_eq_s] using hm1' 0
      exact (tendsto_nhds_unique tendsto_const_nhds h10).trans
        (tendsto_nhds_unique tendsto_const_nhds h20).symm
    have hs2_eq : ((TC.E2 T₁).s : ℝ) = ((TC.E2 T₂).s : ℝ) := by
      have h10 : Tendsto (fun _ : ℕ => ((TC.E2 T₁).s : ℝ)) atTop
          (nhds (TC.momentLimit2 (TC.towerIntersection T₁) 0)) := by
        simpa [moment_zero_eq_s] using TC.hmoment2 T₁ 0
      have h20 : Tendsto (fun _ : ℕ => ((TC.E2 T₂).s : ℝ)) atTop
          (nhds (TC.momentLimit2 (TC.towerIntersection T₁) 0)) := by
        simpa [moment_zero_eq_s] using hm2' 0
      exact (tendsto_nhds_unique tendsto_const_nhds h10).trans
        (tendsto_nhds_unique tendsto_const_nhds h20).symm
    rw [h1eq, h2eq, hν₁_eq, hν₂_eq, hs1_eq, hs2_eq]

/-! ### Theorem 2.1: Kernel Density -/

theorem thm_kernel_density (K : KernelDensitySystem) :
    K.CTrivial ∧ K.KernelDense ∧ K.CompletionIso := by
  have hC : K.CTrivial := by
    by_contra hnot
    obtain ⟨e, dU, he, hcov⟩ := K.hcover_and_presentation hnot
    obtain ⟨k, M_P0, hk, htow⟩ := hcov (K.δ + dU + 1)
    have hpro2 : M_P0.ProTwoInj := lem_pro_two_detection M_P0
    obtain ⟨b1F2_B, TC, T_A, T_B, hb1_le, hinter, hs_inf, hidx_B, hlow, hupp⟩ := htow hpro2
    obtain ⟨L_A, hL_A⟩ := (lem_compare_towers TC).1 T_A
    obtain ⟨L_B, hL_B⟩ := (lem_compare_towers TC).1 T_B
    have hL_eq : L_A = L_B := (lem_compare_towers TC).2 T_A T_B hinter L_A L_B hL_A hL_B
    set r₀ : ℕ := 1 + K.δ + k * (K.r - 1 - K.δ)
    set c₀ : ℕ := k * (K.r - 1 - K.δ)
    have hgap := (kernel_density_betti_gap_and_relators K.δ K.r e dU k
      K.hδ_le K.hr_pos he hk).2.2 b1F2_B hb1_le
    -- Lower bound: c₀ ≤ L_A.
    have hLA_ge : (c₀ : ℝ) ≤ L_A := by
      refine ge_of_tendsto hL_A (Eventually.of_forall fun i => ?_)
      have hsi_pos : (0 : ℝ) < (TC.towerIndex T_A i : ℝ) :=
        Nat.cast_pos.mpr (TC.towerIndex_pos T_A i)
      rw [le_div_iff₀ hsi_pos]
      have hlow_i := hlow i
      have hδ_nn : (0 : ℝ) ≤ 1 + (K.δ : ℝ) := by positivity
      linarith
    -- Upper bound: L_B ≤ (b1F2_B - 1) / e.
    have hLB_le : L_B ≤ ((b1F2_B : ℝ) - 1) / (e : ℝ) := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
      have hinv_zero : Tendsto (fun i => (1 : ℝ) / ((e : ℝ) * (TC.towerIndex T_A i : ℝ)))
          atTop (nhds 0) := by
        have hmul_inf : Tendsto (fun i => (e : ℝ) * (TC.towerIndex T_A i : ℝ)) atTop atTop :=
          hs_inf.const_mul_atTop he_pos
        exact (tendsto_inv_atTop_zero.comp hmul_inf).congr (fun i => by simp [one_div])
      have hupper_lim :
          Tendsto (fun i => (1 : ℝ) / ((e : ℝ) * (TC.towerIndex T_A i : ℝ)) +
            ((b1F2_B : ℝ) - 1) / (e : ℝ)) atTop (nhds (((b1F2_B : ℝ) - 1) / (e : ℝ))) := by
        simpa using hinv_zero.add_const (((b1F2_B : ℝ) - 1) / (e : ℝ))
      refine le_of_tendsto_of_tendsto hL_B hupper_lim (Eventually.of_forall fun i => ?_)
      have hsi_pos : (0 : ℝ) < (TC.towerIndex T_A i : ℝ) :=
        Nat.cast_pos.mpr (TC.towerIndex_pos T_A i)
      have hB_idx : (TC.towerIndex T_B i : ℝ) = (e : ℝ) * (TC.towerIndex T_A i : ℝ) := by
        exact_mod_cast hidx_B i
      dsimp only
      rw [hB_idx]
      have hden_pos : (0 : ℝ) < (e : ℝ) * (TC.towerIndex T_A i : ℝ) := mul_pos he_pos hsi_pos
      calc
        (TC.towerB1Q T_B i : ℝ) / ((e : ℝ) * (TC.towerIndex T_A i : ℝ))
            ≤ (1 + (TC.towerIndex T_A i : ℝ) * ((b1F2_B : ℝ) - 1)) /
                ((e : ℝ) * (TC.towerIndex T_A i : ℝ)) :=
              div_le_div_of_nonneg_right (hupp i) (le_of_lt hden_pos)
        _ = (1 : ℝ) / ((e : ℝ) * (TC.towerIndex T_A i : ℝ)) +
              ((b1F2_B : ℝ) - 1) / (e : ℝ) := by
              field_simp
    linarith
  exact ⟨hC, K.hC_iff_dense.mp hC, K.hC_iff_iso.mp hC⟩

/-! ### Corollary 2.4: Fuchsian Quotient Recovery -/

theorem cor_fuchsian_recovery (F : FuchsianRecoverySystem) :
    ∃ (u : F.G →* F.Gamma) (α : F.GammaHat →* F.GammaHat),
      Function.Surjective u ∧
      F.IsContAut α ∧
      α.comp (F.compGGamma u) = F.f ∧
      F.kerClosureSubgroup u.ker = F.kerProf := by
  have hkd := thm_kernel_density F.kd
  obtain ⟨v⟩ := F.hrecognize_iso hkd.2.2
  let u : F.G →* F.Gamma := v.toMonoidHom.comp F.q
  let α : F.GammaHat →* F.GammaHat := F.iota.comp (F.compGammaA v.symm.toMonoidHom)
  have hu_surj : Function.Surjective u := v.surjective.comp F.hq_surj
  have hα_aut : F.IsContAut α := F.hcont_aut_of_iso hkd.2.2 v
  have hcomp : α.comp (F.compGGamma u) = F.f := by
    dsimp only [u, α]
    rw [F.hcomp_assoc v.toMonoidHom]
    calc
      (F.iota.comp (F.compGammaA v.symm.toMonoidHom)).comp
          ((F.compAGamma v.toMonoidHom).comp (F.compGA F.q))
          = F.iota.comp (((F.compGammaA v.symm.toMonoidHom).comp
              (F.compAGamma v.toMonoidHom)).comp (F.compGA F.q)) := by
            simp only [MonoidHom.comp_assoc]
      _ = F.iota.comp ((MonoidHom.id F.AHat).comp (F.compGA F.q)) := by
            rw [F.hcomp_iso_left v]
      _ = F.iota.comp (F.compGA F.q) := by
            rw [MonoidHom.id_comp]
      _ = F.f := F.hfactor
  have hker_eq : u.ker = F.q.ker := by
    ext g
    simp [u, MonoidHom.mem_ker]
  have hker : F.kerClosureSubgroup u.ker = F.kerProf := by
    rw [hker_eq]
    exact F.hdense_eq hkd.2.1
  exact ⟨u, α, hu_surj, hα_aut, hcomp, hker⟩

end BridsonSeifertProfinite.Proofs
