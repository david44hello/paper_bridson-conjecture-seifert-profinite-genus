-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import BridsonSeifertProfinite.Proofs.Section4Cyclotomic
public import BridsonSeifertProfinite.Proofs.Section5
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### Lemma 4.2 Proof -/

theorem lem_cyclic_kernel_proof (C : CyclicKernelSystem) :
    C.K.FG ∧ C.ProfiniteInj ∧ (C.ClosureIsoZHat → Nonempty (C.K ≃* Multiplicative ℤ)) := by
  have hfg : C.K.FG :=
    (cyclic_kernel_sign_fg_and_z_iso_proof C.G C.K C.hK_sign C.relators
      C.hrelators_sub C.hK_normGen).2
  have hinj : C.ProfiniteInj := C.hprofinite_inj_of_fg hfg
  exact ⟨hfg, hinj, C.hiso_Z_of_fg_inj hfg hinj⟩

/-! ### Algebraic Deductions from `RawSeifertScaling` (Section 4.3) -/

theorem orientationCover_base (S : SeifertSymbol) :
    S.orientationCover.base = S.base.orientationCover := by
  cases h : S.base <;> simp [SeifertSymbol.orientationCover, BaseSurface.orientationCover, h]

private lemma base_eq_of_orient_and_cover {b₁ b₂ : BaseSurface}
    (hor : b₁.isOrientable = b₂.isOrientable)
    (hcov : b₁.orientationCover = b₂.orientationCover) : b₁ = b₂ := by
  cases b₁ with
  | orientable g₁ =>
    cases b₂ with
    | orientable g₂ =>
      simp only [BaseSurface.orientationCover, BaseSurface.orientable.injEq] at hcov
      rw [hcov]
    | nonorientable _ _ => simp [BaseSurface.isOrientable] at hor
  | nonorientable g₁ h₁ =>
    cases b₂ with
    | orientable _ => simp [BaseSurface.isOrientable] at hor
    | nonorientable g₂ h₂ =>
      simp only [BaseSurface.orientationCover, BaseSurface.orientable.injEq] at hcov
      have hg : g₁ = g₂ := by omega
      subst hg; rfl

theorem cleared_euler_eq_int (S : SeifertSymbol) :
    let d := S.lcmOrders
    ((d : ℚ) * (-S.eulerNumber)) =
      ((d : ℤ) * S.b + ∑ i : Fin S.cones.length, ((d / (S.cones.get i).p : ℕ) : ℤ) *
        ((S.cones.get i).q : ℤ) : ℤ) := by
  intro d
  unfold SeifertSymbol.eulerNumber
  have hsum_list : (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
      ∑ i : Fin S.cones.length, ((S.cones.get i).q : ℚ) / ((S.cones.get i).p : ℚ) := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hsum_list, neg_neg, mul_add, Finset.mul_sum]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have hdvd : (S.cones.get i).p ∣ d := dvd_lcmOrders_of_mem (List.get_mem _ _)
  have hp0 : ((S.cones.get i).p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (S.cones.get i).hp; omega)
  have hmul : ((d / (S.cones.get i).p : ℕ) : ℚ) * ((S.cones.get i).p : ℚ) = (d : ℚ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  field_simp [hp0]
  rw [← hmul]
  ring

private lemma cleared_euler_perm_eq {O₁ O₂ : SeifertSymbol} (raw : RawSeifertScaling O₁ O₂) :
    let d := O₁.lcmOrders
    ((d : ℚ) * (-O₂.eulerNumber)) =
      ((d : ℤ) * O₂.b + ∑ i : Fin O₁.cones.length,
        ((d / (O₁.cones.get i).p : ℕ) : ℤ) *
          ((raw.permCones.get (i.cast raw.hlen.symm)).q : ℤ) : ℤ) := by
  intro d
  unfold SeifertSymbol.eulerNumber
  have hsum_perm : (O₂.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
      (raw.permCones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum := by
    have := (raw.hperm.map (fun pq : ℕ × ℕ => (pq.2 : ℚ) / (pq.1 : ℚ))).sum_eq
    simpa [SeifertSymbol.conePairs, List.map_map, Function.comp_def] using this
  have hsum_fin : (raw.permCones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
      ∑ i : Fin O₁.cones.length,
        ((raw.permCones.get (i.cast raw.hlen.symm)).q : ℚ) / ((O₁.cones.get i).p : ℚ) := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp [raw.hlen]) ?_
    intro i hi1 hi2
    have hi : i < O₁.cones.length := by simpa using hi2
    have hip : i < raw.permCones.length := by rw [raw.hlen]; exact hi
    simp only [List.getElem_map, List.getElem_ofFn]
    have hget : raw.permCones[i]'hip = raw.permCones.get (Fin.cast raw.hlen.symm ⟨i, hi⟩) := rfl
    rw [hget, raw.horders ⟨i, hi⟩]
  rw [hsum_perm, hsum_fin, neg_neg, mul_add, Finset.mul_sum]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have hdvd : (O₁.cones.get i).p ∣ d := dvd_lcmOrders_of_mem (List.get_mem _ _)
  have hp0 : ((O₁.cones.get i).p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (O₁.cones.get i).hp; omega)
  have hmul : ((d / (O₁.cones.get i).p : ℕ) : ℚ) * ((O₁.cones.get i).p : ℚ) = (d : ℚ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  field_simp [hp0]
  rw [← hmul]
  ring

private lemma discreteEquiv_of_raw_nonzero {S S' : SeifertSymbol}
    (he_ne : S.eulerNumber ≠ 0)
    (hor : S.base.isOrientable = S'.base.isOrientable)
    (hcov : S.orientationCover.base = S'.orientationCover.base)
    (raw : RawSeifertScaling S.orientationCover S'.orientationCover) :
    S.DiscreteEquiv S' := by
  have hbase : S.base = S'.base :=
    base_eq_of_orient_and_cover hor (by rw [← orientationCover_base, ← orientationCover_base]; exact hcov)
  set O₁ := S.orientationCover
  set O₂ := S'.orientationCover
  set d := O₁.lcmOrders
  have hd_pos : 0 < d := lcmOrders_pos O₁
  -- Apply unconditional (eq:seifert-scale)
  have hscale := ((seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.1)
    (fun i => (O₁.cones.get i).p)
    (fun i => (O₁.cones.get i).q)
    (fun i => (raw.permCones.get (i.cast raw.hlen.symm)).q)
    raw.m raw.k raw.t (O₁.b : raw.R) (O₂.b : raw.R) raw.lam raw.kap d
    (fun i => dvd_lcmOrders_of_mem (List.get_mem _ _))
    raw.hcone_rel raw.hk_rel raw.hsurf_rel).2
  set E₁ : ℤ := (d : ℤ) * O₁.b + ∑ i : Fin O₁.cones.length,
    ((d / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₁.cones.get i).q : ℤ)
  set E₂ : ℤ := (d : ℤ) * O₂.b + ∑ i : Fin O₁.cones.length,
    ((d / (O₁.cones.get i).p : ℕ) : ℤ) * ((raw.permCones.get (i.cast raw.hlen.symm)).q : ℤ)
  have hE1_Q : (E₁ : ℚ) = (d : ℚ) * (-O₁.eulerNumber) := (cleared_euler_eq_int O₁).symm
  have hE2_Q : (E₂ : ℚ) = (d : ℚ) * (-O₂.eulerNumber) := (cleared_euler_perm_eq raw).symm
  have hO1_ne : O₁.eulerNumber ≠ 0 := by
    cases h : S.base.isOrientable
    · rw [(seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S h).2]
      exact mul_ne_zero two_ne_zero he_ne
    · cases hb : S.base with
      | orientable g => simpa [O₁, SeifertSymbol.orientationCover, hb] using he_ne
      | nonorientable g hpos => simp [hb, BaseSurface.isOrientable] at h
  have hE1_ne : E₁ ≠ 0 := by
    intro h0
    have : (d : ℚ) * (-O₁.eulerNumber) = 0 := by rw [← hE1_Q, h0]; simp
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hO1_ne (neg_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdQ))
  have hscale_E : raw.lam * (E₁ : raw.R) = raw.kap * (E₂ : raw.R) := by
    simp only [E₁, E₂, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    exact hscale
  -- Case split on O₁.eulerNumber = ± O₂.eulerNumber
  rcases raw.heuler_abs_eq with heq | hneg
  · have hE_eq : E₁ = E₂ := by
      apply Int.cast_injective (α := ℚ)
      rw [hE1_Q, hE2_Q, heq]
    have hlam_kap : raw.lam = raw.kap := by
      have h0 : (E₁ : raw.R) * (raw.lam - raw.kap) = 0 := by
        rw [← hE_eq] at hscale_E
        linear_combination hscale_E
      exact sub_eq_zero.mp (raw.hcanc_int E₁ (raw.lam - raw.kap) hE1_ne h0)
    have hperm_O : List.Perm O₁.conePairs O₂.conePairs := by
      have hmatch : raw.permCones.map (fun c => (c.p, c.q)) = O₁.conePairs := by
        refine List.ext_getElem (by simp [SeifertSymbol.conePairs, raw.hlen]) ?_
        intro i hi1 hi2
        simp only [List.getElem_map, SeifertSymbol.conePairs]
        have hi : i < O₁.cones.length := by simpa [SeifertSymbol.conePairs] using hi2
        have hip : i < raw.permCones.length := by rw [raw.hlen]; exact hi
        have h1 : raw.permCones[i]'hip = raw.permCones.get (Fin.cast raw.hlen.symm ⟨i, hi⟩) := rfl
        have h2 : O₁.cones[i]'hi = O₁.cones.get ⟨i, hi⟩ := rfl
        rw [h1, h2]
        exact Prod.ext (raw.horders ⟨i, hi⟩) (raw.hu_of_eq hlam_kap ⟨i, hi⟩)
      rw [← hmatch]
      exact raw.hperm.symm
    have hperm_S : List.Perm S.conePairs S'.conePairs := by
      cases hb : S.base with
      | orientable g =>
        have hb' : S'.base = .orientable g := hbase.symm.trans hb
        simpa [O₁, O₂, SeifertSymbol.orientationCover, hb, hb'] using hperm_O
      | nonorientable g hpos =>
        have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
        have h1 : List.Perm (S.conePairs ++ S.conePairs) (S'.conePairs ++ S'.conePairs) := by
          simpa [O₁, O₂, SeifertSymbol.orientationCover, SeifertSymbol.conePairs, hb, hb',
            List.map_append] using hperm_O
        exact seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.2 _ _ h1
    have hb_eq : S.b = S'.b := by
      have heS : S.eulerNumber = S'.eulerNumber := by
        cases h : S.base.isOrientable
        · have h' : S'.base.isOrientable = false := by rw [← hor, h]
          have h1 := (seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S h).2
          have h2 := (seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S' h').2
          linarith
        · cases hb : S.base with
          | orientable g =>
            have hb' : S'.base = .orientable g := hbase.symm.trans hb
            simpa [O₁, O₂, SeifertSymbol.orientationCover, hb, hb'] using heq
          | nonorientable _ _ => simp [hb, BaseSurface.isOrientable] at h
      exact (eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm_S).mp heS
    exact ⟨hbase, Or.inl ⟨hb_eq, hperm_S⟩⟩
  · have hE_neg : E₂ = -E₁ := by
      apply Int.cast_injective (α := ℚ)
      rw [hE2_Q, Int.cast_neg, hE1_Q, hneg]
      ring
    have hlam_nkap : raw.lam = -raw.kap := by
      have h0 : (E₁ : raw.R) * (raw.lam + raw.kap) = 0 := by
        rw [hE_neg, Int.cast_neg] at hscale_E
        linear_combination hscale_E
      exact eq_neg_of_add_eq_zero_left (raw.hcanc_int E₁ (raw.lam + raw.kap) hE1_ne h0)
    have hperm_O : List.Perm O₁.negate.conePairs O₂.conePairs := by
      have hmatch : raw.permCones.map (fun c => (c.p, c.q)) = O₁.negate.conePairs := by
        rw [conePairs_negate_eq]
        refine List.ext_getElem (by simp [raw.hlen]) ?_
        intro i hi1 hi2
        simp only [List.getElem_map]
        have hi : i < O₁.cones.length := by simpa using hi2
        have hip : i < raw.permCones.length := by rw [raw.hlen]; exact hi
        have h1 : raw.permCones[i]'hip = raw.permCones.get (Fin.cast raw.hlen.symm ⟨i, hi⟩) := rfl
        have h2 : O₁.cones[i]'hi = O₁.cones.get ⟨i, hi⟩ := rfl
        rw [h1, h2]
        exact Prod.ext (raw.horders ⟨i, hi⟩) (raw.hu_of_neg hlam_nkap ⟨i, hi⟩)
      rw [← hmatch]
      exact raw.hperm.symm
    have hperm_S : List.Perm S.negate.conePairs S'.conePairs := by
      cases hb : S.base with
      | orientable g =>
        have hb' : S'.base = .orientable g := hbase.symm.trans hb
        simpa [O₁, O₂, SeifertSymbol.orientationCover, hb, hb'] using hperm_O
      | nonorientable g hpos =>
        have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
        have h1 : List.Perm (S.negate.conePairs ++ S.negate.conePairs)
            (S'.conePairs ++ S'.conePairs) := by
          simpa [O₁, O₂, SeifertSymbol.orientationCover, SeifertSymbol.negate,
            SeifertSymbol.conePairs, hb, hb', List.map_append] using hperm_O
        exact seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.2 _ _ h1
    have hb_eq : S.negate.b = S'.b := by
      have heS : S.negate.eulerNumber = S'.eulerNumber := by
        rw [eulerNumber_negate]
        cases h : S.base.isOrientable
        · have h' : S'.base.isOrientable = false := by rw [← hor, h]
          have h1 := (seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S h).2
          have h2 := (seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S' h').2
          linarith
        · cases hb : S.base with
          | orientable g =>
            have hb' : S'.base = .orientable g := hbase.symm.trans hb
            have : S.eulerNumber = -S'.eulerNumber := by
              simpa [O₁, O₂, SeifertSymbol.orientationCover, hb, hb'] using hneg
            linarith
          | nonorientable _ _ => simp [hb, BaseSurface.isOrientable] at h
      exact (eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm_S).mp heS
    exact ⟨hbase, Or.inr ⟨hb_eq, hperm_S⟩⟩

private lemma commonUnit_of_raw_zero {S S' : SeifertSymbol}
    (he0 : S.eulerNumber = 0)
    (hor : S.base.isOrientable = S'.base.isOrientable)
    (hcov : S.orientationCover.base = S'.orientationCover.base)
    (raw : RawSeifertScaling S.orientationCover S'.orientationCover) :
    S.CommonUnitRelated S' := by
  have hbase : S.base = S'.base :=
    base_eq_of_orient_and_cover hor (by rw [← orientationCover_base, ← orientationCover_base]; exact hcov)
  set O₁ := S.orientationCover
  set O₂ := S'.orientationCover
  have hO1_e0 : O₁.eulerNumber = 0 := by
    cases h : S.base.isOrientable
    · rw [(seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S h).2, he0, mul_zero]
    · cases hb : S.base with
      | orientable g => simpa [O₁, SeifertSymbol.orientationCover, hb] using he0
      | nonorientable _ _ => simp [hb, BaseSurface.isOrientable] at h
  have hO2_e0 : O₂.eulerNumber = 0 := by
    rcases raw.heuler_abs_eq with h | h <;> linarith
  have he'0 : S'.eulerNumber = 0 := by
    cases h : S'.base.isOrientable
    · have := (seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S' h).2
      linarith
    · cases hb : S'.base with
      | orientable g => simpa [O₂, SeifertSymbol.orientationCover, hb] using hO2_e0
      | nonorientable _ _ => simp [hb, BaseSurface.isOrientable] at h
  have hdiv := ((seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.1)
    (fun i => (O₁.cones.get i).p)
    (fun i => (O₁.cones.get i).q)
    (fun i => (raw.permCones.get (i.cast raw.hlen.symm)).q)
    raw.m raw.k raw.t (O₁.b : raw.R) (O₂.b : raw.R) raw.lam raw.kap O₁.lcmOrders
    (fun i => dvd_lcmOrders_of_mem (List.get_mem _ _))
    raw.hcone_rel raw.hk_rel raw.hsurf_rel).1
  have hmatch : raw.permCones.map (fun c => (c.p, c.q)) =
      O₁.cones.map (fun c => (c.p, (raw.u * c.q) % c.p)) := by
    refine List.ext_getElem (by simp [raw.hlen]) ?_
    intro i hi1 hi2
    simp only [List.getElem_map]
    have hi : i < O₁.cones.length := by simpa using hi2
    have hip : i < raw.permCones.length := by rw [raw.hlen]; exact hi
    have h1 : raw.permCones[i]'hip = raw.permCones.get (Fin.cast raw.hlen.symm ⟨i, hi⟩) := rfl
    have h2 : O₁.cones[i]'hi = O₁.cones.get ⟨i, hi⟩ := rfl
    rw [h1, h2]
    rcases hdiv ⟨i, hi⟩ with ⟨s, hs⟩
    exact Prod.ext (raw.horders ⟨i, hi⟩) (raw.hu_cong ⟨i, hi⟩ s hs)
  have hperm_O : List.Perm O₂.conePairs (O₁.cones.map (fun c => (c.p, (raw.u * c.q) % c.p))) := by
    rw [← hmatch]; exact raw.hperm
  have hperm_S : List.Perm S'.conePairs (S.cones.map (fun c => (c.p, (raw.u * c.q) % c.p))) := by
    cases hb : S.base with
    | orientable g =>
      have hb' : S'.base = .orientable g := hbase.symm.trans hb
      simpa [O₁, O₂, SeifertSymbol.orientationCover, hb, hb'] using hperm_O
    | nonorientable g hpos =>
      have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
      have h1 : List.Perm (S'.conePairs ++ S'.conePairs)
          (S.cones.map (fun c => (c.p, (raw.u * c.q) % c.p)) ++
           S.cones.map (fun c => (c.p, (raw.u * c.q) % c.p))) := by
        simpa [O₁, O₂, SeifertSymbol.orientationCover, SeifertSymbol.conePairs, hb, hb',
          List.map_append] using hperm_O
      exact seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.2 _ _ h1
  refine ⟨hbase, he0, he'0, raw.u, ?_, hperm_S⟩
  have hlcm := lcmOrders_orientationCover S
  rw [← hlcm]
  exact raw.hu_coprime

/-! ### Small-Geometry Unconditional Lemmas & `IntegerLiftData` Construction -/

/-- Two finite groups admitting surjections in both directions are isomorphic. -/
theorem iso_of_finite_mutual_surj {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f)
    (g : H →* G) (hg : Function.Surjective g) :
    Nonempty (G ≃* H) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  have h1 : Fintype.card H ≤ Fintype.card G := Fintype.card_le_of_surjective f hf
  have h2 : Fintype.card G ≤ Fintype.card H := Fintype.card_le_of_surjective g hg
  have hcard : Fintype.card G = Fintype.card H := le_antisymm h2 h1
  have hinj : Function.Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩ |>.1
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hf⟩⟩

private lemma dihedral_conj_zpow {G : Type*} [Group G] (t s : G)
    (hconj : s * t * s⁻¹ = t⁻¹) (k : ℤ) : s * t ^ k = t ^ (-k) * s := by
  have h1 : s * t ^ k * s⁻¹ = (s * t * s⁻¹) ^ k := by simp
  rw [hconj, inv_zpow, ← zpow_neg] at h1
  calc s * t ^ k = s * t ^ k * s⁻¹ * s := by group
    _ = t ^ (-k) * s := by rw [h1]

/-- Any two groups carrying `IsInfiniteDihedral` are isomorphic. -/
theorem iso_of_infinite_dihedral {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (D₁ : IsInfiniteDihedral G₁) (D₂ : IsInfiniteDihedral G₂) :
    Nonempty (G₁ ≃* G₂) := by
  let e₁ : ℤ × Bool ≃ G₁ :=
    Equiv.ofBijective (fun p : ℤ × Bool => D₁.t ^ p.1 * if p.2 then D₁.s else 1) D₁.hbij
  let e₂ : ℤ × Bool ≃ G₂ :=
    Equiv.ofBijective (fun p : ℤ × Bool => D₂.t ^ p.1 * if p.2 then D₂.s else 1) D₂.hbij
  let op : (ℤ × Bool) → (ℤ × Bool) → (ℤ × Bool) :=
    fun p q => (p.1 + if p.2 then -q.1 else q.1, xor p.2 q.2)
  have hmul₁ : ∀ p q : ℤ × Bool,
      e₁ p * e₁ q = e₁ (op p q) := by
    intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    simp only [e₁, Equiv.ofBijective_apply, op]
    cases b₁ <;> cases b₂
    · simp [← zpow_add]
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← mul_assoc, ← zpow_add]; rfl
    · simp only [↓reduceIte, Bool.false_eq_true, mul_one]
      calc D₁.t ^ k₁ * D₁.s * D₁.t ^ k₂ = D₁.t ^ k₁ * (D₁.s * D₁.t ^ k₂) := by group
        _ = D₁.t ^ k₁ * (D₁.t ^ (-k₂) * D₁.s) := by rw [dihedral_conj_zpow D₁.t D₁.s D₁.hconj]
        _ = D₁.t ^ (k₁ + -k₂) * D₁.s := by rw [← mul_assoc, ← zpow_add]
    · simp only [↓reduceIte]
      have hs2 : D₁.s * D₁.s = 1 := by simpa [sq] using D₁.hs_sq
      calc D₁.t ^ k₁ * D₁.s * (D₁.t ^ k₂ * D₁.s)
          = D₁.t ^ k₁ * (D₁.s * D₁.t ^ k₂) * D₁.s := by group
        _ = D₁.t ^ k₁ * (D₁.t ^ (-k₂) * D₁.s) * D₁.s := by rw [dihedral_conj_zpow D₁.t D₁.s D₁.hconj]
        _ = (D₁.t ^ k₁ * D₁.t ^ (-k₂)) * (D₁.s * D₁.s) := by group
        _ = D₁.t ^ (k₁ + -k₂) * (if xor true true then D₁.s else 1) := by
            rw [← zpow_add, hs2]; rfl
  have hmul₂ : ∀ p q : ℤ × Bool,
      e₂ p * e₂ q = e₂ (op p q) := by
    intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    simp only [e₂, Equiv.ofBijective_apply, op]
    cases b₁ <;> cases b₂
    · simp [← zpow_add]
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← mul_assoc, ← zpow_add]; rfl
    · simp only [↓reduceIte, Bool.false_eq_true, mul_one]
      calc D₂.t ^ k₁ * D₂.s * D₂.t ^ k₂ = D₂.t ^ k₁ * (D₂.s * D₂.t ^ k₂) := by group
        _ = D₂.t ^ k₁ * (D₂.t ^ (-k₂) * D₂.s) := by rw [dihedral_conj_zpow D₂.t D₂.s D₂.hconj]
        _ = D₂.t ^ (k₁ + -k₂) * D₂.s := by rw [← mul_assoc, ← zpow_add]
    · simp only [↓reduceIte]
      have hs2 : D₂.s * D₂.s = 1 := by simpa [sq] using D₂.hs_sq
      calc D₂.t ^ k₁ * D₂.s * (D₂.t ^ k₂ * D₂.s)
          = D₂.t ^ k₁ * (D₂.s * D₂.t ^ k₂) * D₂.s := by group
        _ = D₂.t ^ k₁ * (D₂.t ^ (-k₂) * D₂.s) * D₂.s := by rw [dihedral_conj_zpow D₂.t D₂.s D₂.hconj]
        _ = (D₂.t ^ k₁ * D₂.t ^ (-k₂)) * (D₂.s * D₂.s) := by group
        _ = D₂.t ^ (k₁ + -k₂) * (if xor true true then D₂.s else 1) := by
            rw [← zpow_add, hs2]; rfl
  refine ⟨MulEquiv.mk (e₁.symm.trans e₂) ?_⟩
  intro x y
  rcases e₁.surjective x with ⟨p, rfl⟩
  rcases e₁.surjective y with ⟨q, rfl⟩
  change e₂ (e₁.symm (e₁ p * e₁ q)) = e₂ (e₁.symm (e₁ p)) * e₂ (e₁.symm (e₁ q))
  rw [hmul₁ p q, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hmul₂ p q]

/-- Construct concrete `IntegerLiftData S S'` unconditionally from `S.CommonUnitRelated S'`:
builds the reordered cone list, sets `shifts i = -((u * q_i) / p_i : ℤ)`, verifies
`q'_i - u * q_i = p_i * shifts i`, and proves `∑ shifts i = u * S.b - S'.b` from `e = e' = 0`. -/
theorem integerLiftData_of_commonUnitRelated {S S' : SeifertSymbol}
    (hcur : S.CommonUnitRelated S') : Nonempty (IntegerLiftData S S') := by
  rcases hcur with ⟨hbase, he0, he'0, u, hu, hperm⟩
  rcases seifert_common_unit_zero_euler_integrality_proof S he0 u hu with
    ⟨S_can, _, _, he_can, hpairs_can⟩
  have hlen : S_can.cones.length = S.cones.length := by
    have := congrArg List.length hpairs_can
    simpa [SeifertSymbol.conePairs] using this
  have hpair_get : ∀ i : Fin S.cones.length,
      ((S_can.cones.get (i.cast hlen.symm)).p, (S_can.cones.get (i.cast hlen.symm)).q) =
        ((S.cones.get i).p, (u * (S.cones.get i).q) % (S.cones.get i).p) := by
    intro i
    have hidx : i.1 < S_can.conePairs.length := by
      simp [SeifertSymbol.conePairs, hlen]
    have h1 : S_can.conePairs[i.1]'hidx =
        (S.cones.map (fun c => (c.p, (u * c.q) % c.p)))[i.1]'(by simp) := by
      simp only [hpairs_can]
    simpa [SeifertSymbol.conePairs] using h1
  have horders : ∀ i : Fin S.cones.length,
      (S_can.cones.get (i.cast hlen.symm)).p = (S.cones.get i).p :=
    fun i => congrArg Prod.fst (hpair_get i)
  have hq_eq : ∀ i : Fin S.cones.length,
      (S_can.cones.get (i.cast hlen.symm)).q = (u * (S.cones.get i).q) % (S.cones.get i).p :=
    fun i => congrArg Prod.snd (hpair_get i)
  have hperm_can : List.Perm S'.conePairs (S_can.cones.map (fun c => (c.p, c.q))) := by
    change List.Perm S'.conePairs S_can.conePairs
    rw [hpairs_can]
    exact hperm
  have hb_can : S_can.b = S'.b :=
    (eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm_can.symm).mp (he_can.trans he'0.symm)
  let shifts : Fin S.cones.length → ℤ := fun i => -(((u * (S.cones.get i).q) / (S.cones.get i).p : ℕ) : ℤ)
  have hshift_cone : ∀ i : Fin S.cones.length,
      ((S_can.cones.get (i.cast hlen.symm)).q : ℤ) - (u : ℤ) * ((S.cones.get i).q : ℤ) =
        ((S.cones.get i).p : ℤ) * shifts i := by
    intro i
    rw [hq_eq i]
    have hdiv : (S.cones.get i).p * ((u * (S.cones.get i).q) / (S.cones.get i).p) +
        (u * (S.cones.get i).q) % (S.cones.get i).p = u * (S.cones.get i).q :=
      Nat.div_add_mod (u * (S.cones.get i).q) (S.cones.get i).p
    have hdivZ : ((S.cones.get i).p : ℤ) * (((u * (S.cones.get i).q) / (S.cones.get i).p : ℕ) : ℤ) +
        (((u * (S.cones.get i).q) % (S.cones.get i).p : ℕ) : ℤ) =
        (u : ℤ) * ((S.cones.get i).q : ℤ) := by
      exact_mod_cast hdiv
    simp only [shifts]
    linarith
  have hshift_sum : (∑ i : Fin S.cones.length, shifts i) = (u : ℤ) * S.b - S'.b := by
    apply Int.cast_injective (α := ℚ)
    have hsum_can : (S_can.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum = -(S'.b : ℚ) := by
      unfold SeifertSymbol.eulerNumber at he_can
      rw [hb_can] at he_can
      linarith
    have hsum_S : (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum = -(S.b : ℚ) := by
      unfold SeifertSymbol.eulerNumber at he0
      linarith
    have hlist_S : (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
        ∑ i : Fin S.cones.length, ((S.cones.get i).q : ℚ) / ((S.cones.get i).p : ℚ) := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) (fun i _ _ => by simp)
    have hlist_can : (S_can.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
        ∑ i : Fin S.cones.length,
          ((S_can.cones.get (i.cast hlen.symm)).q : ℚ) / ((S.cones.get i).p : ℚ) := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hlen]) ?_
      intro i hi1 hi2
      have hi : i < S.cones.length := by simpa using hi2
      have hic : i < S_can.cones.length := by rw [hlen]; exact hi
      simp only [List.getElem_map, List.getElem_ofFn]
      have hget : S_can.cones[i]'hic = S_can.cones.get (Fin.cast hlen.symm ⟨i, hi⟩) := rfl
      rw [hget, horders ⟨i, hi⟩]
    have hterm : ∀ i : Fin S.cones.length,
        (shifts i : ℚ) =
          ((S_can.cones.get (i.cast hlen.symm)).q : ℚ) / ((S.cones.get i).p : ℚ) -
            (u : ℚ) * (((S.cones.get i).q : ℚ) / ((S.cones.get i).p : ℚ)) := by
      intro i
      have hp0 : ((S.cones.get i).p : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (S.cones.get i).hp; omega)
      have hQ : ((S_can.cones.get (i.cast hlen.symm)).q : ℚ) - (u : ℚ) * ((S.cones.get i).q : ℚ) =
          ((S.cones.get i).p : ℚ) * (shifts i : ℚ) := by
        exact_mod_cast hshift_cone i
      field_simp [hp0]
      linarith
    simp only [Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← hlist_can, ← hlist_S, hsum_can, hsum_S]
    ring
  exact ⟨⟨hbase, he0, he'0, S_can.cones, hperm_can, hlen, horders, u, hu, shifts, hshift_cone, hshift_sum⟩⟩

/-! ### Theorem 4.1(a) and Theorem 4.1(b) Proofs -/

theorem thm_closed_genus_rigid_proof (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hnot : ¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0))
    (G : Type) [Group G] [Group.FG G] (hRF : IsResiduallyFinite G)
    (hprof : @C.SameFiniteQuotients G (C.Pi1 S) _ (C.instGroupPi1 S)) :
    Nonempty (G ≃* C.Pi1 S) := by
  cases hgeom : C.geometry S with
  | spherical =>
    rcases C.hspherical_finite S G hRF hgeom hprof with ⟨hfinG, hfinPi, ⟨f, hf⟩, ⟨g, hg⟩⟩
    exact @iso_of_finite_mutual_surj G (C.Pi1 S) _ _ hfinG hfinPi f hf g hg
  | s2xR =>
    rcases C.hs2xR_models S G hRF hgeom hprof with
      ⟨⟨ePi⟩, hfin_comm, hG_iso⟩ | ⟨⟨dPi⟩, ⟨dG⟩⟩
    · have hcomm : ∀ x y : G, x * y = y * x :=
        comm_of_rf_and_finite_quotients_comm G hRF hfin_comm
      rcases hG_iso hcomm with ⟨eG⟩
      exact ⟨eG.trans ePi.symm⟩
    · exact iso_of_infinite_dihedral dG dPi
  | flat =>
    rcases C.hflat_recognition S G hRF hgeom hprof with ⟨hfPi, hfG, hab⟩
    exact C.hflat_ab_separates G (C.Pi1 S) hfG hfPi hab
  | nil =>
    have he_ne : S.eulerNumber ≠ 0 := C.hgeom_nil_nonzero S hgeom
    rcases C.hrecognize_nil_or_hyp S G hRF (Or.inl hgeom) hprof with
      ⟨S', ⟨eG⟩, hor, hcov, ⟨raw⟩⟩
    have hde : S.DiscreteEquiv S' := discreteEquiv_of_raw_nonzero he_ne hor hcov raw
    rcases C.hdiscrete_iso_of_equiv S S' hde with ⟨eS⟩
    exact ⟨eG.trans eS⟩
  | hyperbolicNonZeroEuler =>
    have he_ne : S.eulerNumber ≠ 0 := (C.hgeom_hyp_nonzero S hgeom).2
    rcases C.hrecognize_nil_or_hyp S G hRF (Or.inr (Or.inl hgeom)) hprof with
      ⟨S', ⟨eG⟩, hor, hcov, ⟨raw⟩⟩
    have hde : S.DiscreteEquiv S' := discreteEquiv_of_raw_nonzero he_ne hor hcov raw
    rcases C.hdiscrete_iso_of_equiv S S' hde with ⟨eS⟩
    exact ⟨eG.trans eS⟩
  | hyperbolicZeroEuler =>
    exact (hnot ((C.hgeom_hyp_zero S).mp hgeom)).elim

theorem thm_closed_genus_hyperbolic_zero_euler_proof (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hhyp : S.isHyperbolicBase) (he0 : S.eulerNumber = 0) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      @C.SameFiniteQuotients G (C.Pi1 S) _ (C.instGroupPi1 S) →
      ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧ Nonempty (G ≃* C.Pi1 S')) ∧
    (∀ u : ℕ, Nat.Coprime u S.lcmOrders →
      ∃ S' : SeifertSymbol,
        S.CommonUnitRelated S' ∧
        S'.base = S.base ∧
        S'.eulerNumber = 0 ∧
        S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) ∧
        Group.FG (C.Pi1 S') ∧
        IsResiduallyFinite (C.Pi1 S') ∧
        @C.SameFiniteQuotients (C.Pi1 S') (C.Pi1 S) (C.instGroupPi1 S') (C.instGroupPi1 S)) ∧
    (∀ S' : SeifertSymbol, S'.eulerNumber = 0 →
      (Nonempty (C.Pi1 S' ≃* C.Pi1 S) ↔ S.DiscreteEquiv S')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ hRF hprof
    have hgeom : C.geometry S = .hyperbolicZeroEuler :=
      (C.hgeom_hyp_zero S).mpr ⟨hhyp, he0⟩
    rcases C.hrecognize_nil_or_hyp S G hRF (Or.inr (Or.inr hgeom)) hprof with
      ⟨S', ⟨eG⟩, hor, hcov, ⟨raw⟩⟩
    exact ⟨S', commonUnit_of_raw_zero he0 hor hcov raw, ⟨eG⟩⟩
  · intro u hu
    rcases seifert_common_unit_zero_euler_integrality_proof S he0 u hu with
      ⟨S', hcur, hbase, he', hpairs⟩
    rcases integerLiftData_of_commonUnitRelated hcur with ⟨lift⟩
    exact ⟨S', hcur, hbase, he', hpairs, C.instFGPi1 S', C.hPi1_RF S',
      C.hpresentation_lift_prof_iso S S' hhyp he0 he' lift⟩
  · intro S' he'
    constructor
    · intro hiso
      rcases C.hdiscrete_iso_rotation_sign S S' hhyp he0 he' hiso with ⟨hbase, hperm_O | hperm_O⟩
      · have hperm_S : List.Perm S.conePairs S'.conePairs := by
          cases hb : S.base with
          | orientable g =>
            have hb' : S'.base = .orientable g := hbase.symm.trans hb
            simpa [SeifertSymbol.orientationCover, hb, hb'] using hperm_O
          | nonorientable g hpos =>
            have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
            have h1 : List.Perm (S.conePairs ++ S.conePairs) (S'.conePairs ++ S'.conePairs) := by
              simpa [SeifertSymbol.orientationCover, SeifertSymbol.conePairs, hb, hb',
                List.map_append] using hperm_O
            exact seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.2 _ _ h1
        have hb_eq : S.b = S'.b :=
          (eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm_S).mp (he0.trans he'.symm)
        exact ⟨hbase, Or.inl ⟨hb_eq, hperm_S⟩⟩
      · have hperm_S : List.Perm S.negate.conePairs S'.conePairs := by
          cases hb : S.base with
          | orientable g =>
            have hb' : S'.base = .orientable g := hbase.symm.trans hb
            simpa [SeifertSymbol.orientationCover, hb, hb'] using hperm_O
          | nonorientable g hpos =>
            have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
            have h1 : List.Perm (S.negate.conePairs ++ S.negate.conePairs)
                (S'.conePairs ++ S'.conePairs) := by
              simpa [SeifertSymbol.orientationCover, SeifertSymbol.negate,
                SeifertSymbol.conePairs, hb, hb', List.map_append] using hperm_O
            exact seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.2 _ _ h1
        have hb_eq : S.negate.b = S'.b :=
          (eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm_S).mp
            (by rw [eulerNumber_negate, he0, neg_zero, he'])
        exact ⟨hbase, Or.inr ⟨hb_eq, hperm_S⟩⟩
    · exact C.hdiscrete_iso_of_equiv S S'

/-! ### Proposition 4.3 and Corollary 4.4 Proofs -/

theorem prop_nonorientable_example_proof (C : ClosedSeifertSystem) :
    @C.SameFiniteQuotients (C.Pi1 seifertRP2_23) (C.Pi1 seifertRP2_14)
      (C.instGroupPi1 seifertRP2_23) (C.instGroupPi1 seifertRP2_14) ∧
    ¬ Nonempty (C.Pi1 seifertRP2_23 ≃* C.Pi1 seifertRP2_14) ∧
    Finite (Abelianization (C.Pi1 seifertRP2_14)) ∧
    Finite (Abelianization (C.Pi1 seifertRP2_23)) ∧
    ¬ C.FibresOverCircle seifertRP2_14 ∧
    ¬ C.FibresOverCircle seifertRP2_23 := by
  have harith := nonorientable_example_arithmetic_and_no_surj_int_proof
  have hhyp14 : seifertRP2_14.isHyperbolicBase := by
    unfold SeifertSymbol.isHyperbolicBase; rw [harith.1]; norm_num
  rcases integerLiftData_of_commonUnitRelated harith.2.2.2.2.1 with ⟨lift14⟩
  have hprof := C.hpresentation_lift_prof_iso seifertRP2_14 seifertRP2_23 hhyp14
    harith.2.2.1 harith.2.2.2.1 lift14
  have h41b := (thm_closed_genus_hyperbolic_zero_euler_proof C seifertRP2_14 hhyp14 harith.2.2.1).2.2
    seifertRP2_23 harith.2.2.2.1
  have hnoniso : ¬ Nonempty (C.Pi1 seifertRP2_23 ≃* C.Pi1 seifertRP2_14) := by
    rw [h41b]; exact harith.2.2.2.2.2.1
  rcases C.hRP2_presentation seifertRP2_14 rfl with ⟨P14⟩
  rcases C.hRP2_presentation seifertRP2_23 rfl with ⟨P23⟩
  have h14 := harith.2.2.2.2.2.2 (C.Pi1 seifertRP2_14) seifertRP2_14 P14
  have h23 := harith.2.2.2.2.2.2 (C.Pi1 seifertRP2_23) seifertRP2_23 P23
  have hnofib : ∀ S, (∀ φ : C.Pi1 S →* Multiplicative ℤ, ∀ x, φ x = 1) →
      ¬ C.FibresOverCircle S := by
    intro S htriv hfib
    rcases C.hfibres_surj_int S hfib with ⟨φ, hsurj⟩
    rcases hsurj (Multiplicative.ofAdd (1 : ℤ)) with ⟨x, hx⟩
    rw [htriv φ x] at hx
    have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd hx
    omega
  exact ⟨hprof, hnoniso, h14.1, h23.1, hnofib _ h14.2, hnofib _ h23.2⟩

theorem cor_prescribed_proof (C : ClosedSeifertSystem) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : SeifertSymbol,
      S.isHyperbolicBase ∧
      S.eulerNumber = 0 ∧
      C.IsRationalHomologySphere S ∧
      ∃ reps : Fin m → SeifertSymbol,
        (∀ i : Fin m, S.CommonUnitRelated (reps i) ∧
          Group.FG (C.Pi1 (reps i)) ∧
          IsResiduallyFinite (C.Pi1 (reps i)) ∧
          @C.SameFiniteQuotients (C.Pi1 (reps i)) (C.Pi1 S)
            (C.instGroupPi1 (reps i)) (C.instGroupPi1 S)) ∧
        (∀ i j : Fin m, Nonempty (C.Pi1 (reps i) ≃* C.Pi1 (reps j)) → i = j) ∧
        (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
          @C.SameFiniteQuotients G (C.Pi1 S) _ (C.instGroupPi1 S) →
          ∃ i : Fin m, Nonempty (G ≃* C.Pi1 (reps i))) := by
  rcases cyclotomic_prescribed_genus_core_proof m hm with
    ⟨p, _, _, _, _, S, _, hbase, hhyp, he0, reps, hcur, hdistinct, hexhaust⟩
  rcases C.hRP2_presentation S hbase with ⟨P⟩
  have hnohom := (rp2_presentation_finite_ab_and_no_hom_int (C.Pi1 S) S P).2
  have hrhs : C.IsRationalHomologySphere S := C.hrhs_of_no_hom_int S hnohom
  have h41 := thm_closed_genus_hyperbolic_zero_euler_proof C S hhyp he0
  have hreps_hyp : ∀ i : Fin m, (reps i).isHyperbolicBase := by
    intro i
    rcases hcur i with ⟨hb_i, _, _, u, _, hperm_i⟩
    have hord_perm : List.Perm (S.cones.map (·.p)) ((reps i).cones.map (·.p)) := by
      have hmap := hperm_i.symm.map Prod.fst
      simpa [SeifertSymbol.conePairs, List.map_map, Function.comp_def] using hmap
    unfold SeifertSymbol.isHyperbolicBase at hhyp ⊢
    rw [← orbifoldEulerChar_eq_of_perm_orders hb_i hord_perm]
    exact hhyp
  refine ⟨S, hhyp, he0, hrhs, reps, ?_, ?_, ?_⟩
  · intro i
    rcases integerLiftData_of_commonUnitRelated (hcur i) with ⟨lift_i⟩
    exact ⟨hcur i, C.instFGPi1 (reps i), C.hPi1_RF (reps i),
      C.hpresentation_lift_prof_iso S (reps i) hhyp he0 (hcur i).2.2.1 lift_i⟩
  · intro i j hiso
    have he_i : (reps i).eulerNumber = 0 := (hcur i).2.2.1
    have he_j : (reps j).eulerNumber = 0 := (hcur j).2.2.1
    have h41_j := (thm_closed_genus_hyperbolic_zero_euler_proof C (reps j)
      (hreps_hyp j) he_j).2.2 (reps i) he_i
    have hde : (reps j).DiscreteEquiv (reps i) := h41_j.mp hiso
    exact hdistinct i j (discreteEquiv_symm hde)
  · intro G _ _ hRF hprof
    rcases h41.1 G hRF hprof with ⟨S', hcurS', ⟨eG⟩⟩
    rcases hexhaust S' hcurS' with ⟨i, hde⟩
    rcases C.hdiscrete_iso_of_equiv (reps i) S' hde with ⟨eS⟩
    exact ⟨i, ⟨eG.trans eS⟩⟩

end BridsonSeifertProfinite.Proofs
