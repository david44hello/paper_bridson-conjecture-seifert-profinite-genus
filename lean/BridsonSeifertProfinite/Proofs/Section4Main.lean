-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import BridsonSeifertProfinite.Proofs.Section4Cyclotomic
public import BridsonSeifertProfinite.Proofs.Section4Presentations
public import BridsonSeifertProfinite.Proofs.Section5
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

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
    rw [← List.sum_ofFn]; congr 1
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
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdvd : (O₁.cones.get i).p ∣ d := dvd_lcmOrders_of_mem (List.get_mem _ _)
  have hp0 : ((O₁.cones.get i).p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (O₁.cones.get i).hp; omega)
  have hmul : ((d / (O₁.cones.get i).p : ℕ) : ℚ) * ((O₁.cones.get i).p : ℚ) = (d : ℚ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  field_simp [hp0]; rw [← hmul]; ring

private lemma euler_abs_eq_of_raw {O₁ O₂ : SeifertSymbol} (raw : RawSeifertScaling O₁ O₂) :
    O₁.eulerNumber = O₂.eulerNumber ∨ O₁.eulerNumber = -O₂.eulerNumber := by
  set d := O₁.lcmOrders
  have hd_pos : 0 < d := lcmOrders_pos O₁
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set E₁ : ℤ := (d : ℤ) * O₁.b + ∑ i : Fin O₁.cones.length,
    ((d / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₁.cones.get i).q : ℤ)
  set E₂ : ℤ := (d : ℤ) * O₂.b + ∑ i : Fin O₁.cones.length,
    ((d / (O₁.cones.get i).p : ℕ) : ℤ) * ((raw.permCones.get (i.cast raw.hlen.symm)).q : ℤ)
  have hE1_Q : (E₁ : ℚ) = (d : ℚ) * (-O₁.eulerNumber) := (cleared_euler_eq_int O₁).symm
  have hE2_Q : (E₂ : ℚ) = (d : ℚ) * (-O₂.eulerNumber) := (cleared_euler_perm_eq raw).symm
  rcases int_eq_or_neg_of_unit_mod_eq E₁ E₂ raw.heuler_mod_two_way with heq | hneg
  · left
    have h1 : (d : ℚ) * (-O₁.eulerNumber) = (d : ℚ) * (-O₂.eulerNumber) := by
      rw [← hE1_Q, ← hE2_Q, heq]
    have h2 := mul_left_cancel₀ hdQ h1
    linarith
  · right
    have h1 : (d : ℚ) * (-O₁.eulerNumber) = -((d : ℚ) * (-O₂.eulerNumber)) := by
      rw [← hE1_Q, ← hE2_Q, hneg]; push_cast; rfl
    have h2 : (d : ℚ) * O₁.eulerNumber = (d : ℚ) * (-O₂.eulerNumber) := by linarith
    exact mul_left_cancel₀ hdQ h2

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
  rcases euler_abs_eq_of_raw raw with heq | hneg
  · have hE_eq : E₁ = E₂ := by
      apply Int.cast_injective (α := ℚ); rw [hE1_Q, hE2_Q, heq]
    have hlam_kap : raw.lam = raw.kap := by
      have h0 : (E₁ : raw.R) * (raw.lam - raw.kap) = 0 := by
        rw [← hE_eq] at hscale_E; linear_combination hscale_E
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
      rw [← hmatch]; exact raw.hperm.symm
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
      apply Int.cast_injective (α := ℚ); rw [hE2_Q, Int.cast_neg, hE1_Q, hneg]; ring
    have hlam_nkap : raw.lam = -raw.kap := by
      have h0 : (E₁ : raw.R) * (raw.lam + raw.kap) = 0 := by
        rw [hE_neg, Int.cast_neg] at hscale_E; linear_combination hscale_E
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
      rw [← hmatch]; exact raw.hperm.symm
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
    rcases euler_abs_eq_of_raw raw with h | h <;> linarith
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
  rw [← lcmOrders_orientationCover S]
  exact raw.hu_coprime

/-! ### Small-Geometry Unconditional Lemmas -/

/-- Unconditional spherical profinite rigidity: if `H` is finite, `G` is residually finite,
and `HasSameFiniteQuotientSet G H`, then `G ≃* H`. -/
theorem iso_of_sameFiniteQuotientSet_of_finite
    (G H : Type) [Group G] [Group H] [Finite H]
    (hRF : IsResiduallyFinite G) (hsame : HasSameFiniteQuotientSet G H) :
    Nonempty (G ≃* H) := by
  obtain ⟨f, hf⟩ := (hsame H).mpr ⟨MonoidHom.id H, Function.surjective_id⟩
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hg1
    obtain ⟨Q, hGQ, hFinQ, φ, hφ⟩ := hRF g hg1
    let _ : Group Q := hGQ
    have : Finite Q := hFinQ
    let φ' : G →* H × Q := f.prod φ
    have : Finite φ'.range := inferInstance
    obtain ⟨ψ, hψ⟩ := (hsame φ'.range).mp ⟨φ'.rangeRestrict, φ'.rangeRestrict_surjective⟩
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype φ'.range := Fintype.ofFinite φ'.range
    let p1 : φ'.range → H := fun r => r.1.1
    have hp1_surj : Function.Surjective p1 := by
      intro h
      obtain ⟨x, hx⟩ := hf h
      exact ⟨φ'.rangeRestrict x, hx⟩
    have hcard_le1 : Fintype.card H ≤ Fintype.card φ'.range :=
      Fintype.card_le_of_surjective p1 hp1_surj
    have hcard_le2 : Fintype.card φ'.range ≤ Fintype.card H :=
      Fintype.card_le_of_surjective ψ hψ
    have hcard : Fintype.card φ'.range = Fintype.card H := le_antisymm hcard_le2 hcard_le1
    have hp1_inj : Function.Injective p1 :=
      ((Fintype.bijective_iff_surjective_and_card p1).mpr ⟨hp1_surj, hcard⟩).1
    have heq_r : φ'.rangeRestrict g = φ'.rangeRestrict 1 := by
      apply hp1_inj
      simp [p1, φ', hg]
    have hq_eq : φ g = 1 := by
      have := congrArg (fun r : φ'.range => r.1.2) heq_r
      simpa [φ'] using this
    exact hφ hq_eq
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hf⟩⟩

private lemma dihedral_conj_zpow {G : Type*} [Group G] (t s : G)
    (hconj : s * t * s⁻¹ = t⁻¹) (k : ℤ) : s * t ^ k = t ^ (-k) * s := by
  have h1 : s * t ^ k * s⁻¹ = (s * t * s⁻¹) ^ k := by simp
  rw [hconj, inv_zpow, ← zpow_neg] at h1
  calc s * t ^ k = s * t ^ k * s⁻¹ * s := by group
    _ = t ^ (-k) * s := by rw [h1]

theorem iso_of_infinite_dihedral {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (D₁ : IsInfiniteDihedral G₁) (D₂ : IsInfiniteDihedral G₂) :
    Nonempty (G₁ ≃* G₂) := by
  let e₁ : ℤ × Bool ≃ G₁ :=
    Equiv.ofBijective (fun p : ℤ × Bool => D₁.t ^ p.1 * if p.2 then D₁.s else 1) D₁.hbij
  let e₂ : ℤ × Bool ≃ G₂ :=
    Equiv.ofBijective (fun p : ℤ × Bool => D₂.t ^ p.1 * if p.2 then D₂.s else 1) D₂.hbij
  let op : (ℤ × Bool) → (ℤ × Bool) → (ℤ × Bool) :=
    fun p q => (p.1 + if p.2 then -q.1 else q.1, xor p.2 q.2)
  have hmul₁ : ∀ p q : ℤ × Bool, e₁ p * e₁ q = e₁ (op p q) := by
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
        _ = D₁.t ^ (k₁ + -k₂) * (if xor true true then D₁.s else 1) := by rw [← zpow_add, hs2]; rfl
  have hmul₂ : ∀ p q : ℤ × Bool, e₂ p * e₂ q = e₂ (op p q) := by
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
        _ = D₂.t ^ (k₁ + -k₂) * (if xor true true then D₂.s else 1) := by rw [← zpow_add, hs2]; rfl
  refine ⟨MulEquiv.mk (e₁.symm.trans e₂) ?_⟩
  intro x y
  rcases e₁.surjective x with ⟨p, rfl⟩
  rcases e₁.surjective y with ⟨q, rfl⟩
  change e₂ (e₁.symm (e₁ p * e₁ q)) = e₂ (e₁.symm (e₁ p)) * e₂ (e₁.symm (e₁ q))
  rw [hmul₁ p q, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hmul₂ p q]

/-! ### Theorem 4.1(a), Theorem 4.1(b), Proposition 4.3, and Corollary 4.4 Proofs -/

theorem thm_closed_genus_rigid_proof (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hnot : ¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0))
    (G : Type) [Group G] [Group.FG G] (hRF : IsResiduallyFinite G)
    (hprof : HasSameFiniteQuotientSet G (SeifertGroup S)) :
    Nonempty (G ≃* SeifertGroup S) := by
  cases hgeom : C.geometry S with
  | spherical =>
    have : Finite (SeifertGroup S) := C.hspherical_finite S hgeom
    exact iso_of_sameFiniteQuotientSet_of_finite G (SeifertGroup S) hRF hprof
  | s2xR =>
    rcases C.hs2xR_models S G hRF hgeom hprof with ⟨⟨ePi⟩⟩ | ⟨⟨dPi⟩, ⟨dG⟩⟩
    · let e1 : Multiplicative ℤ ≃* (Fin 1 → Multiplicative ℤ) :=
        { toFun := fun x _ => x
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by fin_cases i; rfl
          map_mul' := fun _ _ => rfl }
      let ePi1 : SeifertGroup S ≃* (Fin 1 → Multiplicative ℤ) := ePi.trans e1
      have hsame1 : HasSameFiniteQuotientSet G (Fin 1 → Multiplicative ℤ) := by
        intro Q _ _
        rw [hprof Q]
        exact ⟨fun ⟨f, hf⟩ => ⟨f.comp ePi1.symm.toMonoidHom, hf.comp ePi1.symm.surjective⟩,
               fun ⟨g, hg⟩ => ⟨g.comp ePi1.toMonoidHom, hg.comp ePi1.surjective⟩⟩
      rcases iso_zpow_of_sameFiniteQuotientSet_zpow G hRF 1 hsame1 with ⟨eG⟩
      exact ⟨eG.trans ePi1.symm⟩
    · exact iso_of_infinite_dihedral dG dPi
  | flat =>
    rcases C.hflat_recognition S G hRF hgeom hprof with ⟨hfPi, hfG, hab⟩
    exact C.hflat_ab_separates G (SeifertGroup S) hfG hfPi hab
  | nil =>
    have he_ne : S.eulerNumber ≠ 0 := C.hgeom_nil_nonzero S hgeom
    rcases C.hrecognize_nil_or_hyp S G hRF (Or.inl hgeom) hprof with
      ⟨S', ⟨eG⟩, hor, hcov, ⟨raw⟩⟩
    have hde : S.DiscreteEquiv S' := discreteEquiv_of_raw_nonzero he_ne hor hcov raw
    rcases seifertGroup_iso_of_discreteEquiv S S' hde with ⟨eS⟩
    exact ⟨eG.trans eS⟩
  | hyperbolicNonZeroEuler =>
    have he_ne : S.eulerNumber ≠ 0 := (C.hgeom_hyp_nonzero S hgeom).2
    rcases C.hrecognize_nil_or_hyp S G hRF (Or.inr (Or.inl hgeom)) hprof with
      ⟨S', ⟨eG⟩, hor, hcov, ⟨raw⟩⟩
    have hde : S.DiscreteEquiv S' := discreteEquiv_of_raw_nonzero he_ne hor hcov raw
    rcases seifertGroup_iso_of_discreteEquiv S S' hde with ⟨eS⟩
    exact ⟨eG.trans eS⟩
  | hyperbolicZeroEuler =>
    exact (hnot ((C.hgeom_hyp_zero S).mp hgeom)).elim

theorem thm_closed_genus_hyperbolic_zero_euler_proof (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hhyp : S.isHyperbolicBase) (he0 : S.eulerNumber = 0) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      HasSameFiniteQuotientSet G (SeifertGroup S) →
      ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧ Nonempty (G ≃* SeifertGroup S')) ∧
    (∀ u : ℕ, Nat.Coprime u S.lcmOrders →
      ∃ S' : SeifertSymbol,
        S.CommonUnitRelated S' ∧
        S'.base = S.base ∧
        S'.eulerNumber = 0 ∧
        S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) ∧
        Group.FG (SeifertGroup S') ∧
        IsResiduallyFinite (SeifertGroup S') ∧
        HasSameFiniteQuotientSet (SeifertGroup S') (SeifertGroup S)) ∧
    (∀ S' : SeifertSymbol, S'.eulerNumber = 0 →
      (Nonempty (SeifertGroup S' ≃* SeifertGroup S) ↔ S.DiscreteEquiv S')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ hRF hprof
    have hgeom : C.geometry S = .hyperbolicZeroEuler := (C.hgeom_hyp_zero S).mpr ⟨hhyp, he0⟩
    rcases C.hrecognize_nil_or_hyp S G hRF (Or.inr (Or.inr hgeom)) hprof with
      ⟨S', ⟨eG⟩, hor, hcov, ⟨raw⟩⟩
    exact ⟨S', commonUnit_of_raw_zero he0 hor hcov raw, ⟨eG⟩⟩
  · intro u hu
    rcases seifert_common_unit_zero_euler_integrality_proof S he0 u hu with
      ⟨S', hcur, hbase, he', hpairs⟩
    exact ⟨S', hcur, hbase, he', hpairs, SeifertGroup.fg S', C.hSeifert_RF S',
      seifertGroup_sameFiniteQuotients_of_commonUnit S S' hcur⟩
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
    · exact seifertGroup_iso_of_discreteEquiv S S'

theorem prop_nonorientable_example_unconditional_proof :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    (∀ φ : SeifertGroup seifertRP2_14 →* Multiplicative ℤ, ∀ x, φ x = 1) ∧
    (∀ φ : SeifertGroup seifertRP2_23 →* Multiplicative ℤ, ∀ x, φ x = 1) := by
  have harith := nonorientable_example_arithmetic_and_no_surj_int_proof.{0}
  have hprof : HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) :=
    seifertGroup_sameFiniteQuotients_of_commonUnit seifertRP2_14 seifertRP2_23 harith.2.2.2.2.1
  have h14 := harith.2.2.2.2.2.2 (SeifertGroup seifertRP2_14) seifertRP2_14
    (SeifertGroup.rp2Presentation seifertRP2_14 rfl)
  have h23 := harith.2.2.2.2.2.2 (SeifertGroup seifertRP2_23) seifertRP2_23
    (SeifertGroup.rp2Presentation seifertRP2_23 rfl)
  exact ⟨hprof, h14.1, h23.1, h14.2, h23.2⟩

theorem prop_nonorientable_example_proof (C : ClosedSeifertSystem) :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    ¬ Nonempty (SeifertGroup seifertRP2_23 ≃* SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    ¬ C.FibresOverCircle seifertRP2_14 ∧
    ¬ C.FibresOverCircle seifertRP2_23 := by
  have hunc := prop_nonorientable_example_unconditional_proof
  have harith := nonorientable_example_arithmetic_and_no_surj_int_proof.{0}
  have hhyp14 : seifertRP2_14.isHyperbolicBase := by
    unfold SeifertSymbol.isHyperbolicBase; rw [harith.1]; norm_num
  have h41b := (thm_closed_genus_hyperbolic_zero_euler_proof C seifertRP2_14 hhyp14 harith.2.2.1).2.2
    seifertRP2_23 harith.2.2.2.1
  have hnoniso : ¬ Nonempty (SeifertGroup seifertRP2_23 ≃* SeifertGroup seifertRP2_14) := by
    rw [h41b]; exact harith.2.2.2.2.2.1
  have hnofib : ∀ S, (∀ φ : SeifertGroup S →* Multiplicative ℤ, ∀ x, φ x = 1) →
      ¬ C.FibresOverCircle S := by
    intro S htriv hfib
    rcases C.hfibres_surj_int S hfib with ⟨φ, hsurj⟩
    rcases hsurj (Multiplicative.ofAdd (1 : ℤ)) with ⟨x, hx⟩
    rw [htriv φ x] at hx
    have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd hx
    omega
  exact ⟨hunc.1, hnoniso, hunc.2.1, hunc.2.2.1, hnofib _ hunc.2.2.2.1, hnofib _ hunc.2.2.2.2⟩

theorem cor_prescribed_proof (C : ClosedSeifertSystem) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : SeifertSymbol,
      S.isHyperbolicBase ∧
      S.eulerNumber = 0 ∧
      C.IsRationalHomologySphere S ∧
      ∃ reps : Fin m → SeifertSymbol,
        (∀ i : Fin m, S.CommonUnitRelated (reps i) ∧
          Group.FG (SeifertGroup (reps i)) ∧
          IsResiduallyFinite (SeifertGroup (reps i)) ∧
          HasSameFiniteQuotientSet (SeifertGroup (reps i)) (SeifertGroup S)) ∧
        (∀ i j : Fin m, Nonempty (SeifertGroup (reps i) ≃* SeifertGroup (reps j)) → i = j) ∧
        (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
          HasSameFiniteQuotientSet G (SeifertGroup S) →
          ∃ i : Fin m, Nonempty (G ≃* SeifertGroup (reps i))) := by
  rcases cyclotomic_prescribed_genus_core_proof m hm with
    ⟨p, _, _, _, _, S, _, hbase, hhyp, he0, reps, hcur, hdistinct, hexhaust⟩
  have hnohom := (rp2_presentation_finite_ab_and_no_hom_int (SeifertGroup S) S
    (SeifertGroup.rp2Presentation S hbase)).2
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
    exact ⟨hcur i, SeifertGroup.fg (reps i), C.hSeifert_RF (reps i),
      seifertGroup_sameFiniteQuotients_of_commonUnit S (reps i) (hcur i)⟩
  · intro i j hiso
    have he_i : (reps i).eulerNumber = 0 := (hcur i).2.2.1
    have he_j : (reps j).eulerNumber = 0 := (hcur j).2.2.1
    have h41_j := (thm_closed_genus_hyperbolic_zero_euler_proof C (reps j)
      (hreps_hyp j) he_j).2.2 (reps i) he_i
    exact hdistinct i j (discreteEquiv_symm (h41_j.mp hiso))
  · intro G _ _ hRF hprof
    rcases h41.1 G hRF hprof with ⟨S', hcurS', ⟨eG⟩⟩
    rcases hexhaust S' hcurS' with ⟨i, hde⟩
    rcases seifertGroup_iso_of_discreteEquiv (reps i) S' hde with ⟨eS⟩
    exact ⟨i, ⟨eG.trans eS⟩⟩

end BridsonSeifertProfinite.Proofs
