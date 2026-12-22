-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### Helper Lemmas for Seifert Symbols -/

theorem dvd_lcmOrders_of_mem {S : SeifertSymbol} {c : ConeData} (hc : c ∈ S.cones) :
    c.p ∣ S.lcmOrders := by
  unfold SeifertSymbol.lcmOrders
  generalize S.cones = L at hc ⊢
  induction L with
  | nil => cases hc
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | ht
    · exact Nat.dvd_lcm_left c.p _
    · exact dvd_trans (ih ht) (Nat.dvd_lcm_right a.p _)

theorem lcmOrders_pos (S : SeifertSymbol) : 0 < S.lcmOrders := by
  unfold SeifertSymbol.lcmOrders
  induction S.cones with
  | nil => exact Nat.zero_lt_one
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact Nat.lcm_pos (Nat.lt_trans Nat.zero_lt_one a.hp) ih

theorem lcmOrders_orientationCover (S : SeifertSymbol) :
    S.orientationCover.lcmOrders = S.lcmOrders := by
  unfold SeifertSymbol.orientationCover
  cases hbase : S.base with
  | orientable g => rfl
  | nonorientable g hpos =>
    simp only [SeifertSymbol.lcmOrders, List.foldr_append]
    have hfold : ∀ (L : List ConeData) (init : ℕ),
        L.foldr (fun c acc => Nat.lcm c.p acc) init =
          Nat.lcm (L.foldr (fun c acc => Nat.lcm c.p acc) 1) init := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons a t ih =>
        intro init
        simp only [List.foldr_cons]
        rw [ih, ih 1, Nat.lcm_one_right, Nat.lcm_assoc]
    rw [hfold, Nat.lcm_self]

theorem conePairs_negate_eq (S : SeifertSymbol) :
    S.negate.conePairs = S.cones.map (fun c => (c.p, c.p - c.q)) := by
  simp [SeifertSymbol.negate, SeifertSymbol.conePairs, ConeData.negate]

theorem eulerNumber_negate (S : SeifertSymbol) :
    S.negate.eulerNumber = -S.eulerNumber := by
  unfold SeifertSymbol.eulerNumber SeifertSymbol.negate
  simp only [List.map_map, Function.comp_def, ConeData.negate]
  have hsum : (S.cones.map (fun c => ((c.p - c.q : ℕ) : ℚ) / (c.p : ℚ))).sum =
      (S.cones.length : ℚ) - (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum := by
    induction S.cones with
    | nil => simp
    | cons c t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hp0 : (c.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := c.hp; omega)
      have hsub : ((c.p - c.q : ℕ) : ℚ) = (c.p : ℚ) - (c.q : ℚ) :=
        Nat.cast_sub (Nat.le_of_lt c.hq_lt)
      rw [ih, hsub, sub_div, div_self hp0]
      ring
  rw [hsum]
  push_cast
  ring

theorem orbifoldEulerChar_eq_of_perm_orders {S₁ S₂ : SeifertSymbol}
    (hbase : S₁.base = S₂.base)
    (hperm : List.Perm (S₁.cones.map (·.p)) (S₂.cones.map (·.p))) :
    S₁.orbifoldEulerChar = S₂.orbifoldEulerChar := by
  unfold SeifertSymbol.orbifoldEulerChar
  rw [hbase]
  have hmap : List.Perm (S₁.cones.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ)))
      (S₂.cones.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ))) := by
    have := hperm.map (fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ))
    simpa [List.map_map, Function.comp_def] using this
  rw [hmap.sum_eq]

theorem eulerNumber_eq_iff_b_eq_of_perm_conePairs {S₁ S₂ : SeifertSymbol}
    (hperm : List.Perm S₁.conePairs S₂.conePairs) :
    S₁.eulerNumber = S₂.eulerNumber ↔ S₁.b = S₂.b := by
  unfold SeifertSymbol.eulerNumber
  have hsum : (S₁.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
      (S₂.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum := by
    have := (hperm.map (fun pq : ℕ × ℕ => (pq.2 : ℚ) / (pq.1 : ℚ))).sum_eq
    simpa [SeifertSymbol.conePairs, List.map_map, Function.comp_def] using this
  rw [hsum]
  constructor
  · intro h
    have hb : (S₁.b : ℚ) = (S₂.b : ℚ) := by linarith
    exact Int.cast_injective hb
  · intro h
    rw [h]

theorem coneData_ext {c₁ c₂ : ConeData} (hp : c₁.p = c₂.p) (hq : c₁.q = c₂.q) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at hp hq; subst hp; subst hq; rfl

theorem discreteEquiv_symm {S₁ S₂ : SeifertSymbol} (h : S₁.DiscreteEquiv S₂) :
    S₂.DiscreteEquiv S₁ := by
  rcases h with ⟨hbase, ⟨hb, hp⟩ | ⟨hb, hp⟩⟩
  · exact ⟨hbase.symm, Or.inl ⟨hb.symm, hp.symm⟩⟩
  · refine ⟨hbase.symm, Or.inr ⟨?_, ?_⟩⟩
    · have hlen : S₁.cones.length = S₂.cones.length := by
        have := hp.length_eq
        simpa [SeifertSymbol.negate, SeifertSymbol.conePairs] using this
      simp only [SeifertSymbol.negate] at hb ⊢
      omega
    · have hinv : ∀ c : ConeData, (c.p, c.p - (c.p - c.q)) = (c.p, c.q) := by
        intro c
        exact Prod.ext rfl (Nat.sub_sub_self (Nat.le_of_lt c.hq_lt))
      have hmap := hp.symm.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2))
      have hL : S₂.conePairs.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2)) = S₂.negate.conePairs := by
        simp [SeifertSymbol.conePairs, SeifertSymbol.negate, ConeData.negate, List.map_map,
          Function.comp_def]
      have hR : S₁.negate.conePairs.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2)) = S₁.conePairs := by
        simp only [SeifertSymbol.conePairs, SeifertSymbol.negate, ConeData.negate, List.map_map,
          Function.comp_def]
        exact List.map_congr_left (fun c _ => hinv c)
      rw [hL, hR] at hmap
      exact hmap

/-! ### Section 4.1: Sign-Action Normal Generation = Ordinary Finite Generation -/

theorem cyclic_kernel_sign_fg_and_z_iso_proof
    (G : Type*) [Group G] (K : Subgroup G)
    (hsign : ∀ g : G, (∀ x ∈ K, g * x * g⁻¹ = x) ∨ (∀ x ∈ K, g * x * g⁻¹ = x⁻¹))
    (S : Finset G) (hS : (S : Set G) ⊆ K)
    (hnorm : ∀ x ∈ K, x ∈ Subgroup.normalClosure (S : Set G)) :
    K = Subgroup.closure (S : Set G) ∧ K.FG := by
  have hcl_le_K : Subgroup.closure (S : Set G) ≤ K := (Subgroup.closure_le K).mpr hS
  have hnorm_le_cl : Subgroup.normalClosure (S : Set G) ≤ Subgroup.closure (S : Set G) := by
    have hnormal : (Subgroup.closure (S : Set G)).Normal := by
      constructor
      intro n hn g
      have hnK : n ∈ K := hcl_le_K hn
      rcases hsign g with h1 | h2
      · rw [h1 n hnK]; exact hn
      · rw [h2 n hnK]; exact Subgroup.inv_mem _ hn
    exact Subgroup.normalClosure_le_normal Subgroup.subset_closure
  have hEq : K = Subgroup.closure (S : Set G) :=
    le_antisymm (fun x hx => hnorm_le_cl (hnorm x hx)) hcl_le_K
  exact ⟨hEq, (Subgroup.fg_iff K).mpr ⟨(S : Set G), hEq.symm, Finset.finite_toSet S⟩⟩

/-! ### Section 4.1: Crystallographic Cocycle Averaging -/

theorem lattice_cocycle_coboundary_proof
    (F : Type*) [Group F] [Fintype F]
    (V : Type*) [AddCommGroup V] [Module ℚ V] [DistribMulAction F V]
    [SMulCommClass F ℚ V]
    (c : F → F → V)
    (hcocycle : ∀ x y z : F, c x y + c (x * y) z = x • c y z + c x (y * z)) :
    let t : F → V := fun x => ((Fintype.card F : ℚ)⁻¹) • ∑ z : F, c x z
    ∀ x y : F, t x + x • t y - t (x * y) = c x y := by
  intro t x y
  have hcard_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_eq : ∑ z : F, (c x y + c (x * y) z) = ∑ z : F, (x • c y z + c x (y * z)) :=
    Finset.sum_congr rfl (fun z _ => hcocycle x y z)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ] at hsum_eq
  have hsmul_pull : ∑ z : F, x • c y z = x • ∑ z : F, c y z := by
    induction (Finset.univ : Finset F) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, smul_add, ih]
  rw [hsmul_pull] at hsum_eq
  have hshift : ∑ z : F, c x (y * z) = ∑ z : F, c x z :=
    Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun _ => rfl)
  rw [hshift] at hsum_eq
  have hdiff : (Fintype.card F : ℚ) • c x y =
      ∑ z : F, c x z + x • ∑ z : F, c y z - ∑ z : F, c (x * y) z := by
    rw [eq_sub_iff_add_eq, add_comm (∑ z : F, c x z), ← hsum_eq]
  change ((Fintype.card F : ℚ)⁻¹) • ∑ z : F, c x z +
      x • (((Fintype.card F : ℚ)⁻¹) • ∑ z : F, c y z) -
      ((Fintype.card F : ℚ)⁻¹) • ∑ z : F, c (x * y) z = c x y
  rw [smul_comm x ((Fintype.card F : ℚ)⁻¹), ← smul_add, ← smul_sub, ← hdiff,
    smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

/-! ### Section 4.2: Torsion-Free Seifert Extension Constraints -/

theorem torsion_free_seifert_extension_constraints_proof
    (G : Type*) [Group G]
    (htf : ∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (z : G) :
    (∀ g : G, g * z * g⁻¹ = z⁻¹ → g ^ 2 ∈ Subgroup.zpowers z → g = 1) ∧
    (∀ (a : G) (p q c : ℕ), a * z = z * a → a ^ p = z ^ (-(q : ℤ)) →
      c ∣ p → c ∣ q → 0 < c → a ^ (p / c) * z ^ (q / c) = 1) := by
  constructor
  · intro g hinv hg2
    rcases hg2 with ⟨k, hk⟩
    have hconj_zpow : g * z ^ k * g⁻¹ = (z ^ k)⁻¹ := by
      have h1 : g * z ^ k * g⁻¹ = (g * z * g⁻¹) ^ k := by simp
      rw [h1, hinv, inv_zpow]
    have hcomm : g * g ^ 2 * g⁻¹ = g ^ 2 := by group
    rw [← hk] at hcomm
    have hg2_inv : g ^ 2 = (g ^ 2)⁻¹ := by
      rw [← hk]
      calc z ^ k = g * z ^ k * g⁻¹ := hcomm.symm
        _ = (z ^ k)⁻¹ := hconj_zpow
    have hg4 : g ^ 4 = 1 := by
      have h1 : g ^ 2 * g ^ 2 = 1 := by
        calc g ^ 2 * g ^ 2 = g ^ 2 * (g ^ 2)⁻¹ := by rw [← hg2_inv]
          _ = 1 := mul_inv_cancel _
      calc g ^ 4 = g ^ (2 + 2) := rfl
        _ = g ^ 2 * g ^ 2 := pow_add g 2 2
        _ = 1 := h1
    exact htf g 4 (by decide) hg4
  · intro a p q c hcomm hrel hcp hcq hcpos
    have hcomm_pow : Commute (a ^ (p / c)) (z ^ (q / c)) :=
      (Commute.pow_left hcomm (p / c)).pow_right (q / c)
    have hpow : (a ^ (p / c) * z ^ (q / c)) ^ c = 1 := by
      rw [hcomm_pow.mul_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel hcp,
        Nat.div_mul_cancel hcq, hrel, ← zpow_natCast z q, ← zpow_add, neg_add_cancel, zpow_zero]
    exact htf _ c hcpos hpow

/-! ### Section 4.3: Residue Scaling `(eq:seifert-scale)` and Nonorientable Double-Cover Halving -/

theorem seifert_residue_scaling_and_nonorientable_halving_proof :
    (∀ {R : Type*} [CommRing R] {r : ℕ}
      (p q q' : Fin r → ℕ) (m k t : Fin r → R) (b b' lam kap : R) (d : ℕ),
      (∀ i, p i ∣ d) →
      (∀ i, (p i : R) * m i = k i * (q' i : R) - lam * (q i : R)) →
      (∀ i, k i = kap + (p i : R) * t i) →
      (∑ i, m i) - lam * b = -kap * b' + ∑ i, t i * (q' i : R) →
      (∀ i, ∃ s : R, lam * (q i : R) - kap * (q' i : R) = (p i : R) * s) ∧
      lam * ((d : R) * b + ∑ i, ((d / p i : ℕ) : R) * (q i : R)) =
        kap * ((d : R) * b' + ∑ i, ((d / p i : ℕ) : R) * (q' i : R))) ∧
    (∀ S : SeifertSymbol, S.base.isOrientable = false →
      S.orientationCover.orbifoldEulerChar = 2 * S.orbifoldEulerChar ∧
      S.orientationCover.eulerNumber = 2 * S.eulerNumber) ∧
    (∀ {α : Type*} [DecidableEq α] (L₁ L₂ : List α),
      List.Perm (L₁ ++ L₁) (L₂ ++ L₂) → List.Perm L₁ L₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ r p q q' m k t b b' lam kap d hdvd hcone hk hsurf
    have hdiff : ∀ i : Fin r,
        lam * (q i : R) - kap * (q' i : R) = (p i : R) * (t i * (q' i : R) - m i) := by
      intro i
      have h1 := hcone i
      rw [hk i] at h1
      linear_combination h1
    refine ⟨fun i => ⟨t i * (q' i : R) - m i, hdiff i⟩, ?_⟩
    have hterm : ∀ i : Fin r,
        ((d / p i : ℕ) : R) * (lam * (q i : R) - kap * (q' i : R)) =
          (d : R) * (t i * (q' i : R) - m i) := by
      intro i
      rw [hdiff i, ← mul_assoc]
      have hmul : ((d / p i : ℕ) : R) * (p i : R) = (d : R) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (hdvd i)]
      rw [hmul]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin r))) rfl (fun i _ => hterm i)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hsum' : lam * ∑ i : Fin r, ((d / p i : ℕ) : R) * (q i : R) -
        kap * ∑ i : Fin r, ((d / p i : ℕ) : R) * (q' i : R) =
        (d : R) * (∑ i : Fin r, t i * (q' i : R) - ∑ i : Fin r, m i) := by
      have hL1 : ∑ i : Fin r, ((d / p i : ℕ) : R) * (lam * (q i : R)) =
          lam * ∑ i : Fin r, ((d / p i : ℕ) : R) * (q i : R) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hL2 : ∑ i : Fin r, ((d / p i : ℕ) : R) * (kap * (q' i : R)) =
          kap * ∑ i : Fin r, ((d / p i : ℕ) : R) * (q' i : R) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [← hL1, ← hL2, mul_sub]
      exact hsum
    have hsurf' : (∑ i : Fin r, t i * (q' i : R)) - ∑ i : Fin r, m i =
        kap * b' - lam * b := by
      linear_combination -hsurf
    rw [hsurf'] at hsum'
    linear_combination hsum'
  · intro S hnon
    cases hbase : S.base with
    | orientable g => simp [hbase, BaseSurface.isOrientable] at hnon
    | nonorientable g hpos =>
      unfold SeifertSymbol.orientationCover SeifertSymbol.orbifoldEulerChar
        SeifertSymbol.eulerNumber
      simp only [hbase, BaseSurface.eulerChar, List.map_append, List.sum_append]
      have hg : ((g - 1 : ℕ) : ℚ) = (g : ℚ) - 1 := Nat.cast_sub hpos
      push_cast
      rw [hg]
      constructor <;> ring
  · intro α _ L₁ L₂ hperm
    rw [List.perm_iff_count] at hperm ⊢
    intro a
    have h := hperm a
    simp only [List.count_append] at h
    omega

/-! ### Section 4.3: Zero-Euler Common-Unit Integrality -/

theorem seifert_common_unit_zero_euler_integrality_proof
    (S : SeifertSymbol) (he0 : S.eulerNumber = 0)
    (u : ℕ) (hu : Nat.Coprime u S.lcmOrders) :
    ∃ S' : SeifertSymbol,
      S.CommonUnitRelated S' ∧
      S'.base = S.base ∧
      S'.eulerNumber = 0 ∧
      S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) := by
  have hcop : ∀ c ∈ S.cones, Nat.Coprime u c.p := fun c hc =>
    hu.coprime_dvd_right (dvd_lcmOrders_of_mem hc)
  have hmod_cop : ∀ c ∈ S.cones, Nat.Coprime c.p ((u * c.q) % c.p) := by
    intro c hc
    have h1 : Nat.Coprime c.p (u * c.q) := (hcop c hc).symm.mul_right c.hcoprime
    change Nat.gcd c.p ((u * c.q) % c.p) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact h1
  have hmod_pos : ∀ c ∈ S.cones, 0 < (u * c.q) % c.p := by
    intro c hc
    by_contra h0
    have hzero : (u * c.q) % c.p = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := hmod_cop c hc
    rw [hzero, Nat.coprime_zero_right] at h1
    have := c.hp
    omega
  -- Build scaled cones list cleanly
  let mkCone : ∀ c ∈ S.cones, ConeData := fun c hc =>
    { p := c.p
      q := (u * c.q) % c.p
      hp := c.hp
      hq_pos := hmod_pos c hc
      hq_lt := Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one c.hp)
      hcoprime := hmod_cop c hc }
  let scaledCones : List ConeData := S.cones.attach.map (fun ⟨c, hc⟩ => mkCone c hc)
  have hscaled_pairs : scaledCones.map (fun c => (c.p, c.q)) =
      S.cones.map (fun c => (c.p, (u * c.q) % c.p)) := by
    simp [scaledCones, mkCone, List.map_map, Function.comp_def]
  -- Show the rational sum ∑ (u * q_i % p_i) / p_i is an integer
  have hsum_int : ∃ k : ℤ,
      (scaledCones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum = (k : ℚ) := by
    have horig : (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum = -(S.b : ℚ) := by
      unfold SeifertSymbol.eulerNumber at he0
      linarith
    have hdiff_int : ∀ c ∈ S.cones,
        (((u * c.q) % c.p : ℕ) : ℚ) / (c.p : ℚ) =
          (u : ℚ) * ((c.q : ℚ) / (c.p : ℚ)) - (((u * c.q) / c.p : ℕ) : ℚ) := by
      intro c _
      have hp0 : (c.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := c.hp; omega)
      have hdiv : ((u * c.q : ℕ) : ℚ) =
          ((c.p : ℕ) : ℚ) * (((u * c.q) / c.p : ℕ) : ℚ) + (((u * c.q) % c.p : ℕ) : ℚ) := by
        exact_mod_cast (Nat.div_add_mod (u * c.q) c.p).symm
      rw [Nat.cast_mul] at hdiv
      field_simp [hp0]
      linarith
    have hmap_eq : (scaledCones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
        (S.cones.map (fun c => (u : ℚ) * ((c.q : ℚ) / (c.p : ℚ)) -
          (((u * c.q) / c.p : ℕ) : ℚ))).sum := by
      have : scaledCones.map (fun c => (c.q : ℚ) / (c.p : ℚ)) =
          S.cones.attach.map (fun ⟨c, _⟩ => (((u * c.q) % c.p : ℕ) : ℚ) / (c.p : ℚ)) := by
        simp [scaledCones, mkCone, List.map_map, Function.comp_def]
      rw [this]
      have hcongr : S.cones.attach.map (fun ⟨c, _⟩ => (((u * c.q) % c.p : ℕ) : ℚ) / (c.p : ℚ)) =
          S.cones.attach.map (fun ⟨c, _⟩ =>
            (u : ℚ) * ((c.q : ℚ) / (c.p : ℚ)) - (((u * c.q) / c.p : ℕ) : ℚ)) :=
        List.map_congr_left (fun ⟨c, hc⟩ _ => hdiff_int c hc)
      rw [hcongr]
      have hattach : (S.cones.attach.map (fun ⟨c, _⟩ =>
          (u : ℚ) * ((c.q : ℚ) / (c.p : ℚ)) - (((u * c.q) / c.p : ℕ) : ℚ))) =
          S.cones.map (fun c =>
            (u : ℚ) * ((c.q : ℚ) / (c.p : ℚ)) - (((u * c.q) / c.p : ℕ) : ℚ)) := by
        simp
      rw [hattach]
    have hsum_sub : ∀ (L : List ConeData),
        (L.map (fun c => (u : ℚ) * ((c.q : ℚ) / (c.p : ℚ)) -
          (((u * c.q) / c.p : ℕ) : ℚ))).sum =
        (u : ℚ) * (L.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum -
          ((L.map (fun c => (u * c.q) / c.p)).sum : ℕ) := by
      intro L
      induction L with
      | nil => simp
      | cons c t ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [ih]
        ring
    rw [hmap_eq, hsum_sub, horig]
    refine ⟨-(u : ℤ) * S.b - ((S.cones.map (fun c => (u * c.q) / c.p)).sum : ℤ), ?_⟩
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring
  rcases hsum_int with ⟨k, hk⟩
  let S' : SeifertSymbol := { b := -k, base := S.base, cones := scaledCones }
  have he' : S'.eulerNumber = 0 := by
    unfold SeifertSymbol.eulerNumber
    change -(((-k : ℤ) : ℚ) + (scaledCones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum) = 0
    rw [hk]
    push_cast
    ring
  refine ⟨S', ⟨rfl, he0, he', u, hu, ?_⟩, rfl, he', hscaled_pairs⟩
  rw [SeifertSymbol.conePairs, hscaled_pairs]

/-! ### Proposition 4.3: Concrete Arithmetic, Finite Abelianization, and `Hom(G, ℤ) = 0` -/

theorem rp2_presentation_finite_ab_and_no_hom_int
    (G : Type*) [Group G] (S : SeifertSymbol)
    (P : IsRP2SeifertPresentation G S) :
    Finite (Abelianization G) ∧ ∀ φ : G →* Multiplicative ℤ, ∀ x : G, φ x = 1 := by
  let ab : G →* Abelianization G := Abelianization.of
  have hab_surj : Function.Surjective ab := QuotientGroup.mk_surjective
  -- 1. Order of ab P.h divides 2
  have hh2 : (ab P.h) ^ 2 = 1 := by
    have hc : ab (P.c * P.h * P.c⁻¹) = ab P.h⁻¹ := congrArg ab P.hconj
    simp only [map_mul, map_inv] at hc
    have hcomm : ab P.c * ab P.h * (ab P.c)⁻¹ = ab P.h := by
      rw [mul_comm (ab P.c) (ab P.h), mul_assoc, mul_inv_cancel, mul_one]
    rw [hcomm] at hc
    calc (ab P.h) ^ 2 = ab P.h * ab P.h := sq _
      _ = ab P.h * (ab P.h)⁻¹ := by nth_rw 2 [hc]
      _ = 1 := mul_inv_cancel _
  -- 2. Order of ab (P.a i) divides 2 * p_i
  have ha_pow : ∀ i : Fin S.cones.length, (ab (P.a i)) ^ (2 * (S.cones.get i).p) = 1 := by
    intro i
    have h1 := congrArg ab (P.hcone i)
    simp only [map_pow, map_zpow] at h1
    rw [mul_comm 2, pow_mul, h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hh2, one_zpow]
  -- 3. Order of ab P.c divides 4 * S.lcmOrders
  let d := S.lcmOrders
  have hd_pos : 0 < d := lcmOrders_pos S
  have ha_pow_2d : ∀ i : Fin S.cones.length, (ab (P.a i)) ^ (2 * d) = 1 := by
    intro i
    have hdvd : (S.cones.get i).p ∣ d := dvd_lcmOrders_of_mem (List.get_mem _ _)
    rcases hdvd with ⟨k, hk⟩
    have : 2 * d = (2 * (S.cones.get i).p) * k := by rw [hk]; ring
    rw [this, pow_mul, ha_pow i, one_pow]
  have hprod_pow : (ab (List.ofFn P.a).prod) ^ (2 * d) = 1 := by
    have hmap : ab (List.ofFn P.a).prod = (List.ofFn (fun i => ab (P.a i))).prod := by
      rw [map_list_prod, List.map_ofFn]; rfl
    rw [hmap]
    have hlist : ∀ (L : List (Abelianization G)),
        (∀ x ∈ L, x ^ (2 * d) = 1) → L.prod ^ (2 * d) = 1 := by
      intro L hL
      induction L with
      | nil => simp
      | cons x t ih =>
        simp only [List.prod_cons, mul_pow]
        rw [hL x (List.mem_cons_self ..), ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)), one_mul]
    apply hlist
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact ha_pow_2d i
  have hc_pow : (ab P.c) ^ (4 * d) = 1 := by
    have hsurf := congrArg ab P.hsurf
    simp only [map_mul, map_pow, map_zpow] at hsurf
    have h2d := congrArg (· ^ (2 * d)) hsurf
    rw [mul_pow, hprod_pow, one_mul, ← pow_mul] at h2d
    have h4 : 2 * (2 * d) = 4 * d := by ring
    rw [h4] at h2d
    have hrhs : (ab P.h ^ S.b) ^ (2 * d) = 1 := by
      rw [← zpow_natCast (ab P.h ^ S.b) (2 * d), ← zpow_mul]
      have : S.b * ↑(2 * d) = (2 : ℤ) * (S.b * (d : ℤ)) := by push_cast; ring
      rw [this, zpow_mul, zpow_two, ← sq, hh2, one_zpow]
    rw [hrhs] at h2d
    exact h2d
  -- 4. Surjection from finite product ZMod 2 × ZMod (4 * d) × ∀ i, ZMod (2 * p_i) onto Abelianization G
  let Dom := Multiplicative (ZMod 2) × Multiplicative (ZMod (4 * d)) ×
    (∀ i : Fin S.cones.length, Multiplicative (ZMod (2 * (S.cones.get i).p)))
  have : NeZero (4 * d) := ⟨by omega⟩
  have : ∀ i : Fin S.cones.length, NeZero (2 * (S.cones.get i).p) := fun i =>
    ⟨by have := (S.cones.get i).hp; omega⟩
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have : Finite (Multiplicative (ZMod (4 * d))) := Finite.of_equiv (ZMod (4 * d)) Multiplicative.ofAdd
  have : ∀ i : Fin S.cones.length, Finite (Multiplicative (ZMod (2 * (S.cones.get i).p))) :=
    fun i => Finite.of_equiv (ZMod (2 * (S.cones.get i).p)) Multiplicative.ofAdd
  have : Finite Dom := by infer_instance
  let fH : Multiplicative (ZMod 2) →* Abelianization G :=
    { toFun := fun x => (ab P.h) ^ (ZMod.val (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y => by
        change (ab P.h) ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
          (ab P.h) ^ (Multiplicative.toAdd x).val * (ab P.h) ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, ← pow_add]
        have := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 2
        nth_rw 2 [← this]
        rw [pow_add, pow_mul, hh2, one_pow, one_mul] }
  let fC : Multiplicative (ZMod (4 * d)) →* Abelianization G :=
    { toFun := fun x => (ab P.c) ^ (ZMod.val (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y => by
        change (ab P.c) ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
          (ab P.c) ^ (Multiplicative.toAdd x).val * (ab P.c) ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, ← pow_add]
        have := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) (4 * d)
        nth_rw 2 [← this]
        rw [pow_add, pow_mul, hc_pow, one_pow, one_mul] }
  let fA : ∀ i : Fin S.cones.length,
      Multiplicative (ZMod (2 * (S.cones.get i).p)) →* Abelianization G := fun i =>
    { toFun := fun x => (ab (P.a i)) ^ (ZMod.val (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y => by
        change (ab (P.a i)) ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
          (ab (P.a i)) ^ (Multiplicative.toAdd x).val * (ab (P.a i)) ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, ← pow_add]
        have := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)
          (2 * (S.cones.get i).p)
        nth_rw 2 [← this]
        rw [pow_add, pow_mul, ha_pow i, one_pow, one_mul] }
  let Φ : Dom →* Abelianization G :=
    { toFun := fun x => fH x.1 * fC x.2.1 * ∏ i : Fin S.cones.length, fA i (x.2.2 i)
      map_one' := by simp [fH, fC, fA]
      map_mul' := fun x y => by
        change fH (x.1 * y.1) * fC (x.2.1 * y.2.1) *
            ∏ i : Fin S.cones.length, fA i (x.2.2 i * y.2.2 i) =
          (fH x.1 * fC x.2.1 * ∏ i : Fin S.cones.length, fA i (x.2.2 i)) *
          (fH y.1 * fC y.2.1 * ∏ i : Fin S.cones.length, fA i (y.2.2 i))
        simp only [map_mul, Finset.prod_mul_distrib]
        ac_rfl }
  have hΦ_surj : Function.Surjective Φ := by
    have hrange_top : Φ.range = ⊤ := by
      rw [eq_top_iff]
      have hgen_ab : Subgroup.closure (ab '' ({P.h, P.c} ∪ Set.range P.a)) = ⊤ := by
        rw [← MonoidHom.map_closure, P.hgen]
        rw [eq_top_iff]
        intro y _
        rcases hab_surj y with ⟨x, rfl⟩
        exact ⟨x, trivial, rfl⟩
      rw [← hgen_ab, Subgroup.closure_le]
      rintro y ⟨x, hx, rfl⟩
      rcases hx with (rfl | rfl) | ⟨i, rfl⟩
      · refine ⟨(Multiplicative.ofAdd (1 : ZMod 2), 1, 1), ?_⟩
        have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
        simp [Φ, fH, fC, fA, h1]
      · refine ⟨(1, Multiplicative.ofAdd (1 : ZMod (4 * d)), 1), ?_⟩
        have h1 : (1 : ZMod (4 * d)).val = 1 := by
          have : 1 < 4 * d := by omega
          have : Fact (1 < 4 * d) := ⟨this⟩
          exact ZMod.val_one (4 * d)
        simp [Φ, fH, fC, fA, h1]
      · let e_i : ∀ j : Fin S.cones.length, Multiplicative (ZMod (2 * (S.cones.get j).p)) :=
          Pi.mulSingle (M := fun j => Multiplicative (ZMod (2 * (S.cones.get j).p))) i
            (Multiplicative.ofAdd (1 : ZMod (2 * (S.cones.get i).p)))
        refine ⟨(1, 1, e_i), ?_⟩
        have h1 : (1 : ZMod (2 * (S.cones.get i).p)).val = 1 := by
          have : 1 < 2 * (S.cones.get i).p := by have := (S.cones.get i).hp; omega
          have : Fact (1 < 2 * (S.cones.get i).p) := ⟨this⟩
          exact ZMod.val_one (2 * (S.cones.get i).p)
        have hprod : ∏ j : Fin S.cones.length, fA j (e_i j) = ab (P.a i) := by
          rw [Finset.prod_eq_single i]
          · simp [e_i, fA, h1]
          · intro j _ hji
            simp [e_i, Pi.mulSingle_eq_of_ne hji, fA]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        simp [Φ, fH, fC, hprod]
    exact MonoidHom.range_eq_top.mp hrange_top
  have hfin : Finite (Abelianization G) := Finite.of_surjective Φ hΦ_surj
  refine ⟨hfin, ?_⟩
  intro φ x
  let ψ : Abelianization G →* Multiplicative ℤ := Abelianization.lift φ
  have hval : φ x = ψ (ab x) := by simp [ψ, ab]
  rw [hval]
  have hord := orderOf_pos (ab x)
  have hpow1 : (ψ (ab x)) ^ orderOf (ab x) = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  -- In Multiplicative ℤ, y^n = 1 with n > 0 implies y = 1
  have hz : (orderOf (ab x) : ℤ) * Multiplicative.toAdd (ψ (ab x)) = 0 := by
    have hadd := congrArg Multiplicative.toAdd hpow1
    simpa [toAdd_pow, nsmul_eq_mul] using hadd
  have hne : (orderOf (ab x) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hord)
  have h0 : Multiplicative.toAdd (ψ (ab x)) = 0 := (mul_eq_zero.mp hz).resolve_left hne
  simpa using congrArg Multiplicative.ofAdd h0

theorem nonorientable_example_arithmetic_and_no_surj_int_proof :
    seifertRP2_14.orbifoldEulerChar = (-3 / 5 : ℚ) ∧
    seifertRP2_23.orbifoldEulerChar = (-3 / 5 : ℚ) ∧
    seifertRP2_14.eulerNumber = 0 ∧
    seifertRP2_23.eulerNumber = 0 ∧
    seifertRP2_14.CommonUnitRelated seifertRP2_23 ∧
    ¬ seifertRP2_14.DiscreteEquiv seifertRP2_23 ∧
    (∀ (G : Type*) [Group G] (S : SeifertSymbol),
      IsRP2SeifertPresentation G S →
      Finite (Abelianization G) ∧
      ∀ φ : G →* Multiplicative ℤ, ∀ x : G, φ x = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold seifertRP2_14 SeifertSymbol.orbifoldEulerChar BaseSurface.eulerChar
    norm_num
  · unfold seifertRP2_23 SeifertSymbol.orbifoldEulerChar BaseSurface.eulerChar
    norm_num
  · unfold seifertRP2_14 SeifertSymbol.eulerNumber
    norm_num
  · unfold seifertRP2_23 SeifertSymbol.eulerNumber
    norm_num
  · refine ⟨rfl, ?_, ?_, 2, ?_, ?_⟩
    · unfold seifertRP2_14 SeifertSymbol.eulerNumber; norm_num
    · unfold seifertRP2_23 SeifertSymbol.eulerNumber; norm_num
    · decide
    · have h1 : seifertRP2_23.conePairs = [(5, 2), (5, 3)] := rfl
      have h2 : seifertRP2_14.cones.map (fun c => (c.p, (2 * c.q) % c.p)) = [(5, 2), (5, 3)] := rfl
      rw [h1, h2]
  · intro h
    rcases h with ⟨_, ⟨_, hp⟩ | ⟨_, hp⟩⟩
    · have hmem : (5, 1) ∈ seifertRP2_23.conePairs := hp.subset (by simp [seifertRP2_14, SeifertSymbol.conePairs])
      simp [seifertRP2_23, SeifertSymbol.conePairs] at hmem
    · have hmem : (5, 4) ∈ seifertRP2_23.conePairs := hp.subset (by simp [seifertRP2_14, SeifertSymbol.negate, SeifertSymbol.conePairs, ConeData.negate])
      simp [seifertRP2_23, SeifertSymbol.conePairs] at hmem
  · exact fun G _ S P => rp2_presentation_finite_ab_and_no_hom_int G S P

theorem cleared_euler_eq_int (S : SeifertSymbol) :
    let d := S.lcmOrders
    ((d : ℚ) * (-S.eulerNumber)) =
      ((d : ℤ) * S.b + ∑ i : Fin S.cones.length, ((d / (S.cones.get i).p : ℕ) : ℤ) *
        ((S.cones.get i).q : ℤ) : ℤ) := by
  intro d
  unfold SeifertSymbol.eulerNumber
  have hsum_list : (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
      ∑ i : Fin S.cones.length, ((S.cones.get i).q : ℚ) / ((S.cones.get i).p : ℚ) := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hsum_list, neg_neg, mul_add, Finset.mul_sum]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdvd : (S.cones.get i).p ∣ d := dvd_lcmOrders_of_mem (List.get_mem _ _)
  have hp0 : ((S.cones.get i).p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (S.cones.get i).hp; omega)
  have hmul : ((d / (S.cones.get i).p : ℕ) : ℚ) * ((S.cones.get i).p : ℚ) = (d : ℚ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  field_simp [hp0]; rw [← hmul]; ring

/-- Construct concrete `IntegerLiftData S S'` unconditionally from `S.CommonUnitRelated S'`. -/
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
    have hidx : i.1 < S_can.conePairs.length := by simp [SeifertSymbol.conePairs, hlen]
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
    rw [hpairs_can]; exact hperm
  have hb_can : S_can.b = S'.b :=
    (eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm_can.symm).mp (he_can.trans he'0.symm)
  let shifts : Fin S.cones.length → ℤ :=
    fun i => -(((u * (S.cones.get i).q) / (S.cones.get i).p : ℕ) : ℤ)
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
    simp only [shifts]; linarith
  have hshift_sum : (∑ i : Fin S.cones.length, shifts i) = (u : ℤ) * S.b - S'.b := by
    apply Int.cast_injective (α := ℚ)
    have hsum_can : (S_can.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum = -(S'.b : ℚ) := by
      unfold SeifertSymbol.eulerNumber at he_can; rw [hb_can] at he_can; linarith
    have hsum_S : (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum = -(S.b : ℚ) := by
      unfold SeifertSymbol.eulerNumber at he0; linarith
    have hlist_S : (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
        ∑ i : Fin S.cones.length, ((S.cones.get i).q : ℚ) / ((S.cones.get i).p : ℚ) := by
      rw [← List.sum_ofFn]; congr 1
      exact List.ext_getElem (by simp) (fun i _ _ => by simp)
    have hlist_can : (S_can.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum =
        ∑ i : Fin S.cones.length,
          ((S_can.cones.get (i.cast hlen.symm)).q : ℚ) / ((S.cones.get i).p : ℚ) := by
      rw [← List.sum_ofFn]; congr 1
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
          ((S.cones.get i).p : ℚ) * (shifts i : ℚ) := by exact_mod_cast hshift_cone i
      field_simp [hp0]; linarith
    simp only [Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← hlist_can, ← hlist_S, hsum_can, hsum_S]
    ring
  exact ⟨⟨hbase, he0, he'0, S_can.cones, hperm_can, hlen, horders, u, hu, shifts, hshift_cone, hshift_sum⟩⟩

end BridsonSeifertProfinite.Proofs
