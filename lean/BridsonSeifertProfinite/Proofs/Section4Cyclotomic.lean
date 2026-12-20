-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### Part 1: Cyclotomic Prime `p ∣ Φ_{2m}(12m)` with `p ≥ 5` and `2m ∣ p - 1` -/

theorem exists_cyclotomic_prime (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 2 * m ∣ p - 1 ∧
      (p : ℤ) ∣ Polynomial.eval (6 * (2 * m) : ℤ) (Polynomial.cyclotomic (2 * m) ℤ) := by
  set N := 2 * m
  have hN_gt1 : 1 < N := by omega
  have hN_pos : 0 < N := by omega
  set q : ℕ := 6 * N
  have hq_ne1 : q ≠ 1 := by omega
  set valZ : ℤ := Polynomial.eval (q : ℤ) (Polynomial.cyclotomic N ℤ)
  have hval_gt : q - 1 < valZ.natAbs := by
    have h := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := N) (q := q) hN_gt1 hq_ne1
    simpa [valZ] using h
  have hnatAbs_gt1 : 1 < valZ.natAbs := by omega
  set p := valZ.natAbs.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd_natAbs : p ∣ valZ.natAbs := Nat.minFac_dvd valZ.natAbs
  have hp_dvd_valZ : (p : ℤ) ∣ valZ := Int.natCast_dvd.mpr hp_dvd_natAbs
  -- Show p does not divide q = 6 * N using Φ_N(0) = 1
  have hcoeff0 : Polynomial.eval (0 : ℤ) (Polynomial.cyclotomic N ℤ) = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.cyclotomic_coeff_zero ℤ hN_gt1
  have hq_dvd_sub : (q : ℤ) ∣ valZ - 1 := by
    have hsub := Polynomial.sub_dvd_eval_sub (q : ℤ) (0 : ℤ) (Polynomial.cyclotomic N ℤ)
    simpa [valZ, hcoeff0] using hsub
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hpq
    have hpqZ : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hpq
    have hp_dvd_sub : (p : ℤ) ∣ valZ - 1 := dvd_trans hpqZ hq_dvd_sub
    have hp_dvd_one : (p : ℤ) ∣ 1 := by
      have := dvd_sub hp_dvd_valZ hp_dvd_sub
      simpa using this
    have hp_dvd_one_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_dvd_one
    exact hp_prime.not_dvd_one hp_dvd_one_nat
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hp_ndvd_q; exact hp_ndvd_q ⟨3 * N, by omega⟩
  have hp_ne3 : p ≠ 3 := by
    intro h3; rw [h3] at hp_ndvd_q; exact hp_ndvd_q ⟨2 * N, by omega⟩
  have hp_ge5 : 5 ≤ p := by
    have hp2 := hp_prime.two_le
    by_contra hlt
    have h4 : p = 4 := by omega
    rw [h4] at hp_prime
    exact (by decide : ¬ Nat.Prime 4) hp_prime
  have hp_ndvd_N : ¬ (p ∣ N) := fun h => hp_ndvd_q (dvd_mul_of_dvd_right h 6)
  -- Reduce modulo p: (q : ZMod p) is a primitive N-th root of unity
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero (N : ZMod p) := ⟨by
    intro h0
    exact hp_ndvd_N ((ZMod.natCast_eq_zero_iff N p).mp h0)⟩
  have hroot : Polynomial.IsRoot (Polynomial.cyclotomic N (ZMod p)) (q : ZMod p) := by
    rw [Polynomial.IsRoot.def]
    have hmap : Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.cyclotomic N ℤ) =
        Polynomial.cyclotomic N (ZMod p) := Polynomial.map_cyclotomic_int N (ZMod p)
    have hq_cast : (q : ZMod p) = Int.castRingHom (ZMod p) (q : ℤ) := by simp
    rw [← hmap, hq_cast, Polynomial.eval_map, Polynomial.eval₂_hom]
    change (valZ : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd valZ p).mpr hp_dvd_valZ
  have hprim : IsPrimitiveRoot (q : ZMod p) N :=
    (Polynomial.isRoot_cyclotomic_iff (n := N) (R := ZMod p)).mp hroot
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    exact hp_ndvd_q ((ZMod.natCast_eq_zero_iff q p).mp h0)
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne0
  have hN_dvd : N ∣ p - 1 := hprim.dvd_of_pow_eq_one (p - 1) hfermat
  refine ⟨p, hp_prime, hp_ge5, hN_dvd, ?_⟩
  simpa [valZ, q, N, Nat.cast_mul] using hp_dvd_valZ

/-! ### Part 2: Index-`m` Subgroup Construction over `ℝP²` and Exact Genus Size `m` -/

private lemma zmod_unit_val_pos {p : ℕ} [Fact p.Prime] (x : (ZMod p)ˣ) :
    0 < (x : ZMod p).val := by
  have hne : (x : ZMod p) ≠ 0 := Units.ne_zero x
  exact Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero _).mp h0))

private lemma zmod_unit_val_lt {p : ℕ} [Fact p.Prime] (x : (ZMod p)ˣ) :
    (x : ZMod p).val < p :=
  ZMod.val_lt (x : ZMod p)

private lemma zmod_unit_coprime {p : ℕ} [Fact p.Prime] (x : (ZMod p)ˣ) :
    Nat.Coprime p (x : ZMod p).val := by
  have hp : Nat.Prime p := Fact.out
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  have hpos := zmod_unit_val_pos x
  have hlt := zmod_unit_val_lt x
  exact Nat.not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd)

private def unitToCone {p : ℕ} [Fact p.Prime] (x : (ZMod p)ˣ) : ConeData where
  p := p
  q := (x : ZMod p).val
  hp := (Fact.out : Nat.Prime p).one_lt
  hq_pos := zmod_unit_val_pos x
  hq_lt := zmod_unit_val_lt x
  hcoprime := zmod_unit_coprime x

theorem cyclotomic_prescribed_genus_core_proof (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 2 * m ∣ p - 1 ∧
      (p : ℤ) ∣ Polynomial.eval (6 * (2 * m) : ℤ) (Polynomial.cyclotomic (2 * m) ℤ) ∧
      ∃ S : SeifertSymbol,
        S.lcmOrders = p ∧
        S.base = .nonorientable 1 (Nat.le_refl 1) ∧
        S.isHyperbolicBase ∧
        S.eulerNumber = 0 ∧
        ∃ reps : Fin m → SeifertSymbol,
          (∀ i : Fin m, S.CommonUnitRelated (reps i)) ∧
          (∀ i j : Fin m, (reps i).DiscreteEquiv (reps j) → i = j) ∧
          (∀ S' : SeifertSymbol, S.CommonUnitRelated S' →
            ∃ i : Fin m, (reps i).DiscreteEquiv S') := by
  rcases exists_cyclotomic_prime m hm with ⟨p, hp_prime, hp_ge5, h2m_dvd, hp_dvd_phi⟩
  refine ⟨p, hp_prime, hp_ge5, h2m_dvd, hp_dvd_phi, ?_⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have hm_pos : 0 < m := by omega
  have hp_card : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  have hord_g : orderOf g = p - 1 := by
    rw [← hp_card, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  -- Define index-m subgroup A = ⟨g^m⟩
  set A : Subgroup (ZMod p)ˣ := Subgroup.zpowers (g ^ m)
  have hmem_A_iff : ∀ k : ℕ, g ^ k ∈ A ↔ m ∣ k := by
    intro k
    constructor
    · rintro ⟨t, ht⟩
      dsimp only at ht
      have hpow : g ^ ((m : ℤ) * t - (k : ℤ)) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, ht, mul_inv_cancel]
      have hdvd_ord : (orderOf g : ℤ) ∣ (m : ℤ) * t - (k : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hpow
      rw [hord_g] at hdvd_ord
      have hm_dvd_pm1 : (m : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast dvd_trans (dvd_mul_left m 2) h2m_dvd
      have hm_dvd_diff : (m : ℤ) ∣ (m : ℤ) * t - (k : ℤ) := dvd_trans hm_dvd_pm1 hdvd_ord
      have hm_dvd_kZ : (m : ℤ) ∣ (k : ℤ) := by
        have := dvd_sub (dvd_mul_right (m : ℤ) t) hm_dvd_diff
        simpa using this
      exact Int.natCast_dvd_natCast.mp hm_dvd_kZ
    · rintro ⟨q, rfl⟩
      refine ⟨(q : ℤ), ?_⟩
      dsimp only
      rw [zpow_natCast, ← pow_mul]
  -- Every element x ∈ (ZMod p)ˣ is g ^ k for some k : ℕ
  have hgen_nat : ∀ x : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = x := by
    intro x
    rcases hg x with ⟨t, rfl⟩
    have hpos : 0 < orderOf g := by rw [hord_g]; omega
    let k : ℕ := (t % (orderOf g : ℤ)).toNat
    refine ⟨k, ?_⟩
    have hk_eq : (k : ℤ) = t % (orderOf g : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg t (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos)))
    have hdiv : (orderOf g : ℤ) ∣ t - (k : ℤ) := by
      rw [hk_eq]
      exact ⟨t / (orderOf g : ℤ), by linarith [Int.mul_ediv_add_emod t (orderOf g : ℤ)]⟩
    have h1 : g ^ (t - (k : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.mp hdiv
    rw [zpow_sub, mul_inv_eq_one, zpow_natCast] at h1
    exact h1.symm
  -- Show -1 ∈ A
  rcases h2m_dvd with ⟨s, hs⟩
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs
    omega
  have hneg1_mem_A : (-1 : (ZMod p)ˣ) ∈ A := by
    have hpow2 : (g ^ (m * s)) ^ 2 = 1 := by
      rw [← pow_mul, show m * s * 2 = p - 1 by rw [hs]; ring, ← hord_g, pow_orderOf_eq_one]
    have hne1 : g ^ (m * s) ≠ 1 := by
      intro h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hord_g] at hdvd
      have hle := Nat.le_of_dvd (Nat.mul_pos hm_pos hs_pos) hdvd
      have hms_pos : 0 < m * s := Nat.mul_pos hm_pos hs_pos
      rw [hs] at hle
      nlinarith
    have hval_sq : ((g ^ (m * s) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      have h := congrArg Units.val hpow2
      simpa using h
    have hval_eq : ((g ^ (m * s) : (ZMod p)ˣ) : ZMod p) = -1 := by
      rcases sq_eq_one_iff.mp hval_sq with h1 | hm1
      · exfalso; apply hne1; exact Units.ext h1
      · exact hm1
    have hunit_eq : g ^ (m * s) = (-1 : (ZMod p)ˣ) := Units.ext hval_eq
    rw [← hunit_eq]
    exact (hmem_A_iff (m * s)).mpr (dvd_mul_right m s)
  -- Cardinality of A: |A| = (p - 1) / m = 2 * s, so |A| is even and ≥ 2
  let Afin : Finset (ZMod p)ˣ := Finset.univ.filter (fun x => x ∈ A)
  have hAfin_mem : ∀ x : (ZMod p)ˣ, x ∈ Afin ↔ x ∈ A := by
    intro x; simp [Afin]
  have hAfin_card : Afin.card = 2 * s := by
    have hbij : Finset.card (Finset.image (fun j : Fin (2 * s) => g ^ (m * j.1)) Finset.univ) =
        2 * s := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        dsimp only at hij
        by_contra hne
        have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
        rcases hlt with h | h
        · have h1 : g ^ (m * (j.1 - i.1)) = 1 := by
            have hmul : g ^ (m * i.1) * g ^ (m * (j.1 - i.1)) = g ^ (m * j.1) := by
              rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
            rw [hij] at hmul
            exact mul_left_cancel (a := g ^ (m * j.1)) (by simpa using hmul)
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hord_g] at hdvd
          have hpos : 0 < m * (j.1 - i.1) := Nat.mul_pos hm_pos (Nat.sub_pos_of_lt h)
          have hle := Nat.le_of_dvd hpos hdvd
          have hj := j.isLt
          have hsub_lt : j.1 - i.1 < 2 * s := by omega
          have hlt2 : m * (j.1 - i.1) < m * (2 * s) := Nat.mul_lt_mul_of_pos_left hsub_lt hm_pos
          have heq_pm1 : p - 1 = m * (2 * s) := by rw [hs]; ring
          omega
        · have h1 : g ^ (m * (i.1 - j.1)) = 1 := by
            have hmul : g ^ (m * j.1) * g ^ (m * (i.1 - j.1)) = g ^ (m * i.1) := by
              rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
            rw [← hij] at hmul
            exact mul_left_cancel (a := g ^ (m * i.1)) (by simpa using hmul)
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hord_g] at hdvd
          have hpos : 0 < m * (i.1 - j.1) := Nat.mul_pos hm_pos (Nat.sub_pos_of_lt h)
          have hle := Nat.le_of_dvd hpos hdvd
          have hi := i.isLt
          have hsub_lt : i.1 - j.1 < 2 * s := by omega
          have hlt2 : m * (i.1 - j.1) < m * (2 * s) := Nat.mul_lt_mul_of_pos_left hsub_lt hm_pos
          have heq_pm1 : p - 1 = m * (2 * s) := by rw [hs]; ring
          omega
    have hset_eq : Afin = Finset.image (fun j : Fin (2 * s) => g ^ (m * j.1)) Finset.univ := by
      ext x
      rw [hAfin_mem, Finset.mem_image]
      constructor
      · intro hx
        rcases hgen_nat x with ⟨k, rfl⟩
        rcases (hmem_A_iff k).mp hx with ⟨q, hq⟩
        refine ⟨⟨q % (2 * s), Nat.mod_lt q (by omega)⟩, Finset.mem_univ _, ?_⟩
        rw [hq]
        have hdiv : q = (2 * s) * (q / (2 * s)) + q % (2 * s) := (Nat.div_add_mod q (2 * s)).symm
        conv_rhs => rw [hdiv, Nat.mul_add, pow_add]
        have h1 : g ^ (m * (2 * s * (q / (2 * s)))) = 1 := by
          have : m * (2 * s * (q / (2 * s))) = (p - 1) * (q / (2 * s)) := by rw [hs]; ring
          rw [this, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
        rw [h1, one_mul]
      · rintro ⟨j, _, rfl⟩
        exact (hmem_A_iff (m * j.1)).mpr (dvd_mul_right m j.1)
    rw [hset_eq, hbij]
  -- Define SeifertSymbol for each coset u * A over ℝP² with b = -s
  let Alist : List (ZMod p)ˣ := Afin.toList
  have hAlist_nodup : Alist.Nodup := Finset.nodup_toList Afin
  have hAlist_len : Alist.length = 2 * s := by
    rw [Finset.length_toList, hAfin_card]
  have hAlist_mem : ∀ x : (ZMod p)ˣ, x ∈ Alist ↔ x ∈ A := by
    intro x; rw [Finset.mem_toList, hAfin_mem]
  let cosetSym : (ZMod p)ˣ → SeifertSymbol := fun u =>
    { b := -(s : ℤ)
      base := .nonorientable 1 (Nat.le_refl 1)
      cones := Alist.map (fun a => unitToCone (u * a)) }
  -- Prove eulerNumber (cosetSym u) = 0 for every u
  have hcoset_e0 : ∀ u : (ZMod p)ˣ, (cosetSym u).eulerNumber = 0 := by
    intro u
    unfold SeifertSymbol.eulerNumber
    simp only [cosetSym, List.map_map, Function.comp_def, unitToCone]
    have hsum_list : (Alist.map (fun a => (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) / (p : ℚ))).sum =
        (∑ a ∈ Afin, (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ)) / (p : ℚ) := by
      have h1 : (Alist.map (fun a => (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) / (p : ℚ))).sum =
          ∑ a ∈ Afin, ((((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) / (p : ℚ)) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [h1, Finset.sum_div]
    -- Pairing a with (-1) * a gives 2 * ∑ (u*a).val = |A| * p
    have hpair : 2 * (∑ a ∈ Afin, (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ)) =
        (2 * s : ℚ) * (p : ℚ) := by
      have hinv_sum : ∑ a ∈ Afin, (((u * ((-1) * a) : (ZMod p)ˣ) : ZMod p).val : ℚ) =
          ∑ a ∈ Afin, (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) := by
        refine Finset.sum_bij (fun a _ => (-1 : (ZMod p)ˣ) * a) ?_ ?_ ?_ ?_
        · intro a ha
          rw [hAfin_mem] at ha ⊢
          exact A.mul_mem hneg1_mem_A ha
        · intro a₁ _ a₂ _ h
          exact mul_left_cancel h
        · intro a ha
          refine ⟨(-1 : (ZMod p)ˣ) * a, ?_, ?_⟩
          · rw [hAfin_mem] at ha ⊢
            exact A.mul_mem hneg1_mem_A ha
          · simp
        · intro a _; rfl
      have hadd_sum :
          2 * ∑ a ∈ Afin, (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) =
          ∑ a ∈ Afin, ((((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) +
            (((u * ((-1) * a) : (ZMod p)ˣ) : ZMod p).val : ℚ)) := by
        rw [Finset.sum_add_distrib, hinv_sum, two_mul]
      rw [hadd_sum]
      have heach : ∀ a ∈ Afin,
          (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) +
            (((u * ((-1) * a) : (ZMod p)ˣ) : ZMod p).val : ℚ) = (p : ℚ) := by
        intro a _
        have hneg_val : ((u * ((-1) * a) : (ZMod p)ˣ) : ZMod p) = -((u * a : (ZMod p)ˣ) : ZMod p) := by
          simp [Units.val_mul, mul_comm]
        rw [hneg_val]
        have : NeZero ((u * a : (ZMod p)ˣ) : ZMod p) := ⟨Units.ne_zero _⟩
        have hv := ZMod.val_neg_of_ne_zero ((u * a : (ZMod p)ˣ) : ZMod p)
        have hlt := ZMod.val_lt ((u * a : (ZMod p)ˣ) : ZMod p)
        rw [hv, Nat.cast_sub (Nat.le_of_lt hlt)]
        ring
      rw [Finset.sum_congr rfl heach, Finset.sum_const, hAfin_card, nsmul_eq_mul]
      push_cast
      ring
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_val : (∑ a ∈ Afin, (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ)) / (p : ℚ) = (s : ℚ) := by
      have : ∑ a ∈ Afin, (((u * a : (ZMod p)ˣ) : ZMod p).val : ℚ) = (s : ℚ) * (p : ℚ) := by
        linarith
      rw [this, mul_div_cancel_right₀ _ hp0]
    rw [hsum_list, hsum_val]
    push_cast
    ring
  -- Prove S = cosetSym 1 is hyperbolic
  let S : SeifertSymbol := cosetSym 1
  have hS_hyp : S.isHyperbolicBase := by
    unfold SeifertSymbol.isHyperbolicBase SeifertSymbol.orbifoldEulerChar
    simp only [S, cosetSym, BaseSurface.eulerChar, List.map_map, Function.comp_def, unitToCone]
    have hconst : (Alist.map (fun _ => (1 : ℚ) - 1 / (p : ℚ))).sum =
        (Alist.length : ℚ) * ((1 : ℚ) - 1 / (p : ℚ)) := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    rw [hconst, hAlist_len]
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (by omega)
    have hp5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge5
    have hs1 : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs_pos
    have h1p : 1 / (p : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp5
    have hterm : (4 / 5 : ℚ) ≤ 1 - 1 / (p : ℚ) := by linarith
    have h2s : (2 : ℚ) ≤ ((2 * s : ℕ) : ℚ) := by push_cast; linarith
    nlinarith
  -- Show S.lcmOrders = p
  have hS_lcm : S.lcmOrders = p := by
    unfold SeifertSymbol.lcmOrders
    have hmap : ∀ (L : List (ZMod p)ˣ), L ≠ [] →
        (L.map (fun a => unitToCone ((1 : (ZMod p)ˣ) * a))).foldr
          (fun c acc => Nat.lcm c.p acc) 1 = p := by
      intro L hL
      induction L with
      | nil => exact (hL rfl).elim
      | cons a t ih =>
        cases t with
        | nil => simp [unitToCone]
        | cons b t' =>
          change (unitToCone ((1 : (ZMod p)ˣ) * a)).p.lcm
            (((b :: t').map (fun a => unitToCone ((1 : (ZMod p)ˣ) * a))).foldr
              (fun c acc => Nat.lcm c.p acc) 1) = p
          rw [ih (List.cons_ne_nil _ _)]
          simp [unitToCone]
    exact hmap Alist (by intro h0; rw [h0] at hAlist_len; simp at hAlist_len; omega)
  -- Helper: cosetSym u and cosetSym v have Perm conePairs iff u⁻¹ * v ∈ A
  have hcoset_perm_of_mem : ∀ u v : (ZMod p)ˣ, u⁻¹ * v ∈ A →
      List.Perm (cosetSym u).conePairs (cosetSym v).conePairs := by
    intro u v huv
    rw [List.perm_iff_count]
    intro pq
    have hcount : ∀ w : (ZMod p)ˣ,
        List.count pq (cosetSym w).conePairs =
          if ∃ a ∈ Afin, (p, ((w * a : (ZMod p)ˣ) : ZMod p).val) = pq then 1 else 0 := by
      intro w
      have hnodup : (cosetSym w).conePairs.Nodup := by
        simp only [cosetSym, SeifertSymbol.conePairs, List.map_map, Function.comp_def, unitToCone]
        refine List.Nodup.map ?_ hAlist_nodup
        intro a₁ a₂ h
        have hval : ((w * a₁ : (ZMod p)ˣ) : ZMod p).val = ((w * a₂ : (ZMod p)ˣ) : ZMod p).val :=
          congrArg Prod.snd h
        have hz : ((w * a₁ : (ZMod p)ˣ) : ZMod p) = ((w * a₂ : (ZMod p)ˣ) : ZMod p) :=
          ZMod.val_injective p hval
        exact mul_left_cancel (Units.ext hz)
      by_cases hmem : pq ∈ (cosetSym w).conePairs
      · have h1 : List.count pq (cosetSym w).conePairs = 1 :=
          List.count_eq_one_of_mem hnodup hmem
        have hex : ∃ a ∈ Afin, (p, ((w * a : (ZMod p)ˣ) : ZMod p).val) = pq := by
          simp only [cosetSym, SeifertSymbol.conePairs, List.map_map, Function.comp_def, unitToCone,
            List.mem_map] at hmem
          rcases hmem with ⟨a, ha, hpq⟩
          exact ⟨a, (Finset.mem_toList).mp ha, hpq⟩
        rw [h1]; split_ifs; rfl
      · have h0 : List.count pq (cosetSym w).conePairs = 0 := List.count_eq_zero.mpr hmem
        have hnex : ¬ ∃ a ∈ Afin, (p, ((w * a : (ZMod p)ˣ) : ZMod p).val) = pq := by
          rintro ⟨a, ha, hpq⟩
          apply hmem
          simp only [cosetSym, SeifertSymbol.conePairs, List.map_map, Function.comp_def, unitToCone,
            List.mem_map]
          exact ⟨a, (Finset.mem_toList).mpr ha, hpq⟩
        rw [h0]; split_ifs; rfl
    rw [hcount u, hcount v]
    have hiff : (∃ a ∈ Afin, (p, ((u * a : (ZMod p)ˣ) : ZMod p).val) = pq) ↔
        (∃ a ∈ Afin, (p, ((v * a : (ZMod p)ˣ) : ZMod p).val) = pq) := by
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨v⁻¹ * u * a, ?_, ?_⟩
        · rw [hAfin_mem] at ha ⊢
          have hvu : v⁻¹ * u ∈ A := by
            have := A.inv_mem huv
            simpa [mul_inv_rev] using this
          exact A.mul_mem hvu ha
        · congr 1; congr 1; simp [← mul_assoc]
      · rintro ⟨a, ha, rfl⟩
        refine ⟨u⁻¹ * v * a, ?_, ?_⟩
        · rw [hAfin_mem] at ha ⊢
          exact A.mul_mem huv ha
        · congr 1; congr 1; simp [← mul_assoc]
    rw [if_congr hiff rfl rfl]
  -- Helper: scaling S by any unit w : (ZMod p)ˣ matches cosetSym w
  have hS_commonUnit_coset : ∀ w : (ZMod p)ˣ, S.CommonUnitRelated (cosetSym w) := by
    intro w
    refine ⟨rfl, hcoset_e0 1, hcoset_e0 w, (w : ZMod p).val, ?_, ?_⟩
    · rw [hS_lcm]; exact (zmod_unit_coprime w).symm
    · have heq : (cosetSym w).conePairs =
          S.cones.map (fun c => (c.p, ((w : ZMod p).val * c.q) % c.p)) := by
        simp only [cosetSym, S, SeifertSymbol.conePairs, List.map_map, Function.comp_def, unitToCone,
          one_mul]
        refine List.map_congr_left ?_
        intro a _
        congr 1
        have hmul : ((w * a : (ZMod p)ˣ) : ZMod p).val =
            ((w : ZMod p).val * (a : ZMod p).val) % p := by
          rw [Units.val_mul, ZMod.val_mul]
        exact hmul
      rw [heq]
  -- Build the m representatives reps i = cosetSym (g ^ i.1)
  let reps : Fin m → SeifertSymbol := fun i => cosetSym (g ^ i.1)
  refine ⟨S, hS_lcm, rfl, hS_hyp, hcoset_e0 1, reps, ?_, ?_, ?_⟩
  · intro i
    exact hS_commonUnit_coset (g ^ i.1)
  · intro i j hde
    have hmem_i : (p, ((g ^ i.1 : (ZMod p)ˣ) : ZMod p).val) ∈ (reps i).conePairs := by
      simp only [reps, cosetSym, SeifertSymbol.conePairs, List.map_map, Function.comp_def, unitToCone,
        List.mem_map]
      refine ⟨1, (hAlist_mem 1).mpr A.one_mem, by simp⟩
    have hmem_j : (p, ((g ^ i.1 : (ZMod p)ˣ) : ZMod p).val) ∈ (reps j).conePairs := by
      rcases hde with ⟨_, ⟨_, hp⟩ | ⟨_, hp⟩⟩
      · exact hp.subset hmem_i
      · have hneg_i : (p, ((g ^ i.1 : (ZMod p)ˣ) : ZMod p).val) ∈ (reps i).negate.conePairs := by
          simp only [reps, cosetSym, SeifertSymbol.negate, SeifertSymbol.conePairs, List.map_map,
            Function.comp_def, ConeData.negate, unitToCone, List.mem_map]
          refine ⟨-1, (hAlist_mem (-1)).mpr hneg1_mem_A, ?_⟩
          congr 1
          have hneg_val : ((g ^ i.1 * (-1) : (ZMod p)ˣ) : ZMod p) = -((g ^ i.1 : (ZMod p)ˣ) : ZMod p) := by
            simp
          have : NeZero ((g ^ i.1 : (ZMod p)ˣ) : ZMod p) := ⟨Units.ne_zero _⟩
          rw [hneg_val, ZMod.val_neg_of_ne_zero ((g ^ i.1 : (ZMod p)ˣ) : ZMod p)]
          exact Nat.sub_sub_self (Nat.le_of_lt (ZMod.val_lt _))
        exact hp.subset hneg_i
    simp only [reps, cosetSym, SeifertSymbol.conePairs, List.map_map, Function.comp_def, unitToCone,
      List.mem_map] at hmem_j
    rcases hmem_j with ⟨a, ha, hpair⟩
    have haA : a ∈ A := (hAlist_mem a).mp ha
    have hz : ((g ^ j.1 * a : (ZMod p)ˣ) : ZMod p) = ((g ^ i.1 : (ZMod p)ˣ) : ZMod p) :=
      ZMod.val_injective p (congrArg Prod.snd hpair)
    have hunit : g ^ j.1 * a = g ^ i.1 := Units.ext hz
    have hdiff_mem : (g ^ j.1)⁻¹ * g ^ i.1 ∈ A := by
      have : (g ^ j.1)⁻¹ * g ^ i.1 = a := by rw [← hunit]; simp
      rw [this]; exact haA
    by_cases hij : j.1 ≤ i.1
    · have hpow_eq : g ^ (i.1 - j.1) = (g ^ j.1)⁻¹ * g ^ i.1 := by
        rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_cancel' hij]
      have hdvd : m ∣ (i.1 - j.1) := (hmem_A_iff _).mp (hpow_eq.symm ▸ hdiff_mem)
      have hlt : i.1 - j.1 < m := by omega
      have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    · have hji : i.1 ≤ j.1 := by omega
      have hpow_eq : g ^ (j.1 - i.1) = ((g ^ j.1)⁻¹ * g ^ i.1)⁻¹ := by
        simp only [mul_inv_rev, inv_inv]
        rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_cancel' hji]
      have hdvd : m ∣ (j.1 - i.1) := (hmem_A_iff _).mp (hpow_eq.symm ▸ A.inv_mem hdiff_mem)
      have hlt : j.1 - i.1 < m := by omega
      have h0 : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
  · intro S' hcur
    rcases hcur with ⟨hbase, _, he', u, hu, hperm⟩
    rw [hS_lcm] at hu
    let w : (ZMod p)ˣ := ZMod.unitOfCoprime u hu
    rcases hgen_nat w with ⟨t, ht⟩
    let i : Fin m := ⟨t % m, Nat.mod_lt t hm_pos⟩
    have hwi : (g ^ i.1)⁻¹ * w ∈ A := by
      have hdiv : t = m * (t / m) + i.1 := (Nat.div_add_mod t m).symm
      have heq : (g ^ i.1)⁻¹ * w = g ^ (m * (t / m)) := by
        rw [← ht]
        conv_lhs => rw [hdiv, add_comm, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [heq]
      exact (hmem_A_iff _).mpr (dvd_mul_right m _)
    have hperm_w : List.Perm (cosetSym w).conePairs S'.conePairs := by
      have hscaled : (cosetSym w).conePairs =
          S.cones.map (fun c => (c.p, (u * c.q) % c.p)) := by
        simp only [cosetSym, S, SeifertSymbol.conePairs, List.map_map, Function.comp_def, unitToCone,
          one_mul]
        refine List.map_congr_left ?_
        intro a _
        congr 1
        have hmul : ((w * a : (ZMod p)ˣ) : ZMod p).val =
            (u * (a : ZMod p).val) % p := by
          have hw_cast : ((w : (ZMod p)ˣ) : ZMod p) = (u : ZMod p) := ZMod.coe_unitOfCoprime u hu
          rw [Units.val_mul, hw_cast, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
        exact hmul
      rw [hscaled]
      exact hperm.symm
    have hperm_i : List.Perm (reps i).conePairs S'.conePairs :=
      (hcoset_perm_of_mem (g ^ i.1) w hwi).trans hperm_w
    have hb_eq : (reps i).b = S'.b :=
      (eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm_i).mp ((hcoset_e0 (g ^ i.1)).trans he'.symm)
    exact ⟨i, ⟨hbase, Or.inl ⟨hb_eq, hperm_i⟩⟩⟩

end BridsonSeifertProfinite.Proofs
