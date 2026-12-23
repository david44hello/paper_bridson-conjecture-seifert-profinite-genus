-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Polynomial
open Filter Topology

/-! ### 1. Section 2.1: Trivial Center of `SL_{2^k}` in Characteristic 2 and Frobenius Squaring -/

private lemma char_two_pow_two_eq_one {K : Type*} [Field K] [CharP K 2] :
    ∀ (k : ℕ) (c : K), c ^ (2 ^ k) = 1 → c = 1
  | 0, c, hc => by simpa using hc
  | k + 1, c, hc => by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      have hsq : (c ^ (2 ^ k) - 1) ^ 2 = 0 := by
        have hc' : (c ^ (2 ^ k)) ^ 2 = 1 := by
          simpa [pow_succ, pow_mul] using hc
        calc
          (c ^ (2 ^ k) - 1) ^ 2
              = (c ^ (2 ^ k)) ^ 2 - (2 : K) * c ^ (2 ^ k) + 1 := by ring
          _ = 1 - 0 * c ^ (2 ^ k) + 1 := by rw [hc', h2]
          _ = (2 : K) := by ring
          _ = 0 := h2
      have hsub : c ^ (2 ^ k) - 1 = 0 := sq_eq_zero_iff.mp hsq
      exact char_two_pow_two_eq_one k c (sub_eq_zero.mp hsub)

/-- Unconditional Section 2.1 algebraic core: trivial center of `SL_{2^k}(K)` in char 2,
and surjectivity of squaring on `Kˣ` for finite fields of char 2. -/
theorem sl_pow_two_center_trivial_and_frob_surj
    (K : Type*) [Field K] [CharP K 2] :
    (∀ (k : ℕ) (c : K) (A : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K),
      (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) = Matrix.scalar (Fin (2 ^ k)) c → c = 1) ∧
    (∀ [Fintype K] (y : Kˣ), ∃ t : Kˣ, t ^ 2 = y) := by
  refine ⟨?_, ?_⟩
  · intro k c A hA
    have hdet : Matrix.det (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) = 1 := A.prop
    rw [hA, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hdet
    exact char_two_pow_two_eq_one k c hdet
  · intro _ y
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hinj : Function.Injective (fun t : Kˣ => t ^ 2) := by
      intro t₁ t₂ h
      have hval : ((t₁ : K) - (t₂ : K)) ^ 2 = 0 := by
        have hsq : (t₁ : K) ^ 2 = (t₂ : K) ^ 2 := by
          have := congrArg Units.val h
          simpa [Units.val_pow_eq_pow_val] using this
        calc
          ((t₁ : K) - (t₂ : K)) ^ 2
              = (t₁ : K) ^ 2 - (2 : K) * (t₁ : K) * (t₂ : K) + (t₂ : K) ^ 2 := by ring
          _ = (t₂ : K) ^ 2 - 0 * (t₁ : K) * (t₂ : K) + (t₂ : K) ^ 2 := by rw [hsq, h2]
          _ = (2 : K) * (t₂ : K) ^ 2 := by ring
          _ = 0 := by rw [h2, zero_mul]
      exact Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hval))
    exact (Finite.injective_iff_surjective.mp hinj) y

/-! ### 2. Section 2.1: Asymptotic Representation Count `(eq:top-count)` -/

/-- Unconditional Section 2.1 asymptotic counting core `(eq:top-count)`. -/
theorem pro_two_top_count_asymptotic
    (n d r₀ δ : ℕ) (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hr₀ : (d + 1) * (n ^ 2 - 1) + 2 < r₀)
    (Ycount factoringCount nontrivialCCount SLnCard : ℕ → ℝ) (C_err : ℝ)
    (_hC_err : 0 ≤ C_err)
    (hsplit : ∀ a, Ycount a = factoringCount a + nontrivialCCount a)
    (hnt : ∀ a, 0 ≤ nontrivialCCount a ∧
      nontrivialCCount a ≤ C_err * ((2 : ℝ) ^ a) ^ (d * (n ^ 2 - 1) + (n ^ 2 - 2) * r₀))
    (hSL_pos : ∀ a, 0 < SLnCard a)
    (hSL_asymp : Tendsto (fun a : ℕ => SLnCard a / ((2 : ℝ) ^ a) ^ (n ^ 2 - 1)) atTop (nhds 1))
    (hfac : (δ = 0 ∧ ∀ a, factoringCount a = (SLnCard a) ^ r₀) ∨
      (δ = 1 ∧ ∃ surfErr : ℕ → ℝ,
        (∀ a, factoringCount a = (SLnCard a) ^ (r₀ - 1) * (1 + surfErr a)) ∧
        (∀ a, 1 ≤ a → |surfErr a| ≤ SLnCard a / (((2 : ℝ) ^ a - 1) ^ (r₀ - 2))))) :
    d * (n ^ 2 - 1) + (n ^ 2 - 2) * r₀ < (r₀ - δ) * (n ^ 2 - 1) ∧
    Tendsto (fun a : ℕ => Ycount a / ((2 : ℝ) ^ a) ^ ((r₀ - δ) * (n ^ 2 - 1)))
      atTop (nhds 1) := by
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  set m : ℕ := n ^ 2 - 1
  have hm_ge : 3 ≤ m := by omega
  have hn2_sub2 : n ^ 2 - 2 = m - 1 := by omega
  have hr₀_ge : 2 ≤ r₀ := by nlinarith
  have hexp : d * m + (n ^ 2 - 2) * r₀ < (r₀ - δ) * m := by
    rw [hn2_sub2]
    have h1 : (d + δ) * m < r₀ := by nlinarith
    have h2 : (m - 1) * r₀ + r₀ = m * r₀ := by
      have : 1 ≤ m := by omega
      zify [this]
      ring
    have h3 : (r₀ - δ) * m + δ * m = r₀ * m := by
      have : δ ≤ r₀ := by omega
      zify [this]
      ring
    nlinarith
  refine ⟨hexp, ?_⟩
  set E_nt : ℕ := d * m + (n ^ 2 - 2) * r₀
  set D : ℕ := (r₀ - δ) * m
  have hD_sub : 1 ≤ D - E_nt := by omega
  -- First show the nontrivial-C term tends to 0.
  have hnt_tendsto :
      Tendsto (fun a : ℕ => nontrivialCCount a / ((2 : ℝ) ^ a) ^ D) atTop (nhds 0) := by
    have hgeom : Tendsto (fun a : ℕ => C_err * ((1 / 2 : ℝ) ^ (D - E_nt)) ^ a) atTop (nhds 0) := by
      have hbase_lt : (1 / 2 : ℝ) ^ (D - E_nt) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hbase_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (D - E_nt) := by positivity
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt).const_mul C_err
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom ?_ ?_
    · intro a
      exact div_nonneg (hnt a).1 (by positivity)
    · intro a
      have hposD : (0 : ℝ) < ((2 : ℝ) ^ a) ^ D := by positivity
      have hdiv_eq :
          ((2 : ℝ) ^ a) ^ E_nt / ((2 : ℝ) ^ a) ^ D = ((1 / 2 : ℝ) ^ (D - E_nt)) ^ a := by
        have hD_eq : D = E_nt + (D - E_nt) := by omega
        have hpowD : ((2 : ℝ) ^ a) ^ D = ((2 : ℝ) ^ a) ^ E_nt * ((2 : ℝ) ^ a) ^ (D - E_nt) := by
          rw [← pow_add, ← hD_eq]
        rw [hpowD, div_mul_eq_div_div, div_self (by positivity), one_div, ← inv_pow, ← inv_pow]
        rw [← pow_mul, ← pow_mul, mul_comm]
        simp [one_div]
      calc
        nontrivialCCount a / ((2 : ℝ) ^ a) ^ D
            ≤ (C_err * ((2 : ℝ) ^ a) ^ E_nt) / ((2 : ℝ) ^ a) ^ D := by
                exact div_le_div_of_nonneg_right (hnt a).2 (le_of_lt hposD)
        _ = C_err * (((2 : ℝ) ^ a) ^ E_nt / ((2 : ℝ) ^ a) ^ D) := by ring
        _ = C_err * ((1 / 2 : ℝ) ^ (D - E_nt)) ^ a := by rw [hdiv_eq]
  -- Next show the factoring-through-P₀ term tends to 1.
  have hfac_tendsto :
      Tendsto (fun a : ℕ => factoringCount a / ((2 : ℝ) ^ a) ^ D) atTop (nhds 1) := by
    rcases hfac with ⟨hδ0, hfac0⟩ | ⟨hδ1, surfErr, hfac1, hsurf_bd⟩
    · have hD0 : D = r₀ * m := by simp [D, hδ0]
      have heq : (fun a : ℕ => factoringCount a / ((2 : ℝ) ^ a) ^ D) =
          (fun a : ℕ => (SLnCard a / ((2 : ℝ) ^ a) ^ m) ^ r₀) := by
        funext a
        rw [hfac0 a, hD0, div_pow]
        congr 1
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [heq]
      simpa using hSL_asymp.pow r₀
    · have hD1 : D = (r₀ - 1) * m := by simp [D, hδ1]
      have hm_lt : m < r₀ - 2 := by
        have : m + 2 ≤ (d + 1) * m + 2 := by nlinarith
        omega
      have hsurf_tendsto : Tendsto surfErr atTop (nhds 0) := by
        have hgap : 1 ≤ r₀ - 2 - m := by omega
        have hgeom :
            Tendsto (fun a : ℕ =>
              (SLnCard a / ((2 : ℝ) ^ a) ^ m) * (2 : ℝ) ^ (r₀ - 2) *
                ((1 / 2 : ℝ) ^ (r₀ - 2 - m)) ^ a) atTop (nhds 0) := by
          have hpow : Tendsto (fun a : ℕ => ((1 / 2 : ℝ) ^ (r₀ - 2 - m)) ^ a) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
              (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
          have hmul := (hSL_asymp.mul_const ((2 : ℝ) ^ (r₀ - 2))).mul hpow
          simpa using hmul
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
          (Eventually.of_forall fun _ => norm_nonneg _) ?_
        filter_upwards [eventually_ge_atTop 1] with a ha
        rw [Real.norm_eq_abs]
        have h2a_ge : (2 : ℝ) ≤ (2 : ℝ) ^ a := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
        have hhalf : ((2 : ℝ) ^ a) / 2 ≤ (2 : ℝ) ^ a - 1 := by linarith
        have hhalf_pos : (0 : ℝ) < ((2 : ℝ) ^ a) / 2 := by positivity
        have hpow_le : (((2 : ℝ) ^ a) / 2) ^ (r₀ - 2) ≤ ((2 : ℝ) ^ a - 1) ^ (r₀ - 2) :=
          pow_le_pow_left₀ (le_of_lt hhalf_pos) hhalf (r₀ - 2)
        have hpow_pos : (0 : ℝ) < (((2 : ℝ) ^ a) / 2) ^ (r₀ - 2) := by positivity
        have hstep1 : |surfErr a| ≤ SLnCard a / (((2 : ℝ) ^ a) / 2) ^ (r₀ - 2) :=
          (hsurf_bd a ha).trans (div_le_div_of_nonneg_left (le_of_lt (hSL_pos a)) hpow_pos hpow_le)
        have hstep2 :
            SLnCard a / (((2 : ℝ) ^ a) / 2) ^ (r₀ - 2) =
              (SLnCard a / ((2 : ℝ) ^ a) ^ m) * (2 : ℝ) ^ (r₀ - 2) *
                ((1 / 2 : ℝ) ^ (r₀ - 2 - m)) ^ a := by
          have hr_eq : r₀ - 2 = m + (r₀ - 2 - m) := by omega
          have hpow_split :
              ((2 : ℝ) ^ a) ^ (r₀ - 2) = ((2 : ℝ) ^ a) ^ m * ((2 : ℝ) ^ a) ^ (r₀ - 2 - m) := by
            rw [← pow_add, ← hr_eq]
          have hpow_eq : (((2 : ℝ) ^ a) ^ (r₀ - 2 - m))⁻¹ = ((1 / 2 : ℝ) ^ (r₀ - 2 - m)) ^ a := by
            rw [← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
            simp [one_div]
          rw [div_pow, div_div_eq_mul_div, hpow_split, ← hpow_eq]
          field_simp
        exact hstep1.trans_eq hstep2
      have heq : (fun a : ℕ => factoringCount a / ((2 : ℝ) ^ a) ^ D) =
          (fun a : ℕ => (SLnCard a / ((2 : ℝ) ^ a) ^ m) ^ (r₀ - 1) * (1 + surfErr a)) := by
        funext a
        rw [hfac1 a, hD1, mul_div_right_comm, div_pow]
        congr 1
        congr 1
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [heq]
      have h1 : Tendsto (fun a : ℕ => (SLnCard a / ((2 : ℝ) ^ a) ^ m) ^ (r₀ - 1)) atTop (nhds 1) := by
        simpa using hSL_asymp.pow (r₀ - 1)
      have h2 : Tendsto (fun a : ℕ => 1 + surfErr a) atTop (nhds 1) := by
        simpa using hsurf_tendsto.const_add 1
      simpa using h1.mul h2
  -- Combine both terms.
  have hsum : (fun a : ℕ => Ycount a / ((2 : ℝ) ^ a) ^ D) =
      (fun a : ℕ => factoringCount a / ((2 : ℝ) ^ a) ^ D +
        nontrivialCCount a / ((2 : ℝ) ^ a) ^ D) := by
    funext a
    rw [hsplit a, add_div]
  rw [hsum]
  simpa using hfac_tendsto.add hnt_tendsto

/-! ### 3. Section 2.2: Lück Eigenvalue Cutoff and Spectral Convergence -/

private lemma luck_mass_bound (E : EigenvalueSequence) (i : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    E.normalizedMassIn i ε ≤ (E.s : ℝ) * Real.log E.L / Real.log (1 / ε) := by
  let P : Finset (Fin (E.s * E.N i)) := Finset.univ.filter (fun j => 0 < E.vals i j)
  let A : Finset (Fin (E.s * E.N i)) :=
    Finset.univ.filter (fun j => 0 < E.vals i j ∧ E.vals i j ≤ ε)
  let B : Finset (Fin (E.s * E.N i)) := Finset.univ.filter (fun j => ε < E.vals i j)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB
    linarith
  have hunion : A ∪ B = P := by
    ext j
    simp only [A, B, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hpos, _⟩ | hgt)
      · exact hpos
      · linarith
    · intro hpos
      by_cases hle : E.vals i j ≤ ε
      · exact Or.inl ⟨hpos, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
  have hprod_bound : ∀ (S : Finset (Fin (E.s * E.N i))) (c : ℝ), 0 ≤ c →
      (∀ j ∈ S, 0 ≤ E.vals i j ∧ E.vals i j ≤ c) → ∏ j ∈ S, E.vals i j ≤ c ^ S.card := by
    intro S c hc
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S ha ih =>
      intro hS
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha' := hS a (Finset.mem_insert_self a S)
      have hS' : ∀ j ∈ S, 0 ≤ E.vals i j ∧ E.vals i j ≤ c :=
        fun j hj => hS j (Finset.mem_insert_of_mem hj)
      exact mul_le_mul ha'.2 (ih hS')
        (Finset.prod_nonneg fun j hj => (hS' j hj).1) hc
  have hprod_A : ∏ j ∈ A, E.vals i j ≤ ε ^ A.card := by
    refine hprod_bound A ε (le_of_lt hε0) fun j hj => ?_
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨le_of_lt hj.1, hj.2⟩
  have hprod_B : ∏ j ∈ B, E.vals i j ≤ E.L ^ (E.s * E.N i) := by
    have hB_le : ∏ j ∈ B, E.vals i j ≤ E.L ^ B.card :=
      hprod_bound B E.L (by linarith [E.hL]) (fun j _ => ⟨E.hnonneg i j, E.hle i j⟩)
    have hcard_le : B.card ≤ E.s * E.N i := by
      simpa [Fintype.card_fin] using B.card_le_univ
    exact hB_le.trans (pow_le_pow_right₀ (le_of_lt E.hL) hcard_le)
  have hprod_A_nonneg : 0 ≤ ∏ j ∈ A, E.vals i j :=
    Finset.prod_nonneg (fun j _ => E.hnonneg i j)
  have hprod_B_nonneg : 0 ≤ ∏ j ∈ B, E.vals i j :=
    Finset.prod_nonneg (fun j _ => E.hnonneg i j)
  have h1_le : (1 : ℝ) ≤ ε ^ A.card * E.L ^ (E.s * E.N i) := by
    calc
      (1 : ℝ) ≤ ∏ j ∈ P, E.vals i j := E.hprod_pos i
      _ = (∏ j ∈ A, E.vals i j) * (∏ j ∈ B, E.vals i j) := by
            rw [← hunion, Finset.prod_union hdisj]
      _ ≤ ε ^ A.card * E.L ^ (E.s * E.N i) :=
            mul_le_mul hprod_A hprod_B hprod_B_nonneg (by positivity)
  have hL_pos : 0 < E.L := by linarith [E.hL]
  have hlog : (0 : ℝ) ≤ Real.log (ε ^ A.card * E.L ^ (E.s * E.N i)) := by
    simpa [Real.log_one] using Real.log_le_log (by norm_num) h1_le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hlog_inv : Real.log ε = -Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog_inv] at hlog
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; exact hε1)
  have hN_pos : (0 : ℝ) < (E.N i : ℝ) := Nat.cast_pos.mpr (E.hN i)
  have hineq : (A.card : ℝ) * Real.log (1 / ε) ≤ (E.s : ℝ) * (E.N i : ℝ) * Real.log E.L := by
    push_cast at hlog
    linarith
  show (A.card : ℝ) / (E.N i : ℝ) ≤ (E.s : ℝ) * Real.log E.L / Real.log (1 / ε)
  rw [div_le_div_iff₀ hN_pos hlog_pos]
  linarith

private lemma normalizedEval_polynomial (E : EigenvalueSequence) (i : ℕ) (p : ℝ[X]) :
    E.normalizedEval i (fun x => p.eval x) = ∑ k ∈ p.support, p.coeff k * E.moment i k := by
  unfold EigenvalueSequence.normalizedEval EigenvalueSequence.moment
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_assoc, div_eq_mul_inv]

private lemma normalizedEval_polynomial_tendsto
    (E : EigenvalueSequence) (m : ℕ → ℝ)
    (hm : ∀ k : ℕ, Tendsto (fun i => E.moment i k) atTop (nhds (m k))) (p : ℝ[X]) :
    Tendsto (fun i => E.normalizedEval i (fun x => p.eval x)) atTop
      (nhds (∑ k ∈ p.support, p.coeff k * m k)) := by
  simp_rw [normalizedEval_polynomial]
  exact tendsto_finsetSum p.support (fun k _ => (hm k).const_mul (p.coeff k))

private lemma normalizedEval_sub_le (E : EigenvalueSequence) (i : ℕ) (f g : ℝ → ℝ) (η : ℝ)
    (hfg : ∀ x ∈ Set.Icc (0 : ℝ) E.L, |f x - g x| ≤ η) :
    |E.normalizedEval i f - E.normalizedEval i g| ≤ (E.s : ℝ) * η := by
  unfold EigenvalueSequence.normalizedEval
  have hN_pos : (0 : ℝ) < (E.N i : ℝ) := Nat.cast_pos.mpr (E.hN i)
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN_pos]
  calc
    |∑ j : Fin (E.s * E.N i), (f (E.vals i j) - g (E.vals i j))| / (E.N i : ℝ)
        ≤ (∑ j : Fin (E.s * E.N i), |f (E.vals i j) - g (E.vals i j)|) / (E.N i : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hN_pos)
    _ ≤ (∑ _j : Fin (E.s * E.N i), η) / (E.N i : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
          exact Finset.sum_le_sum (fun j _ => hfg _ ⟨E.hnonneg i j, E.hle i j⟩)
    _ = (E.s : ℝ) * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          field_simp

private lemma normalizedEval_continuous_tendsto
    (E : EigenvalueSequence) (m : ℕ → ℝ)
    (hm : ∀ k : ℕ, Tendsto (fun i => E.moment i k) atTop (nhds (m k)))
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ Lf : ℝ, Tendsto (fun i => E.normalizedEval i f) atTop (nhds Lf) := by
  have hcauchy : CauchySeq (fun i => E.normalizedEval i f) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    set δp : ℝ := η / (3 * ((E.s : ℝ) + 1))
    have hδp : 0 < δp := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 E.L f hf.continuousOn δp hδp
    have hp_cauchy : CauchySeq (fun i => E.normalizedEval i (fun x => p.eval x)) :=
      (normalizedEval_polynomial_tendsto E m hm p).cauchySeq
    rw [Metric.cauchySeq_iff] at hp_cauchy
    obtain ⟨N₀, hN₀⟩ := hp_cauchy (η / 3) (by positivity)
    refine ⟨N₀, fun i hi j hj => ?_⟩
    have hdiff_i : |E.normalizedEval i f - E.normalizedEval i (fun x => p.eval x)| ≤
        (E.s : ℝ) * δp := by
      refine normalizedEval_sub_le E i f (fun x => p.eval x) δp ?_
      intro x hx
      rw [abs_sub_comm]
      exact le_of_lt (hp x hx)
    have hdiff_j : |E.normalizedEval j f - E.normalizedEval j (fun x => p.eval x)| ≤
        (E.s : ℝ) * δp := by
      refine normalizedEval_sub_le E j f (fun x => p.eval x) δp ?_
      intro x hx
      rw [abs_sub_comm]
      exact le_of_lt (hp x hx)
    have hs_lt : (E.s : ℝ) * δp < η / 3 := by
      have hsp : (0 : ℝ) < (E.s : ℝ) + 1 := by positivity
      have hle : (E.s : ℝ) < (E.s : ℝ) + 1 := by linarith
      have : (E.s : ℝ) * δp < ((E.s : ℝ) + 1) * δp := mul_lt_mul_of_pos_right hle hδp
      have heq : ((E.s : ℝ) + 1) * δp = η / 3 := by
        dsimp [δp]
        field_simp
      linarith
    have hmid : |E.normalizedEval i (fun x => p.eval x) -
        E.normalizedEval j (fun x => p.eval x)| < η / 3 := by
      simpa [Real.dist_eq] using hN₀ i hi j hj
    rw [Real.dist_eq]
    have htri :
        |E.normalizedEval i f - E.normalizedEval j f| ≤
          |E.normalizedEval i f - E.normalizedEval i (fun x => p.eval x)| +
          |E.normalizedEval i (fun x => p.eval x) - E.normalizedEval j (fun x => p.eval x)| +
          |E.normalizedEval j f - E.normalizedEval j (fun x => p.eval x)| := by
      have h1 : E.normalizedEval i f - E.normalizedEval j f =
          (E.normalizedEval i f - E.normalizedEval i (fun x => p.eval x)) +
          ((E.normalizedEval i (fun x => p.eval x) - E.normalizedEval j (fun x => p.eval x)) +
            (E.normalizedEval j (fun x => p.eval x) - E.normalizedEval j f)) := by ring
      rw [h1]
      have h2 := abs_add_le
        (E.normalizedEval i f - E.normalizedEval i (fun x => p.eval x))
        ((E.normalizedEval i (fun x => p.eval x) - E.normalizedEval j (fun x => p.eval x)) +
          (E.normalizedEval j (fun x => p.eval x) - E.normalizedEval j f))
      have h3 := abs_add_le
        (E.normalizedEval i (fun x => p.eval x) - E.normalizedEval j (fun x => p.eval x))
        (E.normalizedEval j (fun x => p.eval x) - E.normalizedEval j f)
      rw [abs_sub_comm (E.normalizedEval j (fun x => p.eval x)) (E.normalizedEval j f)] at h3
      linarith
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

private lemma normalizedEval_continuous_eq_of_same_moments
    (E E' : EigenvalueSequence) (m : ℕ → ℝ)
    (hm : ∀ k : ℕ, Tendsto (fun i => E.moment i k) atTop (nhds (m k)))
    (hm' : ∀ k : ℕ, Tendsto (fun i => E'.moment i k) atTop (nhds (m k)))
    (f : ℝ → ℝ) (hf : Continuous f) (L1 L2 : ℝ)
    (hL1 : Tendsto (fun i => E.normalizedEval i f) atTop (nhds L1))
    (hL2 : Tendsto (fun i => E'.normalizedEval i f) atTop (nhds L2)) :
    L1 = L2 := by
  by_contra hne
  set η : ℝ := |L1 - L2| / 3
  have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  set M : ℝ := max E.L E'.L
  set S : ℝ := (max E.s E'.s : ℝ) + 1
  have hS : 0 < S := by positivity
  set δp : ℝ := η / S
  have hδp : 0 < δp := div_pos hη hS
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 M f hf.continuousOn δp hδp
  set Lp : ℝ := ∑ k ∈ p.support, p.coeff k * m k
  have hp1 := normalizedEval_polynomial_tendsto E m hm p
  have hp2 := normalizedEval_polynomial_tendsto E' m hm' p
  have hbd1 : |L1 - Lp| ≤ (E.s : ℝ) * δp := by
    have hsub := (hL1.sub hp1).abs
    refine le_of_tendsto hsub (Eventually.of_forall fun i => ?_)
    refine normalizedEval_sub_le E i f (fun x => p.eval x) δp ?_
    intro x hx
    rw [abs_sub_comm]
    exact le_of_lt (hp x ⟨hx.1, hx.2.trans (le_max_left _ _)⟩)
  have hbd2 : |L2 - Lp| ≤ (E'.s : ℝ) * δp := by
    have hsub := (hL2.sub hp2).abs
    refine le_of_tendsto hsub (Eventually.of_forall fun i => ?_)
    refine normalizedEval_sub_le E' i f (fun x => p.eval x) δp ?_
    intro x hx
    rw [abs_sub_comm]
    exact le_of_lt (hp x ⟨hx.1, hx.2.trans (le_max_right _ _)⟩)
  have hs1 : (E.s : ℝ) * δp ≤ η := by
    have h1 : (E.s : ℝ) ≤ S := by
      have : (E.s : ℝ) ≤ max (E.s : ℝ) (E'.s : ℝ) := le_max_left _ _
      linarith
    calc (E.s : ℝ) * δp ≤ S * δp := mul_le_mul_of_nonneg_right h1 (le_of_lt hδp)
      _ = η := by dsimp [δp]; field_simp
  have hs2 : (E'.s : ℝ) * δp ≤ η := by
    have h1 : (E'.s : ℝ) ≤ S := by
      have : (E'.s : ℝ) ≤ max (E.s : ℝ) (E'.s : ℝ) := le_max_right _ _
      linarith
    calc (E'.s : ℝ) * δp ≤ S * δp := mul_le_mul_of_nonneg_right h1 (le_of_lt hδp)
      _ = η := by dsimp [δp]; field_simp
  have htri : |L1 - L2| ≤ |L1 - Lp| + |L2 - Lp| := by
    have h1 : L1 - L2 = (L1 - Lp) + (Lp - L2) := by ring
    rw [h1]
    have h2 := abs_add_le (L1 - Lp) (Lp - L2)
    rw [abs_sub_comm Lp L2] at h2
    exact h2
  have hη_eq : 3 * η = |L1 - L2| := by dsimp [η]; ring
  linarith

private noncomputable def cutoffFun (ε : ℝ) (x : ℝ) : ℝ := max 0 (1 - x / ε)

private lemma continuous_cutoffFun (ε : ℝ) : Continuous (cutoffFun ε) := by
  unfold cutoffFun
  exact continuous_const.max (continuous_const.sub (continuous_id.div_const ε))

private lemma cutoffFun_sandwich (E : EigenvalueSequence) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    E.normalizedNullity i ≤ E.normalizedEval i (cutoffFun ε) ∧
    E.normalizedEval i (cutoffFun ε) ≤ E.normalizedNullity i + E.normalizedMassIn i ε := by
  let Z : Finset (Fin (E.s * E.N i)) := Finset.univ.filter (fun j => E.vals i j = 0)
  let A : Finset (Fin (E.s * E.N i)) :=
    Finset.univ.filter (fun j => 0 < E.vals i j ∧ E.vals i j ≤ ε)
  let B : Finset (Fin (E.s * E.N i)) := Finset.univ.filter (fun j => ε < E.vals i j)
  have hZA : Disjoint Z A := by
    rw [Finset.disjoint_left]
    intro j hjZ hjA
    simp only [Z, A, Finset.mem_filter, Finset.mem_univ, true_and] at hjZ hjA
    linarith
  have hZAB : Disjoint (Z ∪ A) B := by
    rw [Finset.disjoint_left]
    intro j hjZA hjB
    simp only [Z, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hjZA hjB
    rcases hjZA with hjZ | ⟨_, hjle⟩ <;> linarith
  have huniv : Z ∪ A ∪ B = Finset.univ := by
    ext j
    simp only [Z, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hnn := E.hnonneg i j
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exact Or.inl (Or.inl h0.symm)
    · by_cases hle : E.vals i j ≤ ε
      · exact Or.inl (Or.inr ⟨hpos, hle⟩)
      · exact Or.inr (lt_of_not_ge hle)
  have hsum_split :
      ∑ j : Fin (E.s * E.N i), cutoffFun ε (E.vals i j) =
        (∑ j ∈ Z, cutoffFun ε (E.vals i j)) +
        (∑ j ∈ A, cutoffFun ε (E.vals i j)) +
        (∑ j ∈ B, cutoffFun ε (E.vals i j)) := by
    rw [← huniv, Finset.sum_union hZAB, Finset.sum_union hZA]
  have hZ_sum : ∑ j ∈ Z, cutoffFun ε (E.vals i j) = (Z.card : ℝ) := by
    have : ∀ j ∈ Z, cutoffFun ε (E.vals i j) = 1 := by
      intro j hj
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [cutoffFun, hj]
    rw [Finset.sum_congr rfl this]
    simp
  have hB_sum : ∑ j ∈ B, cutoffFun ε (E.vals i j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hge1 : 1 ≤ E.vals i j / ε := (one_le_div hε).mpr (le_of_lt hj)
    simp [cutoffFun, max_eq_left (by linarith : 1 - E.vals i j / ε ≤ 0)]
  have hA_ge : 0 ≤ ∑ j ∈ A, cutoffFun ε (E.vals i j) :=
    Finset.sum_nonneg (fun j _ => le_max_left _ _)
  have hA_le : ∑ j ∈ A, cutoffFun ε (E.vals i j) ≤ (A.card : ℝ) := by
    calc
      ∑ j ∈ A, cutoffFun ε (E.vals i j) ≤ ∑ _j ∈ A, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hdiv : 0 ≤ E.vals i j / ε := div_nonneg (le_of_lt hj.1) (le_of_lt hε)
        exact max_le (by norm_num) (by linarith)
      _ = (A.card : ℝ) := by simp
  have hN_pos : (0 : ℝ) < (E.N i : ℝ) := Nat.cast_pos.mpr (E.hN i)
  unfold EigenvalueSequence.normalizedNullity EigenvalueSequence.normalizedEval
    EigenvalueSequence.normalizedMassIn
  rw [hsum_split, hZ_sum, hB_sum, add_zero, ← add_div]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)
  · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)

private lemma exists_small_eps_bound (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ C / Real.log (1 / ε) < η := by
  set M : ℝ := C / η + 1
  have hM : 0 < M := by positivity
  refine ⟨Real.exp (-M), Real.exp_pos (-M), ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    linarith
  · have hlog : Real.log (1 / Real.exp (-M)) = M := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog, div_lt_iff₀ hM]
    have h1 : C / η * η = C := div_mul_cancel₀ C (ne_of_gt hη)
    have h2 : M * η = C + η := by
      dsimp [M]
      rw [add_mul, h1, one_mul]
    linarith

/-- Unconditional Section 2.2 Lück spectral cutoff theorem. -/
theorem luck_eigenvalue_cutoff_limit
    (E : EigenvalueSequence) (m : ℕ → ℝ)
    (hm : ∀ k : ℕ, Tendsto (fun i => E.moment i k) atTop (nhds (m k))) :
    (∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      E.normalizedMassIn i ε ≤ (E.s : ℝ) * Real.log E.L / Real.log (1 / ε)) ∧
    (∃ ν : ℝ, Tendsto E.normalizedNullity atTop (nhds ν)) ∧
    (∀ E' : EigenvalueSequence,
      (∀ k : ℕ, Tendsto (fun i => E'.moment i k) atTop (nhds (m k))) →
      ∀ ν ν' : ℝ,
        Tendsto E.normalizedNullity atTop (nhds ν) →
        Tendsto E'.normalizedNullity atTop (nhds ν') →
        ν = ν') := by
  refine ⟨fun i ε hε0 hε1 => luck_mass_bound E i hε0 hε1, ?_, ?_⟩
  · -- Existence of limit via Cauchy sequence + cutoff approximation.
    have hcauchy : CauchySeq E.normalizedNullity := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      have hC_nonneg : 0 ≤ (E.s : ℝ) * Real.log E.L :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.log_pos E.hL))
      obtain ⟨ε, hε0, hε1, hε_bd⟩ := exists_small_eps_bound ((E.s : ℝ) * Real.log E.L)
        (η / 3) hC_nonneg (by positivity)
      obtain ⟨Lf, hLf⟩ := normalizedEval_continuous_tendsto E m hm (cutoffFun ε)
        (continuous_cutoffFun ε)
      have hf_cauchy := hLf.cauchySeq
      rw [Metric.cauchySeq_iff] at hf_cauchy
      obtain ⟨N₀, hN₀⟩ := hf_cauchy (η / 3) (by positivity)
      refine ⟨N₀, fun i hi j hj => ?_⟩
      have hsi := cutoffFun_sandwich E i hε0
      have hsj := cutoffFun_sandwich E j hε0
      have hmi := (luck_mass_bound E i hε0 hε1).trans_lt hε_bd
      have hmj := (luck_mass_bound E j hε0 hε1).trans_lt hε_bd
      have hmid : |E.normalizedEval i (cutoffFun ε) - E.normalizedEval j (cutoffFun ε)| < η / 3 := by
        simpa [Real.dist_eq] using hN₀ i hi j hj
      rw [Real.dist_eq]
      rw [abs_lt] at hmid ⊢
      constructor <;> linarith
    exact cauchySeq_tendsto_of_complete hcauchy
  · -- Uniqueness across two sequences with identical moment limits.
    intro E' hm' ν ν' hν hν'
    by_contra hne
    set η : ℝ := |ν - ν'| / 3
    have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    set Cmax : ℝ := max ((E.s : ℝ) * Real.log E.L) ((E'.s : ℝ) * Real.log E'.L)
    have hCmax : 0 ≤ Cmax :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.log_pos E.hL))) (le_max_left _ _)
    obtain ⟨ε, hε0, hε1, hε_bd⟩ := exists_small_eps_bound Cmax η hCmax hη
    obtain ⟨L1, hL1⟩ := normalizedEval_continuous_tendsto E m hm (cutoffFun ε)
      (continuous_cutoffFun ε)
    obtain ⟨L2, hL2⟩ := normalizedEval_continuous_tendsto E' m hm' (cutoffFun ε)
      (continuous_cutoffFun ε)
    have hL_eq : L1 = L2 :=
      normalizedEval_continuous_eq_of_same_moments E E' m hm hm'
        (cutoffFun ε) (continuous_cutoffFun ε) L1 L2 hL1 hL2
    have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; exact hε1)
    have h1_le : ν ≤ L1 :=
      le_of_tendsto_of_tendsto hν hL1 (Eventually.of_forall fun i => (cutoffFun_sandwich E i hε0).1)
    have h1_ge : L1 ≤ ν + η := by
      have hupper : ∀ i, E.normalizedEval i (cutoffFun ε) ≤ E.normalizedNullity i + η := by
        intro i
        have hmb := luck_mass_bound E i hε0 hε1
        have hlt : (E.s : ℝ) * Real.log E.L / Real.log (1 / ε) < η :=
          (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hlog_pos)).trans_lt hε_bd
        linarith [(cutoffFun_sandwich E i hε0).2]
      exact le_of_tendsto_of_tendsto hL1 (hν.add_const η) (Eventually.of_forall hupper)
    have h2_le : ν' ≤ L2 :=
      le_of_tendsto_of_tendsto hν' hL2 (Eventually.of_forall fun i => (cutoffFun_sandwich E' i hε0).1)
    have h2_ge : L2 ≤ ν' + η := by
      have hupper : ∀ i, E'.normalizedEval i (cutoffFun ε) ≤ E'.normalizedNullity i + η := by
        intro i
        have hmb := luck_mass_bound E' i hε0 hε1
        have hlt : (E'.s : ℝ) * Real.log E'.L / Real.log (1 / ε) < η :=
          (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hlog_pos)).trans_lt hε_bd
        linarith [(cutoffFun_sandwich E' i hε0).2]
      exact le_of_tendsto_of_tendsto hL2 (hν'.add_const η) (Eventually.of_forall hupper)
    rw [← hL_eq] at h2_le h2_ge
    have habs : |ν - ν'| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    have hη_eq : 3 * η = |ν - ν'| := by dsimp [η]; ring
    linarith

/-! ### 4. Section 2.2: Betti-Gap Arithmetic `(eq:gap-two)` -/

/-- Unconditional Section 2.2 Betti-gap arithmetic `(eq:gap-two)` for any achievable cover
index `k ≥ δ + dU + 1`. -/
theorem kernel_density_betti_gap_and_relators
    (δ r e dU k : ℕ) (hδ : δ ≤ 1) (hr : 1 + δ < r) (he : 2 ≤ e) (hk : δ + dU + 1 ≤ k) :
    let r₀ := 1 + δ + k * (r - 1 - δ)
    let c₀ := k * (r - 1 - δ)
    1 ≤ k ∧ (r₀ + dU : ℝ) - 1 < (e : ℝ) * (c₀ : ℝ) ∧
    ∀ (b1F2 : ℕ), b1F2 ≤ r₀ + dU → ((b1F2 : ℝ) - 1) / (e : ℝ) < (c₀ : ℝ) := by
  intro r₀ c₀
  have hk1 : 1 ≤ k := by omega
  have hr_sub : 1 ≤ r - 1 - δ := by omega
  have hc₀_ge_k : k ≤ c₀ := Nat.le_mul_of_pos_right k hr_sub
  have hgap_nat : r₀ + dU - 1 < e * c₀ := by
    have h1 : r₀ + dU - 1 = δ + dU + c₀ := by omega
    have h2 : δ + dU < k := by omega
    have h3 : 2 * c₀ ≤ e * c₀ := Nat.mul_le_mul_right c₀ he
    omega
  have hgap_real : (r₀ + dU : ℝ) - 1 < (e : ℝ) * (c₀ : ℝ) := by
    have hpos : 1 ≤ r₀ + dU := by omega
    have hcast : ((r₀ + dU - 1 : ℕ) : ℝ) < ((e * c₀ : ℕ) : ℝ) := Nat.cast_lt.mpr hgap_nat
    rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hcast
    exact hcast
  refine ⟨hk1, hgap_real, ?_⟩
  intro b1F2 hb
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  rw [div_lt_iff₀ he_pos]
  have hb_real : (b1F2 : ℝ) ≤ (r₀ + dU : ℝ) := by
    exact_mod_cast hb
  linarith

end BridsonSeifertProfinite.Proofs
