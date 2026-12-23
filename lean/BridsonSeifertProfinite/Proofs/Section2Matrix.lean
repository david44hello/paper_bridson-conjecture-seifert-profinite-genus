-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix
open Filter Topology

/-! ### Section 2.2 Cellular Boundary Matrices over `ℤ[J]` and Lück Moment Stabilization -/

@[simp]
lemma groupRingStar_coeff {J : Type*} [Group J] (x : MonoidAlgebra ℤ J) (g : J) :
    (groupRingStar x).coeff g = x.coeff g⁻¹ := by
  simp [groupRingStar, Finsupp.equivMapDomain_apply]

lemma inducedIntMatrix_apply {J : Type*} [Group J] (N : Subgroup J) [N.Normal]
    {r s : ℕ} (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J))
    (p : Fin r × (J ⧸ N)) (q : Fin s × (J ⧸ N)) :
    inducedIntMatrix N M p q =
      ∑ g ∈ (M p.1 q.1).coeff.support,
        if (QuotientGroup.mk g : J ⧸ N) * q.2 = p.2 then (M p.1 q.1).coeff g else 0 := rfl

lemma inducedIntMatrix_transpose {J : Type*} [Group J] (N : Subgroup J) [N.Normal]
    {r s : ℕ} (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J)) :
    (inducedIntMatrix N M)ᵀ = inducedIntMatrix N (groupRingConjTranspose M) := by
  ext p q
  rw [Matrix.transpose_apply, inducedIntMatrix_apply, inducedIntMatrix_apply]
  change (∑ g ∈ (M q.1 p.1).coeff.support,
      if (QuotientGroup.mk g : J ⧸ N) * p.2 = q.2 then (M q.1 p.1).coeff g else 0) =
    ∑ g ∈ (groupRingStar (M q.1 p.1)).coeff.support,
      if (QuotientGroup.mk g : J ⧸ N) * q.2 = p.2 then (groupRingStar (M q.1 p.1)).coeff g else 0
  refine Finset.sum_bij (fun g _ => g⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finsupp.mem_support_iff] at hg ⊢
    simpa using hg
  · intro g₁ _ g₂ _ h
    exact inv_injective h
  · intro g hg
    refine ⟨g⁻¹, ?_, inv_inv g⟩
    rw [Finsupp.mem_support_iff] at hg ⊢
    simpa using hg
  · intro g _
    simp only [groupRingStar_coeff, inv_inv, QuotientGroup.mk_inv]
    have hiff : ((QuotientGroup.mk g : J ⧸ N) * p.2 = q.2) ↔
        ((QuotientGroup.mk g : J ⧸ N)⁻¹ * q.2 = p.2) := by
      constructor
      · intro h; rw [← h, inv_mul_cancel_left]
      · intro h; rw [← h, mul_inv_cancel_left]
    by_cases h : (QuotientGroup.mk g : J ⧸ N) * p.2 = q.2
    · have h' := hiff.mp h
      simp [h, h']
    · have h' : (QuotientGroup.mk g : J ⧸ N)⁻¹ * q.2 ≠ p.2 := fun h2 => h (hiff.mpr h2)
      simp [h, h']

/-- Induced matrix of a product of `ℤ[J]`-matrices equals the product of induced matrices. -/
lemma inducedIntMatrix_mul {J : Type*} [Group J] (N : Subgroup J) [N.Normal] [Fintype (J ⧸ N)]
    {p q s : ℕ}
    (A : Matrix (Fin p) (Fin q) (MonoidAlgebra ℤ J))
    (B : Matrix (Fin q) (Fin s) (MonoidAlgebra ℤ J)) :
    inducedIntMatrix N (A * B) = inducedIntMatrix N A * inducedIntMatrix N B := by
  ext ⟨a, x⟩ ⟨c, z⟩
  rw [inducedIntMatrix_apply]
  change (∑ g ∈ ((A * B) a c).coeff.support,
      if (QuotientGroup.mk g : J ⧸ N) * z = x then ((A * B) a c).coeff g else 0) =
    (inducedIntMatrix N A * inducedIntMatrix N B) (a, x) (c, z)
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hAB : (A * B) a c = ∑ b : Fin q, A a b * B b c := Matrix.mul_apply
  rw [hAB]
  let evalCoset : (J ⧸ N) → (J ⧸ N) → MonoidAlgebra ℤ J →+ ℤ := fun u v =>
    { toFun := fun f =>
        ∑ g ∈ f.coeff.support, if (QuotientGroup.mk g : J ⧸ N) * v = u then f.coeff g else 0
      map_zero' := by simp
      map_add' := fun f₁ f₂ => by
        let fn : J → ℤ → ℤ := fun g r =>
          if (QuotientGroup.mk g : J ⧸ N) * v = u then r else 0
        have hfn0 : ∀ g, fn g 0 = 0 := fun g => by simp [fn]
        have hfnadd : ∀ g r₁ r₂, fn g (r₁ + r₂) = fn g r₁ + fn g r₂ := fun g r₁ r₂ => by
          simp only [fn]; split_ifs <;> simp
        have hsum := Finsupp.sum_add_index (f := f₁.coeff) (g := f₂.coeff) (h := fn)
          (fun g _ => hfn0 g) (fun g _ => hfnadd g)
        simpa [Finsupp.sum, fn, MonoidAlgebra.coeff_add] using hsum }
  have heval_eq : ∀ (u v : J ⧸ N) (f : MonoidAlgebra ℤ J),
      evalCoset u v f =
        ∑ g ∈ f.coeff.support, if (QuotientGroup.mk g : J ⧸ N) * v = u then f.coeff g else 0 :=
    fun _ _ _ => rfl
  rw [← heval_eq x z, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmul_eval : ∀ (f h : MonoidAlgebra ℤ J),
      evalCoset x z (f * h) = ∑ y : J ⧸ N, evalCoset x y f * evalCoset y z h := by
    intro f h
    have hL : evalCoset x z (f * h) =
        ∑ g₁ ∈ f.coeff.support, ∑ g₂ ∈ h.coeff.support,
          if (QuotientGroup.mk (g₁ * g₂) : J ⧸ N) * z = x then f.coeff g₁ * h.coeff g₂ else 0 := by
      rw [MonoidAlgebra.mul_def, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      change (∑ g ∈ (Finsupp.single (g₁ * g₂) (f.coeff g₁ * h.coeff g₂)).support,
          if (QuotientGroup.mk g : J ⧸ N) * z = x then
            (Finsupp.single (g₁ * g₂) (f.coeff g₁ * h.coeff g₂)) g else 0) = _
      have hss := Finsupp.sum_single_index (a := g₁ * g₂) (b := f.coeff g₁ * h.coeff g₂)
        (h := fun g r => if (QuotientGroup.mk g : J ⧸ N) * z = x then r else 0) (by split_ifs <;> rfl)
      exact hss
    rw [hL]
    simp_rw [heval_eq]
    have hR : ∑ y : J ⧸ N,
        (∑ g₁ ∈ f.coeff.support, if (QuotientGroup.mk g₁ : J ⧸ N) * y = x then f.coeff g₁ else 0) *
        (∑ g₂ ∈ h.coeff.support, if (QuotientGroup.mk g₂ : J ⧸ N) * z = y then h.coeff g₂ else 0) =
      ∑ g₁ ∈ f.coeff.support, ∑ g₂ ∈ h.coeff.support,
        ∑ y : J ⧸ N,
          (if (QuotientGroup.mk g₁ : J ⧸ N) * y = x then f.coeff g₁ else 0) *
          (if (QuotientGroup.mk g₂ : J ⧸ N) * z = y then h.coeff g₂ else 0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_comm]
    rw [hR]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
    have huniq : (∑ y : J ⧸ N,
        (if (QuotientGroup.mk g₁ : J ⧸ N) * y = x then f.coeff g₁ else 0) *
        (if (QuotientGroup.mk g₂ : J ⧸ N) * z = y then h.coeff g₂ else 0)) =
      (if (QuotientGroup.mk g₁ : J ⧸ N) * ((QuotientGroup.mk g₂ : J ⧸ N) * z) = x then f.coeff g₁ else 0) *
        h.coeff g₂ := by
      rw [Finset.sum_eq_single ((QuotientGroup.mk g₂ : J ⧸ N) * z)]
      · simp
      · intro y _ hy
        have hne : (QuotientGroup.mk g₂ : J ⧸ N) * z ≠ y := hy.symm
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [huniq, QuotientGroup.mk_mul, mul_assoc]
    split_ifs <;> simp
  rw [hmul_eval]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [heval_eq, heval_eq, inducedIntMatrix_apply, inducedIntMatrix_apply]

lemma inducedIntMatrix_pow {J : Type*} [Group J] (N : Subgroup J) [N.Normal] [Fintype (J ⧸ N)]
    {s : ℕ} (D : Matrix (Fin s) (Fin s) (MonoidAlgebra ℤ J)) (k : ℕ) :
    inducedIntMatrix N (D ^ k) = (inducedIntMatrix N D) ^ k := by
  induction k with
  | zero =>
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [pow_zero, pow_zero, inducedIntMatrix_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      have hone : (1 : MonoidAlgebra ℤ J).coeff = Finsupp.single (1 : J) (1 : ℤ) := rfl
      rw [hone]
      simp [QuotientGroup.mk_one, eq_comm]
    · simp only [hab, ↓reduceIte, Prod.mk.injEq, false_and, MonoidAlgebra.coeff_zero,
        Finsupp.support_zero, Finset.sum_empty]
  | succ k ih =>
    rw [pow_succ, pow_succ, inducedIntMatrix_mul, ih]

/-- Normalized trace of `inducedIntMatrix N D` equals the sum of diagonal coefficients in `N`. -/
lemma inducedIntMatrix_trace_div {J : Type*} [Group J] (N : Subgroup J) [N.Normal] [Fintype (J ⧸ N)]
    {s : ℕ} (D : Matrix (Fin s) (Fin s) (MonoidAlgebra ℤ J)) :
    ((inducedIntMatrix N D).trace : ℝ) / (Fintype.card (J ⧸ N) : ℝ) =
      ∑ a : Fin s, ((∑ g ∈ (D a a).coeff.support, if g ∈ N then (D a a).coeff g else 0 : ℤ) : ℝ) := by
  have htr : (inducedIntMatrix N D).trace =
      (Fintype.card (J ⧸ N) : ℤ) *
        ∑ a : Fin s, ∑ g ∈ (D a a).coeff.support, if g ∈ N then (D a a).coeff g else 0 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply]
    have hinner : ∀ (a : Fin s) (x : J ⧸ N),
        inducedIntMatrix N D (a, x) (a, x) =
          ∑ g ∈ (D a a).coeff.support, if g ∈ N then (D a a).coeff g else 0 := by
      intro a x
      rw [inducedIntMatrix_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hiff : ((QuotientGroup.mk g : J ⧸ N) * x = x) ↔ g ∈ N := by
        have hmk1 : ((QuotientGroup.mk g : J ⧸ N) = 1) ↔ g ∈ N := by
          rw [← QuotientGroup.mk_one, QuotientGroup.eq]
          simp
        constructor
        · intro h
          exact hmk1.mp (mul_right_cancel (h.trans (one_mul x).symm))
        · intro h
          rw [hmk1.mpr h, one_mul]
      by_cases hg : g ∈ N
      · have h' := hiff.mpr hg
        simp [hg, h']
      · have h' : (QuotientGroup.mk g : J ⧸ N) * x ≠ x := fun h => hg (hiff.mp h)
        simp [hg, h']
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  rw [htr, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  have hpos : (Fintype.card (J ⧸ N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_cancel_left₀ _ hpos]

/-- Helper: trace of `k`-th power of a real symmetric matrix equals the sum of `k`-th powers
of its eigenvalues. -/
lemma trace_pow_eq_sum_eigenvalues_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : n, (hA.eigenvalues i) ^ k := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hU_mul : star U * U = 1 := by simp [U]
  have hU_mul' : U * star U = 1 := by simp [U]
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hpow : A ^ k = U * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ k) * star U := by
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, mul_one, hU_mul']
    | succ k ih =>
      rw [pow_succ, ih]
      calc
        U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * star U * A
            = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * star U *
                (U * Matrix.diagonal hA.eigenvalues * star U) :=
              congrArg (fun X => U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * star U * X) hspec
        _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * (star U * U) *
                Matrix.diagonal hA.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => hA.eigenvalues i ^ k) *
              Matrix.diagonal hA.eigenvalues) * star U := by
              rw [hU_mul, mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ (k + 1)) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [← pow_succ]
  rw [hpow, Matrix.trace_mul_cycle, hU_mul, one_mul, Matrix.trace_diagonal]

/-- Helper: for any integer matrix `T_ℤ` whose real cast `T_ℝ` is positive semidefinite,
the product of all strictly positive eigenvalues of `T_ℝ` is at least `1` (by integrality of
the characteristic polynomial of `T_ℤ`). -/
lemma prod_pos_eigenvalues_ge_one_of_int {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℤ) (hpos : (T.map (Int.cast : ℤ → ℝ)).PosSemidef) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.univ.filter (fun i : n => 0 < hpos.1.eigenvalues i),
      hpos.1.eigenvalues i := by
  set TR : Matrix n n ℝ := T.map (Int.cast : ℤ → ℝ)
  set lam : n → ℝ := hpos.1.eigenvalues
  set Spos : Finset n := Finset.univ.filter (fun i : n => 0 < lam i)
  set Szero : Finset n := Finset.univ.filter (fun i : n => lam i = 0)
  have hdisj : Disjoint Szero Spos := by
    rw [Finset.disjoint_filter]
    intro i _ h0 hp; linarith
  have hunion : Szero ∪ Spos = Finset.univ := by
    ext i
    simp only [Szero, Spos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hnn : 0 ≤ lam i := hpos.eigenvalues_nonneg i
    exact (eq_or_lt_of_le hnn).imp Eq.symm id
  have hchar_fac : TR.charpoly =
      Polynomial.X ^ Szero.card * ∏ i ∈ Spos, (Polynomial.X - Polynomial.C (lam i)) := by
    have hc := hpos.1.charpoly_eq
    simp only [RCLike.ofReal_real_eq_id] at hc
    rw [hc, ← hunion, Finset.prod_union hdisj]
    congr 1
    calc
      ∏ i ∈ Szero, (Polynomial.X - Polynomial.C (lam i))
          = ∏ _i ∈ Szero, (Polynomial.X : Polynomial ℝ) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have h0 : lam i = 0 := (Finset.mem_filter.mp hi).2
            rw [h0, map_zero, sub_zero]
      _ = Polynomial.X ^ Szero.card := by rw [Finset.prod_const]
  have hcoeff_fac : TR.charpoly.coeff Szero.card =
      (-1 : ℝ) ^ Spos.card * ∏ i ∈ Spos, lam i := by
    rw [hchar_fac, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h => (h (le_refl _)).elim),
      Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    rw [Finset.prod_neg]
  have hchar_int : TR.charpoly = T.charpoly.map (Int.castRingHom ℝ) := by
    exact Matrix.charpoly_map T (Int.castRingHom ℝ)
  have hcoeff_int : TR.charpoly.coeff Szero.card = ((T.charpoly.coeff Szero.card : ℤ) : ℝ) := by
    rw [hchar_int, Polynomial.coeff_map, Int.coe_castRingHom]
  have hprod_pos : 0 < ∏ i ∈ Spos, lam i :=
    Finset.prod_pos (fun i hi => (Finset.mem_filter.mp hi).2)
  have habs_eq : ∏ i ∈ Spos, lam i = |(T.charpoly.coeff Szero.card : ℤ)| := by
    have h1 : |TR.charpoly.coeff Szero.card| = ∏ i ∈ Spos, lam i := by
      rw [hcoeff_fac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hprod_pos]
    rw [← h1, hcoeff_int, Int.cast_abs]
  have hint_ne : T.charpoly.coeff Szero.card ≠ 0 := by
    intro h0
    rw [h0, abs_zero, Int.cast_zero] at habs_eq
    linarith
  have habs_ge : (1 : ℤ) ≤ |T.charpoly.coeff Szero.card| := Int.one_le_abs hint_ne
  rw [habs_eq]
  exact_mod_cast habs_ge

/-- Gershgorin max-coordinate eigenvalue bound for a real symmetric matrix: every eigenvalue
is bounded above by the maximum absolute row sum. -/
lemma eigenvalue_le_max_row_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {L : ℝ}
    (hrow : ∀ p : n, ∑ q : n, |A p q| ≤ L) (i : n) :
    hA.eigenvalues i ≤ L := by
  let v : n → ℝ := fun p => (hA.eigenvectorBasis i).ofLp p
  have hv_norm : ∑ p : n, (v p) ^ 2 = 1 := by
    have hn : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [v, Real.norm_eq_abs, sq_abs] using hsq
  have hne : ∃ p : n, v p ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ p : n, (v p) ^ 2 = 0 := Finset.sum_eq_zero fun p _ => by rw [hall p]; ring
    linarith
  obtain ⟨p₀, hp₀⟩ := hne
  have hnonempty : (Finset.univ : Finset n).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image (Finset.univ : Finset n) (fun q => |v q|) hnonempty
  have hp_pos : 0 < |v p| := lt_of_lt_of_le (abs_pos.mpr hp₀) (hp_max p₀ (Finset.mem_univ p₀))
  have heig : A.mulVec v = hA.eigenvalues i • v := by
    have h := hA.mulVec_eigenvectorBasis i
    simpa [v, RCLike.ofReal_real_eq_id] using h
  have hpt : ∑ q : n, A p q * v q = hA.eigenvalues i * v p := by
    have := congrFun heig p
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
  have hbound : |hA.eigenvalues i| * |v p| ≤ L * |v p| := by
    calc
      |hA.eigenvalues i| * |v p| = |hA.eigenvalues i * v p| := (abs_mul _ _).symm
      _ = |∑ q : n, A p q * v q| := by rw [hpt]
      _ ≤ ∑ q : n, |A p q * v q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : n, |A p q| * |v q| := Finset.sum_congr rfl fun q _ => abs_mul _ _
      _ ≤ ∑ q : n, |A p q| * |v p| :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hp_max q (Finset.mem_univ q)) (abs_nonneg _)
      _ = (∑ q : n, |A p q|) * |v p| := (Finset.sum_mul _ _ _).symm
      _ ≤ L * |v p| := mul_le_mul_of_nonneg_right (hrow p) (le_of_lt hp_pos)
  exact le_trans (le_abs_self _) (le_of_mul_le_mul_right hbound hp_pos)

/-- Exact limiting `k`-th spectral moment of `M^* M` for a tower with intersection `K`:
sum over diagonal entries of coefficients supported inside `K`. -/
noncomputable def groupRingIntersectionMoment {J : Type*} [Group J] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J)) (K : Subgroup J) (k : ℕ) : ℝ :=
  let D : Matrix (Fin s) (Fin s) (MonoidAlgebra ℤ J) := (groupRingConjTranspose M * M) ^ k
  ∑ a : Fin s, ((∑ g ∈ (D a a).coeff.support, if g ∈ K then (D a a).coeff g else 0 : ℤ) : ℝ)

/-- **Main Concrete Lemma 2.3 Cellular-Matrix Theorem (Pure Mathlib):**
Given ANY group `J`, ANY descending sequence of finite-index normal subgroups `J_i ◁ J`
with intersection `K = ⨅ i, J_i`, and ANY cellular boundary matrix `M` over `ℤ[J]`,
the induced Gram matrices `T_i = M_iᵀ M_i` form a genuine `EigenvalueSequence` `E` with:
1. `E.s = s` and `E.N i = (J_i i).index`,
2. exact pointwise nullity-rank identity
   `(s : ℝ) - E.normalizedNullity i = (inducedRealRank (J_seq i) M : ℝ) / ((J_seq i).index : ℝ)`,
3. for every `k : ℕ`, `E.moment i k` is **eventually equal** to (and hence converges to)
   `groupRingIntersectionMoment M K k`, depending **ONLY on `K = ⨅ i, J_i`**! -/
theorem cellular_matrix_eigenvalue_sequence_and_moments
    {J : Type*} [Group J] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J))
    (J_seq : ℕ → Subgroup J)
    [∀ i, (J_seq i).Normal]
    [∀ i, (J_seq i).FiniteIndex]
    (hdesc : ∀ i, J_seq (i + 1) ≤ J_seq i) :
    ∃ E : EigenvalueSequence,
      E.s = s ∧
      (∀ i, E.N i = (J_seq i).index) ∧
      (∀ i, (s : ℝ) - E.normalizedNullity i =
        (inducedRealRank (J_seq i) M : ℝ) / ((J_seq i).index : ℝ)) ∧
      (∀ k : ℕ, ∃ I₀ : ℕ, ∀ i : ℕ, I₀ ≤ i →
        E.moment i k = groupRingIntersectionMoment M (⨅ i, J_seq i) k) ∧
      (∀ k : ℕ, Tendsto (fun i => E.moment i k) atTop
        (nhds (groupRingIntersectionMoment M (⨅ i, J_seq i) k))) := by
  classical
  let D1 : Matrix (Fin s) (Fin s) (MonoidAlgebra ℤ J) := groupRingConjTranspose M * M
  let L : ℝ := 2 + ∑ a : Fin s, ∑ b : Fin s, ∑ g ∈ (D1 a b).coeff.support, |((D1 a b).coeff g : ℝ)|
  have hL : 1 < L := by
    have hnn : (0 : ℝ) ≤ ∑ a : Fin s, ∑ b : Fin s, ∑ g ∈ (D1 a b).coeff.support, |((D1 a b).coeff g : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let _ : ∀ i, Fintype (J ⧸ J_seq i) := fun i => Fintype.ofFinite (J ⧸ J_seq i)
  have hN_card : ∀ i, (J_seq i).index = Fintype.card (J ⧸ J_seq i) := by
    intro i
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let eIdx : ∀ i, Fin (s * (J_seq i).index) ≃ Fin s × (J ⧸ J_seq i) := fun i =>
    (finCongr (by rw [hN_card i])).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin s)) (Fintype.equivFin (J ⧸ J_seq i)).symm))
  let T_int : ∀ i, Matrix (Fin s × (J ⧸ J_seq i)) (Fin s × (J ⧸ J_seq i)) ℤ := fun i =>
    (inducedIntMatrix (J_seq i) M)ᵀ * inducedIntMatrix (J_seq i) M
  let T_real : ∀ i, Matrix (Fin s × (J ⧸ J_seq i)) (Fin s × (J ⧸ J_seq i)) ℝ := fun i =>
    (T_int i).map (Int.cast : ℤ → ℝ)
  have hT_psd : ∀ i, (T_real i).PosSemidef := by
    intro i
    have hM_eq : T_real i =
        ((inducedIntMatrix (J_seq i) M).map (Int.cast : ℤ → ℝ))ᴴ *
        ((inducedIntMatrix (J_seq i) M).map (Int.cast : ℤ → ℝ)) := by
      ext p q
      simp only [T_real, T_int, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, star_trivial, Int.cast_sum, Int.cast_mul]
    rw [hM_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hT_eq_D1 : ∀ i, T_int i = inducedIntMatrix (J_seq i) D1 := by
    intro i
    change (inducedIntMatrix (J_seq i) M)ᵀ * inducedIntMatrix (J_seq i) M =
      inducedIntMatrix (J_seq i) (groupRingConjTranspose M * M)
    rw [inducedIntMatrix_transpose, inducedIntMatrix_mul]
  let vals : ∀ i, Fin (s * (J_seq i).index) → ℝ := fun i j =>
    (hT_psd i).1.eigenvalues (eIdx i j)
  have hrow_bound : ∀ i (p : Fin s × (J ⧸ J_seq i)),
      ∑ q : Fin s × (J ⧸ J_seq i), |T_real i p q| ≤ L := by
    intro i ⟨a, x⟩
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b : Fin s,
        ∑ y : J ⧸ J_seq i, |T_real i (a, x) (b, y)| ≤
          ∑ g ∈ (D1 a b).coeff.support, |((D1 a b).coeff g : ℝ)| := by
      intro b
      calc
        ∑ y : J ⧸ J_seq i, |T_real i (a, x) (b, y)|
            = ∑ y : J ⧸ J_seq i,
                |∑ g ∈ (D1 a b).coeff.support,
                  if (QuotientGroup.mk g : J ⧸ J_seq i) * y = x then ((D1 a b).coeff g : ℝ) else 0| := by
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [T_real, hT_eq_D1 i, Matrix.map_apply, inducedIntMatrix_apply, Int.cast_sum]
              congr 1; refine Finset.sum_congr rfl fun g _ => ?_; split_ifs <;> simp
        _ ≤ ∑ y : J ⧸ J_seq i,
              ∑ g ∈ (D1 a b).coeff.support,
                |if (QuotientGroup.mk g : J ⧸ J_seq i) * y = x then ((D1 a b).coeff g : ℝ) else 0| :=
              Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ g ∈ (D1 a b).coeff.support,
              ∑ y : J ⧸ J_seq i,
                if (QuotientGroup.mk g : J ⧸ J_seq i) * y = x then |((D1 a b).coeff g : ℝ)| else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
              split_ifs <;> simp
        _ = ∑ g ∈ (D1 a b).coeff.support, |((D1 a b).coeff g : ℝ)| := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_eq_single ((QuotientGroup.mk g : J ⧸ J_seq i)⁻¹ * x)]
              · simp
              · intro y _ hy
                have hne : (QuotientGroup.mk g : J ⧸ J_seq i) * y ≠ x := by
                  intro h; apply hy; rw [← h, inv_mul_cancel_left]
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hsum_a : ∑ b : Fin s, ∑ y : J ⧸ J_seq i, |T_real i (a, x) (b, y)| ≤
        ∑ b : Fin s, ∑ g ∈ (D1 a b).coeff.support, |((D1 a b).coeff g : ℝ)| :=
      Finset.sum_le_sum fun b _ => hinner b
    have hle_all : ∑ b : Fin s, ∑ g ∈ (D1 a b).coeff.support, |((D1 a b).coeff g : ℝ)| ≤
        ∑ a' : Fin s, ∑ b : Fin s, ∑ g ∈ (D1 a' b).coeff.support, |((D1 a' b).coeff g : ℝ)| :=
      Finset.single_le_sum (f := fun a' => ∑ b : Fin s, ∑ g ∈ (D1 a' b).coeff.support, |((D1 a' b).coeff g : ℝ)|)
        (fun a' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    dsimp only [L]
    linarith
  let E : EigenvalueSequence :=
    { s := s
      L := L
      hL := hL
      N := fun i => (J_seq i).index
      hN := fun i => by
        rw [hN_card i]
        exact Fintype.card_pos
      vals := vals
      hnonneg := fun i j => (hT_psd i).eigenvalues_nonneg (eIdx i j)
      hle := fun i j => eigenvalue_le_max_row_sum (hT_psd i).1 (hrow_bound i) (eIdx i j)
      hprod_pos := fun i => by
        have hbi : ∏ j ∈ Finset.univ.filter (fun j : Fin (s * (J_seq i).index) => 0 < vals i j), vals i j =
            ∏ p ∈ Finset.univ.filter (fun p : Fin s × (J ⧸ J_seq i) => 0 < (hT_psd i).1.eigenvalues p),
              (hT_psd i).1.eigenvalues p := by
          refine Finset.prod_bij (fun j _ => eIdx i j) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, vals] at hj ⊢
            exact hj
          · intro j₁ _ j₂ _ h; exact (eIdx i).injective h
          · intro p hp
            refine ⟨(eIdx i).symm p, ?_, (eIdx i).apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, vals] at hp ⊢
            simpa using hp
          · intro j _; rfl
        rw [hbi]
        exact prod_pos_eigenvalues_ge_one_of_int (T_int i) (hT_psd i) }
  have hnullity_rank : ∀ i, (s : ℝ) - E.normalizedNullity i =
      (inducedRealRank (J_seq i) M : ℝ) / ((J_seq i).index : ℝ) := by
    intro i
    have hM_eq : T_real i =
        ((inducedIntMatrix (J_seq i) M).map (Int.cast : ℤ → ℝ))ᴴ *
        ((inducedIntMatrix (J_seq i) M).map (Int.cast : ℤ → ℝ)) := by
      ext p q
      simp only [T_real, T_int, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, star_trivial, Int.cast_sum, Int.cast_mul]
    have hrank_eq : inducedRealRank (J_seq i) M =
        (Finset.univ.filter (fun p : Fin s × (J ⧸ J_seq i) => (hT_psd i).1.eigenvalues p ≠ 0)).card := by
      change ((inducedIntMatrix (J_seq i) M).map (Int.cast : ℤ → ℝ)).rank = _
      rw [← Matrix.rank_conjTranspose_mul_self, ← hM_eq, (hT_psd i).1.rank_eq_card_non_zero_eigs,
        Fintype.card_subtype]
    have hzero_card : (Finset.univ.filter (fun j : Fin (s * (J_seq i).index) => vals i j = 0)).card =
        (Finset.univ.filter (fun p : Fin s × (J ⧸ J_seq i) => (hT_psd i).1.eigenvalues p = 0)).card := by
      refine Finset.card_bij (fun j _ => eIdx i j) ?_ ?_ ?_
      · intro j hj; simpa [vals] using hj
      · intro j₁ _ j₂ _ h; exact (eIdx i).injective h
      · intro p hp; exact ⟨(eIdx i).symm p, by simpa [vals] using hp, (eIdx i).apply_symm_apply p⟩
    have hsum_card :
        (Finset.univ.filter (fun p : Fin s × (J ⧸ J_seq i) => (hT_psd i).1.eigenvalues p = 0)).card +
        (Finset.univ.filter (fun p : Fin s × (J ⧸ J_seq i) => (hT_psd i).1.eigenvalues p ≠ 0)).card =
        s * (J_seq i).index := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s × (J ⧸ J_seq i))))
        (p := fun p => (hT_psd i).1.eigenvalues p = 0)
      simpa [Fintype.card_prod, Fintype.card_fin, hN_card i] using hpart
    unfold EigenvalueSequence.normalizedNullity
    dsimp only [E]
    rw [hzero_card, hrank_eq]
    have hidx_ne : ((J_seq i).index : ℝ) ≠ 0 := by
      rw [hN_card i]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsumR :
        ((Finset.univ.filter (fun p : Fin s × (J ⧸ J_seq i) => (hT_psd i).1.eigenvalues p = 0)).card : ℝ) +
        ((Finset.univ.filter (fun p : Fin s × (J ⧸ J_seq i) => (hT_psd i).1.eigenvalues p ≠ 0)).card : ℝ) =
        (s : ℝ) * ((J_seq i).index : ℝ) := by
      exact_mod_cast hsum_card
    field_simp [hidx_ne]
    linarith
  have heventual : ∀ k : ℕ, ∃ I₀ : ℕ, ∀ i : ℕ, I₀ ≤ i →
      E.moment i k = groupRingIntersectionMoment M (⨅ i, J_seq i) k := by
    intro k
    set K : Subgroup J := ⨅ i, J_seq i
    set Dk : Matrix (Fin s) (Fin s) (MonoidAlgebra ℤ J) := D1 ^ k
    have hmoment_eq : ∀ i,
        E.moment i k =
          ∑ a : Fin s, ((∑ g ∈ (Dk a a).coeff.support, if g ∈ J_seq i then (Dk a a).coeff g else 0 : ℤ) : ℝ) := by
      intro i
      unfold EigenvalueSequence.moment
      dsimp only [E]
      have hsum : ∑ j : Fin (s * (J_seq i).index), (vals i j) ^ k =
          ∑ p : Fin s × (J ⧸ J_seq i), ((hT_psd i).1.eigenvalues p) ^ k :=
        Equiv.sum_comp (eIdx i) (fun p => ((hT_psd i).1.eigenvalues p) ^ k)
      rw [hsum, ← trace_pow_eq_sum_eigenvalues_pow (hT_psd i).1 k, hN_card i]
      have hpow_map : (T_real i) ^ k = ((T_int i) ^ k).map (Int.cast : ℤ → ℝ) := by
        simpa [T_real] using ((Int.castRingHom ℝ).mapMatrix.map_pow (T_int i) k).symm
      have htr_map : ((T_real i) ^ k).trace = (((T_int i) ^ k).trace : ℝ) := by
        rw [hpow_map, Matrix.trace, Matrix.trace, Int.cast_sum]
        rfl
      rw [htr_map, hT_eq_D1 i, ← inducedIntMatrix_pow (J_seq i) D1 k]
      exact inducedIntMatrix_trace_div (J_seq i) Dk
    have hmono : ∀ {i₁ i₂ : ℕ}, i₁ ≤ i₂ → J_seq i₂ ≤ J_seq i₁ := by
      intro i₁ i₂ hle
      induction hle with
      | refl => exact le_refl _
      | step _ ih => exact le_trans (hdesc _) ih
    let suppAll : Finset J := Finset.univ.biUnion fun a : Fin s => (Dk a a).coeff.support
    let idxOf : J → ℕ := fun g =>
      if h : g ∉ K then
        Classical.choose (by rw [Subgroup.mem_iInf] at h; push Not at h; exact h : ∃ i₀, g ∉ J_seq i₀)
      else 0
    refine ⟨suppAll.sup idxOf, fun i hi => ?_⟩
    rw [hmoment_eq i]
    unfold groupRingIntersectionMoment
    dsimp only [D1, Dk]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg_all : g ∈ suppAll := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hg⟩
    have hiff : g ∈ J_seq i ↔ g ∈ K := by
      constructor
      · intro hgi
        by_contra hgK
        have hspec : g ∉ J_seq (idxOf g) := by
          simp only [idxOf, hgK]
          exact Classical.choose_spec (by rw [Subgroup.mem_iInf] at hgK; push Not at hgK; exact hgK : ∃ i₀, g ∉ J_seq i₀)
        have hle : idxOf g ≤ i := le_trans (Finset.le_sup (f := idxOf) hg_all) hi
        exact hspec (hmono hle hgi)
      · intro hgK
        exact (Subgroup.mem_iInf.mp hgK) i
    by_cases hgK : g ∈ K
    · have hgi := hiff.mpr hgK
      simp [hgK, hgi]
    · have hgnot : g ∉ J_seq i := fun h => hgK (hiff.mp h)
      simp [hgK, hgnot]
  refine ⟨E, rfl, fun _ => rfl, hnullity_rank, heventual, fun k => ?_⟩
  rcases heventual k with ⟨I₀, hI₀⟩
  exact tendsto_atTop_of_eventually_const (i₀ := I₀) hI₀

end BridsonSeifertProfinite.Proofs
