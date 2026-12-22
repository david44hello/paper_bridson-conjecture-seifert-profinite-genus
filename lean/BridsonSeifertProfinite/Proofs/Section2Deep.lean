-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators
open Filter Topology Matrix

/-! ### Section 2.1 Deepened Unconditional Cores (`SL_{2^k}`, Embedding, `|SL_n|`, Centralizer) -/

/-- Full trivial center of `SL_{2^k}(K)` over any field `K` of characteristic `2`:
combines Mathlib's `Matrix.SpecialLinearGroup.mem_center_iff` (central matrices in `SL_n`
are scalar `n`-th roots of unity) with Frobenius injectivity (`c^(2^k) = 1 → c = 1`). -/
theorem sl_pow_two_center_eq_bot (K : Type*) [Field K] [CharP K 2] (k : ℕ) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 ^ k)) K) = ⊥ := by
  have hpow : ∀ (m : ℕ) (c : K), c ^ (2 ^ m) = 1 → c = 1 := by
    intro m
    induction m with
    | zero => intro c hc; simpa using hc
    | succ m ih =>
      intro c hc
      have hsq : (c ^ (2 ^ m)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, ← pow_succ']
        exact hc
      have hsub : (c ^ (2 ^ m) - 1) ^ 2 = 0 := by
        rw [sub_sq]
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have h11 : (1 : K) + 1 = 0 := by rwa [one_add_one_eq_two]
        rw [hsq]
        simp [h2, h11]
      exact ih c (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
  rw [eq_bot_iff]
  intro A hA
  have hmem := (Matrix.SpecialLinearGroup.mem_center_iff (A := A)).mp hA
  rcases hmem with ⟨r, hr_pow, hr_eq⟩
  simp only [Fintype.card_fin] at hr_pow
  have hr1 : r = 1 := hpow k r hr_pow
  subst hr1
  apply Subtype.ext
  rw [← hr_eq]
  simp

/-- Every finite group `Q` embeds into `SL_{2^k}(𝔽₂)` for some `k ≥ 1` via padded regular
permutation matrices (over `𝔽₂`, every permutation matrix has determinant `1`). -/
theorem exists_inj_hom_sl_pow_two_zmod2 (Q : Type*) [Group Q] [Finite Q] :
    ∃ (k : ℕ), 1 ≤ k ∧
      ∃ φ : Q →* Matrix.SpecialLinearGroup (Fin (2 ^ k)) (ZMod 2),
        Function.Injective φ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let m : ℕ := Fintype.card Q
  let k : ℕ := max 1 m
  have hk1 : 1 ≤ k := le_max_left 1 m
  have hm_le : m ≤ 2 ^ k := le_trans (le_max_right 1 m) (Nat.le_of_lt Nat.lt_two_pow_self)
  let eQ : Q ≃ Fin m := Fintype.equivFin Q
  let emb : Fin m ↪ Fin (2 ^ k) := Fin.castLEEmb hm_le
  -- Embed left multiplication of `Q` as a permutation of `Fin (2^k)` fixing indices `≥ m`.
  let permOf : Q →* Equiv.Perm (Fin (2 ^ k)) :=
    { toFun := fun g =>
        { toFun := fun i =>
            if h : i.1 < m then emb (eQ (g * eQ.symm ⟨i.1, h⟩)) else i
          invFun := fun i =>
            if h : i.1 < m then emb (eQ (g⁻¹ * eQ.symm ⟨i.1, h⟩)) else i
          left_inv := fun i => by
            by_cases h : i.1 < m
            · have h1 : (emb (eQ (g * eQ.symm ⟨i.1, h⟩))).1 < m := (eQ _).isLt
              simp only [h, ↓reduceDIte, h1]
              have hfin : (⟨(emb (eQ (g * eQ.symm ⟨i.1, h⟩))).1, h1⟩ : Fin m) =
                  eQ (g * eQ.symm ⟨i.1, h⟩) := Fin.ext rfl
              rw [hfin, Equiv.symm_apply_apply, inv_mul_cancel_left, Equiv.apply_symm_apply]
              exact Fin.ext rfl
            · simp [h]
          right_inv := fun i => by
            by_cases h : i.1 < m
            · have h1 : (emb (eQ (g⁻¹ * eQ.symm ⟨i.1, h⟩))).1 < m := (eQ _).isLt
              simp only [h, ↓reduceDIte, h1]
              have hfin : (⟨(emb (eQ (g⁻¹ * eQ.symm ⟨i.1, h⟩))).1, h1⟩ : Fin m) =
                  eQ (g⁻¹ * eQ.symm ⟨i.1, h⟩) := Fin.ext rfl
              rw [hfin, Equiv.symm_apply_apply, mul_inv_cancel_left, Equiv.apply_symm_apply]
              exact Fin.ext rfl
            · simp [h] }
      map_one' := by
        ext i
        by_cases h : i.1 < m <;> simp [emb]
      map_mul' := fun g₁ g₂ => by
        ext i
        by_cases h : i.1 < m
        · have h2 : (emb (eQ (g₂ * eQ.symm ⟨i.1, h⟩))).1 < m := (eQ _).isLt
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, h, ↓reduceDIte, h2]
          have hfin : (⟨(emb (eQ (g₂ * eQ.symm ⟨i.1, h⟩))).1, h2⟩ : Fin m) =
              eQ (g₂ * eQ.symm ⟨i.1, h⟩) := Fin.ext rfl
          rw [hfin, Equiv.symm_apply_apply, mul_assoc]
        · simp [h] }
  have hdet_perm : ∀ σ : Equiv.Perm (Fin (2 ^ k)),
      (Matrix.permMatrixHom (R := ZMod 2) σ).det = 1 := by
    intro σ
    rw [Matrix.permMatrixHom_apply, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with h | h <;> rw [h] <;> decide
  let toSL : Equiv.Perm (Fin (2 ^ k)) →* Matrix.SpecialLinearGroup (Fin (2 ^ k)) (ZMod 2) :=
    { toFun := fun σ => ⟨Matrix.permMatrixHom (R := ZMod 2) σ, hdet_perm σ⟩
      map_one' := Subtype.ext (map_one (Matrix.permMatrixHom (R := ZMod 2)))
      map_mul' := fun σ τ => Subtype.ext (map_mul (Matrix.permMatrixHom (R := ZMod 2)) σ τ) }
  refine ⟨k, hk1, toSL.comp permOf, ?_⟩
  intro g₁ g₂ hEq
  have hmat : (permOf g₁)⁻¹.permMatrix (ZMod 2) = (permOf g₂)⁻¹.permMatrix (ZMod 2) :=
    congrArg Subtype.val hEq
  have h1 : (eQ 1).1 < m := (eQ 1).isLt
  let i0 : Fin (2 ^ k) := emb (eQ 1)
  have hi0 : i0.1 < m := h1
  let v0 : Fin (2 ^ k) → ZMod 2 := fun j => if j = i0 then 1 else 0
  have hmv : ((permOf g₁)⁻¹.permMatrix (ZMod 2)).mulVec v0 =
      ((permOf g₂)⁻¹.permMatrix (ZMod 2)).mulVec v0 := by rw [hmat]
  have hpt := congrFun hmv (permOf g₁ i0)
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec] at hpt
  have hinv1 : (permOf g₁)⁻¹ (permOf g₁ i0) = i0 := Equiv.symm_apply_apply (permOf g₁) i0
  simp only [Function.comp_apply, hinv1, v0, ↓reduceIte] at hpt
  have hj : (permOf g₂)⁻¹ (permOf g₁ i0) = i0 := by
    simpa using hpt.symm
  have hval : permOf g₁ i0 = permOf g₂ i0 := by
    have := congrArg (permOf g₂) hj
    simpa using this
  simp only [permOf, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, hi0, ↓reduceDIte] at hval
  have hfin : (⟨i0.1, hi0⟩ : Fin m) = eQ 1 := Fin.ext rfl
  rw [hfin, Equiv.symm_apply_apply, mul_one, mul_one] at hval
  exact eQ.injective (emb.injective hval)

/-- Exact cardinality upper bound `|SL_n(K)| ≤ q^(n^2 - 1)` for every `n ≥ 1` and finite field `K`:
the `i = n - 1` factor in `|GL_n(K)|` is `q^n - q^(n-1) = (q - 1) * q^(n-1)`, cancelling `|Kˣ| = q - 1`. -/
theorem card_sl_le_pow (K : Type*) [Field K] [Fintype K] (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) K) ≤ (Fintype.card K) ^ (n ^ 2 - 1) := by
  have : NeZero n := ⟨by omega⟩
  set q : ℕ := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hmul := Matrix.card_SL_mul_card_units (n := Fin n) (R := K)
  rw [Matrix.card_GL_field, Nat.card_units, Nat.card_eq_fintype_card (α := K)] at hmul
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hsplit : ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) =
      (q ^ n - q ^ (n - 1)) *
        ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), (q ^ n - q ^ (i : ℕ)) := by
    rw [← Finset.mul_prod_erase _ _ hlast_mem]
  have hlast_eq : q ^ n - q ^ (n - 1) = (q - 1) * q ^ (n - 1) := by
    have hpow : q ^ n = q * q ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hpow, Nat.sub_mul, one_mul]
  have hprod_le :
      ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), (q ^ n - q ^ (i : ℕ)) ≤
        (q ^ n) ^ (n - 1) := by
    calc
      ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), (q ^ n - q ^ (i : ℕ))
          ≤ ∏ _i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), q ^ n :=
            Finset.prod_le_prod (fun i _ => Nat.sub_le _ _)
      _ = (q ^ n) ^ (n - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hlast_mem,
              Finset.card_univ, Fintype.card_fin]
  have htot : Nat.card (Matrix.SpecialLinearGroup (Fin n) K) * (q - 1) ≤
      (q - 1) * q ^ (n ^ 2 - 1) := by
    rw [hmul, hsplit, hlast_eq, mul_assoc]
    refine Nat.mul_le_mul_left (q - 1) ?_
    calc
      q ^ (n - 1) * ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), (q ^ n - q ^ (i : ℕ))
          ≤ q ^ (n - 1) * (q ^ n) ^ (n - 1) := Nat.mul_le_mul_left _ hprod_le
      _ = q ^ (n - 1 + n * (n - 1)) := by rw [← pow_mul, ← pow_add]
      _ = q ^ (n ^ 2 - 1) := by
            congr 1
            have h1 : n - 1 + n * (n - 1) = (n + 1) * (n - 1) := by ring
            have h2 : (n + 1) * (n - 1) = n ^ 2 - 1 := by
              zify [hn, (by nlinarith : 1 ≤ n ^ 2)]
              ring
            omega
  rw [mul_comm (q - 1)] at htot
  exact Nat.le_of_mul_le_mul_right htot (by omega)

/-- Exact asymptotic `|SL_n(K_a)| / q_a^(n^2 - 1) → 1` along any sequence of finite fields
with `|K_a| → ∞` (for every `n ≥ 2`). -/
theorem card_sl_div_pow_tendsto_one (n : ℕ) (hn : 2 ≤ n)
    (K : ℕ → Type*) [∀ a, Field (K a)] [∀ a, Fintype (K a)]
    (hq_inf : Tendsto (fun a => (Fintype.card (K a) : ℝ)) atTop atTop) :
    Tendsto
      (fun a => (Nat.card (Matrix.SpecialLinearGroup (Fin n) (K a)) : ℝ) /
        ((Fintype.card (K a) : ℝ) ^ (n ^ 2 - 1)))
      atTop (nhds 1) := by
  have : NeZero n := ⟨by omega⟩
  have hrew : ∀ a : ℕ,
      (Nat.card (Matrix.SpecialLinearGroup (Fin n) (K a)) : ℝ) /
        ((Fintype.card (K a) : ℝ) ^ (n ^ 2 - 1)) =
      (∏ i : Fin n, (1 - ((Fintype.card (K a) : ℝ))⁻¹ ^ (n - (i : ℕ)))) /
        (1 - ((Fintype.card (K a) : ℝ))⁻¹) := by
    intro a
    set q : ℝ := (Fintype.card (K a) : ℝ)
    have hq_nat : 2 ≤ Fintype.card (K a) := Fintype.one_lt_card
    have hq_pos : 0 < q := Nat.cast_pos.mpr (by omega)
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hqm1_ne : q - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hq_nat
      linarith
    have hmul := Matrix.card_SL_mul_card_units (n := Fin n) (R := K a)
    rw [Matrix.card_GL_field, Nat.card_units, Nat.card_eq_fintype_card (α := K a)] at hmul
    have hmulR : (Nat.card (Matrix.SpecialLinearGroup (Fin n) (K a)) : ℝ) * (q - 1) =
        ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hmul
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card (K a)), Nat.cast_one,
        Nat.cast_prod] at hcast
      refine hcast.trans (Finset.prod_congr rfl fun i _ => ?_)
      have hi : (Fintype.card (K a)) ^ (i : ℕ) ≤ (Fintype.card (K a)) ^ n :=
        Nat.pow_le_pow_right (by omega) (le_of_lt i.isLt)
      rw [Nat.cast_sub hi, Nat.cast_pow, Nat.cast_pow]
    have hprod_fac : ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) =
        q ^ (n ^ 2) * ∏ i : Fin n, (1 - q⁻¹ ^ (n - (i : ℕ))) := by
      have hpow : q ^ (n ^ 2) = ∏ _i : Fin n, q ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (i : ℕ) ≤ n := le_of_lt i.isLt
      rw [mul_sub, mul_one, inv_pow, ← div_eq_mul_inv]
      have hdiv : q ^ n / q ^ (n - (i : ℕ)) = q ^ (i : ℕ) := by
        rw [div_eq_iff (pow_ne_zero _ hq_ne), ← pow_add, Nat.add_sub_of_le hi]
      rw [hdiv]
    have hden_fac : q - 1 = q * (1 - q⁻¹) := by field_simp [hq_ne]
    have hq_exp : q ^ (n ^ 2) = q * q ^ (n ^ 2 - 1) := by
      have h1 : 1 ≤ n ^ 2 := by nlinarith
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    have h1m_ne : 1 - q⁻¹ ≠ 0 := by
      intro h0
      have : q - 1 = 0 := by rw [hden_fac, h0, mul_zero]
      exact hqm1_ne this
    rw [div_eq_div_iff (pow_ne_zero _ hq_ne) h1m_ne]
    have hstep : (Nat.card (Matrix.SpecialLinearGroup (Fin n) (K a)) : ℝ) * (q - 1) =
        q * q ^ (n ^ 2 - 1) * ∏ i : Fin n, (1 - q⁻¹ ^ (n - (i : ℕ))) := by
      rw [hmulR, hprod_fac, hq_exp]
    rw [hden_fac] at hstep
    have hcancel : q * ((Nat.card (Matrix.SpecialLinearGroup (Fin n) (K a)) : ℝ) * (1 - q⁻¹)) =
        q * ((∏ i : Fin n, (1 - q⁻¹ ^ (n - (i : ℕ)))) * q ^ (n ^ 2 - 1)) := by
      linarith
    exact mul_left_cancel₀ hq_ne hcancel
  simp_rw [hrew]
  have hinv : Tendsto (fun a => ((Fintype.card (K a) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hq_inf
  have hnum : Tendsto
      (fun a => ∏ i : Fin n, (1 - ((Fintype.card (K a) : ℝ))⁻¹ ^ (n - (i : ℕ))))
      atTop (nhds 1) := by
    have hprod_one : (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
    rw [hprod_one]
    refine tendsto_finsetProd _ fun i _ => ?_
    have hpos : 0 < n - (i : ℕ) := Nat.sub_pos_of_lt i.isLt
    have hp : Tendsto (fun a => ((Fintype.card (K a) : ℝ))⁻¹ ^ (n - (i : ℕ))) atTop (nhds 0) := by
      simpa [zero_pow (Nat.ne_of_gt hpos)] using hinv.pow (n - (i : ℕ))
    simpa using tendsto_const_nhds.sub hp
  have hden : Tendsto (fun a => 1 - ((Fintype.card (K a) : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hdiv : Tendsto
      (fun a => (∏ i : Fin n, (1 - ((Fintype.card (K a) : ℝ))⁻¹ ^ (n - (i : ℕ)))) /
        (1 - ((Fintype.card (K a) : ℝ))⁻¹)) atTop (nhds (1 / 1)) :=
    hnum.div hden one_ne_zero
  simpa using hdiv

/-- Exact centralizer upper bound in `SL_{2^k}(K)` over any finite field `K` of characteristic `2`:
for every non-identity `A ∈ SL_{2^k}(K)` (`k ≥ 1`), the centralizer of `A` in `SL_{2^k}(K)` has
cardinality at most `2^k * |K| ^ ((2^k)^2 - 2)`.
Proved via trivial center + proper commutant subspace + `MvPolynomial.schwartz_zippel_totalDegree`
on `det - 1`. -/
theorem card_centralizer_sl_le (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (k : ℕ) (hk : 1 ≤ k) (A : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K) (hA : A ≠ 1) :
    Nat.card { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A = A * X } ≤
      2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2) := by
  classical
  have hn2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let V : Submodule K (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) :=
    { carrier := { X | X * A.1 = A.1 * X }
      add_mem' := fun {X Y} hX hY => by
        change (X + Y) * A.1 = A.1 * (X + Y)
        rw [add_mul, mul_add, hX, hY]
      zero_mem' := by change 0 * A.1 = A.1 * 0; simp
      smul_mem' := fun c {X} hX => by
        change (c • X) * A.1 = A.1 * (c • X)
        rw [smul_mul_assoc, mul_smul_comm, hX] }
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hcent : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 ^ k)) K) := by
      rw [Subgroup.mem_center_iff]
      intro B
      have hB : B.1 ∈ V := by rw [htop]; trivial
      exact Subtype.ext hB
    rw [sl_pow_two_center_eq_bot K k] at hcent
    exact hA (Subgroup.mem_bot.mp hcent)
  have hdim_lt : Module.finrank K V < (2 ^ k) ^ 2 := by
    have hlt := Submodule.finrank_lt hV_ne_top
    have hmat : Module.finrank K (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) = (2 ^ k) ^ 2 := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, sq]
    rwa [hmat] at hlt
  set m : ℕ := Module.finrank K V
  have hm_le : m ≤ (2 ^ k) ^ 2 - 1 := by omega
  by_cases hm0 : m = 0
  · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hm0
    have hempty : IsEmpty { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A = A * X } := by
      refine ⟨fun ⟨X, hX⟩ => ?_⟩
      have hmem : X.1 ∈ V := congrArg Subtype.val hX
      rw [hbot, Submodule.mem_bot] at hmem
      have hdet := X.2
      have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by omega⟩⟩
      rw [hmem, Matrix.det_zero] at hdet
      exact zero_ne_one hdet
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _
  · have hm_pos : 1 ≤ m := by omega
    let b : Module.Basis (Fin m) K V := Module.finBasis K V
    let M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MvPolynomial (Fin m) K) :=
      Matrix.of fun i j => ∑ t : Fin m, MvPolynomial.C ((b t).1 i j) * MvPolynomial.X t
    let p : MvPolynomial (Fin m) K := M.det - 1
    have heval_mat : ∀ (f : Fin m → K) (i j : Fin (2 ^ k)),
        MvPolynomial.eval f (M i j) = (∑ t : Fin m, f t • (b t).1) i j := by
      intro f i j
      dsimp only [M]
      rw [Matrix.of_apply, map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have heval_det : ∀ f : Fin m → K,
        MvPolynomial.eval f M.det = (∑ t : Fin m, f t • (b t).1).det := by
      intro f
      rw [RingHom.map_det (MvPolynomial.eval f) M]
      congr 1
      ext i j
      exact heval_mat f i j
    have hp_ne : p ≠ 0 := by
      intro hp0
      have h0 := congrArg (MvPolynomial.eval (0 : Fin m → K)) hp0
      simp only [p, map_sub, map_one, map_zero, heval_det] at h0
      have hsum0 : (∑ t : Fin m, (0 : Fin m → K) t • (b t).1) = 0 := by simp
      have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by omega⟩⟩
      rw [hsum0, Matrix.det_zero, zero_sub] at h0
      exact neg_ne_zero.mpr one_ne_zero h0
    have hp_deg : p.totalDegree ≤ 2 ^ k := by
      have hM_deg : ∀ i j : Fin (2 ^ k), (M i j).totalDegree ≤ 1 := by
        intro i j
        change (∑ t : Fin m, MvPolynomial.C ((b t).1 i j) * MvPolynomial.X t).totalDegree ≤ 1
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun t _ => ?_)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      have hdet_deg : M.det.totalDegree ≤ 2 ^ k := by
        rw [Matrix.det_apply]
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun σ _ => ?_)
        have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (2 ^ k), M (σ i) i).totalDegree ≤
            (∏ i : Fin (2 ^ k), M (σ i) i).totalDegree := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · rw [h]; simp
          · rw [h]
            have hneg : (((-1 : ℤˣ) : ℤ) • ∏ i : Fin (2 ^ k), M (σ i) i) =
                MvPolynomial.C (-1 : K) * ∏ i : Fin (2 ^ k), M (σ i) i := by
              simp
            rw [hneg]
            exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add])
        refine le_trans hsmul (le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_)
        calc
          ∑ i : Fin (2 ^ k), (M (σ i) i).totalDegree ≤ ∑ _i : Fin (2 ^ k), 1 :=
            Finset.sum_le_sum fun i _ => hM_deg (σ i) i
          _ = 2 ^ k := by simp
      have hsub : p = M.det + MvPolynomial.C (-1 : K) := by
        simp [p, sub_eq_add_neg]
      rw [hsub]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hdet_deg ?_)
      rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    -- Inject centralizer into `{f : Fin m → K | eval f p = 0}`.
    let Z : Finset (Fin m → K) :=
      Finset.univ.filter (fun f : Fin m → K => MvPolynomial.eval f p = 0)
    let toZ : { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A = A * X } → Z :=
      fun ⟨X, hX⟩ =>
        let v : V := ⟨X.1, congrArg Subtype.val hX⟩
        let f : Fin m → K := fun t => b.repr v t
        ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [p, map_sub, map_one, heval_det]
          have hcomb : ∑ t : Fin m, f t • (b t).1 = X.1 := by
            have h1 : (∑ t : Fin m, b.repr v t • b t : V) = v := b.sum_repr v
            have h2 := congrArg (fun u : V => u.1) h1
            rw [AddSubmonoidClass.coe_finsetSum] at h2
            simpa [f, v] using h2
          rw [hcomb, X.2, sub_self]⟩⟩
    have htoZ_inj : Function.Injective toZ := by
      intro ⟨X₁, hX₁⟩ ⟨X₂, hX₂⟩ hEq
      have hf : (fun t => b.repr ⟨X₁.1, congrArg Subtype.val hX₁⟩ t) =
          (fun t => b.repr ⟨X₂.1, congrArg Subtype.val hX₂⟩ t) := congrArg Subtype.val hEq
      have hrepr : b.repr ⟨X₁.1, congrArg Subtype.val hX₁⟩ =
          b.repr ⟨X₂.1, congrArg Subtype.val hX₂⟩ := Finsupp.ext (congrFun hf)
      have hv : (⟨X₁.1, congrArg Subtype.val hX₁⟩ : V) = ⟨X₂.1, congrArg Subtype.val hX₂⟩ :=
        b.repr.injective hrepr
      have hmat : X₁.1 = X₂.1 := congrArg (fun u : V => u.1) hv
      exact Subtype.ext (Subtype.ext hmat)
    have hcard_le : Nat.card { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A = A * X } ≤ Z.card := by
      rw [Nat.card_eq_fintype_card]
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective toZ htoZ_inj
    -- Apply Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`.
    have hsz := MvPolynomial.schwartz_zippel_totalDegree hp_ne (Finset.univ : Finset K)
    have hZ_eq : Z = (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset K)).filter
        (fun f => MvPolynomial.eval f p = 0) := by
      ext f; simp [Z]
    rw [← hZ_eq, Finset.card_univ] at hsz
    set q : ℕ := Fintype.card K
    have hq_pos : 0 < q := Fintype.card_pos
    have hZ_le : Z.card ≤ p.totalDegree * q ^ (m - 1) := by
      have hq_posQ : (0 : NNRat) < (q : NNRat) := Nat.cast_pos.mpr hq_pos
      have hqm_posQ : (0 : NNRat) < (q : NNRat) ^ m := pow_pos hq_posQ m
      have hmulQ : (Z.card : NNRat) ≤ ((p.totalDegree : NNRat) / (q : NNRat)) * (q : NNRat) ^ m :=
        (div_le_iff₀ hqm_posQ).mp hsz
      have hpowQ : ((p.totalDegree : NNRat) / (q : NNRat)) * (q : NNRat) ^ m =
          (p.totalDegree : NNRat) * (q : NNRat) ^ (m - 1) := by
        have hm1 : (q : NNRat) ^ m = (q : NNRat) * (q : NNRat) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
        rw [hm1, div_mul_eq_mul_div, mul_div_assoc, mul_comm (q : NNRat),
          mul_div_cancel_right₀ _ (ne_of_gt hq_posQ)]
      rw [hpowQ] at hmulQ
      exact_mod_cast hmulQ
    calc
      Nat.card { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A = A * X }
          ≤ Z.card := hcard_le
      _ ≤ p.totalDegree * q ^ (m - 1) := hZ_le
      _ ≤ 2 ^ k * q ^ ((2 ^ k) ^ 2 - 2) := by
        refine Nat.mul_le_mul hp_deg (Nat.pow_le_pow_right hq_pos (by omega))

/-- Left cosets of the centralizer of `A` in `SL_{2^k}(K)` have the same cardinality as the
centralizer itself, hence at most `2^k * |K| ^ ((2^k)^2 - 2)`. -/
theorem card_conj_fiber_sl_le (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (k : ℕ) (hk : 1 ≤ k) (A B : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K) (hA : A ≠ 1) :
    Nat.card { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A * X⁻¹ = B } ≤
      2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2) := by
  classical
  by_cases hne : Nonempty { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A * X⁻¹ = B }
  · rcases hne with ⟨⟨X₀, hX₀⟩⟩
    let e : { X : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // X * A * X⁻¹ = B } ≃
        { Y : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K // Y * A = A * Y } :=
      { toFun := fun ⟨X, hX⟩ => ⟨X₀⁻¹ * X, by
          have h1 : X * A * X⁻¹ = X₀ * A * X₀⁻¹ := hX.trans hX₀.symm
          have h2 : (X₀⁻¹ * X) * A * (X₀⁻¹ * X)⁻¹ = A := by
            calc
              (X₀⁻¹ * X) * A * (X₀⁻¹ * X)⁻¹ = X₀⁻¹ * (X * A * X⁻¹) * X₀ := by group
              _ = X₀⁻¹ * (X₀ * A * X₀⁻¹) * X₀ := by rw [h1]
              _ = A := by group
          calc
            (X₀⁻¹ * X) * A = (X₀⁻¹ * X) * A * (X₀⁻¹ * X)⁻¹ * (X₀⁻¹ * X) := by group
            _ = A * (X₀⁻¹ * X) := by rw [h2]⟩
        invFun := fun ⟨Y, hY⟩ => ⟨X₀ * Y, by
          calc
            (X₀ * Y) * A * (X₀ * Y)⁻¹ = X₀ * (Y * A * Y⁻¹) * X₀⁻¹ := by group
            _ = X₀ * (A * Y * Y⁻¹) * X₀⁻¹ := by rw [hY]
            _ = X₀ * A * X₀⁻¹ := by group
            _ = B := hX₀⟩
        left_inv := fun ⟨X, _⟩ => Subtype.ext (by group)
        right_inv := fun ⟨Y, _⟩ => Subtype.ext (by group) }
    rw [Nat.card_congr e]
    exact card_centralizer_sl_le K k hk A hA
  · rw [Nat.card_eq_fintype_card, @Fintype.card_eq_zero _ _ (not_nonempty_iff.mp hne)]
    exact Nat.zero_le _

end BridsonSeifertProfinite.Proofs
