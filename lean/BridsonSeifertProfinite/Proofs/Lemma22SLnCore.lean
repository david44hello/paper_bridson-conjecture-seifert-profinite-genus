-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Proofs.Section2Deep
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix

/-! ### Section 2.1 Deepened Unconditional Cores for Lemma 2.2:
1. Nontrivial-on-`C` representation count `≤ |SL_{2^k}(K)|^d * (2^k * |K|^{(2^k)^2 - 2})^{r₀}`
2. Minimum nontrivial complex representation dimension `|K| - 1 ≤ finrank ℂ V` of `SL_{2^k}(K)`
   over any finite field `K` of characteristic `2` (`k ≥ 1`). -/

/-- **Unconditional Lemma 2.2 Nontrivial-on-`C` Representation Count (`100%` Pure Mathlib):**
Let `A` be a group, `C : Subgroup A` normal, `cGen : Fin d → C` generating `C`, and
`lifts : Fin r₀ → A` whose images together with `C` generate `A` (i.e. `C ⊔ closure (range lifts) = ⊤`).
Then for any finite field `K` of characteristic `2` and `k ≥ 1`, the number of homomorphisms
`ρ : A →* SL_{2^k}(K)` that are nontrivial on `C` is at most
`|SL_{2^k}(K)| ^ d * (2 ^ k * |K| ^ ((2 ^ k) ^ 2 - 2)) ^ r₀`! -/
theorem card_hom_sl_nontrivial_on_normal_le
    {A : Type*} [Group A] (C : Subgroup A) [C.Normal]
    {d r₀ : ℕ} (cGen : Fin d → C)
    (hcGen : Subgroup.closure (Set.range cGen) = ⊤)
    (lifts : Fin r₀ → A)
    (hA_gen : C ⊔ Subgroup.closure (Set.range lifts) = ⊤)
    (K : Type*) [Field K] [Fintype K] [CharP K 2] (k : ℕ) (hk : 1 ≤ k) :
    let J := Matrix.SpecialLinearGroup (Fin (2 ^ k)) K
    Nat.card { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } ≤
      (Nat.card J) ^ d * (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) ^ r₀ := by
  intro J
  let _ : Fintype J := Fintype.ofFinite J
  -- Map `ρ` to its values on `cGen` (`Fin d → J`) and on `lifts` (`Fin r₀ → J`).
  let evalPair : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } → (Fin d → J) × (Fin r₀ → J) :=
    fun ρ => (fun i => ρ.1 (cGen i).1, fun j => ρ.1 (lifts j))
  have heval_inj : Function.Injective evalPair := by
    intro ⟨ρ₁, _⟩ ⟨ρ₂, _⟩ hEq
    have hcEq : ∀ i : Fin d, ρ₁ (cGen i).1 = ρ₂ (cGen i).1 :=
      congrFun (congrArg Prod.fst hEq)
    have hlEq : ∀ j : Fin r₀, ρ₁ (lifts j) = ρ₂ (lifts j) :=
      congrFun (congrArg Prod.snd hEq)
    apply Subtype.ext; apply MonoidHom.ext; intro a
    have hC_le : C ≤ MonoidHom.eqLocus ρ₁ ρ₂ := by
      intro x hx
      have hsub : (⊤ : Subgroup C) ≤ MonoidHom.eqLocus (ρ₁.comp C.subtype) (ρ₂.comp C.subtype) := by
        rw [← hcGen, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact hcEq i
      exact hsub (Subgroup.mem_top ⟨x, hx⟩)
    have hL_le : Subgroup.closure (Set.range lifts) ≤ MonoidHom.eqLocus ρ₁ ρ₂ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact hlEq j
    have htop : (⊤ : Subgroup A) ≤ MonoidHom.eqLocus ρ₁ ρ₂ := by
      rw [← hA_gen]
      exact sup_le hC_le hL_le
    exact htop (Subgroup.mem_top a)
  -- For any fixed `f : Fin d → J` arising from some `ρ` nontrivial on `C`, pick `i₀` with `f i₀ ≠ 1`.
  have hfiber_le : ∀ f : Fin d → J,
      Nat.card { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f } ≤
        (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) ^ r₀ := by
    intro f
    by_cases hne : Nonempty { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f }
    · rcases hne with ⟨⟨⟨ρ₀, ⟨c₀, hc₀⟩⟩, hf₀⟩⟩
      -- Every `ρ` in this fiber agrees with `ρ₀` on ALL of `C`!
      have hagreeC : ∀ (ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 }),
          (evalPair ρ).1 = f → ∀ c : C, ρ.1 c.1 = ρ₀ c.1 := by
        intro ρ hρ c
        have hsub : (⊤ : Subgroup C) ≤ MonoidHom.eqLocus (ρ.1.comp C.subtype) (ρ₀.comp C.subtype) := by
          rw [← hcGen, Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact (congrFun hρ i).trans (congrFun hf₀ i).symm
        exact hsub (Subgroup.mem_top c)
      -- For each `j : Fin r₀`, `ρ (lifts j)` conjugates `ρ₀ c₀` to `ρ₀ (lifts j * c₀ * (lifts j)⁻¹)`!
      let target (j : Fin r₀) : J := ρ₀ (lifts j * c₀.1 * (lifts j)⁻¹)
      let toFib : { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f } →
          (∀ j : Fin r₀, { X : J // X * ρ₀ c₀.1 * X⁻¹ = target j }) := fun ⟨ρ, hρ⟩ j =>
        ⟨ρ.1 (lifts j), by
          have h1 : ρ.1 (lifts j * c₀.1 * (lifts j)⁻¹) = target j :=
            hagreeC ρ hρ ⟨lifts j * c₀.1 * (lifts j)⁻¹,
              Subgroup.Normal.conj_mem inferInstance c₀.1 c₀.2 (lifts j)⟩
          have h2 : ρ.1 c₀.1 = ρ₀ c₀.1 := hagreeC ρ hρ c₀
          simpa [map_mul, map_inv, h2] using h1⟩
      have htoFib_inj : Function.Injective toFib := by
        intro ⟨ρ₁, hρ₁⟩ ⟨ρ₂, hρ₂⟩ hEq
        apply Subtype.ext
        apply heval_inj
        apply Prod.ext
        · exact hρ₁.trans hρ₂.symm
        · funext j
          exact congrArg Subtype.val (congrFun hEq j)
      have : Finite { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f } :=
        Finite.of_injective toFib htoFib_inj
      calc Nat.card { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f }
          ≤ Nat.card (∀ j : Fin r₀, { X : J // X * ρ₀ c₀.1 * X⁻¹ = target j }) :=
            Nat.card_le_card_of_injective toFib htoFib_inj
        _ = ∏ j : Fin r₀, Nat.card { X : J // X * ρ₀ c₀.1 * X⁻¹ = target j } := by
            rw [Nat.card_pi]
        _ ≤ ∏ _j : Fin r₀, (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) :=
            Finset.prod_le_prod fun j _ => card_conj_fiber_sl_le K k hk (ρ₀ c₀.1) (target j) hc₀
        _ = (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) ^ r₀ := by
            simp
    · have : IsEmpty { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f } :=
        not_nonempty_iff.mp hne
      simp
  have : Finite { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } :=
    Finite.of_injective evalPair heval_inj
  let _ : Fintype { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } := Fintype.ofFinite _
  let eSigma : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } ≃
      Σ f : Fin d → J, { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f } :=
    { toFun := fun ρ => ⟨(evalPair ρ).1, ⟨ρ, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨f, ⟨ρ, hρ⟩⟩ => by subst hρ; rfl }
  rw [Nat.card_congr eSigma, Nat.card_sigma]
  calc ∑ f : Fin d → J, Nat.card { ρ : { ρ : A →* J // ∃ c : C, ρ c.1 ≠ 1 } // (evalPair ρ).1 = f }
      ≤ ∑ _f : Fin d → J, (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) ^ r₀ :=
        Finset.sum_le_sum fun f _ => hfiber_le f
    _ = Fintype.card (Fin d → J) * (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) ^ r₀ := by
        simp
    _ = (Nat.card J) ^ d * (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) ^ r₀ := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- Elementary transvection `I + x E_{i,j}` in `SL_{2^k}(K)` for `i ≠ j`. -/
private def elemTransv {K : Type*} [Field K] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x : K) :
    Matrix.SpecialLinearGroup (Fin n) K :=
  ⟨Matrix.transvection i j x, by rw [Matrix.det_transvection_of_ne i j hij x]⟩

/-- Diagonal element `diag(t, t⁻¹, 1, ..., 1)` in `SL_{2^k}(K)` (`k ≥ 1`) for `t ∈ Kˣ`. -/
private def diag01 {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) (t : Kˣ) :
    Matrix.SpecialLinearGroup (Fin (2 ^ k)) K :=
  let i0 : Fin (2 ^ k) := ⟨0, by positivity⟩
  let i1 : Fin (2 ^ k) := ⟨1, by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega⟩
  ⟨Matrix.diagonal fun i => if i = i0 then (t : K) else if i = i1 then (t⁻¹ : K) else 1, by
    rw [Matrix.det_diagonal]
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsub : ({i0, i1} : Finset (Fin (2 ^ k))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair h01]
      simp [h01.symm]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]⟩

/-- **Unconditional Lemma 2.2 Minimum Nontrivial Complex Representation Dimension (`100%` Pure Mathlib):**
For any finite field `K` of characteristic `2`, any `k ≥ 1`, and ANY nontrivial homomorphism
`ρ : SL_{2^k}(K) →* (V ≃ₗ[ℂ] V)` into a finite-dimensional complex vector space `V`,
**`Fintype.card K - 1 ≤ Module.finrank ℂ V`**!
Proved 100% elementarily (Subsection 2.1, Lemma 2.2):
1. Conjugates of `E(x) = I + x E_{0,1}` generate `SL_{2^k}(K)` (via Mathlib transvection
   generation + char-2 permutation matrices having `det = 1`), so `ρ` is nontrivial on `E(K)`.
2. Commuting involutions `{ρ(E(x)) : x ∈ K}` have a simultaneous eigenvector `v₀ ≠ 0` with a
   nontrivial additive character `χ : K →+ ZMod 2` (`ρ(E(x)) v₀ = (-1)^{χ(x)} v₀`).
3. Conjugating by `diag(t, t⁻¹, 1, ..., 1)` (`t ∈ Kˣ`) acts on `E(x)` by `x ↦ t² x`; in char `2`,
   Frobenius `t ↦ t²` is surjective on `Kˣ`, producing `|K| - 1` pairwise distinct simultaneous
   eigenspaces, hence `|K| - 1` linearly independent vectors in `V`! -/
theorem sl_pow_two_min_nontriv_rep_dim
    (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (k : ℕ) (hk : 1 ≤ k)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K →* (V ≃ₗ[ℂ] V))
    (hnontriv : ∃ g, ρ g ≠ LinearEquiv.refl ℂ V) :
    Fintype.card K - 1 ≤ Module.finrank ℂ V := by
  have hn2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  let i0 : Fin (2 ^ k) := ⟨0, by omega⟩
  let i1 : Fin (2 ^ k) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  -- Step 1: `ρ` is nontrivial on `{ elemTransv i0 i1 h01 x | x ∈ K }`.
  have hE_nontriv : ∃ x₀ : K, ρ (elemTransv i0 i1 h01 x₀) ≠ LinearEquiv.refl ℂ V := by
    by_contra hall
    push Not at hall
    -- Every transvection `elemTransv i j hij x` is conjugate in `SL_{2^k}(K)` to `elemTransv i0 i1 h01 x`
    -- via a permutation matrix (det = 1 in char 2!).
    have hkill_transv : ∀ (i j : Fin (2 ^ k)) (hij : i ≠ j) (x : K),
        ρ (elemTransv i j hij x) = LinearEquiv.refl ℂ V := by
      intro i j hij x
      let σ₁ : Equiv.Perm (Fin (2 ^ k)) := Equiv.swap i0 i
      let σ : Equiv.Perm (Fin (2 ^ k)) := Equiv.swap (σ₁ i1) j * σ₁
      have hσ0 : σ i0 = i := by
        simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, σ₁, Equiv.swap_apply_left]
        have hne1 : i ≠ (Equiv.swap i0 i) i1 := by
          intro heq
          have h2 : (Equiv.swap i0 i) i0 = (Equiv.swap i0 i) i1 := by
            rw [Equiv.swap_apply_left]; exact heq
          exact h01 (Equiv.injective (Equiv.swap i0 i) h2)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hij]
      have hσ1 : σ i1 = j := by
        simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      have hdet_perm : (σ.permMatrix K).det = 1 := by
        rw [Matrix.det_permutation]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h]; simp
        · rw [h]
          have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          have : (-1 : K) = 1 := by
            have h11 : (1 : K) + 1 = 0 := by rwa [one_add_one_eq_two]
            exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -h11)
          simpa using this
      let P : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K :=
        ⟨σ⁻¹.permMatrix K, by
          rw [Matrix.det_permutation, Equiv.Perm.sign_inv]
          simpa [Matrix.det_permutation] using hdet_perm⟩
      let Pinv : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := ⟨σ.permMatrix K, hdet_perm⟩
      have hPinv : P⁻¹ = Pinv := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul]
        change σ⁻¹.permMatrix K * σ.permMatrix K = 1
        rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
      have hconj : P * elemTransv i0 i1 h01 x * P⁻¹ = elemTransv i j hij x := by
        rw [hPinv]
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        change σ⁻¹.permMatrix K * Matrix.transvection i0 i1 x * σ.permMatrix K =
          Matrix.transvection i j x
        simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        have hP_mul : σ⁻¹.permMatrix K * σ.permMatrix K = 1 := by
          rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
        rw [hP_mul]
        congr 1
        ext a b
        have hperm_apply : ∀ (τ : Equiv.Perm (Fin (2 ^ k))) (r c : Fin (2 ^ k)),
            (τ.permMatrix K) r c = if τ r = c then 1 else 0 := fun τ r c => by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        have hperm_single : ∀ r c, (σ⁻¹.permMatrix K * Matrix.single i0 i1 x) r c =
            if r = i ∧ c = i1 then x else 0 := fun r c => by
          rw [Matrix.mul_apply, Finset.sum_eq_single i0]
          · rw [hperm_apply, Matrix.single_apply]
            have hr : σ⁻¹ r = i0 ↔ r = i := by
              rw [← hσ0]
              exact Equiv.symm_apply_eq σ
            by_cases hc : c = i1
            · by_cases hr' : r = i
              · have hri : σ⁻¹ r = i0 := hr.mpr hr'
                rw [hri]; simp [hc, hr']
              · have hri : σ⁻¹ r ≠ i0 := mt hr.mp hr'
                rw [ite_eq_right_iff.mpr (fun h => (hri h).elim)]; simp [hc, hr']
            · simp [hc, Ne.symm hc]
          · intro l _ hl
            simp [Ne.symm hl]
          · intro hmem; exact (hmem (Finset.mem_univ i0)).elim
        rw [Matrix.mul_apply, Matrix.single_apply, Finset.sum_eq_single i1]
        · rw [hperm_single a i1, hperm_apply, hσ1]
          by_cases ha : a = i <;> by_cases hbj : j = b
          · simp [ha, hbj]
          · simp [ha, hbj]
          · simp [ha, hbj, Ne.symm ha]
          · simp [ha, hbj, Ne.symm ha]
        · intro l _ hl
          rw [hperm_single a l]
          simp [hl]
        · intro hmem; exact (hmem (Finset.mem_univ i1)).elim
      rw [← hconj, map_mul, map_mul, hall x, map_inv]
      change ρ P * 1 * (ρ P)⁻¹ = 1
      simp
    -- Whitehead identity: every `diag(t, t⁻¹)` on two indices `a ≠ b` is a product of 6 transvections!
    have hdiag_pair : ∀ (a b : Fin (2 ^ k)) (hab : a ≠ b) (t : Kˣ),
        ∃ (D : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K),
          D.1 = Matrix.diagonal (fun i => if i = a then (t : K) else if i = b then (t⁻¹ : K) else 1) ∧
          ρ D = LinearEquiv.refl ℂ V := by
      intro a b hab t
      let W (u : Kˣ) : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K :=
        elemTransv a b hab (u : K) * elemTransv b a hab.symm (-(u⁻¹ : K)) * elemTransv a b hab (u : K)
      let D : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := W t * W (-1)
      have hW_entry : ∀ (u : Kˣ) (r c : Fin (2 ^ k)),
          (W u).1 r c =
            if r = a ∧ c = b then (u : K)
            else if r = b ∧ c = a then -(u⁻¹ : K)
            else if r = c ∧ r ≠ a ∧ r ≠ b then 1
            else 0 := by
        intro u r c
        rw [show (W u).1 = Matrix.transvection a b (u : K) * Matrix.transvection b a (-(u⁻¹ : K)) *
          Matrix.transvection a b (u : K) from rfl]
        have hT : ∀ (p q : Fin (2 ^ k)) (z : K) (r' c' : Fin (2 ^ k)),
            Matrix.transvection p q z r' c' = (if r' = c' then 1 else 0) + (if r' = p ∧ c' = q then z else 0) := by
          intro p q z r' c'
          rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
          simp only [eq_comm]
        have hstep1 : ∀ r l, (Matrix.transvection a b (u : K) * Matrix.transvection b a (-(u⁻¹ : K))) r l =
            (if r = l then 1 else 0) + (if r = a ∧ l = b then (u : K) else 0) +
            (if r = b ∧ l = a then -(u⁻¹ : K) else 0) + (if r = a ∧ l = a then -1 else 0) := fun r l => by
          rw [Matrix.mul_apply]
          simp_rw [hT]
          have hu_inv : (u : K) * -(u⁻¹ : K) = -1 := by
            rw [mul_neg, mul_inv_cancel₀ u.ne_zero]
          by_cases hra : r = a
          · rw [hra]
            rw [Finset.sum_eq_add a b hab]
            · by_cases hla : a = l <;> by_cases hlb : b = l
              · exact False.elim (hab (hla.trans hlb.symm))
              · rw [← hla]; simp [hab, Ne.symm hab, hu_inv]
              · rw [← hlb]; simp [hab, Ne.symm hab]
              · simp [hla, hlb, Ne.symm hla, Ne.symm hlb, hab]
            · intro l' _ hne; simp [hne.2, Ne.symm hne.1]
            · intro h; exact (h (Finset.mem_univ a)).elim
            · intro h; exact (h (Finset.mem_univ b)).elim
          · rw [Finset.sum_eq_single r]
            · split_ifs <;> simp_all [Ne.symm hab]
            · intro l' _ hne; simp [hra, Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ r)).elim
        rw [Matrix.mul_apply]
        simp_rw [hstep1, hT]
        have hinv_u : -(u⁻¹ : K) * (u : K) = -1 := by
          rw [neg_mul, inv_mul_cancel₀ u.ne_zero]
        by_cases hca : c = a
        · rw [hca]
          rw [Finset.sum_eq_single a]
          · by_cases hra : r = a <;> by_cases hrb : r = b
            · exact False.elim (hab (hra.symm.trans hrb))
            · rw [hra]; simp [hab]
            · rw [hrb]; simp [hab, Ne.symm hab]
            · simp [hra, hrb]
          · intro l _ hla; simp [hab, hla]
          · intro h; exact (h (Finset.mem_univ a)).elim
        · by_cases hcb : c = b
          · rw [hcb]
            rw [Finset.sum_eq_add a b hab]
            · by_cases hra : r = a <;> by_cases hrb : r = b
              · exact False.elim (hab (hra.symm.trans hrb))
              · rw [hra]; simp [hab, Ne.symm hab]
              · rw [hrb]; simp [hab, Ne.symm hab, hinv_u]
              · simp [hra, hrb]
            · intro l _ hne; simp [hne.1, hne.2]
            · intro h; exact (h (Finset.mem_univ a)).elim
            · intro h; exact (h (Finset.mem_univ b)).elim
          · rw [Finset.sum_eq_single c]
            · by_cases hra : r = a
              · rw [hra]; simp [hab, hca, hcb, Ne.symm hca]
              · by_cases hrb : r = b
                · rw [hrb]; simp [Ne.symm hab, hca, hcb, Ne.symm hcb]
                · by_cases hrc : r = c
                  · rw [hrc]; simp [hca, hcb]
                  · simp [hra, hrb, hrc, hca, hcb]
            · intro l _ hlc; simp [hlc, hcb]
            · intro h; exact (h (Finset.mem_univ c)).elim
      refine ⟨D, ?_, ?_⟩
      · ext r c
        change (W t * W (-1)).1 r c = _
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.diagonal_apply]
        have hsum : ∑ l : Fin (2 ^ k), (W t).1 r l * (W (-1)).1 l c =
            if r = a then (t : K) * (W (-1)).1 b c
            else if r = b then -(t⁻¹ : K) * (W (-1)).1 a c
            else (W (-1)).1 r c := by
          by_cases hra : r = a
          · simp only [hra, ↓reduceIte]
            rw [Finset.sum_eq_single b]
            · rw [hW_entry t a b]; simp
            · intro l _ hlb; rw [hW_entry t a l]; simp [hab, hlb]
            · intro hb; exact (hb (Finset.mem_univ b)).elim
          · by_cases hrb : r = b
            · simp only [hrb, hab.symm, ↓reduceIte]
              rw [Finset.sum_eq_single a]
              · rw [hW_entry t b a]; simp [hab, hab.symm]
              · intro l _ hla; rw [hW_entry t b l]; simp [hab.symm, hla]
              · intro ha; exact (ha (Finset.mem_univ a)).elim
            · simp only [hra, hrb, ↓reduceIte]
              rw [Finset.sum_eq_single r]
              · rw [hW_entry t r r]; simp [hra, hrb]
              · intro l _ hlr; rw [hW_entry t r l]; simp [hra, hrb, Ne.symm hlr]
              · intro hr; exact (hr (Finset.mem_univ r)).elim
        rw [hsum]
        by_cases hra : r = a
        · simp only [hra, ↓reduceIte, hW_entry (-1) b c]
          by_cases hca : c = a
          · rw [hca]; simp [hab, hab.symm]
          · simp [hca, hab.symm, Ne.symm hca]
        · by_cases hrb : r = b
          · simp only [hrb, hab.symm, ↓reduceIte, hW_entry (-1) a c]
            by_cases hcb : c = b
            · rw [hcb]; simp
            · simp [hcb, hab, Ne.symm hcb]
          · simp only [hra, hrb, ↓reduceIte, hW_entry (-1) r c]
            by_cases hrc : r = c
            · rw [hrc]; simp [hra, hrb, ← hrc]
            · simp [hrc, hra, hrb]
      · simp only [D, W, map_mul, hkill_transv]; rfl
    -- Every diagonal matrix of det 1 is killed by `ρ`.
    have hkill_diag : ∀ (D : Fin (2 ^ k) → K) (hD : (Matrix.diagonal D).det = 1),
        ρ ⟨Matrix.diagonal D, hD⟩ = LinearEquiv.refl ℂ V := by
      have haux : ∀ (S : Finset (Fin (2 ^ k))) (D : Fin (2 ^ k) → K) (hD : (Matrix.diagonal D).det = 1),
          (∀ i, i ∉ S → i ≠ i0 → D i = 1) →
          ρ ⟨Matrix.diagonal D, hD⟩ = LinearEquiv.refl ℂ V := by
        intro S
        induction S using Finset.induction with
        | empty =>
          intro D hD h1
          have hDi0 : D i0 = 1 := by
            rw [Matrix.det_diagonal] at hD
            rw [Finset.prod_eq_single i0] at hD
            · exact hD
            · intro i _ hi; exact h1 i (by simp) hi
            · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
          let DSL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := ⟨Matrix.diagonal D, hD⟩
          have hDeq : DSL = 1 := by
            apply Subtype.ext; ext r c
            change Matrix.diagonal D r c = (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) r c
            by_cases hrc : r = c
            · subst hrc
              by_cases hr0 : r = i0
              · subst hr0; simp [hDi0]
              · simp [h1 r (by simp) hr0]
            · simp [hrc]
          change ρ DSL = LinearEquiv.refl ℂ V
          rw [hDeq, map_one]; rfl
        | insert a s ha ih =>
          intro D hD hsupp
          by_cases ha0 : a = i0
          · apply ih D hD
            intro i hi hi0
            apply hsupp i
            · simp only [Finset.mem_insert, not_or]; exact ⟨by rwa [ha0], hi⟩
            · exact hi0
          · have hDa_ne : D a ≠ 0 := by
              intro h0
              rw [Matrix.det_diagonal] at hD
              have := Finset.prod_eq_zero (Finset.mem_univ a) h0
              rw [this] at hD
              exact zero_ne_one hD
            let u : Kˣ := Units.mk0 (D a) hDa_ne
            obtain ⟨E, hE_val, hE_rho⟩ := hdiag_pair a i0 ha0 u⁻¹
            let D' : Fin (2 ^ k) → K := fun i =>
              if i = a then 1 else if i = i0 then D a * D i0 else D i
            let DSL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := ⟨Matrix.diagonal D, hD⟩
            have hprod : (E * DSL).1 = Matrix.diagonal D' := by
              rw [Matrix.SpecialLinearGroup.coe_mul, hE_val]
              change Matrix.diagonal _ * Matrix.diagonal D = Matrix.diagonal D'
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; funext i
              by_cases hia : i = a
              · rw [hia]; simp only [D', ↓reduceIte, u, Units.val_inv_eq_inv_val, Units.val_mk0]
                exact inv_mul_cancel₀ hDa_ne
              · by_cases hi0 : i = i0
                · rw [hi0]; simp [D', Ne.symm ha0, u]
                · simp [D', hia, hi0]
            have hD'_det : (Matrix.diagonal D').det = 1 := by
              rw [← hprod]; exact (E * DSL).2
            let D'SL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := ⟨Matrix.diagonal D', hD'_det⟩
            have hED : E * DSL = D'SL := Subtype.ext hprod
            have hih : ρ D'SL = LinearEquiv.refl ℂ V := ih D' hD'_det fun i his hi0 => by
              by_cases hia : i = a
              · simp [D', hia]
              · simp only [D', hia, hi0, ↓reduceIte]
                exact hsupp i (by simp [hia, his]) hi0
            have hmul := congrArg ρ hED
            rw [map_mul, hE_rho, hih] at hmul
            change ρ DSL = LinearEquiv.refl ℂ V
            exact (one_mul (ρ DSL)).symm.trans hmul
      intro D hD
      exact haux Finset.univ D hD (fun i hi => False.elim (hi (Finset.mem_univ i)))
    -- Every `g ∈ SL_{2^k}(K)` factors as `(L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod`!
    rcases hnontriv with ⟨g, hg⟩
    obtain ⟨L, L', D, hfact⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.1
    have hkill_list : ∀ (M : List (Matrix.TransvectionStruct (Fin (2 ^ k)) K)),
        ρ (⟨(M.map Matrix.TransvectionStruct.toMatrix).prod,
            Matrix.TransvectionStruct.det_toMatrix_prod M⟩ :
            Matrix.SpecialLinearGroup (Fin (2 ^ k)) K) = LinearEquiv.refl ℂ V := by
      intro M
      induction M with
      | nil =>
        let nilSL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K :=
          ⟨(([] : List (Matrix.TransvectionStruct (Fin (2 ^ k)) K)).map
              Matrix.TransvectionStruct.toMatrix).prod,
            Matrix.TransvectionStruct.det_toMatrix_prod []⟩
        have h1 : nilSL = 1 := Subtype.ext rfl
        change ρ nilSL = LinearEquiv.refl ℂ V
        rw [h1, map_one]; rfl
      | cons t ts ih =>
        let tSL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := elemTransv t.i t.j t.hij t.c
        let tsSL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K :=
          ⟨(ts.map Matrix.TransvectionStruct.toMatrix).prod,
            Matrix.TransvectionStruct.det_toMatrix_prod ts⟩
        have hEq : (⟨((t :: ts).map Matrix.TransvectionStruct.toMatrix).prod,
            Matrix.TransvectionStruct.det_toMatrix_prod (t :: ts)⟩ :
            Matrix.SpecialLinearGroup (Fin (2 ^ k)) K) = tSL * tsSL :=
          Subtype.ext rfl
        rw [hEq, map_mul, hkill_transv t.i t.j t.hij t.c, ih]; rfl
    let LSL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K :=
      ⟨(L.map Matrix.TransvectionStruct.toMatrix).prod,
        Matrix.TransvectionStruct.det_toMatrix_prod L⟩
    let L'SL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K :=
      ⟨(L'.map Matrix.TransvectionStruct.toMatrix).prod,
        Matrix.TransvectionStruct.det_toMatrix_prod L'⟩
    have hD_det : (Matrix.diagonal D).det = 1 := by
      have h1 := congrArg Matrix.det hfact
      rw [g.2, Matrix.det_mul, Matrix.det_mul,
        Matrix.TransvectionStruct.det_toMatrix_prod L,
        Matrix.TransvectionStruct.det_toMatrix_prod L', one_mul, mul_one] at h1
      exact h1.symm
    let DSL : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := ⟨Matrix.diagonal D, hD_det⟩
    have hg_eq : g = LSL * DSL * L'SL := Subtype.ext hfact
    rw [hg_eq, map_mul, map_mul, hkill_list L, hkill_diag D hD_det, hkill_list L'] at hg
    exact hg rfl
  -- Step 2: Build a nonzero simultaneous eigenvector `v₀` of `{ ρ (elemTransv i0 i1 h01 x) | x ∈ K }`
  -- with eigenvalue `-1` at `x₀`.
  rcases hE_nontriv with ⟨x₀, hx₀⟩
  let E (x : K) : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K := elemTransv i0 i1 h01 x
  have hE_add : ∀ x y : K, E (x + y) = E x * E y := fun x y => by
    apply Subtype.ext
    change Matrix.transvection i0 i1 (x + y) = Matrix.transvection i0 i1 x * Matrix.transvection i0 i1 y
    exact (Matrix.transvection_mul_transvection_same i0 i1 h01 x y).symm
  have hE_zero : E 0 = 1 := Subtype.ext (Matrix.transvection_zero i0 i1)
  have hE_sq : ∀ x : K, E x * E x = 1 := fun x => by
    rw [← hE_add]
    have hx2 : x + x = 0 := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      have : x + x = (2 : K) * x := by ring
      rw [this, h2, zero_mul]
    rw [hx2, hE_zero]
  have hE_comm : ∀ x y : K, E x * E y = E y * E x := fun x y => by
    rw [← hE_add, ← hE_add, add_comm]
  -- Pick `v_init ≠ 0` with `ρ (E x₀) v_init = -v_init`.
  have hv_init : ∃ v : V, v ≠ 0 ∧ ρ (E x₀) v = -v := by
    have hne : ∃ w : V, ρ (E x₀) w ≠ w := by
      by_contra h
      push Not at h
      exact hx₀ (LinearEquiv.ext h)
    rcases hne with ⟨w, hw⟩
    refine ⟨w - ρ (E x₀) w, sub_ne_zero.mpr hw.symm, ?_⟩
    rw [map_sub]
    have hsq : ρ (E x₀) (ρ (E x₀) w) = w := by
      have := congrArg (fun f : V ≃ₗ[ℂ] V => f w) (by rw [← map_mul, hE_sq x₀, map_one] :
        ρ (E x₀) * ρ (E x₀) = 1)
      simpa using this
    rw [hsq]; abel
  -- By induction on a finite set `S : Finset K`, refine `v ≠ 0` into a simultaneous eigenvector
  -- for all `x ∈ S` (with `±1` eigenvalues) while keeping `ρ (E x₀) v = -v`.
  have hsimul : ∀ S : Finset K,
      ∃ (v : V) (ε : K → ℂ),
        v ≠ 0 ∧ ρ (E x₀) v = -v ∧
        ∀ x ∈ S, (ε x = 1 ∨ ε x = -1) ∧ ρ (E x) v = ε x • v := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rcases hv_init with ⟨v, hv0, hvx⟩
      exact ⟨v, fun _ => 1, hv0, hvx, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    | insert a s ha ih =>
      rcases ih with ⟨v, ε, hv0, hvx, hε⟩
      let vPlus : V := v + ρ (E a) v
      let vMinus : V := v - ρ (E a) v
      have hcomm_apply : ∀ (y : K) (w : V), ρ (E y) (ρ (E a) w) = ρ (E a) (ρ (E y) w) := fun y w => by
        have h1 : ρ (E y) * ρ (E a) = ρ (E a) * ρ (E y) := by
          rw [← map_mul, ← map_mul, hE_comm]
        exact congrArg (fun f : V ≃ₗ[ℂ] V => f w) h1
      have hsq_a : ρ (E a) (ρ (E a) v) = v := by
        have h1 : ρ (E a) * ρ (E a) = 1 := by rw [← map_mul, hE_sq a, map_one]
        exact congrArg (fun f : V ≃ₗ[ℂ] V => f v) h1
      by_cases hp : vPlus ≠ 0
      · refine ⟨vPlus, fun x => if x = a then 1 else ε x, hp, ?_, ?_⟩
        · simp only [vPlus, map_add, hcomm_apply x₀ v, hvx, map_neg]; abel
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · refine ⟨Or.inl (by simp), ?_⟩
            simp only [vPlus, map_add, hsq_a, ↓reduceIte, one_smul]; abel
          · have hxa : x ≠ a := fun h => ha (h ▸ hxs)
            refine ⟨by simpa [hxa] using (hε x hxs).1, ?_⟩
            simp only [hxa, ↓reduceIte, vPlus, map_add, hcomm_apply x v, (hε x hxs).2, map_smul, smul_add]
      · push Not at hp
        have hm : vMinus ≠ 0 := by
          intro h0
          have h1 : (2 : ℂ) • v = vPlus + vMinus := by
            simp only [vPlus, vMinus, two_smul]; abel
          rw [hp, h0, add_zero] at h1
          have h2ne : (2 : ℂ) ≠ 0 := by norm_num
          exact hv0 ((smul_eq_zero.mp h1).resolve_left h2ne)
        refine ⟨vMinus, fun x => if x = a then -1 else ε x, hm, ?_, ?_⟩
        · simp only [vMinus, map_sub, hcomm_apply x₀ v, hvx, map_neg]; abel
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · refine ⟨Or.inr (by simp), ?_⟩
            simp only [vMinus, map_sub, hsq_a, ↓reduceIte, neg_smul, one_smul]; abel
          · have hxa : x ≠ a := fun h => ha (h ▸ hxs)
            refine ⟨by simpa [hxa] using (hε x hxs).1, ?_⟩
            simp only [hxa, ↓reduceIte, vMinus, map_sub, hcomm_apply x v, (hε x hxs).2, map_smul, smul_sub]
  rcases hsimul Finset.univ with ⟨v₀, ε, hv₀, hv₀x₀, hε⟩
  have hε_all : ∀ x : K, ρ (E x) v₀ = ε x • v₀ := fun x => (hε x (Finset.mem_univ x)).2
  have hε_x₀ : ε x₀ = -1 := by
    have h1 : ε x₀ • v₀ = (-1 : ℂ) • v₀ := by rw [← hε_all x₀, hv₀x₀, neg_smul, one_smul]
    exact smul_left_injective ℂ hv₀ h1
  have hε_add : ∀ x y : K, ε (x + y) = ε x * ε y := fun x y => by
    have h1 : ε (x + y) • v₀ = (ε x * ε y) • v₀ := by
      rw [← hε_all (x + y), hE_add, map_mul]
      change ρ (E x) (ρ (E y) v₀) = _
      rw [hε_all y, map_smul, hε_all x, smul_smul, mul_comm]
    exact smul_left_injective ℂ hv₀ h1
  -- Step 3: Conjugate by `diag01 hk t` (`t ∈ Kˣ`): `diag01 t * E x * (diag01 t)⁻¹ = E (t^2 * x)`!
  have hdiag_conj : ∀ (t : Kˣ) (x : K),
      diag01 hk t * E x * (diag01 hk t)⁻¹ = E ((t : K) ^ 2 * x) := by
    intro t x
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have hinv : ((diag01 hk t)⁻¹).1 = (diag01 hk t⁻¹).1 := by
      have h1 : diag01 hk t * diag01 hk t⁻¹ = 1 := by
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul]
        unfold diag01; dsimp only
        rw [Matrix.diagonal_mul_diagonal]
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.diagonal_apply, ↓reduceIte]
          split_ifs <;> simp
        · simp [hrc]
      have h2 : (diag01 hk t)⁻¹ = diag01 hk t⁻¹ := inv_eq_of_mul_eq_one_right h1
      rw [h2]
    rw [hinv]
    unfold diag01 E elemTransv; dsimp only
    ext r c
    rw [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal, Matrix.transvection, Matrix.add_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    simp only [Units.val_inv_eq_inv_val, inv_inv]
    have hdiag1 : (if r = c then
        (if r = i0 then (t : K) else if r = i1 then (t⁻¹ : K) else 1) *
        (if r = i0 then (t⁻¹ : K) else if r = i1 then (t : K) else 1) else 0) =
        (if r = c then 1 else 0) := by
      by_cases hrc : r = c
      · subst hrc
        simp only [↓reduceIte]
        split_ifs <;> simp
      · simp [hrc]
    have hdiag2 : (Matrix.diagonal (fun i : Fin (2 ^ k) =>
          if i = i0 then (t : K) else if i = i1 then (t⁻¹ : K) else 1) *
        Matrix.single i0 i1 x *
        Matrix.diagonal (fun i : Fin (2 ^ k) =>
          if i = i0 then (t⁻¹ : K) else if i = i1 then (t : K) else 1)) r c =
        Matrix.single i0 i1 ((t : K) ^ 2 * x) r c := by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
      by_cases hr0 : r = i0
      · by_cases hc1 : c = i1
        · rw [hr0, hc1]
          simp only [↓reduceIte, and_self, i0, i1, Fin.mk.injEq, one_ne_zero, mul_assoc]
          ring
        · simp [hr0, hc1, Ne.symm hc1]
      · simp [hr0, Ne.symm hr0]
    exact congrArg₂ (· + ·) hdiag1 hdiag2
  -- Define `v_t := ρ (diag01 hk t) v₀` for `t : Kˣ`; its `E(x)`-eigenvalue is `ε (t⁻² * x)`.
  let vFam (t : Kˣ) : V := ρ (diag01 hk t) v₀
  have hvFam_ne : ∀ t : Kˣ, vFam t ≠ 0 := fun t h0 =>
    hv₀ ((ρ (diag01 hk t)).injective (by simpa [vFam] using h0))
  have hvFam_eig : ∀ (t : Kˣ) (x : K), ρ (E x) (vFam t) = ε ((t⁻¹ : K) ^ 2 * x) • vFam t := by
    intro t x
    have h1 : E x * diag01 hk t = diag01 hk t * E ((t⁻¹ : K) ^ 2 * x) := by
      have hconj := hdiag_conj t ((t⁻¹ : K) ^ 2 * x)
      have hsimp : (t : K) ^ 2 * ((t⁻¹ : K) ^ 2 * x) = x := by
        rw [← mul_assoc, ← mul_pow]; simp
      rw [hsimp] at hconj
      calc E x * diag01 hk t
          = (diag01 hk t * E ((t⁻¹ : K) ^ 2 * x) * (diag01 hk t)⁻¹) * diag01 hk t := by rw [hconj]
        _ = diag01 hk t * E ((t⁻¹ : K) ^ 2 * x) := by group
    have h2 := congrArg (fun g => ρ g v₀) h1
    simp only [map_mul] at h2
    change ρ (E x) (vFam t) = ρ (diag01 hk t) (ρ (E ((t⁻¹ : K) ^ 2 * x)) v₀) at h2
    rw [h2, hε_all, map_smul]
  -- Step 4: Characters `t ↦ (x ↦ ε ((t⁻¹)^2 * x))` are pairwise distinct on `Kˣ`!
  have hchar_distinct : ∀ t₁ t₂ : Kˣ, t₁ ≠ t₂ →
      ∃ x : K, ε ((t₁⁻¹ : K) ^ 2 * x) ≠ ε ((t₂⁻¹ : K) ^ 2 * x) := by
    intro t₁ t₂ hne
    have hsq_ne : (t₁⁻¹ : K) ^ 2 ≠ (t₂⁻¹ : K) ^ 2 := by
      intro heq
      have hsub : ((t₁⁻¹ : K) - (t₂⁻¹ : K)) ^ 2 = 0 := by
        rw [sub_sq]
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have h11 : (1 : K) + 1 = 0 := by rwa [one_add_one_eq_two]
        have : (2 : K) * (t₁⁻¹ : K) * (t₂⁻¹ : K) = 0 := by rw [h2]; ring
        rw [this, sub_zero, heq]
        have : (t₂⁻¹ : K) ^ 2 + (t₂⁻¹ : K) ^ 2 = ((1 : K) + 1) * (t₂⁻¹ : K) ^ 2 := by ring
        rw [this, h11, zero_mul]
      have hinv_eq : (t₁⁻¹ : K) = (t₂⁻¹ : K) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      exact hne (Units.ext (inv_injective hinv_eq))
    let diff : K := (t₁⁻¹ : K) ^ 2 - (t₂⁻¹ : K) ^ 2
    have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hsq_ne
    refine ⟨diff⁻¹ * x₀, ?_⟩
    intro heq
    have hdiff_mul : (t₁⁻¹ : K) ^ 2 * (diff⁻¹ * x₀) = (t₂⁻¹ : K) ^ 2 * (diff⁻¹ * x₀) + x₀ := by
      have : ((t₁⁻¹ : K) ^ 2 - (t₂⁻¹ : K) ^ 2) * (diff⁻¹ * x₀) = x₀ := by
        change diff * (diff⁻¹ * x₀) = x₀
        rw [← mul_assoc, mul_inv_cancel₀ hdiff_ne, one_mul]
      linear_combination this
    rw [hdiff_mul, hε_add, hε_x₀] at heq
    have hne0 : ε ((t₂⁻¹ : K) ^ 2 * (diff⁻¹ * x₀)) ≠ 0 := by
      rcases (hε _ (Finset.mem_univ _)).1 with h1 | h1 <;> rw [h1] <;> norm_num
    have h1 : ε ((t₂⁻¹ : K) ^ 2 * (diff⁻¹ * x₀)) * (-1) = ε ((t₂⁻¹ : K) ^ 2 * (diff⁻¹ * x₀)) * 1 := by
      simpa using heq
    have h2 : (-1 : ℂ) = 1 := mul_left_cancel₀ hne0 h1
    norm_num at h2
  -- Step 5: Pairwise distinct simultaneous eigenvectors are linearly independent!
  have hli : LinearIndependent ℂ vFam := by
    rw [linearIndependent_iff']
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro g hsum i hi
      by_cases hcard : S.card ≤ 1
      · have hS : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
          by_contra hji
          have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, Ne.symm hji⟩
          omega⟩
        subst hS
        simp only [Finset.sum_singleton] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (hvFam_ne i)
      · obtain ⟨j, hj, hij⟩ : ∃ j ∈ S, j ≠ i := by
          by_contra hall
          push Not at hall
          have : S ⊆ {i} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have := Finset.card_le_card this
          simp at this
          omega
        obtain ⟨x, hx⟩ := hchar_distinct i j hij.symm
        let c : ℂ := ε ((j⁻¹ : K) ^ 2 * x)
        have happly : ∑ t ∈ S, (g t * (ε ((t⁻¹ : K) ^ 2 * x) - c)) • vFam t = 0 := by
          have h1 := congrArg (ρ (E x)) hsum
          simp only [map_sum, map_smul, map_zero, hvFam_eig] at h1
          have h2 : ∑ t ∈ S, (g t * c) • vFam t = 0 := by
            have := congrArg (c • ·) hsum
            simp only [Finset.smul_sum, smul_smul, smul_zero] at this
            simpa [mul_comm] using this
          have h3 : (∑ t ∈ S, (g t * ε ((t⁻¹ : K) ^ 2 * x)) • vFam t) -
              (∑ t ∈ S, (g t * c) • vFam t) = 0 := by
            have h1' : ∑ t ∈ S, (g t * ε ((t⁻¹ : K) ^ 2 * x)) • vFam t = 0 := by
              simpa [smul_smul] using h1
            rw [h1', h2, sub_self]
          rw [← Finset.sum_sub_distrib] at h3
          simpa [sub_smul, mul_sub] using h3
        have hsub : ∑ t ∈ S.erase j, (g t * (ε ((t⁻¹ : K) ^ 2 * x) - c)) • vFam t = 0 := by
          rw [← Finset.add_sum_erase S _ hj] at happly
          simpa [c] using happly
        have hlt : S.erase j ⊂ S := Finset.erase_ssubset hj
        have hi_er : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij.symm, hi⟩
        have hzero := ih (S.erase j) hlt (fun t => g t * (ε ((t⁻¹ : K) ^ 2 * x) - c)) hsub i hi_er
        exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hx)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_units] at hle
  exact hle

end BridsonSeifertProfinite.Proofs
