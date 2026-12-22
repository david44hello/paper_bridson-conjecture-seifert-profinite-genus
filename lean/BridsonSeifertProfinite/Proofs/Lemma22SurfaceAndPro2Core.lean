-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix

/-! ### Part 1: Frobenius Product-of-Commutators Formula and Surface Homomorphism Count Bound
(Paper Section 2.1, Lines 222–245) -/

/-- Explicit bijection between group homomorphisms `OrientableSurfaceGroup g →* J` and
`2g`-tuples `(a, b)` in `J` whose product of commutators equals `1`. -/
def orientableSurfaceGroupHomEquiv (g : ℕ) (J : Type*) [Group J] :
    (OrientableSurfaceGroup g →* J) ≃
      { p : (Fin g → J) × (Fin g → J) //
        (List.ofFn fun j : Fin g => p.1 j * p.2 j * (p.1 j)⁻¹ * (p.2 j)⁻¹).prod = 1 } where
  toFun φ :=
    ⟨(fun j => φ (PresentedGroup.of (.a j)), fun j => φ (PresentedGroup.of (.b j))), by
      let rels : Set (FreeGroup (OrientableSurfaceGen g)) := { orientableSurfaceRelator g }
      have hrel : φ (PresentedGroup.mk rels (orientableSurfaceRelator g)) = 1 := by
        have h1 : PresentedGroup.mk rels (orientableSurfaceRelator g) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
        rw [h1, map_one]
      have hlift : FreeGroup.lift (fun x : OrientableSurfaceGen g => φ (PresentedGroup.of x))
          (orientableSurfaceRelator g) = 1 := by
        have hcomp : FreeGroup.lift (fun x : OrientableSurfaceGen g => φ (PresentedGroup.of x)) =
            φ.comp (PresentedGroup.mk rels) := by
          apply FreeGroup.ext_hom
          intro x
          simp [PresentedGroup.of, rels]
        rw [hcomp]
        exact hrel
      simpa only [orientableSurfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
        map_mul, map_inv, FreeGroup.lift_apply_of] using hlift⟩
  invFun p :=
    PresentedGroup.toGroup (f := fun x : OrientableSurfaceGen g =>
      match x with
      | .a j => p.1.1 j
      | .b j => p.1.2 j) (by
      intro r hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      simpa only [orientableSurfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
        map_mul, map_inv, FreeGroup.lift_apply_of] using p.2)
  left_inv φ := by
    apply QuotientGroup.monoidHom_ext
    apply FreeGroup.ext_hom
    intro x
    cases x <;> (simp [PresentedGroup.toGroup, PresentedGroup.of, PresentedGroup.mk]; rfl)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext j <;> simp [PresentedGroup.toGroup.of]

section FrobeniusFormula

/-- The commutator sum `C = ∑_{a, b ∈ J} [a, b]` inside the complex group algebra `ℂ[J]`. -/
noncomputable def commSum (J : Type*) [Group J] [Fintype J] : MonoidAlgebra ℂ J :=
  ∑ a : J, ∑ b : J, MonoidAlgebra.single (a * b * a⁻¹ * b⁻¹) (1 : ℂ)

/-- Helper: every element of `MonoidAlgebra ℂ J` expands over `{single g 1 | g : J}`. -/
private lemma monoidAlgebra_eq_sum_single {J : Type*} [Group J] [Fintype J]
    (x : MonoidAlgebra ℂ J) :
    x = ∑ g : J, x.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
  ext h
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single h]
  · simp
  · intro g _ hgh
    simp [hgh]
  · intro hh; exact (hh (Finset.mem_univ h)).elim

/-- Helper: `(x * single g 1).coeff h = x.coeff (h * g⁻¹)` in `MonoidAlgebra ℂ J`. -/
private lemma monoidAlgebra_mul_single_coeff {J : Type*} [Group J] [Fintype J]
    (x : MonoidAlgebra ℂ J) (g h : J) :
    (x * MonoidAlgebra.single g (1 : ℂ)).coeff h = x.coeff (h * g⁻¹) := by
  conv_lhs => rw [monoidAlgebra_eq_sum_single x]
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (h * g⁻¹)]
  · rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel_right]
    simp
  · intro a _ ha
    rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
    have hne : a * g ≠ h := fun heq => ha (eq_mul_inv_of_mul_eq heq)
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Helper: `(single g 1 * x).coeff h = x.coeff (g⁻¹ * h)` in `MonoidAlgebra ℂ J`. -/
private lemma monoidAlgebra_single_mul_coeff {J : Type*} [Group J] [Fintype J]
    (g h : J) (x : MonoidAlgebra ℂ J) :
    (MonoidAlgebra.single g (1 : ℂ) * x).coeff h = x.coeff (g⁻¹ * h) := by
  conv_lhs => rw [monoidAlgebra_eq_sum_single x]
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (g⁻¹ * h)]
  · rw [mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one, mul_inv_cancel_left]
    simp
  · intro a _ ha
    rw [mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one]
    have hne : g * a ≠ h := fun heq => ha (eq_inv_mul_of_mul_eq heq)
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- For every `g : ℕ` and `x : J`, the coefficient of `x` in `(commSum J) ^ g` equals the
number of `2g`-tuples in `J` whose product of commutators equals `x`. -/
private lemma commSum_pow_coeff {J : Type*} [Group J] [Fintype J] :
    ∀ (g : ℕ) (x : J),
      ((commSum J) ^ g).coeff x =
        (Nat.card { p : (Fin g → J) × (Fin g → J) //
          (List.ofFn fun j : Fin g => p.1 j * p.2 j * (p.1 j)⁻¹ * (p.2 j)⁻¹).prod = x } : ℂ) := by
  intro g
  induction g with
  | zero =>
    intro x
    rw [pow_zero]
    change (MonoidAlgebra.single (1 : J) (1 : ℂ)).coeff x = _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hx : (1 : J) = x
    · subst hx
      rw [ite_eq_left rfl]
      have : Unique { p : (Fin 0 → J) × (Fin 0 → J) //
          (List.ofFn fun j : Fin 0 => p.1 j * p.2 j * (p.1 j)⁻¹ * (p.2 j)⁻¹).prod = 1 } :=
        { default := ⟨(Fin.elim0, Fin.elim0), rfl⟩
          uniq := fun ⟨⟨a, b⟩, _⟩ => by
            apply Subtype.ext; apply Prod.ext <;> funext j <;> exact Fin.elim0 j }
      rw [Nat.card_unique]
      norm_num
    · rw [ite_eq_right hx]
      have hempty : IsEmpty { p : (Fin 0 → J) × (Fin 0 → J) //
          (List.ofFn fun j : Fin 0 => p.1 j * p.2 j * (p.1 j)⁻¹ * (p.2 j)⁻¹).prod = x } :=
        ⟨fun ⟨_, hp⟩ => hx hp⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
      norm_num
  | succ g ih =>
    intro x
    have hstep : ∀ a b : J,
        (MonoidAlgebra.single (a * b * a⁻¹ * b⁻¹) (1 : ℂ) * commSum J ^ g).coeff x =
          (Nat.card { q : (Fin g → J) × (Fin g → J) //
            (List.ofFn fun j : Fin g => q.1 j * q.2 j * (q.1 j)⁻¹ * (q.2 j)⁻¹).prod =
              (a * b * a⁻¹ * b⁻¹)⁻¹ * x } : ℂ) := fun a b => by
      rw [monoidAlgebra_single_mul_coeff, ih]
    have hcoeff_eq :
        ((∑ a : J, ∑ b : J, MonoidAlgebra.single (a * b * a⁻¹ * b⁻¹) (1 : ℂ) * commSum J ^ g).coeff x) =
          ∑ a : J, ∑ b : J,
            (Nat.card { q : (Fin g → J) × (Fin g → J) //
              (List.ofFn fun j : Fin g => q.1 j * q.2 j * (q.1 j)⁻¹ * (q.2 j)⁻¹).prod =
                (a * b * a⁻¹ * b⁻¹)⁻¹ * x } : ℂ) := by
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun b _ => hstep a b
    have hpow_eq : commSum J ^ (g + 1) =
        ∑ a : J, ∑ b : J, MonoidAlgebra.single (a * b * a⁻¹ * b⁻¹) (1 : ℂ) * commSum J ^ g := by
      rw [pow_succ']
      conv_lhs => arg 1; rw [commSum]
      simp_rw [Finset.sum_mul]
    rw [hpow_eq, hcoeff_eq]
    let e : { p : (Fin (g + 1) → J) × (Fin (g + 1) → J) //
              (List.ofFn fun j : Fin (g + 1) => p.1 j * p.2 j * (p.1 j)⁻¹ * (p.2 j)⁻¹).prod = x } ≃
            Σ (ab : J × J), { q : (Fin g → J) × (Fin g → J) //
              (List.ofFn fun j : Fin g => q.1 j * q.2 j * (q.1 j)⁻¹ * (q.2 j)⁻¹).prod =
                (ab.1 * ab.2 * ab.1⁻¹ * ab.2⁻¹)⁻¹ * x } :=
      { toFun := fun ⟨⟨a, b⟩, hp⟩ =>
          ⟨(a 0, b 0), ⟨(a ∘ Fin.succ, b ∘ Fin.succ), by
            rw [List.ofFn_succ, List.prod_cons] at hp
            exact eq_inv_mul_of_mul_eq hp⟩⟩
        invFun := fun ⟨⟨a₀, b₀⟩, ⟨⟨a', b'⟩, hq⟩⟩ =>
          ⟨(Fin.cons a₀ a', Fin.cons b₀ b'), by
            rw [List.ofFn_succ, List.prod_cons]
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact mul_eq_of_eq_inv_mul hq⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext <;> exact Fin.cons_self_tail _
        right_inv := fun ⟨⟨a₀, b₀⟩, ⟨⟨a', b'⟩, _⟩⟩ => by
          apply Sigma.ext rfl
          refine heq_of_eq ?_
          apply Subtype.ext; apply Prod.ext <;> funext j <;> simp }
    have hcard : Nat.card { p : (Fin (g + 1) → J) × (Fin (g + 1) → J) //
          (List.ofFn fun j : Fin (g + 1) => p.1 j * p.2 j * (p.1 j)⁻¹ * (p.2 j)⁻¹).prod = x } =
        ∑ a : J, ∑ b : J, Nat.card { q : (Fin g → J) × (Fin g → J) //
          (List.ofFn fun j : Fin g => q.1 j * q.2 j * (q.1 j)⁻¹ * (q.2 j)⁻¹).prod =
            (a * b * a⁻¹ * b⁻¹)⁻¹ * x } := by
      rw [Nat.card_congr e, Nat.card_sigma, Fintype.sum_prod_type]
    rw [hcard]
    push_cast
    rfl

/-- Any complex matrix commuting with all `n × n` matrices is a scalar multiple of `1`. -/
private lemma matrix_central_eq_smul_one {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) (hcomm : ∀ N : Matrix (Fin n) (Fin n) ℂ, M * N = N * M) :
    M = M 0 0 • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext r s
  by_cases hrs : r = s
  · subst hrs
    have h1 := congrFun (congrFun (hcomm (Matrix.single (0 : Fin n) r (1 : ℂ))) 0) r
    have hL : (M * Matrix.single (0 : Fin n) r (1 : ℂ)) 0 r = M 0 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin n)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hR : (Matrix.single (0 : Fin n) r (1 : ℂ) * M) 0 r = M r r := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hr; exact (hr (Finset.mem_univ _)).elim
    rw [hL, hR] at h1
    simp [h1]
  · have h1 := congrFun (congrFun (hcomm (Matrix.single s s (1 : ℂ))) r) s
    have hL : (M * Matrix.single s s (1 : ℂ)) r s = M r s := by
      rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hs; exact (hs (Finset.mem_univ _)).elim
    have hR : (Matrix.single s s (1 : ℂ) * M) r s = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm hrs]
    rw [hL, hR] at h1
    simp [hrs, h1]

/-- Standard `ℂ`-basis of `MonoidAlgebra ℂ J` indexed by `J`. -/
private noncomputable def monoidAlgebraBasis (J : Type*) [Group J] [Fintype J] :
    Module.Basis J ℂ (MonoidAlgebra ℂ J) :=
  Module.Basis.ofEquivFun
    { toFun := fun y g => y.coeff g
      map_add' := fun _ _ => by funext g; simp
      map_smul' := fun _ _ => by funext g; simp
      invFun := fun f => ∑ g : J, f g • MonoidAlgebra.single g (1 : ℂ)
      left_inv := fun y => (monoidAlgebra_eq_sum_single y).symm
      right_inv := fun f => by
        funext g
        dsimp only
        rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single g]
        · simp
        · intro k _ hkg; simp [hkg]
        · intro hg; exact (hg (Finset.mem_univ g)).elim }

private lemma monoidAlgebraBasis_apply {J : Type*} [Group J] [Fintype J] (g : J) :
    monoidAlgebraBasis J g = MonoidAlgebra.single g (1 : ℂ) := by
  apply (monoidAlgebraBasis J).repr.injective
  ext h
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  change (if g = h then (1 : ℂ) else 0) = (MonoidAlgebra.single g (1 : ℂ)).coeff h
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Trace of left multiplication on `MonoidAlgebra ℂ J` equals `|J| * x.coeff 1`. -/
private lemma trace_lmul_monoidAlgebra {J : Type*} [Group J] [Fintype J]
    (x : MonoidAlgebra ℂ J) :
    LinearMap.trace ℂ (MonoidAlgebra ℂ J) (Algebra.lmul ℂ (MonoidAlgebra ℂ J) x) =
      (Fintype.card J : ℂ) * x.coeff 1 := by
  let b := monoidAlgebraBasis J
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hterm : ∀ g : J, b.repr (Algebra.lmul ℂ (MonoidAlgebra ℂ J) x (b g)) g = x.coeff 1 := fun g => by
    change (x * b g).coeff g = x.coeff 1
    rw [monoidAlgebraBasis_apply g, monoidAlgebra_mul_single_coeff, mul_inv_cancel]
  have hsum : (∑ g : J, b.repr (Algebra.lmul ℂ (MonoidAlgebra ℂ J) x (b g)) g) =
      ∑ _g : J, x.coeff 1 := Finset.sum_congr rfl fun g _ => hterm g
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Trace of left multiplication on `Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ` equals
`∑ i, (d i : ℂ) * (M i).trace`. -/
private lemma trace_lmul_pi_matrix {m : ℕ} (d : Fin m → ℕ)
    (M : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    LinearMap.trace ℂ (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (Algebra.lmul ℂ (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ) M) =
      ∑ i : Fin m, (d i : ℂ) * (M i).trace := by
  let b : Module.Basis (Σ i : Fin m, Fin (d i) × Fin (d i)) ℂ
      (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    Module.Basis.ofEquivFun
      { toFun := fun A idx => A idx.1 idx.2.1 idx.2.2
        map_add' := fun _ _ => by funext idx; rfl
        map_smul' := fun _ _ => by funext idx; rfl
        invFun := fun f i r c => f ⟨i, (r, c)⟩
        left_inv := fun _ => by funext i r c; rfl
        right_inv := fun _ => by funext ⟨i, ⟨r, c⟩⟩; rfl }
  have hb_apply : ∀ (i : Fin m) (r c : Fin (d i)),
      b ⟨i, (r, c)⟩ = Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (d k)) ℂ) i
        (Matrix.single r c (1 : ℂ)) := fun i r c => by
    apply b.repr.injective
    ext ⟨j, ⟨r', c'⟩⟩
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    change (if (⟨i, (r, c)⟩ : Σ i : Fin m, Fin (d i) × Fin (d i)) = ⟨j, (r', c')⟩ then (1 : ℂ) else 0) =
      Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (d k)) ℂ) i
        (Matrix.single r c (1 : ℂ)) j r' c'
    by_cases hji : j = i
    · subst hji
      simp [Matrix.single_apply, Prod.mk.injEq]
    · have hne : (⟨i, (r, c)⟩ : Σ i : Fin m, Fin (d i) × Fin (d i)) ≠ ⟨j, (r', c')⟩ := by
        intro h; exact hji (congrArg Sigma.fst h).symm
      rw [ite_eq_right hne, Pi.single_eq_of_ne hji]
      rfl
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hterm : ∀ idx : (Σ i : Fin m, Fin (d i) × Fin (d i)),
      b.repr (Algebra.lmul ℂ _ M (b idx)) idx = M idx.1 idx.2.1 idx.2.1 := by
    rintro ⟨i, ⟨r, c⟩⟩
    change (M * b ⟨i, (r, c)⟩) i r c = M i r r
    rw [hb_apply i r c, Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hkr; simp [Ne.symm hkr]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hsum : (∑ idx : (Σ i : Fin m, Fin (d i) × Fin (d i)),
      b.repr (Algebra.lmul ℂ _ M (b idx)) idx) =
      ∑ idx : (Σ i : Fin m, Fin (d i) × Fin (d i)), M idx.1 idx.2.1 idx.2.1 :=
    Finset.sum_congr rfl fun idx _ => hterm idx
  rw [hsum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Matrix.trace]
  simp only [Matrix.diag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]

/-- **Plancherel / Regular Trace Identity** under a Wedderburn–Artin decomposition of `ℂ[J]`. -/
private lemma plancherel_coeff_one {J : Type*} [Group J] [Fintype J] {m : ℕ} {d : Fin m → ℕ}
    (e : MonoidAlgebra ℂ J ≃ₐ[ℂ] (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (x : MonoidAlgebra ℂ J) :
    (Fintype.card J : ℂ) * x.coeff 1 = ∑ i : Fin m, (d i : ℂ) * (e x i).trace := by
  have hconj : Algebra.lmul ℂ _ (e x) = e.toLinearEquiv.conj (Algebra.lmul ℂ (MonoidAlgebra ℂ J) x) := by
    apply LinearMap.ext
    intro y
    change e x * y = e (x * e.symm y)
    simp
  rw [← trace_lmul_monoidAlgebra x, ← LinearMap.trace_conj' (Algebra.lmul ℂ _ x) e.toLinearEquiv,
    ← hconj, trace_lmul_pi_matrix]

/-- **Frobenius Product-of-Commutators Formula (Exact, Unconditional, Pure Mathlib):**
For any finite group `J`, Wedderburn–Artin decomposes `ℂ[J]` into matrix blocks of dimensions
`d : Fin m → ℕ` with `∑ d_i² = |J|`, a unique trivial 1-dimensional block `i₀`, and nontrivial
representations `ρ i : J →* (ℂ^{d_i} ≃ₗ ℂ^{d_i})` for all `i ≠ i₀`, such that for every `g ≥ 1`:
`Nat.card (OrientableSurfaceGroup g →* J) = |J|^{2g - 1} * ∑_{i : Fin m} d_i^{2 - 2g}`. -/
theorem frobenius_commutator_count_exact {J : Type*} [Group J] [Finite J] :
    ∃ (m : ℕ) (d : Fin m → ℕ) (i₀ : Fin m)
      (ρ : ∀ i : Fin m, J →* ((Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin (d i) → ℂ))),
      (∀ i, 0 < d i) ∧
      (∑ i : Fin m, (d i) ^ 2 = Nat.card J) ∧
      d i₀ = 1 ∧
      (∀ x : J, ρ i₀ x = LinearEquiv.refl ℂ (Fin (d i₀) → ℂ)) ∧
      (∀ i : Fin m, i ≠ i₀ → ∃ x : J, ρ i x ≠ LinearEquiv.refl ℂ (Fin (d i) → ℂ)) ∧
      (∀ g : ℕ, 1 ≤ g →
        (Nat.card (OrientableSurfaceGroup g →* J) : ℝ) =
          (Nat.card J : ℝ) ^ (2 * g - 1) * ∑ i : Fin m, ((d i : ℝ) ^ (2 * g - 2))⁻¹) := by
  let _ : Fintype J := Fintype.ofFinite J
  have hcard_pos : 0 < Fintype.card J := Fintype.card_pos
  have hcard_ne : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  have _ : NeZero (Nat.card J : ℂ) := ⟨by rw [Nat.card_eq_fintype_card]; exact hcard_ne⟩
  have _ : Module.Finite ℂ (MonoidAlgebra ℂ J) := Module.Finite.of_basis (monoidAlgebraBasis J)
  obtain ⟨m, d, hd_nz, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ J)
  have hd_pos : ∀ i : Fin m, 0 < d i := fun i => Nat.pos_of_ne_zero (hd_nz i).out
  have hd_ne : ∀ i : Fin m, (d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (hd_nz i).out
  let R : ∀ i : Fin m, J → Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    fun i g => e (MonoidAlgebra.single g (1 : ℂ)) i
  have hR_one : ∀ i : Fin m, R i 1 = 1 := fun i => by
    change e (MonoidAlgebra.single (1 : J) (1 : ℂ)) i = 1
    change e 1 i = 1
    simp
  have hR_mul : ∀ (i : Fin m) (a b : J), R i (a * b) = R i a * R i b := fun i a b => by
    change e (MonoidAlgebra.single (a * b) (1 : ℂ)) i = _
    have hmul : MonoidAlgebra.single (a * b) (1 : ℂ) =
        MonoidAlgebra.single a (1 : ℂ) * MonoidAlgebra.single b (1 : ℂ) := by
      rw [MonoidAlgebra.single_mul_single, mul_one]
    rw [hmul, map_mul]; rfl
  have hR_inv_mul : ∀ (i : Fin m) (a : J), R i a⁻¹ * R i a = 1 := fun i a => by
    rw [← hR_mul, inv_mul_cancel, hR_one]
  have hR_mul_inv : ∀ (i : Fin m) (a : J), R i a * R i a⁻¹ = 1 := fun i a => by
    rw [← hR_mul, mul_inv_cancel, hR_one]
  -- Spanning property: every matrix `N` in block `i` is a `ℂ`-linear combination of `R i g`.
  have hR_span : ∀ (i : Fin m) (N : Matrix (Fin (d i)) (Fin (d i)) ℂ),
      ∃ c : J → ℂ, N = ∑ g : J, c g • R i g := fun i N => by
    let y : MonoidAlgebra ℂ J := e.symm (Pi.single i N)
    refine ⟨fun g => y.coeff g, ?_⟩
    have hy : e y i = N := by simp [y]
    conv_lhs => rw [← hy, monoidAlgebra_eq_sum_single y]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
    rfl
  -- Any matrix in block `i` commuting with every `R i g` is a scalar multiple of `1`.
  have hcentral_of_R : ∀ (i : Fin m) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ),
      (∀ g : J, M * R i g = R i g * M) →
      ∃ c : ℂ, M = c • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := fun i M hM => by
    have _ : NeZero (d i) := hd_nz i
    refine ⟨M 0 0, matrix_central_eq_smul_one M fun N => ?_⟩
    obtain ⟨c, rfl⟩ := hR_span i N
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hM g]
  -- Dimension sum `∑ d_i² = |J|` from Plancherel on `1`.
  have hsum_sq : ∑ i : Fin m, (d i) ^ 2 = Nat.card J := by
    have h1 := plancherel_coeff_one e (1 : MonoidAlgebra ℂ J)
    have hcoeff1 : (1 : MonoidAlgebra ℂ J).coeff (1 : J) = 1 := by
      change (MonoidAlgebra.single (1 : J) (1 : ℂ)).coeff (1 : J) = 1
      simp
    rw [hcoeff1, mul_one] at h1
    have hRhs : (∑ i : Fin m, (d i : ℂ) * (e 1 i).trace) = (∑ i : Fin m, ((d i) ^ 2 : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_one, Pi.one_apply, Matrix.trace_one, Fintype.card_fin]
      ring
    rw [hRhs] at h1
    have hnat : ((Fintype.card J : ℕ) : ℂ) = ((∑ i : Fin m, (d i) ^ 2 : ℕ) : ℂ) := by
      simpa using h1
    rw [Nat.card_eq_fintype_card]
    exact (Nat.cast_injective (R := ℂ) hnat).symm
  -- Step A: Central idempotent identity `∑ b, tr(R i b) • R i b⁻¹ = (|J| / d i) • 1`.
  have hschur_id : ∀ i : Fin m,
      ∑ b : J, (R i b).trace • R i b⁻¹ =
        ((Fintype.card J : ℂ) / (d i : ℂ)) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro i
    let Pi1 : MonoidAlgebra ℂ J := e.symm (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ))
    have hPi1_coeff : ∀ b : J, Pi1.coeff b = ((d i : ℂ) / (Fintype.card J : ℂ)) * (R i b⁻¹).trace := by
      intro b
      have hpl := plancherel_coeff_one e (Pi1 * MonoidAlgebra.single b⁻¹ (1 : ℂ))
      rw [monoidAlgebra_mul_single_coeff, one_mul, inv_inv] at hpl
      have hsum : (∑ j : Fin m, (d j : ℂ) * (e (Pi1 * MonoidAlgebra.single b⁻¹ (1 : ℂ)) j).trace) =
          (d i : ℂ) * (R i b⁻¹).trace := by
        rw [Finset.sum_eq_single i]
        · rw [map_mul, Pi.mul_apply]
          have hpi : e Pi1 i = 1 := by simp [Pi1]
          rw [hpi, one_mul]
        · intro j _ hji
          rw [map_mul, Pi.mul_apply]
          have hpi : e Pi1 j = 0 := by simp [Pi1, Pi.single_eq_of_ne hji]
          rw [hpi, zero_mul, Matrix.trace_zero, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum] at hpl
      rw [div_mul_eq_mul_div, eq_div_iff hcard_ne, mul_comm]
      exact hpl
    have h1 : (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) =
        ∑ b : J, (((d i : ℂ) / (Fintype.card J : ℂ)) * (R i b⁻¹).trace) • R i b := by
      have he : e Pi1 i = 1 := by simp [Pi1]
      conv_lhs => rw [← he, monoidAlgebra_eq_sum_single Pi1]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hPi1_coeff b]
    have h2 : (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) =
        ((d i : ℂ) / (Fintype.card J : ℂ)) • ∑ b : J, (R i b).trace • R i b⁻¹ := by
      rw [h1, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.inv J) _ _ fun b => ?_
      simp [Equiv.inv_apply, smul_smul]
    have hscal := congrArg (((Fintype.card J : ℂ) / (d i : ℂ)) • ·) h2
    simp only [smul_smul] at hscal
    have hcancel : ((Fintype.card J : ℂ) / (d i : ℂ)) * ((d i : ℂ) / (Fintype.card J : ℂ)) = 1 := by
      field_simp [hcard_ne, hd_ne i]
    rw [hcancel, one_smul] at hscal
    exact hscal.symm
  -- Step B: Action of `commSum J` in block `i`: `e (commSum J) i = (|J| / d i)² • 1`.
  have he_commSum : ∀ i : Fin m,
      e (commSum J) i = (((Fintype.card J : ℂ) / (d i : ℂ)) ^ 2) •
        (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro i
    have hconj_sum : ∀ b : J,
        (∑ a : J, R i a * R i b * R i a⁻¹) =
          (((Fintype.card J : ℂ) / (d i : ℂ)) * (R i b).trace) •
            (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      intro b
      have hcomm : ∀ x : J,
          (∑ a : J, R i a * R i b * R i a⁻¹) * R i x =
            R i x * (∑ a : J, R i a * R i b * R i a⁻¹) := by
        intro x
        rw [Matrix.sum_mul, Matrix.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun a => ?_
        change R i a * R i b * R i a⁻¹ * R i x =
          R i x * (R i (x⁻¹ * a) * R i b * R i (x⁻¹ * a)⁻¹)
        rw [hR_mul, mul_inv_rev, inv_inv, hR_mul]
        simp only [← Matrix.mul_assoc]
        rw [hR_mul_inv, Matrix.one_mul]
      obtain ⟨c, hc⟩ := hcentral_of_R i _ hcomm
      have htr := congrArg Matrix.trace hc
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.trace_sum] at htr
      have htrL : (∑ a : J, (R i a * R i b * R i a⁻¹).trace) =
          (Fintype.card J : ℂ) * (R i b).trace := by
        have hterm : ∀ a : J, (R i a * R i b * R i a⁻¹).trace = (R i b).trace := fun a => by
          rw [Matrix.trace_mul_cycle, hR_inv_mul, Matrix.one_mul]
        simp [hterm]
      rw [htrL] at htr
      have hc_val : c = ((Fintype.card J : ℂ) / (d i : ℂ)) * (R i b).trace := by
        rw [div_mul_eq_mul_div, eq_div_iff (hd_ne i)]
        exact htr.symm
      rw [hc, hc_val]
    have hdecomp : e (commSum J) i =
        ∑ b : J, (∑ a : J, R i a * R i b * R i a⁻¹) * R i b⁻¹ := by
      simp only [commSum, map_sum, Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change R i (a * b * a⁻¹ * b⁻¹) = R i a * R i b * R i a⁻¹ * R i b⁻¹
      simp only [hR_mul]
    rw [hdecomp]
    simp_rw [hconj_sum, Matrix.smul_mul, Matrix.one_mul, mul_smul]
    rw [← Finset.smul_sum, hschur_id i, smul_smul, sq]
  -- Step C: Exact Frobenius formula for every `g ≥ 1`.
  have hfrobenius : ∀ g : ℕ, 1 ≤ g →
      (Nat.card (OrientableSurfaceGroup g →* J) : ℝ) =
        (Nat.card J : ℝ) ^ (2 * g - 1) * ∑ i : Fin m, ((d i : ℝ) ^ (2 * g - 2))⁻¹ := by
    intro g hg
    have hpow : ∀ i : Fin m,
        e ((commSum J) ^ g) i =
          (((Fintype.card J : ℂ) / (d i : ℂ)) ^ (2 * g)) •
            (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := fun i => by
      rw [map_pow, Pi.pow_apply, he_commSum i, smul_pow, one_pow, ← pow_mul]
    have hpl := plancherel_coeff_one e ((commSum J) ^ g)
    rw [commSum_pow_coeff g 1] at hpl
    have hcard_eq : Nat.card (OrientableSurfaceGroup g →* J) =
        Nat.card { p : (Fin g → J) × (Fin g → J) //
          (List.ofFn fun j : Fin g => p.1 j * p.2 j * (p.1 j)⁻¹ * (p.2 j)⁻¹).prod = 1 } :=
      Nat.card_congr (orientableSurfaceGroupHomEquiv g J)
    rw [← hcard_eq] at hpl
    have hrhs : (∑ i : Fin m, (d i : ℂ) * (e ((commSum J) ^ g) i).trace) =
        (Fintype.card J : ℂ) * ((Fintype.card J : ℂ) ^ (2 * g - 1) *
          ∑ i : Fin m, ((d i : ℂ) ^ (2 * g - 2))⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpow i, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_pow]
      have h2g1 : 2 * g = (2 * g - 1) + 1 := by omega
      have h2g2 : 2 * g = (2 * g - 2) + 2 := by omega
      have hdi : (d i : ℂ) ≠ 0 := hd_ne i
      have hpow_d : (d i : ℂ) ^ (2 * g) = (d i : ℂ) ^ (2 * g - 2) * (d i : ℂ) ^ 2 := by
        rw [← pow_add, ← h2g2]
      have hpow_J : (Fintype.card J : ℂ) ^ (2 * g) =
          (Fintype.card J : ℂ) * (Fintype.card J : ℂ) ^ (2 * g - 1) := by
        rw [← pow_succ', ← h2g1]
      rw [hpow_d, hpow_J]
      field_simp [hdi]
    rw [hrhs] at hpl
    have hC : (Nat.card (OrientableSurfaceGroup g →* J) : ℂ) =
        (Fintype.card J : ℂ) ^ (2 * g - 1) * ∑ i : Fin m, ((d i : ℂ) ^ (2 * g - 2))⁻¹ :=
      mul_left_cancel₀ hcard_ne hpl
    rw [Nat.card_eq_fintype_card (α := J)]
    apply Complex.ofReal_injective
    push_cast
    exact hC
  -- Step D: Unique trivial block `i₀` (with `d i₀ = 1`) via `x₀ = ∑ g, single g 1`.
  let x₀ : MonoidAlgebra ℂ J := ∑ g : J, MonoidAlgebra.single g (1 : ℂ)
  have htriv_dim : ∀ i : Fin m, (∀ g : J, R i g = 1) → d i = 1 := by
    intro i htriv
    by_contra hne1
    have hge2 : 2 ≤ d i := by have := hd_pos i; omega
    let p0 : Fin (d i) := ⟨0, by omega⟩
    let p1 : Fin (d i) := ⟨1, by omega⟩
    obtain ⟨c, hc⟩ := hR_span i (Matrix.single p0 p0 (1 : ℂ))
    have h00 := congrFun (congrFun hc p0) p0
    have h11 := congrFun (congrFun hc p1) p1
    simp only [htriv, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, mul_one, Matrix.single_apply, Fin.ext_iff] at h00 h11
    have h01 : (1 : ℂ) = 0 := by
      have hL : (1 : ℂ) = ∑ g : J, c g := by simpa [p0] using h00
      have hR : (0 : ℂ) = ∑ g : J, c g := by simpa [p0, p1] using h11
      exact hL.trans hR.symm
    norm_num at h01
  have hx₀_triv : ∀ i : Fin m, (∀ g : J, R i g = 1) →
      e x₀ i = (Fintype.card J : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro i htriv
    simp only [x₀, map_sum, Finset.sum_apply]
    change (∑ g : J, R i g) = _
    simp only [htriv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hx₀_nontriv : ∀ i : Fin m, (∃ g : J, R i g ≠ 1) → e x₀ i = 0 := by
    intro i ⟨g₀, hg₀⟩
    have hmul : ∀ x : J, R i x * e x₀ i = e x₀ i := fun x => by
      have h1 : MonoidAlgebra.single x (1 : ℂ) * x₀ = x₀ := by
        simp only [x₀, Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one]
        exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl
      have h2 := congrArg (fun z => e z i) h1
      simpa only [map_mul, Pi.mul_apply] using h2
    have hcomm : ∀ x : J, e x₀ i * R i x = R i x * e x₀ i := fun x => by
      have h1 : x₀ * MonoidAlgebra.single x (1 : ℂ) = x₀ := by
        simp only [x₀, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
        exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ => rfl
      have h2 := congrArg (fun z => e z i) h1
      have hL : e x₀ i * R i x = e x₀ i := by simpa only [map_mul, Pi.mul_apply] using h2
      rw [hL, hmul x]
    obtain ⟨c, hc⟩ := hcentral_of_R i (e x₀ i) hcomm
    have hact := hmul g₀
    rw [hc, Matrix.mul_smul, Matrix.mul_one] at hact
    by_cases hc0 : c = 0
    · rw [hc, hc0, zero_smul]
    · exfalso
      apply hg₀
      have hdiff : c • (R i g₀ - 1) = 0 := by
        rw [smul_sub, hact, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hc0)
  let trivSet : Finset (Fin m) := Finset.univ.filter fun i => ∀ g : J, R i g = 1
  have htriv_card : trivSet.card = 1 := by
    have hpl := plancherel_coeff_one e x₀
    have hx₀_coeff1 : x₀.coeff 1 = 1 := by
      simp [x₀, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hx₀_coeff1, mul_one] at hpl
    have hsum : (∑ i : Fin m, (d i : ℂ) * (e x₀ i).trace) =
        (trivSet.card : ℂ) * (Fintype.card J : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ∀ g : J, R i g = 1)]
      have hsecond : ∑ i ∈ Finset.univ.filter (fun i => ¬ ∀ g : J, R i g = 1),
          (d i : ℂ) * (e x₀ i).trace = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hn : ∃ g : J, R i g ≠ 1 := by
          have := (Finset.mem_filter.mp hi).2
          push Not at this
          exact this
        rw [hx₀_nontriv i hn, Matrix.trace_zero, mul_zero]
      rw [hsecond, add_zero]
      have hfirst : ∀ i ∈ trivSet, (d i : ℂ) * (e x₀ i).trace = (Fintype.card J : ℂ) := by
        intro i hi
        have ht : ∀ g : J, R i g = 1 := (Finset.mem_filter.mp hi).2
        rw [hx₀_triv i ht, htriv_dim i ht, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp
      rw [Finset.sum_congr rfl hfirst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at hpl
    have hC : ((trivSet.card : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      apply mul_right_cancel₀ hcard_ne
      simp only [Nat.cast_one, one_mul]
      exact hpl.symm
    exact Nat.cast_injective (R := ℂ) hC
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp htriv_card
  have hi₀_triv : ∀ g : J, R i₀ g = 1 :=
    (Finset.mem_filter.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).2
  have hi₀_unique : ∀ i : Fin m, i ≠ i₀ → ∃ g : J, R i g ≠ 1 := by
    intro i hne
    by_contra hall
    push Not at hall
    have hmem : i ∈ trivSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩
    rw [hi₀_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  -- Step E: Build the explicit linear representations `ρ i : J →* (ℂ^{d_i} ≃ₗ ℂ^{d_i})`.
  let ρ : ∀ i : Fin m, J →* ((Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin (d i) → ℂ)) := fun i =>
    { toFun := fun g =>
        LinearEquiv.ofLinearMap (Matrix.mulVecLin (R i g)) (Matrix.mulVecLin (R i g⁻¹))
          (by rw [← Matrix.mulVecLin_mul, hR_mul_inv, Matrix.mulVecLin_one])
          (by rw [← Matrix.mulVecLin_mul, hR_inv_mul, Matrix.mulVecLin_one])
      map_one' := by
        ext v k
        change (R i 1).mulVec v k = v k
        rw [hR_one, Matrix.one_mulVec]
      map_mul' := fun a b => by
        ext v k
        change (R i (a * b)).mulVec v k = (R i a).mulVec ((R i b).mulVec v) k
        rw [hR_mul, Matrix.mulVec_mulVec] }
  have hρ_eq_refl_iff : ∀ (i : Fin m) (g : J),
      ρ i g = LinearEquiv.refl ℂ (Fin (d i) → ℂ) ↔ R i g = 1 := by
    intro i g
    constructor
    · intro h
      ext r c
      have h1 := congrFun (congrArg (fun f : (Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin (d i) → ℂ) =>
        f (Pi.single (M := fun _ => ℂ) c (1 : ℂ))) h) r
      change (R i g).mulVec (Pi.single (M := fun _ => ℂ) c (1 : ℂ)) r =
        Pi.single (M := fun _ => ℂ) c (1 : ℂ) r at h1
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
    · intro h
      ext v k
      change (R i g).mulVec v k = v k
      rw [h, Matrix.one_mulVec]
  refine ⟨m, d, i₀, ρ, hd_pos, hsum_sq, htriv_dim i₀ hi₀_triv,
    fun x => (hρ_eq_refl_iff i₀ x).mpr (hi₀_triv x),
    fun i hne => ?_, hfrobenius⟩
  obtain ⟨x, hx⟩ := hi₀_unique i hne
  exact ⟨x, fun h => hx ((hρ_eq_refl_iff i x).mp h)⟩

/-- **Unconditional Lemma 2.2 Surface Homomorphism Count Error Bound (Paper Lines 222–245):**
If every nontrivial complex linear representation of a finite group `J` has dimension `≥ d_min`
(`1 ≤ d_min`), then for every orientable surface of genus `g ≥ 1`:
`Nat.card (OrientableSurfaceGroup g →* J) = |J|^{2g - 1} * (1 + surfErr)` with
`0 ≤ surfErr` and `|surfErr| ≤ |J| / d_min^{2g - 2}`. -/
theorem frobenius_surface_hom_count_bound
    {J : Type*} [Group J] [Finite J]
    (g : ℕ) (hg : 1 ≤ g)
    (d_min : ℕ) (hd_min : 1 ≤ d_min)
    (hmin_dim : ∀ (n : ℕ) (ρ : J →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))),
      (∃ x : J, ρ x ≠ LinearEquiv.refl ℂ (Fin n → ℂ)) → d_min ≤ n) :
    ∃ surfErr : ℝ,
      (Nat.card (OrientableSurfaceGroup g →* J) : ℝ) =
        (Nat.card J : ℝ) ^ (2 * g - 1) * (1 + surfErr) ∧
      0 ≤ surfErr ∧
      |surfErr| ≤ (Nat.card J : ℝ) / (d_min : ℝ) ^ (2 * g - 2) := by
  obtain ⟨m, d, i₀, ρ, hd_pos, hsum_sq, hdi₀, _, hnontriv, hfrob⟩ :=
    frobenius_commutator_count_exact (J := J)
  let surfErr : ℝ := ∑ i ∈ Finset.univ.erase i₀, ((d i : ℝ) ^ (2 * g - 2))⁻¹
  have hsplit : ∑ i : Fin m, ((d i : ℝ) ^ (2 * g - 2))⁻¹ = 1 + surfErr := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hdi₀]
    simp [surfErr]
  have herr_nonneg : 0 ≤ surfErr :=
    Finset.sum_nonneg fun i _ => by positivity
  have hcard_er_le : ((Finset.univ.erase i₀).card : ℝ) ≤ (Nat.card J : ℝ) := by
    have hnat : (Finset.univ.erase i₀).card ≤ Nat.card J := by
      calc (Finset.univ.erase i₀).card
          ≤ ∑ i ∈ Finset.univ.erase i₀, (d i) ^ 2 := by
            have h1 : ∀ i ∈ Finset.univ.erase i₀, 1 ≤ (d i) ^ 2 := fun i _ => by
              have := hd_pos i; nlinarith
            simpa using Finset.sum_le_sum h1
        _ ≤ ∑ i : Fin m, (d i) ^ 2 :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        _ = Nat.card J := hsum_sq
    exact_mod_cast hnat
  have herr_le : surfErr ≤ (Nat.card J : ℝ) / (d_min : ℝ) ^ (2 * g - 2) := by
    have hd_min_pos : (0 : ℝ) < (d_min : ℝ) ^ (2 * g - 2) := by
      have : (0 : ℝ) < (d_min : ℝ) := by exact_mod_cast (by omega : 0 < d_min)
      positivity
    have hterm : ∀ i ∈ Finset.univ.erase i₀,
        ((d i : ℝ) ^ (2 * g - 2))⁻¹ ≤ ((d_min : ℝ) ^ (2 * g - 2))⁻¹ := by
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hle_nat : d_min ≤ d i := hmin_dim (d i) (ρ i) (hnontriv i hne)
      have hle_real : (d_min : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hle_nat
      have hpow_le : (d_min : ℝ) ^ (2 * g - 2) ≤ (d i : ℝ) ^ (2 * g - 2) :=
        pow_le_pow_left₀ (by positivity) hle_real _
      exact inv_anti₀ hd_min_pos hpow_le
    calc surfErr
        ≤ ∑ _i ∈ Finset.univ.erase i₀, ((d_min : ℝ) ^ (2 * g - 2))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i₀).card : ℝ) * ((d_min : ℝ) ^ (2 * g - 2))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.card J : ℝ) * ((d_min : ℝ) ^ (2 * g - 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_er_le (by positivity)
      _ = (Nat.card J : ℝ) / (d_min : ℝ) ^ (2 * g - 2) := by
          rw [div_eq_mul_inv]
  refine ⟨surfErr, ?_, herr_nonneg, ?_⟩
  · rw [hfrob g hg, hsplit]
  · rw [abs_of_nonneg herr_nonneg]
    exact herr_le

/-- Ratio form of `frobenius_surface_hom_count_bound`. -/
theorem frobenius_surface_hom_ratio_sub_one_abs_le
    {J : Type*} [Group J] [Finite J]
    (g : ℕ) (hg : 1 ≤ g)
    (d_min : ℕ) (hd_min : 1 ≤ d_min)
    (hmin_dim : ∀ (n : ℕ) (ρ : J →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))),
      (∃ x : J, ρ x ≠ LinearEquiv.refl ℂ (Fin n → ℂ)) → d_min ≤ n) :
    |(Nat.card (OrientableSurfaceGroup g →* J) : ℝ) / (Nat.card J : ℝ) ^ (2 * g - 1) - 1| ≤
      (Nat.card J : ℝ) / (d_min : ℝ) ^ (2 * g - 2) := by
  obtain ⟨surfErr, heq, _, habs⟩ := frobenius_surface_hom_count_bound g hg d_min hd_min hmin_dim
  let _ : Fintype J := Fintype.ofFinite J
  have hJ_pos : (0 : ℝ) < (Nat.card J : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos (α := J)
  have hpow_ne : (Nat.card J : ℝ) ^ (2 * g - 1) ≠ 0 := ne_of_gt (pow_pos hJ_pos _)
  rw [heq, mul_div_cancel_left₀ _ hpow_ne, add_sub_cancel_left]
  exact habs

end FrobeniusFormula

/-! ### Part 2: Characteristic-2 Congruence Kernel `ker(SL_n(R) →* SL_n(R ⧸ 𝔪))` is a Finite 2-Group
(Paper Section 2.1, Lines 298–308) -/

section CongruenceKernelPro2

/-- Level-`j` congruence subgroup `ker(SL_n(R) →* SL_n(R ⧸ 𝔪^j))`. -/
def slCongKer {R : Type*} [CommRing R] (𝔪 : Ideal R) (n j : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) R) :=
  (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk (𝔪 ^ j))).ker

/-- Membership characterization for any ideal `I`: `A ∈ ker(SL_n(R) →* SL_n(R ⧸ I))` iff
every entry of `A - 1` lies in `I`. -/
private lemma mem_slMap_ker_iff {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin n) R) :
    A ∈ (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ↔
      ∀ r c : Fin n, (A.1 - 1) r c ∈ I := by
  simp only [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one]
  constructor
  · intro h r c
    have hrc : Ideal.Quotient.mk I (A.1 r c) =
        Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) R) r c) := by
      have h1 := h r c
      by_cases hrc_eq : r = c
      · subst hrc_eq; simpa using h1
      · simpa [Matrix.one_apply, hrc_eq] using h1
    exact Ideal.Quotient.eq.mp hrc
  · intro h r c
    have hrc := Ideal.Quotient.eq.mpr (h r c)
    by_cases hrc_eq : r = c
    · subst hrc_eq; simpa using hrc
    · simpa [Matrix.one_apply, hrc_eq] using hrc

/-- Membership characterization: `A ∈ slCongKer 𝔪 n j` iff every entry of `A - 1` lies in `𝔪 ^ j`. -/
private lemma mem_slCongKer_iff {R : Type*} [CommRing R] (𝔪 : Ideal R) (n j : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin n) R) :
    A ∈ slCongKer 𝔪 n j ↔ ∀ r c : Fin n, (A.1 - 1) r c ∈ 𝔪 ^ j :=
  mem_slMap_ker_iff (𝔪 ^ j) n A

private lemma slCongKer_succ_le {R : Type*} [CommRing R] (𝔪 : Ideal R) (n j : ℕ) :
    slCongKer 𝔪 n (j + 1) ≤ slCongKer 𝔪 n j := by
  intro A hA
  rw [mem_slCongKer_iff] at hA ⊢
  exact fun r c => Ideal.pow_le_pow_right (Nat.le_succ j) (hA r c)

/-- For `j ≥ 1`, the map `A ↦ (A - 1) mod 𝔪^{j+1}` is a group homomorphism from `slCongKer 𝔪 n j`
to the additive group `M_n(R ⧸ 𝔪^{j+1})` (wrapped in `Multiplicative`). -/
private def slCongStepHom {R : Type*} [CommRing R] (𝔪 : Ideal R) (n j : ℕ) (hj : 1 ≤ j) :
    slCongKer 𝔪 n j →* Multiplicative (Matrix (Fin n) (Fin n) (R ⧸ 𝔪 ^ (j + 1))) where
  toFun A := Multiplicative.ofAdd ((A.1.1 - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1))))
  map_one' := by
    change Multiplicative.ofAdd (((1 : Matrix (Fin n) (Fin n) R) - 1).map _) =
      Multiplicative.ofAdd 0
    congr 1; ext r c; simp
  map_mul' A B := by
    have hA : ∀ r c : Fin n, (A.1.1 - 1) r c ∈ 𝔪 ^ j := (mem_slCongKer_iff 𝔪 n j A.1).mp A.2
    have hB : ∀ r c : Fin n, (B.1.1 - 1) r c ∈ 𝔪 ^ j := (mem_slCongKer_iff 𝔪 n j B.1).mp B.2
    change Multiplicative.ofAdd (((A.1.1 * B.1.1) - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1)))) =
      Multiplicative.ofAdd (((A.1.1 - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1)))) +
        ((B.1.1 - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1)))))
    congr 1
    ext r c
    have hident : (A.1.1 * B.1.1 - 1) r c =
        (A.1.1 - 1) r c + (B.1.1 - 1) r c + ((A.1.1 - 1) * (B.1.1 - 1)) r c := by
      have hmat : A.1.1 * B.1.1 - 1 =
          (A.1.1 - 1) + (B.1.1 - 1) + (A.1.1 - 1) * (B.1.1 - 1) := by
        noncomm_ring
      exact congrFun (congrFun hmat r) c
    have hprod_mem : ((A.1.1 - 1) * (B.1.1 - 1)) r c ∈ 𝔪 ^ (j + 1) := by
      rw [Matrix.mul_apply]
      refine Ideal.sum_mem _ fun k _ => ?_
      have hmul : (A.1.1 - 1) r k * (B.1.1 - 1) k c ∈ 𝔪 ^ j * 𝔪 ^ j :=
        Ideal.mul_mem_mul (hA r k) (hB k c)
      rw [← pow_add] at hmul
      exact Ideal.pow_le_pow_right (by omega : j + 1 ≤ j + j) hmul
    have hprod_zero : Ideal.Quotient.mk (𝔪 ^ (j + 1)) (((A.1.1 - 1) * (B.1.1 - 1)) r c) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hprod_mem
    change Ideal.Quotient.mk (𝔪 ^ (j + 1)) ((A.1.1 * B.1.1 - 1) r c) =
      Ideal.Quotient.mk (𝔪 ^ (j + 1)) ((A.1.1 - 1) r c) +
        Ideal.Quotient.mk (𝔪 ^ (j + 1)) ((B.1.1 - 1) r c)
    rw [hident, map_add, map_add, hprod_zero, add_zero]

private lemma slCongStepHom_ker {R : Type*} [CommRing R] (𝔪 : Ideal R) (n j : ℕ) (hj : 1 ≤ j) :
    (slCongStepHom 𝔪 n j hj).ker = (slCongKer 𝔪 n (j + 1)).subgroupOf (slCongKer 𝔪 n j) := by
  ext A
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_slCongKer_iff]
  change Multiplicative.ofAdd ((A.1.1 - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1)))) =
      Multiplicative.ofAdd 0 ↔ _
  constructor
  · intro h r c
    have hmat : (A.1.1 - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1))) = 0 :=
      Multiplicative.ofAdd.injective h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hmat r) c)
  · intro h
    congr 1; ext r c
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h r c)

/-- When `2 ∈ 𝔪`, every element in the image of `slCongStepHom 𝔪 n j hj` has order dividing `2`. -/
private lemma slCongStepHom_range_sq_eq_one {R : Type*} [CommRing R] (𝔪 : Ideal R)
    (h2 : (2 : R) ∈ 𝔪) (n j : ℕ) (hj : 1 ≤ j)
    (y : (slCongStepHom 𝔪 n j hj).range) : y * y = 1 := by
  rcases y with ⟨_, ⟨A, rfl⟩⟩
  apply Subtype.ext
  have hA : ∀ r c : Fin n, (A.1.1 - 1) r c ∈ 𝔪 ^ j := (mem_slCongKer_iff 𝔪 n j A.1).mp A.2
  change Multiplicative.ofAdd (((A.1.1 - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1)))) +
    ((A.1.1 - 1).map (Ideal.Quotient.mk (𝔪 ^ (j + 1))))) = Multiplicative.ofAdd 0
  congr 1; ext r c
  change Ideal.Quotient.mk (𝔪 ^ (j + 1)) ((A.1.1 - 1) r c) +
      Ideal.Quotient.mk (𝔪 ^ (j + 1)) ((A.1.1 - 1) r c) = 0
  rw [← map_add, Ideal.Quotient.eq_zero_iff_mem]
  have h2x : (A.1.1 - 1) r c + (A.1.1 - 1) r c = (2 : R) * (A.1.1 - 1) r c := by ring
  rw [h2x, pow_succ']
  exact Ideal.mul_mem_mul h2 (hA r c)

/-- **Unconditional Lemma 2.2 Characteristic-2 Congruence Kernel Theorem (Paper Lines 298–308):**
For any finite commutative ring `R`, any nilpotent ideal `𝔪` (`𝔪 ^ N = ⊥`) with `2 ∈ 𝔪`, and any
`n : ℕ`, the congruence kernel `ker(SL_n(R) →* SL_n(R ⧸ 𝔪))` is a finite `2`-group. -/
theorem congruence_kernel_sl_isPGroup_two
    {R : Type*} [CommRing R] [Finite R]
    (𝔪 : Ideal R) (h2 : (2 : R) ∈ 𝔪) (N : ℕ) (hN : 𝔪 ^ N = ⊥)
    (n : ℕ) :
    IsPGroup 2 (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk 𝔪)).ker := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Prove `IsPGroup 2 (slCongKer 𝔪 n j)` for all `1 ≤ j` by induction on `N - j`.
  have hstep : ∀ d j : ℕ, 1 ≤ j → N ≤ j + d → IsPGroup 2 (slCongKer 𝔪 n j) := by
    intro d
    induction d with
    | zero =>
      intro j _ hNj
      have hpow_bot : 𝔪 ^ j = ⊥ :=
        le_bot_iff.mp (le_trans (Ideal.pow_le_pow_right (by omega : N ≤ j)) hN.le)
      have htriv : slCongKer 𝔪 n j = ⊥ := by
        rw [eq_bot_iff]
        intro A hA
        rw [mem_slCongKer_iff, hpow_bot] at hA
        rw [Subgroup.mem_bot]
        apply Subtype.ext; ext r c
        have h0 : (A.1 - 1) r c = 0 := Ideal.mem_bot.mp (hA r c)
        exact sub_eq_zero.mp h0
      have _ : Unique (slCongKer 𝔪 n j) :=
        { default := 1
          uniq := fun a => Subtype.ext (Subgroup.mem_bot.mp (htriv ▸ a.2)) }
      rw [IsPGroup.iff_card]
      exact ⟨0, by rw [Nat.card_unique]; simp⟩
    | succ d ih =>
      intro j hj hNjd
      have hnext : IsPGroup 2 (slCongKer 𝔪 n (j + 1)) := ih (j + 1) (by omega) (by omega)
      obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := 2)).mp hnext
      let f := slCongStepHom 𝔪 n j hj
      have _ : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
      have hrange_pg : IsPGroup 2 f.range := by
        intro y
        refine ⟨1, ?_⟩
        simpa [pow_two] using slCongStepHom_range_sq_eq_one 𝔪 h2 n j hj y
      obtain ⟨b, hb⟩ := (IsPGroup.iff_card (p := 2)).mp hrange_pg
      have hker_card : Nat.card f.ker = 2 ^ a := by
        have e : f.ker ≃* slCongKer 𝔪 n (j + 1) :=
          { toFun := fun x => ⟨x.1.1, by
              have hx : x.1 ∈ (slCongKer 𝔪 n (j + 1)).subgroupOf (slCongKer 𝔪 n j) := by
                rw [← slCongStepHom_ker 𝔪 n j hj]; exact x.2
              exact hx⟩
            invFun := fun y => ⟨⟨y.1, slCongKer_succ_le 𝔪 n j y.2⟩, by
              rw [slCongStepHom_ker 𝔪 n j hj]; exact y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        rw [Nat.card_congr e.toEquiv, ha]
      have hquot_card : Nat.card (slCongKer 𝔪 n j ⧸ f.ker) = 2 ^ b := by
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hb]
      have hcard_mul : Nat.card (slCongKer 𝔪 n j) = 2 ^ (a + b) := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
        rw [hlag, hquot_card, hker_card, ← pow_add, add_comm]
      exact IsPGroup.of_card hcard_mul
  have h1 : IsPGroup 2 (slCongKer 𝔪 n 1) := hstep N 1 (le_refl 1) (by omega)
  have hker_eq : (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk 𝔪)).ker =
      slCongKer 𝔪 n 1 := by
    ext A
    rw [mem_slMap_ker_iff, mem_slCongKer_iff, pow_one]
  exact hker_eq.symm ▸ h1

/-- Cardinality power-of-2 form of `congruence_kernel_sl_isPGroup_two`. -/
theorem congruence_kernel_sl_card_eq_two_pow
    {R : Type*} [CommRing R] [Finite R]
    (𝔪 : Ideal R) (h2 : (2 : R) ∈ 𝔪) (N : ℕ) (hN : 𝔪 ^ N = ⊥)
    (n : ℕ) :
    ∃ t : ℕ, Nat.card (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk 𝔪)).ker = 2 ^ t := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.iff_card (p := 2)).mp (congruence_kernel_sl_isPGroup_two 𝔪 h2 N hN n)

/-- Every finite local commutative ring has nilpotent maximal ideal (`∃ N, 𝔪 ^ N = ⊥`). -/
theorem finite_local_ring_maximalIdeal_nilpotent
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] :
    ∃ N : ℕ, (IsLocalRing.maximalIdeal R) ^ N = ⊥ := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have _ : Finite (Ideal R) := Finite.of_injective (fun I : Ideal R => (I : Set R)) SetLike.coe_injective
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => 𝔪 ^ k)
  have hlt : ∃ k : ℕ, 𝔪 ^ k = 𝔪 ^ (k + 1) := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · refine ⟨a, le_antisymm ?_ (Ideal.pow_le_pow_right (Nat.le_succ a))⟩
      rw [hab_eq]
      exact Ideal.pow_le_pow_right h
    · refine ⟨b, le_antisymm ?_ (Ideal.pow_le_pow_right (Nat.le_succ b))⟩
      rw [← hab_eq]
      exact Ideal.pow_le_pow_right h
  obtain ⟨k, hk⟩ := hlt
  refine ⟨k, ?_⟩
  have hfg : (𝔪 ^ k : Submodule R R).FG := by
    let _ : Fintype { x : R // x ∈ 𝔪 ^ k } := Fintype.ofFinite _
    refine ⟨(Finset.univ (α := { x : R // x ∈ 𝔪 ^ k })).image Subtype.val, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro x hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subtype.range_coe_subtype] at hx
      exact hx
    · intro x hx
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
  have hle_smul : (𝔪 ^ k : Submodule R R) ≤ 𝔪 • (𝔪 ^ k : Submodule R R) := by
    rw [smul_eq_mul, ← pow_succ']
    exact hk.le
  have hle_jac : 𝔪 ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔪 (𝔪 ^ k) hfg hle_smul hle_jac

/-- Helper: if `R ⧸ 𝔪 ≃+* ZMod 2`, then `(2 : R) ∈ 𝔪`. -/
private lemma two_mem_maximalIdeal_of_zmod2
    {R : Type*} [CommRing R] [IsLocalRing R]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃+* ZMod 2) :
    (2 : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply e.injective
  have h2_mk : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (2 : R) = 2 := map_ofNat _ 2
  rw [h2_mk, map_zero, map_ofNat]
  decide

/-- Direct corollary for any finite local ring `R` with residue field `R ⧸ 𝔪 ≃+* ZMod 2`:
`ker(SL_n(R) →* SL_n(ZMod 2))` is a finite `2`-group (`∃ t, Nat.card ker = 2 ^ t`). -/
theorem local_ring_zmod2_sl_congruence_kernel_card_eq_two_pow
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃+* ZMod 2)
    (n : ℕ) :
    ∃ t : ℕ,
      Nat.card (Matrix.SpecialLinearGroup.map (n := Fin n)
        (e.toRingHom.comp (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))).ker = 2 ^ t := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have h2 : (2 : R) ∈ 𝔪 := two_mem_maximalIdeal_of_zmod2 e
  obtain ⟨N, hN⟩ := finite_local_ring_maximalIdeal_nilpotent (R := R)
  have hker_eq : (Matrix.SpecialLinearGroup.map (n := Fin n)
      (e.toRingHom.comp (Ideal.Quotient.mk 𝔪))).ker =
      (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk 𝔪)).ker := by
    ext A
    simp only [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one]
    constructor
    · intro h r c
      have hrc := h r c
      by_cases h1 : r = c
      · subst h1
        apply e.injective
        simpa using hrc
      · apply e.injective
        simpa [Matrix.one_apply, h1] using hrc
    · intro h r c
      have hrc := h r c
      by_cases h1 : r = c
      · subst h1; simpa using hrc
      · simpa [Matrix.one_apply, h1] using hrc
  rw [hker_eq]
  exact congruence_kernel_sl_card_eq_two_pow 𝔪 h2 N hN n

/-- **Pro-2 Kernel Killing on Topological `P₀` (Paper Section 2.1, Lines 298–308):**
If `P₀` is a topological group and `h ∈ P₀` vanishes in every continuous (open-kernel) finite
`2`-group quotient of `P₀`, then for ANY finite local ring `R` with residue field
`R ⧸ 𝔪 ≃+* ZMod 2` and ANY open-kernel homomorphism `ρ : P₀ →* SL_n(R)` whose mod-`𝔪`
reduction is trivial (`∀ p, map(SL_n(R) → SL_n(R ⧸ 𝔪)) (ρ p) = 1`), we have `ρ h = 1`.
(No Nikolov–Segal theorem is needed: `ρ.codRestrict K` has the exact same kernel as `ρ`.) -/
theorem hom_into_sl_local_ring_zmod2_kills_pro2_kernel
    {P₀ : Type*} [Group P₀] [TopologicalSpace P₀] (h : P₀)
    (h_dies_pro2 : ∀ (Q : Type) [Group Q] [Finite Q],
      (∃ t : ℕ, Nat.card Q = 2 ^ t) →
      ∀ φ : P₀ →* Q, IsOpen (φ.ker : Set P₀) → φ h = 1)
    {R : Type} [CommRing R] [IsLocalRing R] [Finite R]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃+* ZMod 2)
    (n : ℕ) (ρ : P₀ →* Matrix.SpecialLinearGroup (Fin n) R)
    (hρ_open : IsOpen (ρ.ker : Set P₀))
    (htriv_mod : ∀ p : P₀,
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) (ρ p) = 1) :
    ρ h = 1 := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have h2 : (2 : R) ∈ 𝔪 := two_mem_maximalIdeal_of_zmod2 e
  obtain ⟨N, hN⟩ := finite_local_ring_maximalIdeal_nilpotent (R := R)
  have hpg : IsPGroup 2 (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk 𝔪)).ker :=
    congruence_kernel_sl_isPGroup_two 𝔪 h2 N hN n
  let K : Subgroup (Matrix.SpecialLinearGroup (Fin n) R) :=
    (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk 𝔪)).ker
  let ρK : P₀ →* K := ρ.codRestrict K fun p => htriv_mod p
  have hρK_ker : (ρK.ker : Set P₀) = (ρ.ker : Set P₀) := by
    ext p
    exact ⟨fun hp => congrArg Subtype.val hp, fun hp => Subtype.ext hp⟩
  have hρK_open : IsOpen (ρK.ker : Set P₀) := hρK_ker.symm ▸ hρ_open
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_card : ∃ t : ℕ, Nat.card K = 2 ^ t := (IsPGroup.iff_card (p := 2)).mp hpg
  exact congrArg Subtype.val (h_dies_pro2 K hK_card ρK hρK_open)

/-- **Restricted Factoring Form (Paper Section 2.1, Lines 298–308):**
Given `ι : A₀ →* P₀` into a topological group `P₀` and `h ∈ A₀` whose image `ι h` dies in every
open-kernel finite `2`-group quotient of `P₀`, any open-kernel representation `ρ : P₀ →* SL_n(R)`
(into a finite local ring `R` with residue field `ZMod 2`) with trivial mod-`𝔪` reduction
satisfies `(ρ.comp ι) h = 1`. -/
theorem hom_into_sl_local_ring_zmod2_factoring_kills_pro2_kernel
    {A₀ P₀ : Type*} [Group A₀] [Group P₀] [TopologicalSpace P₀] (ι : A₀ →* P₀) (h : A₀)
    (h_dies_pro2 : ∀ (Q : Type) [Group Q] [Finite Q],
      (∃ t : ℕ, Nat.card Q = 2 ^ t) →
      ∀ φ : P₀ →* Q, IsOpen (φ.ker : Set P₀) → φ (ι h) = 1)
    {R : Type} [CommRing R] [IsLocalRing R] [Finite R]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃+* ZMod 2)
    (n : ℕ) (ρ : P₀ →* Matrix.SpecialLinearGroup (Fin n) R)
    (hρ_open : IsOpen (ρ.ker : Set P₀))
    (htriv_mod : ∀ p : P₀,
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) (ρ p) = 1) :
    (ρ.comp ι) h = 1 :=
  hom_into_sl_local_ring_zmod2_kills_pro2_kernel (ι h) h_dies_pro2 e n ρ hρ_open htriv_mod

end CongruenceKernelPro2

end BridsonSeifertProfinite.Proofs
