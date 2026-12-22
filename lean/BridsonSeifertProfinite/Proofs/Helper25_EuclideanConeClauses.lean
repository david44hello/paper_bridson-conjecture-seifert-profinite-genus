-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Matrix
open Equiv (swap)

/-! ### Helper 25: Cone clauses for Euclidean base orbifolds

For a closed Euclidean 2-orbifold group `B` with orientation-preserving subgroup `P`, the cone
subgroups `⟨a_i⟩` are maximal finite in `P`, they represent every nontrivial maximal finite
subgroup of `P` up to conjugacy in `B`, and distinct ones are not conjugate in `B`.

The proof counts conjugacy classes under the translation lattice `L`: there are exactly
`2 |P / L|` classes of elements of `P` outside `L`, which forces `∑ (1 - 1 / |C|) ≤ 2` over any
family of pairwise nonconjugate maximal finite subgroups `C`. -/

/-! ### Integral `2 × 2` matrices of finite order -/

private lemma sq_eq_of_det_one (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, -zsmul_eq_mul] <;> linarith

private lemma trace_le_two_of_pow_eq_one (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1)
    {n : ℕ} (hn : 0 < n) (hpow : A ^ n = 1) : A.trace ≤ 2 := by
  by_contra hlt
  have hrec : ∀ k : ℕ, (A ^ (k + 2)).trace = A.trace * (A ^ (k + 1)).trace - (A ^ k).trace := by
    intro k
    rw [pow_add, pow_two, sq_eq_of_det_one A hA, mul_sub, mul_one, mul_smul_comm, ← pow_succ,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hgrow : ∀ k : ℕ, 2 ≤ (A ^ k).trace ∧ (A ^ k).trace < (A ^ (k + 1)).trace := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, zero_add, pow_one, Matrix.trace_one, Fintype.card_fin]
      exact ⟨le_refl _, by push_cast; omega⟩
    | succ k ih =>
      refine ⟨by omega, ?_⟩
      rw [hrec k]
      nlinarith [ih.1, ih.2]
  have hbig : ∀ k : ℕ, 0 < k → 2 < (A ^ k).trace := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := hgrow m
    omega
  have h1 := hbig n hn
  rw [hpow, Matrix.trace_one, Fintype.card_fin] at h1
  norm_num at h1

private lemma det_one_sub (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) :
    (1 - A).det = 2 - A.trace := by
  rw [Matrix.det_fin_two] at hA ⊢
  simp [Matrix.trace_fin_two]
  linarith

private lemma card_quotient_range (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hinj : Function.Injective A.mulVecLin) :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective A.mulVecLin hinj)]
  congr 1
  rw [← LinearMap.det_toLin' A]
  rfl

private lemma finite_quotient_range (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hinj : Function.Injective A.mulVecLin) :
    Finite ((Fin 2 → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_quotient_range A hinj, Int.natAbs_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv0 (hinj (by rw [map_zero]; exact hv))

/-! ### A lattice with a conjugation action by integral matrices -/

/-- Coordinates on a normal finite-index lattice `N ≤ G` of rank two: conjugation by `g` is
multiplication by `M g ∈ SL₂(ℤ)`, the quotient `G ⧸ N` is cyclic, and no element outside `N`
commutes with a nontrivial lattice element. -/
structure PlaneLattice (G : Type) [Group G] (N : Subgroup G) [N.Normal] where
  co : N → (Fin 2 → ℤ)
  co_bij : Function.Bijective co
  co_mul : ∀ u v : N, co (u * v) = co u + co v
  M : G →* Matrix (Fin 2) (Fin 2) ℤ
  M_conj : ∀ (g : G) (v : N), co (conjOnNormal N g v) = M g *ᵥ co v
  M_det : ∀ g, (M g).det = 1
  finiteIndex : N.FiniteIndex
  cyclic : IsCyclic (G ⧸ N)
  fixed : ∀ x : G, x ∉ N → ∀ v ∈ N, x * v * x⁻¹ = v → v = 1

namespace PlaneLattice

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] (Λ : PlaneLattice G N)

include Λ

private lemma co_one : Λ.co 1 = 0 := by
  have h := Λ.co_mul 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

private lemma comm (u v : N) : u * v = v * u :=
  Λ.co_bij.1 (by rw [Λ.co_mul, Λ.co_mul, add_comm])

private lemma co_pow (u : N) (k : ℕ) : Λ.co (u ^ k) = k • Λ.co u := by
  induction k with
  | zero => rw [pow_zero, zero_smul, Λ.co_one]
  | succ k ih => rw [pow_succ, Λ.co_mul, ih, succ_nsmul]

private lemma torsionFree {u : G} (hu : u ∈ N) (hfin : IsOfFinOrder u) : u = 1 := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h1 : (⟨u, hu⟩ : N) ^ k = 1 := Subtype.ext hpow
  have h2 := Λ.co_pow ⟨u, hu⟩ k
  rw [h1, Λ.co_one] at h2
  have h3 : Λ.co ⟨u, hu⟩ = 0 := (smul_eq_zero.mp h2.symm).resolve_left hk.ne'
  exact congrArg Subtype.val (Λ.co_bij.1 (h3.trans Λ.co_one.symm))

private lemma finite_quotient : Finite (G ⧸ N) :=
  have := Λ.finiteIndex
  Subgroup.finite_quotient_of_finiteIndex

private lemma M_eq_one {g : G} (hg : g ∈ N) : Λ.M g = 1 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨v, hv⟩ := Λ.co_bij.2 (Pi.single j 1)
  rw [← hv, ← Λ.M_conj, Matrix.one_mulVec]
  congr 1
  refine Subtype.ext ?_
  have h := congrArg Subtype.val (Λ.comm ⟨g, hg⟩ v)
  change g * v.1 * g⁻¹ = v.1
  exact mul_inv_eq_of_eq_mul h

/-- The holonomy representation of the finite quotient. -/
private def Mbar : (G ⧸ N) →* Matrix (Fin 2) (Fin 2) ℤ :=
  QuotientGroup.lift N Λ.M fun _ hg => Λ.M_eq_one hg

private lemma Mbar_mk (g : G) : Λ.Mbar (QuotientGroup.mk g) = Λ.M g := rfl

private lemma one_sub_injective {g : G} (hg : g ∉ N) :
    Function.Injective (1 - Λ.M g).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨u, rfl⟩ := Λ.co_bij.2 v
  have h1 : Λ.co u - Λ.M g *ᵥ Λ.co u = 0 := by
    rw [← hv, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [← Λ.M_conj, sub_eq_zero] at h1
  have h2 := Λ.fixed g hg u.1 u.2 (congrArg Subtype.val (Λ.co_bij.1 h1)).symm
  rw [show u = 1 from Subtype.ext h2, Λ.co_one]

/-- The number of lattice classes in the coset of `f`. -/
private lemma card_classes {f : G ⧸ N} (hf : f ≠ 1) :
    (Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin) : ℤ) =
      2 - (Λ.Mbar f).trace := by
  have := Λ.finite_quotient
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective f
  have hg : g ∉ N := fun h => hf ((QuotientGroup.eq_one_iff g).mpr h)
  rw [Λ.Mbar_mk, card_quotient_range _ (Λ.one_sub_injective hg), det_one_sub _ (Λ.M_det g)]
  refine Int.natAbs_of_nonneg (sub_nonneg.mpr ?_)
  refine trace_le_two_of_pow_eq_one _ (Λ.M_det g) (Nat.card_pos (α := G ⧸ N)) ?_
  rw [← Λ.Mbar_mk, ← map_pow, pow_card_eq_one', map_one]

private lemma sum_trace [Fintype (G ⧸ N)] {f₀ : G ⧸ N} (hf₀ : f₀ ≠ 1) :
    ∑ f : G ⧸ N, (Λ.Mbar f).trace = 0 := by
  have hS : Λ.Mbar f₀ * ∑ f : G ⧸ N, Λ.Mbar f = ∑ f : G ⧸ N, Λ.Mbar f := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft f₀) _ _ fun f => (map_mul Λ.Mbar f₀ f).symm
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective f₀
  have hg : g ∉ N := fun h => hf₀ ((QuotientGroup.eq_one_iff g).mpr h)
  have hS0 : ∑ f : G ⧸ N, Λ.Mbar f = 0 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    apply Λ.one_sub_injective hg
    rw [Matrix.zero_mulVec, map_zero, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, sub_mul,
      one_mul, ← Λ.Mbar_mk, hS, sub_self, Matrix.zero_mulVec]
  rw [← Matrix.trace_sum, hS0, Matrix.trace_zero]

/-- There are `2 |G ⧸ N|` lattice classes of elements outside the lattice. -/
private lemma sum_card_classes [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
    {f₀ : G ⧸ N} (hf₀ : f₀ ≠ 1) :
    ∑ f ∈ Finset.univ.erase (1 : G ⧸ N),
      (Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin) : ℚ) =
        2 * Fintype.card (G ⧸ N) := by
  have h1 : ∑ f ∈ Finset.univ.erase (1 : G ⧸ N),
      (Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin) : ℤ) =
        ∑ f ∈ Finset.univ.erase (1 : G ⧸ N), (2 - (Λ.Mbar f).trace) :=
    Finset.sum_congr rfl fun f hf => Λ.card_classes (Finset.ne_of_mem_erase hf)
  have h2 := Finset.add_sum_erase Finset.univ (fun f => 2 - (Λ.Mbar f).trace)
    (Finset.mem_univ (1 : G ⧸ N))
  have h3 : ∑ f : G ⧸ N, (2 - (Λ.Mbar f).trace) = 2 * Fintype.card (G ⧸ N) := by
    rw [Finset.sum_sub_distrib, Λ.sum_trace hf₀, sub_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_comm]
  simp only [map_one, Matrix.trace_one, Fintype.card_fin] at h2
  rw [h3] at h2
  have h4 : ∑ f ∈ Finset.univ.erase (1 : G ⧸ N),
      (Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin) : ℤ) =
        2 * Fintype.card (G ⧸ N) := by
    rw [h1, ← h2]
    norm_num
  exact_mod_cast h4

open Classical in
/-- Lattice coordinates of the difference between `x` and the chosen representative of `f`. -/
private noncomputable def offset (f : G ⧸ N) (x : G) : Fin 2 → ℤ :=
  if h : x * f.out⁻¹ ∈ N then Λ.co ⟨x * f.out⁻¹, h⟩ else 0

omit Λ in
private lemma mul_out_inv_mem {f : G ⧸ N} {x : G} (hx : (QuotientGroup.mk x : G ⧸ N) = f) :
    x * f.out⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.out_eq', hx, mul_inv_cancel]

/-- Two elements of one coset with the same class of offsets are conjugate under the lattice. -/
private lemma exists_conj_of_offset {f : G ⧸ N} {x y : G}
    (hx : (QuotientGroup.mk x : G ⧸ N) = f) (hy : (QuotientGroup.mk y : G ⧸ N) = f)
    (h : (Submodule.Quotient.mk (Λ.offset f x) :
        (Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin) =
      Submodule.Quotient.mk (Λ.offset f y)) :
    ∃ v ∈ N, v * x * v⁻¹ = y := by
  have hxN := mul_out_inv_mem hx
  have hyN := mul_out_inv_mem hy
  rw [Submodule.Quotient.eq, offset, offset, dite_eq_left hxN, dite_eq_left hyN] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨v, hv⟩ := Λ.co_bij.2 t
  set s : G := f.out with hs
  have hM : Λ.Mbar f = Λ.M s := by rw [← Λ.Mbar_mk, hs, QuotientGroup.out_eq']
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hM, ← hv, ← Λ.M_conj] at ht
  have h1 : v * (⟨y * s⁻¹, hyN⟩ : N) = conjOnNormal N s v * ⟨x * s⁻¹, hxN⟩ := by
    apply Λ.co_bij.1
    rw [Λ.co_mul, Λ.co_mul, ← sub_eq_zero]
    rw [← sub_eq_zero] at ht
    rw [← ht]
    abel
  have h2 : (conjOnNormal N s v) * ⟨x * s⁻¹, hxN⟩ = ⟨x * s⁻¹, hxN⟩ * conjOnNormal N s v :=
    Λ.comm _ _
  have h3 : v.1 * (y * s⁻¹) = x * s⁻¹ * (s * v.1 * s⁻¹) := congrArg Subtype.val (h1.trans h2)
  refine ⟨v.1⁻¹, N.inv_mem v.2, ?_⟩
  have h4 : v.1 * y = x * v.1 := by
    have h5 := congrArg (· * s) h3
    simpa [mul_assoc] using h5
  rw [inv_inv, mul_assoc, ← h4, inv_mul_cancel_left]

/-! ### Centralizers of elements outside the lattice -/

private lemma eq_one_of_mem_centralizer {x v : G} (hx : x ∉ N) (hv : v ∈ N)
    (hc : v ∈ Subgroup.centralizer {x}) : v = 1 := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hc
  exact Λ.fixed x hx v hv (mul_inv_eq_of_eq_mul hc.symm)

private lemma eq_of_mk_eq {x y z : G} (hx : x ∉ N) (hy : y ∈ Subgroup.centralizer {x})
    (hz : z ∈ Subgroup.centralizer {x})
    (h : (QuotientGroup.mk y : G ⧸ N) = QuotientGroup.mk z) : y = z :=
  inv_mul_eq_one.mp (Λ.eq_one_of_mem_centralizer hx (QuotientGroup.eq.mp h)
    (mul_mem (inv_mem hy) hz))

private lemma finite_centralizer {x : G} (hx : x ∉ N) :
    Finite (Subgroup.centralizer {x} : Subgroup G) :=
  have := Λ.finite_quotient
  Finite.of_injective (fun y : (Subgroup.centralizer {x} : Subgroup G) =>
    (QuotientGroup.mk y.1 : G ⧸ N)) fun y z h => Subtype.ext (Λ.eq_of_mk_eq hx y.2 z.2 h)

private lemma isCyclic_centralizer {x : G} (hx : x ∉ N) :
    IsCyclic (Subgroup.centralizer {x} : Subgroup G) :=
  have := Λ.cyclic
  isCyclic_of_injective
    ((QuotientGroup.mk' N).comp (Subgroup.centralizer {x} : Subgroup G).subtype)
    fun y z h => Subtype.ext (Λ.eq_of_mk_eq hx y.2 z.2 h)

private lemma quotient_comm (a b : G ⧸ N) : a * b = b * a :=
  have := Λ.cyclic
  IsCyclic.commGroup.mul_comm a b

private lemma centralizer_comm {x y z : G} (hx : x ∉ N) (hy : y ∈ Subgroup.centralizer {x})
    (hz : z ∈ Subgroup.centralizer {x}) : y * z = z * y :=
  Λ.eq_of_mk_eq hx (mul_mem hy hz) (mul_mem hz hy)
    (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, Λ.quotient_comm])

private lemma centralizer_eq {x y : G} (hx : x ∉ N) (hy : y ∈ Subgroup.centralizer {x})
    (hy1 : y ≠ 1) :
    (Subgroup.centralizer {y} : Subgroup G) = Subgroup.centralizer {x} := by
  have hyN : y ∉ N := fun h => hy1 (Λ.eq_one_of_mem_centralizer hx h hy)
  have hxy : x ∈ Subgroup.centralizer {y} := by
    rw [Subgroup.mem_centralizer_singleton_iff] at hy ⊢
    exact hy.symm
  refine le_antisymm (fun z hz => ?_) fun z hz => ?_
  · exact Subgroup.mem_centralizer_singleton_iff.mpr (Λ.centralizer_comm hyN hz hxy)
  · exact Subgroup.mem_centralizer_singleton_iff.mpr (Λ.centralizer_comm hx hz hy)

omit [N.Normal] Λ in
private lemma centralizer_map_conj (g y : G) :
    (Subgroup.centralizer {y} : Subgroup G).map (MulAut.conj g).toMonoidHom =
      Subgroup.centralizer {g * y * g⁻¹} := by
  ext z
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' := Subgroup.mem_centralizer_singleton_iff.mp hw
    change g * w * g⁻¹ * (g * y * g⁻¹) = g * y * g⁻¹ * (g * w * g⁻¹)
    calc g * w * g⁻¹ * (g * y * g⁻¹) = g * (w * y) * g⁻¹ := by group
      _ = g * y * g⁻¹ * (g * w * g⁻¹) := by rw [hw']; group
  · intro hz
    refine ⟨g⁻¹ * z * g, Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
    · calc g⁻¹ * z * g * y = g⁻¹ * (z * (g * y * g⁻¹)) * g := by group
        _ = y * (g⁻¹ * z * g) := by rw [hz]; group
    · change g * (g⁻¹ * z * g) * g⁻¹ = z
      group

/-- A conjugation taking a nontrivial element of one centralizer into another one takes the
whole centralizer onto the other one. -/
private lemma map_centralizer_of_conj {x x' g c c' : G} (hx : x ∉ N) (hx' : x' ∉ N)
    (hc : c ∈ Subgroup.centralizer {x}) (hc' : c' ∈ Subgroup.centralizer {x'}) (hc1 : c' ≠ 1)
    (h : g * c' * g⁻¹ = c) :
    (Subgroup.centralizer {x'} : Subgroup G).map (MulAut.conj g).toMonoidHom =
      Subgroup.centralizer {x} := by
  have hc0 : c ≠ 1 := by
    rintro rfl
    exact hc1 (conj_eq_one_iff.mp h)
  rw [← Λ.centralizer_eq hx' hc' hc1, centralizer_map_conj, h, Λ.centralizer_eq hx hc hc0]

/-- A conjugation taking a nontrivial element of a centralizer into the same centralizer is
conjugation by an element of that centralizer, and fixes the element. -/
private lemma eq_and_mem_of_conj {x g c c' : G} (hx : x ∉ N)
    (hc : c ∈ Subgroup.centralizer {x}) (hc' : c' ∈ Subgroup.centralizer {x}) (hc1 : c' ≠ 1)
    (h : g * c' * g⁻¹ = c) : c' = c ∧ g ∈ Subgroup.centralizer {x} := by
  have h1 : c' = c := by
    refine Λ.eq_of_mk_eq hx hc' hc ?_
    rw [← h, QuotientGroup.mk_mul, QuotientGroup.mk_mul, Λ.quotient_comm (QuotientGroup.mk g),
      mul_assoc, ← QuotientGroup.mk_mul, mul_inv_cancel, QuotientGroup.mk_one, mul_one]
  refine ⟨h1, ?_⟩
  rw [← Λ.centralizer_eq hx hc' hc1, Subgroup.mem_centralizer_singleton_iff]
  rw [← h1] at h
  exact mul_inv_eq_iff_eq_mul.mp h

private lemma notMem_of_isOfFinOrder {x : G} (hx : IsOfFinOrder x) (hx1 : x ≠ 1) : x ∉ N :=
  fun h => hx1 (Λ.torsionFree h hx)

private lemma finite_le_centralizer {D : Subgroup G} (hD : Finite D) {x : G} (hxD : x ∈ D) :
    D ≤ Subgroup.centralizer {x} := by
  intro y hy
  rw [Subgroup.mem_centralizer_singleton_iff, ← inv_mul_eq_one]
  have hmem : (y * x)⁻¹ * (x * y) ∈ D :=
    mul_mem (inv_mem (mul_mem hy hxD)) (mul_mem hxD hy)
  have hN : (y * x)⁻¹ * (x * y) ∈ N := by
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul, Λ.quotient_comm]
  exact Λ.torsionFree hN (D.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨_, hmem⟩ : D)))

private lemma maximal_centralizer {x : G} (hx : x ∉ N) :
    Maximal (fun D : Subgroup G => Finite D) (Subgroup.centralizer {x}) := by
  refine ⟨Λ.finite_centralizer hx, fun D hD hle => Λ.finite_le_centralizer hD (hle ?_)⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr rfl

private lemma exists_eq_centralizer {C : Subgroup G} (hC1 : C ≠ ⊥)
    (hC : Maximal (fun D : Subgroup G => Finite D) C) :
    ∃ x : G, x ∉ N ∧ C = Subgroup.centralizer {x} := by
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hC1
  have hx1 : x.1 ≠ 1 := fun h => hx (Subtype.ext h)
  have hfin : Finite C := hC.prop
  have hxN : x.1 ∉ N := Λ.notMem_of_isOfFinOrder
    (C.subtype.isOfFinOrder (isOfFinOrder_of_finite x)) hx1
  have hle := Λ.finite_le_centralizer hfin x.2
  exact ⟨x.1, hxN, le_antisymm hle (hC.le_of_ge (Λ.finite_centralizer hxN) hle)⟩

private lemma finite_nontrivial {x : G} (hx : x ∉ N) :
    Finite {c : G // c ∈ Subgroup.centralizer {x} ∧ c ≠ 1} :=
  have := Λ.finite_centralizer hx
  Finite.of_injective (fun c => (⟨c.1, c.2.1⟩ : (Subgroup.centralizer {x} : Subgroup G)))
    fun c d h => Subtype.ext (by simpa using h)

/-! ### The count of nonconjugate centralizers -/

section Count

variable {ι : Type} [Fintype ι] (x : ι → G)

/-- Index set for the conjugates `s c s⁻¹` of nontrivial `c` in the centralizer of `x i`, with
`s` running through representatives of `G ⧸ N`. -/
private abbrev ConjIndex (N : Subgroup G) (x : ι → G) : Type :=
  Σ i : ι, (G ⧸ N) × {c : G // c ∈ Subgroup.centralizer {x i} ∧ c ≠ 1}

omit [N.Normal] Λ [Fintype ι] in
private noncomputable def conjElt (a : ConjIndex N x) : G :=
  a.2.1.out * a.2.2.1 * a.2.1.out⁻¹

omit [N.Normal] Λ [Fintype ι] in
private noncomputable def conjWeight (a : ConjIndex N x) : ℚ :=
  1 / (Nat.card (Subgroup.centralizer {x a.1} : Subgroup G) : ℚ)

variable (hx : ∀ i, x i ∉ N)
  (hdisj : ∀ i j, i ≠ j → ∀ g : G,
    (Subgroup.centralizer {x j} : Subgroup G).map (MulAut.conj g).toMonoidHom ≠
      Subgroup.centralizer {x i})

include hx

omit [Fintype ι] in
include hdisj in
private lemma sum_weight_le_one (Z : Finset (ConjIndex N x))
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, ∃ v ∈ N, v * conjElt x a * v⁻¹ = conjElt x b) :
    ∑ a ∈ Z, conjWeight x a ≤ 1 := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨⟨i, p, c, hc, hc1⟩, hmem⟩
  · simp
  have := Λ.finite_centralizer (hx i)
  have := Fintype.ofFinite (Subgroup.centralizer {x i} : Subgroup G)
  let back : (Subgroup.centralizer {x i} : Subgroup G) → ConjIndex N x := fun q =>
    ⟨i, p * QuotientGroup.mk q.1, c, hc, hc1⟩
  have hsub : Z ⊆ Finset.univ.image back := by
    rintro ⟨j, p', c', hc', hc1'⟩ hb
    obtain ⟨v, hv, hveq⟩ := hZ _ hb _ hmem
    simp only [conjElt] at hveq
    have hg : (p.out⁻¹ * v * p'.out) * c' * (p.out⁻¹ * v * p'.out)⁻¹ = c := by
      calc (p.out⁻¹ * v * p'.out) * c' * (p.out⁻¹ * v * p'.out)⁻¹
          = p.out⁻¹ * (v * (p'.out * c' * p'.out⁻¹) * v⁻¹) * p.out := by group
        _ = c := by rw [hveq]; group
    have hij : i = j := by
      by_contra hne
      exact hdisj i j hne _ (Λ.map_centralizer_of_conj (hx i) (hx j) hc hc' hc1' hg)
    subst hij
    obtain ⟨rfl, hmemg⟩ := Λ.eq_and_mem_of_conj (hx i) hc hc' hc1' hg
    refine Finset.mem_image.mpr ⟨⟨_, hmemg⟩, Finset.mem_univ _, ?_⟩
    have hp : p * QuotientGroup.mk (p.out⁻¹ * v * p'.out) = p' := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.out_eq', QuotientGroup.out_eq', (QuotientGroup.eq_one_iff v).mpr hv,
        mul_one, mul_inv_cancel_left]
    simp only [back, hp]
  have hcard : Z.card ≤ Nat.card (Subgroup.centralizer {x i} : Subgroup G) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hw : ∀ a ∈ Z, conjWeight x a =
      1 / (Nat.card (Subgroup.centralizer {x i} : Subgroup G) : ℚ) := by
    intro a ha
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (hsub ha)
    rfl
  have hpos : (0 : ℚ) < Nat.card (Subgroup.centralizer {x i} : Subgroup G) := by
    exact_mod_cast Nat.card_pos
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hpos]
  exact_mod_cast hcard

private lemma sum_all_weights [Fintype (G ⧸ N)]
    [∀ i, Fintype {c : G // c ∈ Subgroup.centralizer {x i} ∧ c ≠ 1}] :
    ∑ a : ConjIndex N x, conjWeight x a = Fintype.card (G ⧸ N) *
      ∑ i, (1 - 1 / (Nat.card (Subgroup.centralizer {x i} : Subgroup G) : ℚ)) := by
  rw [Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Λ.finite_centralizer (hx i)
  have hcard : Nat.card {c : G // c ∈ Subgroup.centralizer {x i} ∧ c ≠ 1} + 1 =
      Nat.card (Subgroup.centralizer {x i} : Subgroup G) :=
    Set.ncard_sdiff_singleton_add_one (Subgroup.one_mem (Subgroup.centralizer {x i}))
      (Set.toFinite _)
  have hpos : (Nat.card (Subgroup.centralizer {x i} : Subgroup G) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hcard' : (Fintype.card {c : G // c ∈ Subgroup.centralizer {x i} ∧ c ≠ 1} : ℚ) =
      Nat.card (Subgroup.centralizer {x i} : Subgroup G) - 1 := by
    rw [← hcard, Nat.card_eq_fintype_card]
    push_cast
    ring
  simp only [conjWeight]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, hcard']
  field_simp

include hdisj in
/-- **Count:** over pairwise nonconjugate centralizers, `∑ (1 - 1 / |C|) ≤ 2`. -/
private lemma sum_one_sub_inv_card_le :
    ∑ i, (1 - 1 / (Nat.card (Subgroup.centralizer {x i} : Subgroup G) : ℚ)) ≤ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have := Λ.finite_quotient
  have := Fintype.ofFinite (G ⧸ N)
  have hf₀ : (QuotientGroup.mk (x i₀) : G ⧸ N) ≠ 1 := fun h =>
    hx i₀ ((QuotientGroup.eq_one_iff _).mp h)
  have hfin := fun i => Λ.finite_nontrivial (hx i)
  have := fun i => Fintype.ofFinite {c : G // c ∈ Subgroup.centralizer {x i} ∧ c ≠ 1}
  have hne : ∀ a : ConjIndex N x, (QuotientGroup.mk (conjElt x a) : G ⧸ N) ≠ 1 := by
    rintro ⟨i, p, c, hc, hc1⟩ h
    rw [QuotientGroup.eq_one_iff] at h
    have h1 := ‹N.Normal›.conj_mem _ h p.out⁻¹
    have h2 : p.out⁻¹ * conjElt x ⟨i, p, c, hc, hc1⟩ * p.out⁻¹⁻¹ = c := by
      simp only [conjElt]
      group
    rw [h2] at h1
    exact hc1 (Λ.eq_one_of_mem_centralizer (hx i) h1 hc)
  have hfibre : ∀ f : G ⧸ N, f ≠ 1 →
      ∑ a : ConjIndex N x with (QuotientGroup.mk (conjElt x a) : G ⧸ N) = f, conjWeight x a ≤
        Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin) := by
    intro f hf
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective f
    have hgN : g ∉ N := fun h => hf (hg ▸ (QuotientGroup.eq_one_iff g).mpr h)
    have hfinT : Finite ((Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin) :=
      finite_quotient_range _ (by rw [← hg, Λ.Mbar_mk]; exact Λ.one_sub_injective hgN)
    have := Fintype.ofFinite ((Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin)
    rw [← Finset.sum_fiberwise (g := fun a : ConjIndex N x =>
      (Submodule.Quotient.mk (Λ.offset f (conjElt x a)) :
        (Fin 2 → ℤ) ⧸ LinearMap.range (1 - Λ.Mbar f).mulVecLin))]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans ?_
    · refine Λ.sum_weight_le_one x hx hdisj _ fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Λ.exists_conj_of_offset ha.1 hb.1 (ha.2.trans hb.2.symm)
    · rw [Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  have htotal : ∑ a : ConjIndex N x, conjWeight x a ≤ 2 * Fintype.card (G ⧸ N) := by
    rw [← Λ.sum_card_classes hf₀, ← Finset.sum_fiberwise (g := fun a : ConjIndex N x =>
      (QuotientGroup.mk (conjElt x a) : G ⧸ N)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G ⧸ N))]
    rw [Finset.filter_false_of_mem fun a _ => hne a, Finset.sum_empty, zero_add]
    exact Finset.sum_le_sum fun f hf => hfibre f (Finset.ne_of_mem_erase hf)
  rw [Λ.sum_all_weights x hx, mul_comm] at htotal
  have hpos : (0 : ℚ) < Fintype.card (G ⧸ N) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_right htotal hpos

end Count

/-- **Finite subgroups from a full family:** if the elements `x i` have finite orders `q i > 1`
with `∑ (1 - 1 / q i) = 2` and no conjugates of `x i` and `x j` (`i ≠ j`) lie in one finite
cyclic subgroup, then the `⟨x i⟩` are maximal finite and represent all nontrivial maximal finite
subgroups up to conjugacy. -/
private theorem clauses_of_family {ι : Type} [Fintype ι] (x : ι → G) (q : ι → ℕ)
    (hq : ∀ i, 1 < q i) (hord : ∀ i, orderOf (x i) = q i)
    (hsum : ∑ i, (1 - 1 / (q i : ℚ)) = 2)
    (hsep : ∀ i j, i ≠ j → ∀ g c : G, IsOfFinOrder c → x i ∈ Subgroup.zpowers c →
      g * x j * g⁻¹ ∈ Subgroup.zpowers c → False) :
    (∀ i, Maximal (fun D : Subgroup G => Finite D) (Subgroup.zpowers (x i))) ∧
    ∀ C : Subgroup G, C ≠ ⊥ → Maximal (fun D : Subgroup G => Finite D) C →
      ∃ (i : ι) (g : G), C.map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (x i) := by
  have hself : ∀ y : G, y ∈ Subgroup.centralizer {y} := fun y =>
    Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hfo : ∀ i, IsOfFinOrder (x i) := fun i =>
    orderOf_pos_iff.mp (by rw [hord i]; exact (Nat.zero_lt_one.trans (hq i)))
  have hxN : ∀ i, x i ∉ N := fun i => Λ.notMem_of_isOfFinOrder (hfo i) fun h => by
    have h1 := hord i
    rw [h, orderOf_one] at h1
    exact (hq i).ne h1
  have hdisj : ∀ i j, i ≠ j → ∀ g : G,
      (Subgroup.centralizer {x j} : Subgroup G).map (MulAut.conj g).toMonoidHom ≠
        Subgroup.centralizer {x i} := by
    intro i j hij g h
    have := Λ.isCyclic_centralizer (hxN i)
    have := Λ.finite_centralizer (hxN i)
    obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := (Subgroup.centralizer {x i} : Subgroup G))
    have hmem : ∀ y ∈ Subgroup.centralizer {x i}, y ∈ Subgroup.zpowers c.1 := by
      intro y hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hc ⟨y, hy⟩)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    refine hsep i j hij g c.1 ((Subgroup.subtype _).isOfFinOrder (isOfFinOrder_of_finite c))
      (hmem _ (hself _)) (hmem _ ?_)
    rw [← h]
    exact ⟨x j, hself _, rfl⟩
  have hcard_le : ∀ i, q i ≤ Nat.card (Subgroup.centralizer {x i} : Subgroup G) := by
    intro i
    have := Λ.finite_centralizer (hxN i)
    rw [← hord i, ← Nat.card_zpowers]
    exact Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr (hself _))
  have hterm : ∀ i, (1 - 1 / (q i : ℚ)) ≤
      1 - 1 / (Nat.card (Subgroup.centralizer {x i} : Subgroup G) : ℚ) := by
    intro i
    have h1 : (0 : ℚ) < q i := by exact_mod_cast Nat.zero_lt_one.trans (hq i)
    have h2 : (q i : ℚ) ≤ Nat.card (Subgroup.centralizer {x i} : Subgroup G) := by
      exact_mod_cast hcard_le i
    exact sub_le_sub_left (one_div_le_one_div_of_le h1 h2) 1
  have hC : ∀ i, Subgroup.zpowers (x i) = Subgroup.centralizer {x i} := by
    intro i
    have := Λ.finite_centralizer (hxN i)
    have h1 := (Finset.sum_eq_sum_iff_of_le fun i _ => hterm i).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => hterm i)
        ((Λ.sum_one_sub_inv_card_le x hxN hdisj).trans_eq hsum.symm)) i (Finset.mem_univ i)
    have h2 : (q i : ℚ) = Nat.card (Subgroup.centralizer {x i} : Subgroup G) := by
      have h3 := sub_right_injective h1
      rwa [one_div, one_div, inv_inj] at h3
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hself _)) ?_
    rw [Nat.card_zpowers, hord i]
    exact_mod_cast h2.ge
  refine ⟨fun i => hC i ▸ Λ.maximal_centralizer (hxN i), fun C hC1 hCmax => ?_⟩
  obtain ⟨y, hyN, rfl⟩ := Λ.exists_eq_centralizer hC1 hCmax
  by_contra hno
  push Not at hno
  let x' : Option ι → G := fun o => o.elim y x
  have hx' : ∀ o, x' o ∉ N := by
    rintro (_ | i)
    · exact hyN
    · exact hxN i
  have hdisj' : ∀ o o', o ≠ o' → ∀ g : G,
      (Subgroup.centralizer {x' o'} : Subgroup G).map (MulAut.conj g).toMonoidHom ≠
        Subgroup.centralizer {x' o} := by
    rintro (_ | i) (_ | j) hne g h
    · exact hne rfl
    · refine hno j g⁻¹ ?_
      change (Subgroup.centralizer {x j} : Subgroup G).map _ = Subgroup.centralizer {y} at h
      rw [← h, hC j, Subgroup.map_map]
      convert Subgroup.map_id _
      ext z
      change g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ = z
      group
    · exact hno i g (h.trans (hC i).symm)
    · exact hdisj i j (fun h => hne (congrArg some h)) g h
  have h1 := Λ.sum_one_sub_inv_card_le x' hx' hdisj'
  rw [Fintype.sum_option] at h1
  have h2 : (2 : ℚ) ≤ ∑ i, (1 - 1 / (Nat.card (Subgroup.centralizer {x i} : Subgroup G) : ℚ)) :=
    hsum.symm.le.trans (Finset.sum_le_sum fun i _ => hterm i)
  have := Λ.finite_centralizer hyN
  have h3 : 1 < Nat.card (Subgroup.centralizer {y} : Subgroup G) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    refine ⟨⟨⟨y, hself y⟩, 1, fun h => hyN ?_⟩⟩
    rw [show y = 1 from congrArg Subtype.val h]
    exact N.one_mem
  have h4 : 1 / (Nat.card (Subgroup.centralizer {y} : Subgroup G) : ℚ) < 1 := by
    rw [div_lt_one (by exact_mod_cast Nat.zero_lt_one.trans h3)]
    exact_mod_cast h3
  change (1 - 1 / (Nat.card (Subgroup.centralizer {y} : Subgroup G) : ℚ)) +
    ∑ i, (1 - 1 / (Nat.card (Subgroup.centralizer {x i} : Subgroup G) : ℚ)) ≤ 2 at h1
  linarith

/-- A central element of infinite order leaves no room for finite subgroups. -/
private lemma eq_bot_of_central {z : G} (hz : ∀ g : G, z * g = g * z) (hinf : ¬IsOfFinOrder z)
    (C : Subgroup G) (hC : Finite C) : C = ⊥ := by
  by_contra hne
  obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have haN : a.1 ∉ N := Λ.notMem_of_isOfFinOrder
    (C.subtype.isOfFinOrder (isOfFinOrder_of_finite a)) fun h => ha (Subtype.ext h)
  have := Λ.finite_centralizer haN
  exact hinf ((Subgroup.subtype _).isOfFinOrder (isOfFinOrder_of_finite
    (⟨z, Subgroup.mem_centralizer_singleton_iff.mpr (hz a.1)⟩ :
      (Subgroup.centralizer {a.1} : Subgroup G))))

end PlaneLattice

/-! ### Euclidean orbifold groups carry a plane lattice -/

/-- A homomorphism from `ℤ^d` to `ℤ` is determined by the images of the basis. -/
private lemma toAdd_eq_sum {d : ℕ} (φ : (Fin d → Multiplicative ℤ) →* Multiplicative ℤ)
    (v : Fin d → Multiplicative ℤ) :
    (φ v).toAdd = ∑ j, (φ (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)))).toAdd *
      (v j).toAdd := by
  have hv : (∏ j, (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ) ^
      (v j).toAdd) = v := by
    funext i
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · rw [Pi.pow_apply, Pi.mulSingle_eq_same, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    · intro j _ hj
      rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hj.symm, one_zpow]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h1 := congrArg (fun w => (φ w).toAdd) hv
  simp only [map_prod, toAdd_prod, map_zpow, toAdd_zpow] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]

/-- Integral coordinates on a lattice. -/
private def latticeCo {A : Type} [Group A] (e : A ≃* (Fin 2 → Multiplicative ℤ)) (u : A) :
    Fin 2 → ℤ := fun i => (e u i).toAdd

private lemma latticeCo_aut {A : Type} [Group A] (e : A ≃* (Fin 2 → Multiplicative ℤ))
    (α : A ≃* A) (u : A) :
    latticeCo e (α u) = mulAutZPowMatrix ((e.symm.trans α).trans e) *ᵥ latticeCo e u := by
  funext i
  have h1 := toAdd_eq_sum ((Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℤ) i).comp
    ((e.symm.trans α).trans e).toMonoidHom) (e u)
  have h2 : ((Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℤ) i).comp
      ((e.symm.trans α).trans e).toMonoidHom) (e u) = e (α u) i := by
    change e (α (e.symm (e u))) i = _
    rw [e.symm_apply_apply]
  rw [h2] at h1
  exact h1

private lemma latticeCo_bijective {A : Type} [Group A] (e : A ≃* (Fin 2 → Multiplicative ℤ)) :
    Function.Bijective (latticeCo e) := by
  refine ⟨fun u v h => e.injective (funext fun i => congrFun h i), fun w => ?_⟩
  refine ⟨e.symm fun i => Multiplicative.ofAdd (w i), funext fun i => ?_⟩
  rw [latticeCo, e.apply_symm_apply, toAdd_ofAdd]

private lemma latticeCo_mul {A : Type} [Group A] (e : A ≃* (Fin 2 → Multiplicative ℤ)) (u v : A) :
    latticeCo e (u * v) = latticeCo e u + latticeCo e v := by
  funext i
  simp only [latticeCo, map_mul, Pi.mul_apply, toAdd_mul, Pi.add_apply]

/-- The conjugation matrices of a normal lattice, as a homomorphism. -/
private noncomputable def conjMatrixHom {B : Type} [Group B] (L : Subgroup B) [L.Normal]
    (e : L ≃* (Fin 2 → Multiplicative ℤ)) : B →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun g := mulAutZPowMatrix ((e.symm.trans (conjOnNormal L g)).trans e)
  map_one' := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    obtain ⟨u, hu⟩ := (latticeCo_bijective e).2 (Pi.single j 1)
    rw [← hu, ← latticeCo_aut, Matrix.one_mulVec]
    congr 1
    exact Subtype.ext (by simp [conjOnNormal])
  map_mul' g h := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    obtain ⟨u, hu⟩ := (latticeCo_bijective e).2 (Pi.single j 1)
    rw [← hu, ← latticeCo_aut, ← Matrix.mulVec_mulVec, ← latticeCo_aut, ← latticeCo_aut]
    congr 1
    exact Subtype.ext (by simp [conjOnNormal, mul_assoc])

/-- The Euclidean input provides a plane lattice in the orientation-preserving subgroup. -/
private lemma exists_planeLattice (hEuc : EuclideanLatticeInput) (base : BaseSurface)
    (orders : List ℕ) (hp : ∀ p ∈ orders, 1 < p) (h0 : orbChi base orders = 0) :
    ∃ (N : Subgroup (orbifoldOrientationChar base orders).ker) (_ : N.Normal),
      Nonempty (PlaneLattice (orbifoldOrientationChar base orders).ker N) := by
  obtain ⟨L, hLn, hLf, e, hLP, -, hdet, hcyc, hfix⟩ := hEuc base orders hp h0
  let P := (orbifoldOrientationChar base orders).ker
  let e' : L.subgroupOf P ≃* L := Subgroup.subgroupOfEquivOfLe hLP
  refine ⟨L.subgroupOf P, inferInstance, ⟨{
    co := fun v => latticeCo e (e' v)
    co_bij := (latticeCo_bijective e).comp e'.bijective
    co_mul := fun u v => by rw [map_mul, latticeCo_mul]
    M := (conjMatrixHom L e).comp P.subtype
    M_conj := fun g v => (latticeCo_aut e (conjOnNormal L g.1) (e' v)).symm ▸ rfl
    M_det := fun g => (hdet g.1).trans (by rw [MonoidHom.mem_ker.mp g.2, Units.val_one])
    finiteIndex := inferInstance
    cyclic := hcyc
    fixed := fun x hx v hv h => Subtype.ext (hfix x hx v.1 hv (congrArg Subtype.val h)) }⟩⟩

/-! ### Homomorphisms out of orbifold groups -/

private lemma exists_orbifold_hom {base : BaseSurface} {orders : List ℕ} {Q : Type} [Group Q]
    (f : OrbifoldGen base orders.length → Q) (h1 : ∀ i, f (.a i) ^ orders.get i = 1)
    (h2 : (List.ofFn fun i => f (.a i)).prod *
      ((List.ofFn fun j => f (.surfU j) * f (.surfV j) * (f (.surfU j))⁻¹ *
          (f (.surfV j))⁻¹).prod * (List.ofFn fun j => f (.crosscap j) ^ 2).prod) = 1) :
    ∃ φ : OrbifoldGroup base orders →* Q, ∀ y, φ (PresentedGroup.of y) = f y := by
  have hrel : ∀ r ∈ { r | OrbifoldRel base orders r }, FreeGroup.lift f r = 1 := by
    rintro r hr
    cases hr with
    | conePow i => rw [map_pow, FreeGroup.lift_apply_of, h1]
    | surfRel =>
      rw [← h2]
      simp only [map_mul, orbifoldSurfaceWord, map_list_prod, List.map_ofFn, Function.comp_def,
        map_inv, map_pow, FreeGroup.lift_apply_of]
  exact ⟨PresentedGroup.toGroup hrel, fun y => PresentedGroup.toGroup.of hrel⟩

private lemma exists_sphere_hom {orders : List ℕ} {Q : Type} [Group Q]
    (v : Fin orders.length → Q) (h1 : ∀ i, v i ^ orders.get i = 1)
    (h2 : (List.ofFn v).prod = 1) :
    ∃ φ : OrbifoldGroup (.orientable 0) orders →* Q, ∀ i, φ (PresentedGroup.of (.a i)) = v i := by
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (base := .orientable 0) (orders := orders)
    (fun y => match y with
      | .a i => v i
      | _ => 1) h1 (by simp [h2])
  exact ⟨φ, fun i => hφ _⟩

/-! ### Separating cone generators of spherical bases in finite quotients -/

/-- No conjugates of the cone generators `a_i` and `a_j` lie in one finite cyclic subgroup. -/
private def Separated (orders : List ℕ) (i j : Fin orders.length) : Prop :=
  ∀ g c : OrbifoldGroup (.orientable 0) orders, IsOfFinOrder c →
    PresentedGroup.of (.a i) ∈ Subgroup.zpowers c →
    g * PresentedGroup.of (.a j) * g⁻¹ ∈ Subgroup.zpowers c → False

private lemma commute_of_mem_zpowers {G : Type} [Group G] {x y c : G}
    (hx : x ∈ Subgroup.zpowers c) (hy : y ∈ Subgroup.zpowers c) : x * y = y * x := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact zpow_mul_comm c m n

private lemma zpowers_eq_of_orderOf_eq {G : Type} [Group G] {x y c : G} (hc : IsOfFinOrder c)
    (hx : x ∈ Subgroup.zpowers c) (hy : y ∈ Subgroup.zpowers c) (hxy : orderOf x = orderOf y) :
    Subgroup.zpowers x = Subgroup.zpowers y := by
  have : Finite (Subgroup.zpowers c) := hc.finite_zpowers
  have h1 : Subgroup.zpowers (⟨x, hx⟩ : Subgroup.zpowers c) = Subgroup.zpowers ⟨y, hy⟩ := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers,
      Subgroup.orderOf_mk, Subgroup.orderOf_mk, hxy]
  have h2 := congrArg (Subgroup.map (Subgroup.zpowers c).subtype) h1
  rwa [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at h2

/-- Two families of values in finite groups whose conjugates never commute separate the cone
generators. -/
private lemma separated_of_commute_test {orders : List ℕ} {Q Q' : Type} [Group Q] [Group Q']
    (v : Fin orders.length → Q) (v' : Fin orders.length → Q')
    (h1 : ∀ i, v i ^ orders.get i = 1) (h2 : (List.ofFn v).prod = 1)
    (h1' : ∀ i, v' i ^ orders.get i = 1) (h2' : (List.ofFn v').prod = 1)
    (h : ∀ i j, i ≠ j → (∀ q, v i * (q * v j * q⁻¹) ≠ q * v j * q⁻¹ * v i) ∨
      (∀ q, v' i * (q * v' j * q⁻¹) ≠ q * v' j * q⁻¹ * v' i)) :
    ∀ i j, i ≠ j → Separated orders i j := by
  intro i j hij g c _ hi hj
  have hcomm := commute_of_mem_zpowers hi hj
  rcases h i j hij with h | h
  · obtain ⟨φ, hφ⟩ := exists_sphere_hom v h1 h2
    have h3 := congrArg φ hcomm
    simp only [map_mul, map_inv, hφ] at h3
    exact h _ h3
  · obtain ⟨φ, hφ⟩ := exists_sphere_hom v' h1' h2'
    have h3 := congrArg φ hcomm
    simp only [map_mul, map_inv, hφ] at h3
    exact h _ h3

private lemma separated_2222 : ∀ i j, i ≠ j → Separated [2, 2, 2, 2] i j :=
  separated_of_commute_test (Q := DihedralGroup 4) (Q' := DihedralGroup 4)
    ![.sr 0, .sr 0, .sr 1, .sr 1] ![.sr 0, .sr 1, .sr 1, .sr 0]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_244 : ∀ i j, i ≠ j → Separated [2, 4, 4] i j :=
  separated_of_commute_test (Q := DihedralGroup 4) (Q' := DihedralGroup 4)
    ![.sr 0, .r 1, .sr 1] ![.sr 0, .r 1, .sr 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_424 : ∀ i j, i ≠ j → Separated [4, 2, 4] i j :=
  separated_of_commute_test (Q := DihedralGroup 4) (Q' := DihedralGroup 4)
    ![.r 1, .sr 0, .sr 3] ![.r 1, .sr 0, .sr 3]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_442 : ∀ i j, i ≠ j → Separated [4, 4, 2] i j :=
  separated_of_commute_test (Q := DihedralGroup 4) (Q' := DihedralGroup 4)
    ![.r 1, .sr 0, .sr 3] ![.r 1, .sr 0, .sr 3]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_236 : ∀ i j, i ≠ j → Separated [2, 3, 6] i j :=
  separated_of_commute_test (Q := DihedralGroup 3) (Q' := Equiv.Perm (Fin 4))
    ![.sr 0, .r 1, .sr 1]
    ![swap 0 1 * swap 2 3, swap 1 2 * swap 2 3, swap 0 3 * swap 3 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_263 : ∀ i j, i ≠ j → Separated [2, 6, 3] i j :=
  separated_of_commute_test (Q := DihedralGroup 3) (Q' := Equiv.Perm (Fin 4))
    ![.sr 0, .sr 1, .r 2]
    ![swap 0 1 * swap 2 3, swap 1 2 * swap 2 3, swap 0 3 * swap 3 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_326 : ∀ i j, i ≠ j → Separated [3, 2, 6] i j :=
  separated_of_commute_test (Q := DihedralGroup 3) (Q' := Equiv.Perm (Fin 4))
    ![.r 1, .sr 0, .sr 2]
    ![swap 1 2 * swap 2 3, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_362 : ∀ i j, i ≠ j → Separated [3, 6, 2] i j :=
  separated_of_commute_test (Q := DihedralGroup 3) (Q' := Equiv.Perm (Fin 4))
    ![.r 1, .sr 0, .sr 2]
    ![swap 1 2 * swap 2 3, swap 0 1 * swap 1 2, swap 0 2 * swap 1 3]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_623 : ∀ i j, i ≠ j → Separated [6, 2, 3] i j :=
  separated_of_commute_test (Q := DihedralGroup 3) (Q' := Equiv.Perm (Fin 4))
    ![.sr 0, .sr 1, .r 2]
    ![swap 1 2 * swap 2 3, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_632 : ∀ i j, i ≠ j → Separated [6, 3, 2] i j :=
  separated_of_commute_test (Q := DihedralGroup 3) (Q' := Equiv.Perm (Fin 4))
    ![.sr 0, .r 1, .sr 1]
    ![swap 1 2 * swap 2 3, swap 0 1 * swap 1 2, swap 0 2 * swap 1 3]
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma separated_333
    (hord : ∀ i : Fin [3, 3, 3].length,
      orderOf (PresentedGroup.of (.a i) : OrbifoldGroup (.orientable 0) [3, 3, 3]) =
        [3, 3, 3].get i) :
    ∀ i j, i ≠ j → Separated [3, 3, 3] i j := by
  intro i j hij g c hc hi hj
  have h3 : ∀ k : Fin [3, 3, 3].length, [3, 3, 3].get k = 3 := by decide
  have hz := zpowers_eq_of_orderOf_eq hc hi hj (by
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hord, hord, h3, h3])
  let v : Fin 3 → Fin 3 → Fin 3 → Multiplicative (ZMod 3) := fun i j k =>
    if k = i then .ofAdd 1 else if k = j then 1 else .ofAdd 2
  have hv : ∀ i j : Fin 3, i ≠ j → (∀ k, v i j k ^ 3 = 1) ∧ (List.ofFn (v i j)).prod = 1 ∧
      v i j i ≠ 1 ∧ v i j j = 1 := by decide
  obtain ⟨hv1, hv2, hvi, hvj⟩ := hv i j hij
  obtain ⟨φ, hφ⟩ := exists_sphere_hom (orders := [3, 3, 3]) (v i j)
    (fun k => by rw [h3]; exact hv1 k) hv2
  have hmem : φ (PresentedGroup.of (.a i)) ∈
      Subgroup.zpowers (φ (g * PresentedGroup.of (.a j) * g⁻¹)) := by
    rw [← MonoidHom.map_zpowers, ← hz]
    exact ⟨_, Subgroup.mem_zpowers _, rfl⟩
  have hj1 : φ (g * PresentedGroup.of (.a j) * g⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hφ, hvj, mul_one, mul_inv_cancel]
  rw [hj1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot, hφ] at hmem
  exact hvi hmem

/-! ### The three clauses -/

/-- The three cone clauses for one base orbifold. -/
private def ConeClauses (base : BaseSurface) (orders : List ℕ) : Prop :=
  let B := OrbifoldGroup base orders
  let P := (orbifoldOrientationChar base orders).ker
  (∀ i : Fin orders.length,
    let ai : P := ⟨PresentedGroup.of (.a i), orbifoldConeGen_mem_oriChar_ker base orders i⟩
    Maximal (fun D : Subgroup P => Finite D) (Subgroup.zpowers ai)) ∧
  (∀ C : Subgroup P, C ≠ ⊥ → Maximal (fun D : Subgroup P => Finite D) C →
    ∃ (i : Fin orders.length) (b : B),
      (C.map P.subtype).map (MulAut.conj b).toMonoidHom =
        Subgroup.zpowers (PresentedGroup.of (.a i) : B)) ∧
  (∀ i₁ i₂ : Fin orders.length,
    (∃ b : B,
      (Subgroup.zpowers (PresentedGroup.of (.a i₁) : B)).map (MulAut.conj b).toMonoidHom =
        Subgroup.zpowers (PresentedGroup.of (.a i₂) : B)) →
    i₁ = i₂)

/-- Passing from a conjugation inside `P` to one in the whole group. -/
private lemma map_subtype_conj {B : Type} [Group B] {P : Subgroup B} {C : Subgroup P} {g y : P}
    (h : C.map (MulAut.conj g).toMonoidHom = Subgroup.zpowers y) (b : B) :
    (C.map P.subtype).map (MulAut.conj (b * g.1)).toMonoidHom =
      Subgroup.zpowers (b * y.1 * b⁻¹) := by
  have h1 : Subgroup.zpowers (b * y.1 * b⁻¹) =
      (Subgroup.zpowers y).map ((MulAut.conj b).toMonoidHom.comp P.subtype) := by
    rw [MonoidHom.map_zpowers]
    rfl
  rw [h1, ← h, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext z
  change b * g.1 * z.1 * (b * g.1)⁻¹ = b * (g.1 * z.1 * g.1⁻¹) * b⁻¹
  group

private lemma val_mem_zpowers {B : Type} [Group B] {P : Subgroup B} {y c : P}
    (h : y ∈ Subgroup.zpowers c) : y.1 ∈ Subgroup.zpowers c.1 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, congrArg Subtype.val hk⟩

/-! ### Bases without cone points -/

private lemma orbifold_surface_relation (base : BaseSurface) (orders : List ℕ) :
    (List.ofFn fun i => (PresentedGroup.of (.a i) : OrbifoldGroup base orders)).prod *
      ((List.ofFn fun j => (PresentedGroup.of (.surfU j) : OrbifoldGroup base orders) *
          PresentedGroup.of (.surfV j) * (PresentedGroup.of (.surfU j))⁻¹ *
          (PresentedGroup.of (.surfV j))⁻¹).prod *
        (List.ofFn fun j =>
          (PresentedGroup.of (.crosscap j) : OrbifoldGroup base orders) ^ 2).prod) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := { r | OrbifoldRel base orders r })
    OrbifoldRel.surfRel
  simp only [map_mul, orbifoldSurfaceWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_inv, map_pow] at h
  exact h

/-- If a central element of `P` survives in `ℤ`, then `P` has no finite subgroups. -/
private lemma coneClauses_nil (hEuc : EuclideanLatticeInput) (base : BaseSurface)
    (h0 : orbChi base [] = 0) (z : OrbifoldGroup base [])
    (hzP : z ∈ (orbifoldOrientationChar base []).ker)
    (hz : ∀ y, z * PresentedGroup.of y = PresentedGroup.of y * z)
    (φ : OrbifoldGroup base [] →* Multiplicative ℤ) (hφ : φ z ≠ 1) : ConeClauses base [] := by
  obtain ⟨N, hN, ⟨Λ⟩⟩ := exists_planeLattice hEuc base [] (by simp) h0
  have hcentral : ∀ g, z * g = g * z := by
    have h1 : (⊤ : Subgroup (OrbifoldGroup base [])) ≤ Subgroup.centralizer {z} := by
      rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨y, rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr (hz y).symm
    exact fun g => (Subgroup.mem_centralizer_singleton_iff.mp (h1 (Subgroup.mem_top g))).symm
  refine ⟨fun i => i.elim0, fun C hC1 hC => absurd ?_ hC1, fun i => i.elim0⟩
  refine Λ.eq_bot_of_central (z := ⟨z, hzP⟩) (fun g => Subtype.ext (hcentral g.1))
    (fun h => hφ ?_) C hC.prop
  exact (isOfFinOrder_iff_eq_one _).mp (φ.isOfFinOrder ((Subgroup.subtype _).isOfFinOrder h))

private lemma coneClauses_torus (hEuc : EuclideanLatticeInput)
    (h0 : orbChi (.orientable 1) [] = 0) : ConeClauses (.orientable 1) [] := by
  let uu : OrbifoldGroup (.orientable 1) [] := PresentedGroup.of (.surfU (0 : Fin 1))
  let vv : OrbifoldGroup (.orientable 1) [] := PresentedGroup.of (.surfV (0 : Fin 1))
  have hrel : 1 * (uu * vv * uu⁻¹ * vv⁻¹ * 1 * 1) = 1 :=
    orbifold_surface_relation (.orientable 1) []
  have hcomm : uu * vv = vv * uu := by
    rw [one_mul, mul_one, mul_one] at hrel
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hrel)
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (base := .orientable 1) (orders := [])
    (Q := Multiplicative ℤ) (fun y => match y with
      | .surfU _ => .ofAdd 1
      | _ => 1) (fun i => i.elim0) (by decide)
  refine coneClauses_nil hEuc _ h0 uu rfl (fun y => ?_) φ ?_
  · cases y with
    | a i => exact i.elim0
    | surfU j => rw [show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
    | surfV j =>
      rw [show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
      exact hcomm
    | crosscap j => exact Fin.elim0 j
  · rw [hφ]
    decide

private lemma coneClauses_klein (hEuc : EuclideanLatticeInput) (hk : 1 ≤ 2)
    (h0 : orbChi (.nonorientable 2 hk) [] = 0) : ConeClauses (.nonorientable 2 hk) [] := by
  let c₀ : OrbifoldGroup (.nonorientable 2 hk) [] := PresentedGroup.of (.crosscap (0 : Fin 2))
  let c₁ : OrbifoldGroup (.nonorientable 2 hk) [] := PresentedGroup.of (.crosscap (1 : Fin 2))
  have hrel : 1 * (1 * (c₀ ^ 2 * (c₁ ^ 2 * 1))) = 1 :=
    orbifold_surface_relation (.nonorientable 2 hk) []
  have hc : c₀ ^ 2 = (c₁ ^ 2)⁻¹ := by
    rw [one_mul, one_mul, mul_one] at hrel
    exact eq_inv_of_mul_eq_one_left hrel
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (base := .nonorientable 2 hk) (orders := [])
    (Q := Multiplicative ℤ) (fun y => match y with
      | .crosscap j => if j.val = 0 then .ofAdd 1 else .ofAdd (-1)
      | _ => 1) (fun i => i.elim0) (by
        change 1 * (1 * (.ofAdd 1 ^ 2 * (.ofAdd (-1) ^ 2 * 1))) = (1 : Multiplicative ℤ)
        decide)
  refine coneClauses_nil hEuc _ h0 (c₀ ^ 2) rfl (fun y => ?_) φ ?_
  · cases y with
    | a i => exact i.elim0
    | surfU j => exact Fin.elim0 j
    | surfV j => exact Fin.elim0 j
    | crosscap j =>
      have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases hj j with rfl | rfl
      · exact ((Commute.refl c₀).pow_left 2).eq
      · rw [hc]
        exact ((Commute.refl c₁).pow_left 2).inv_left.eq
  · rw [map_pow, hφ]
    change (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ≠ 1
    decide

/-! ### Spherical underlying surface -/

private lemma coneClauses_sphere (hEuc : EuclideanLatticeInput) (orders : List ℕ)
    (hp : ∀ p ∈ orders, 1 < p) (h0 : orbChi (.orientable 0) orders = 0)
    (hord : ∀ i : Fin orders.length,
      orderOf (PresentedGroup.of (.a i) : OrbifoldGroup (.orientable 0) orders) = orders.get i)
    (hsep : ∀ i j, i ≠ j → Separated orders i j) : ConeClauses (.orientable 0) orders := by
  obtain ⟨N, hN, ⟨Λ⟩⟩ := exists_planeLattice hEuc _ orders hp h0
  have hsum : ∑ i : Fin orders.length, (1 - 1 / (orders.get i : ℚ)) = 2 := by
    have h1 := Fin.sum_univ_fun_getElem orders fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ)
    simp only [orbChi, BaseSurface.eulerChar] at h0
    push_cast at h0
    simp only [List.get_eq_getElem]
    linarith
  obtain ⟨hmax, hcomplete⟩ := Λ.clauses_of_family
    (fun i => ⟨PresentedGroup.of (.a i), orbifoldConeGen_mem_oriChar_ker _ orders i⟩)
    (fun i => orders.get i) (fun i => hp _ (List.get_mem orders i))
    (fun i => (Subgroup.orderOf_mk _ _).trans (hord i)) hsum
    fun i j hij g c hc hi hj => hsep i j hij g.1 c.1 ((Subgroup.subtype _).isOfFinOrder hc)
      (val_mem_zpowers hi) (val_mem_zpowers hj)
  refine ⟨hmax, fun C hC1 hC => ?_, ?_⟩
  · obtain ⟨i, g, h⟩ := hcomplete C hC1 hC
    refine ⟨i, 1 * g.1, (map_subtype_conj h 1).trans ?_⟩
    rw [one_mul, inv_one, mul_one]
  · rintro i₁ i₂ ⟨b, hb⟩
    by_contra hne
    have hfo : IsOfFinOrder (PresentedGroup.of (.a i₂) : OrbifoldGroup (.orientable 0) orders) :=
      orderOf_pos_iff.mp (by rw [hord]; exact Nat.zero_lt_one.trans (hp _ (List.get_mem _ _)))
    refine hsep i₂ i₁ (Ne.symm hne) b _ hfo (Subgroup.mem_zpowers _) ?_
    rw [← hb]
    exact ⟨_, Subgroup.mem_zpowers _, rfl⟩

/-! ### Projective-plane underlying surface -/

private lemma exists_projective_hom (hk : 1 ≤ 1) {Q : Type} [Group Q] (u : Fin 2 → Q) (w : Q)
    (h1 : ∀ i, u i ^ 2 = 1) (h2 : u 0 * u 1 * w ^ 2 = 1) :
    ∃ φ : OrbifoldGroup (.nonorientable 1 hk) [2, 2] →* Q,
      (∀ i : Fin 2, φ (PresentedGroup.of (.a i)) = u i) ∧
        φ (PresentedGroup.of (.crosscap (0 : Fin 1))) = w := by
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (base := .nonorientable 1 hk) (orders := [2, 2])
    (fun y => match y with
      | .a i => u i
      | .crosscap _ => w
      | _ => 1)
    (fun i => by
      have h3 : ∀ i : Fin [2, 2].length, [2, 2].get i = 2 := by decide
      rw [h3]
      exact h1 i)
    (by
      change u 0 * (u 1 * 1) * (1 * (w ^ 2 * 1)) = 1
      rw [mul_one, one_mul, mul_one, h2])
  exact ⟨φ, fun i => hφ _, hφ _⟩

/-- Parity of the rotation index, a character of the dihedral group of order `8`. -/
private def dihedralParity : DihedralGroup 4 →* ℤˣ :=
  MonoidHom.mk' (fun y => match y with
    | .r i => if i.val % 2 = 0 then 1 else -1
    | .sr i => if i.val % 2 = 0 then 1 else -1) (by decide)

private lemma eq_of_zpowers_eq_of_orderOf_two {G : Type} [Group G] {x y : G}
    (hx : orderOf x = 2) (hy : orderOf y = 2) (h : Subgroup.zpowers x = Subgroup.zpowers y) :
    x = y := by
  obtain ⟨k, hk⟩ : x ∈ Subgroup.zpowers y := h ▸ Subgroup.mem_zpowers x
  have hk' : y ^ (k % 2) = x := by
    have h1 := zpow_mod_orderOf y k
    rw [hy] at h1
    exact h1.trans hk
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · rw [h0, zpow_zero] at hk'
    rw [← hk', orderOf_one] at hx
    exact absurd hx (by decide)
  · rw [h1, zpow_one] at hk'
    exact hk'.symm

/-- Values of the four rotations `a_i`, `c a_i c⁻¹` under a homomorphism. -/
private def rotationValue {Q : Type} [Group Q] (u : Fin 2 → Q) (w : Q) (s : Fin 2 × Bool) : Q :=
  if s.2 then w * u s.1 * w⁻¹ else u s.1

private lemma map_rotationValue {Q Q' : Type} [Group Q] [Group Q'] (φ : Q →* Q')
    (u : Fin 2 → Q) (w : Q) (s : Fin 2 × Bool) :
    φ (rotationValue u w s) = rotationValue (fun i => φ (u i)) (φ w) s := by
  rcases s with ⟨i, _ | _⟩
  · rfl
  · change φ (w * u i * w⁻¹) = φ w * φ (u i) * (φ w)⁻¹
    rw [map_mul, map_mul, map_inv]

private lemma coneClauses_projective (hEuc : EuclideanLatticeInput) (hk : 1 ≤ 1)
    (h0 : orbChi (.nonorientable 1 hk) [2, 2] = 0)
    (hord : ∀ i : Fin [2, 2].length,
      orderOf (PresentedGroup.of (.a i) : OrbifoldGroup (.nonorientable 1 hk) [2, 2]) =
        [2, 2].get i) : ConeClauses (.nonorientable 1 hk) [2, 2] := by
  obtain ⟨N, hN, ⟨Λ⟩⟩ := exists_planeLattice hEuc _ [2, 2] (by decide) h0
  let B := OrbifoldGroup (.nonorientable 1 hk) [2, 2]
  let ε : B →* ℤˣ := orbifoldOrientationChar (.nonorientable 1 hk) [2, 2]
  let aa : Fin 2 → B := fun i => PresentedGroup.of (.a i)
  let cc : B := PresentedGroup.of (.crosscap (0 : Fin 1))
  have hord' : ∀ i, orderOf (aa i) = 2 := fun i => (hord i).trans (by revert i; decide)
  have hmem : ∀ s, rotationValue aa cc s ∈ ε.ker := by
    rintro ⟨i, _ | _⟩
    · exact orbifoldConeGen_mem_oriChar_ker (.nonorientable 1 hk) [2, 2] i
    · exact ε.normal_ker.conj_mem _
        (orbifoldConeGen_mem_oriChar_ker (.nonorientable 1 hk) [2, 2] i) cc
  have hords : ∀ s, orderOf (rotationValue aa cc s) = 2 := by
    rintro ⟨i, _ | _⟩
    · exact hord' i
    · change orderOf (cc * aa i * cc⁻¹) = 2
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hord']
  -- Two homomorphisms onto dihedral groups which separate the four rotations under `P`.
  let u₁ : Fin 2 → DihedralGroup 4 := ![.sr 0, .sr 2]
  let u₂ : Fin 2 → DihedralGroup 4 := ![.sr 0, .sr 0]
  have htest : ∀ s t : Fin 2 × Bool, s ≠ t →
      (∀ q, dihedralParity q = 1 →
        rotationValue u₁ (.r 1) s ≠ q * rotationValue u₁ (.r 1) t * q⁻¹) ∨
      (∀ q, dihedralParity q = 1 →
        rotationValue u₂ (.sr 1) s ≠ q * rotationValue u₂ (.sr 1) t * q⁻¹) := by decide
  have hparity : ∀ (φ : B →* DihedralGroup 4), (∀ i, dihedralParity (φ (aa i)) = 1) →
      dihedralParity (φ cc) = -1 → ∀ g ∈ ε.ker, dihedralParity (φ g) = 1 := by
    intro φ ha hc g hg
    have h1 : dihedralParity.comp φ = ε := by
      refine PresentedGroup.ext fun y => ?_
      cases y with
      | a i => exact ha i
      | surfU j => exact Fin.elim0 j
      | surfV j => exact Fin.elim0 j
      | crosscap j =>
        rw [show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
        exact hc
    exact (DFunLike.congr_fun h1 g).trans hg
  obtain ⟨φ₁, hφ₁, hφ₁c⟩ := exists_projective_hom hk u₁ (.r 1) (by decide) (by decide)
  obtain ⟨φ₂, hφ₂, hφ₂c⟩ := exists_projective_hom hk u₂ (.sr 1) (by decide) (by decide)
  have hpar₁ := hparity φ₁ (fun i => by rw [hφ₁]; revert i; decide) (by rw [hφ₁c]; decide)
  have hpar₂ := hparity φ₂ (fun i => by rw [hφ₂]; revert i; decide) (by rw [hφ₂c]; decide)
  have hval₁ : ∀ s, φ₁ (rotationValue aa cc s) = rotationValue u₁ (.r 1) s := fun s => by
    rw [map_rotationValue, hφ₁c, funext hφ₁]
  have hval₂ : ∀ s, φ₂ (rotationValue aa cc s) = rotationValue u₂ (.sr 1) s := fun s => by
    rw [map_rotationValue, hφ₂c, funext hφ₂]
  obtain ⟨hmax, hcomplete⟩ := Λ.clauses_of_family
    (fun s : Fin 2 × Bool => ⟨rotationValue aa cc s, hmem s⟩) (fun _ => 2)
    (fun _ => by decide) (fun s => (Subgroup.orderOf_mk _ _).trans (hords s))
    (by rw [Finset.sum_const, Finset.card_univ]; norm_num [Fintype.card_prod])
    fun s t hst g c hc hs ht => by
      have h1 := zpowers_eq_of_orderOf_eq ((Subgroup.subtype _).isOfFinOrder hc)
        (val_mem_zpowers hs) (val_mem_zpowers ht) (by
          change orderOf (rotationValue aa cc s) =
            orderOf (g.1 * rotationValue aa cc t * g.1⁻¹)
          rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hords, hords])
      have h2 : rotationValue aa cc s = g.1 * rotationValue aa cc t * g.1⁻¹ :=
        eq_of_zpowers_eq_of_orderOf_two (hords s)
          (by rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hords]) h1
      rcases htest s t hst with h | h
      · refine h _ (hpar₁ g.1 g.2) ?_
        rw [← hval₁, ← hval₁, h2, map_mul, map_mul, map_inv]
      · refine h _ (hpar₂ g.1 g.2) ?_
        rw [← hval₂, ← hval₂, h2, map_mul, map_mul, map_inv]
  refine ⟨fun i => hmax (i, false), fun C hC1 hC => ?_, ?_⟩
  · obtain ⟨⟨i, _ | _⟩, g, h⟩ := hcomplete C hC1 hC
    · refine ⟨i, 1 * g.1, (map_subtype_conj h 1).trans ?_⟩
      rw [one_mul, inv_one, mul_one]
      rfl
    · refine ⟨i, cc⁻¹ * g.1, (map_subtype_conj h cc⁻¹).trans ?_⟩
      change Subgroup.zpowers (cc⁻¹ * (cc * aa i * cc⁻¹) * cc⁻¹⁻¹) = Subgroup.zpowers (aa i)
      congr 1
      group
  · rintro i₁ i₂ ⟨b, hb⟩
    by_contra hne
    let u : Fin 2 → Fin 2 → Multiplicative (ZMod 4) := fun i j => if j = i then .ofAdd 2 else 1
    have hu : ∀ i j : Fin 2, i ≠ j → (∀ k, u i k ^ 2 = 1) ∧
        u i 0 * u i 1 * (.ofAdd 1 : Multiplicative (ZMod 4)) ^ 2 = 1 ∧
        u i i ≠ 1 ∧ u i j = 1 := by decide
    obtain ⟨hu1, hu2, hu3, hu4⟩ := hu i₁ i₂ hne
    obtain ⟨φ, hφ, -⟩ := exists_projective_hom hk (u i₁) (.ofAdd 1) hu1 hu2
    have h1 : b * aa i₁ * b⁻¹ ∈ Subgroup.zpowers (aa i₂) := by
      have hb' : (Subgroup.zpowers (aa i₁)).map (MulAut.conj b).toMonoidHom =
        Subgroup.zpowers (aa i₂) := hb
      rw [← hb']
      exact ⟨_, Subgroup.mem_zpowers _, rfl⟩
    have h2 : φ (b * aa i₁ * b⁻¹) ∈ (Subgroup.zpowers (aa i₂)).map φ := ⟨_, h1, rfl⟩
    rw [MonoidHom.map_zpowers, hφ, hu4, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot, map_mul,
      map_mul, map_inv, hφ, mul_right_comm, mul_inv_cancel, one_mul] at h2
    exact hu3 h2

/-! ### Cone orders of Euclidean orbifolds -/

private lemma cone_term_bounds {p : ℕ} (hp : 1 < p) :
    (1 / 2 : ℚ) ≤ 1 - 1 / (p : ℚ) ∧ 1 - 1 / (p : ℚ) < 1 := by
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h3 : (1 : ℚ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have h4 : (0 : ℚ) < 1 / p := by positivity
  constructor <;> linarith

private lemma eq_two_of_cone_term_le {p : ℕ} (hp : 1 < p) (h : 1 - 1 / (p : ℚ) ≤ 1 / 2) :
    p = 2 := by
  have h2 : (0 : ℚ) < p := by exact_mod_cast Nat.zero_lt_one.trans hp
  have h3 : (1 : ℚ) / 2 ≤ 1 / p := by linarith
  have h4 : (p : ℚ) ≤ 2 := (one_div_le_one_div (by norm_num) h2).mp h3
  have h5 : p ≤ 2 := by exact_mod_cast h4
  omega

private lemma cone_sum_nonneg {orders : List ℕ} (hp : ∀ p ∈ orders, 1 < p) :
    0 ≤ (orders.map fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ)).sum := by
  refine List.sum_nonneg fun t ht => ?_
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp ht
  linarith [(cone_term_bounds (hp p hpm)).1]

private lemma eq_nil_of_cone_sum_le {orders : List ℕ} (hp : ∀ p ∈ orders, 1 < p)
    (h : (orders.map fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ)).sum ≤ 0) : orders = [] := by
  rcases orders with _ | ⟨p, l⟩
  · rfl
  · have h1 := cone_sum_nonneg fun t ht => hp t (List.mem_cons_of_mem p ht)
    have h2 := (cone_term_bounds (hp p List.mem_cons_self)).1
    rw [List.map_cons, List.sum_cons] at h
    linarith

private lemma eq_two_two_of_cone_sum {orders : List ℕ} (hp : ∀ p ∈ orders, 1 < p)
    (h : (orders.map fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ)).sum = 1) : orders = [2, 2] := by
  rcases orders with _ | ⟨p, _ | ⟨q, _ | ⟨r, l⟩⟩⟩
  · norm_num at h
  · have h1 := (cone_term_bounds (hp p (by simp))).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    linarith
  · have h1 := (cone_term_bounds (hp p (by simp))).1
    have h2 := (cone_term_bounds (hp q (by simp))).1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [eq_two_of_cone_term_le (hp p (by simp)) (by linarith),
      eq_two_of_cone_term_le (hp q (by simp)) (by linarith)]
  · have h1 := (cone_term_bounds (hp p (by simp))).1
    have h2 := (cone_term_bounds (hp q (by simp))).1
    have h3 := (cone_term_bounds (hp r (by simp))).1
    have h4 := cone_sum_nonneg (orders := l) fun t ht => hp t (by simp [ht])
    simp only [List.map_cons, List.sum_cons] at h
    linarith

private lemma triangle_orders_aux {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (h : p * q + q * r + p * r = p * q * r) (hp3 : p ≤ 3) :
    (p = 2 ∧ q = 3 ∧ r = 6) ∨ (p = 2 ∧ q = 6 ∧ r = 3) ∨ (p = 2 ∧ q = 4 ∧ r = 4) ∨
      (p = 3 ∧ q = 3 ∧ r = 3) ∨ (p = 3 ∧ q = 2 ∧ r = 6) ∨ (p = 3 ∧ q = 6 ∧ r = 2) := by
  have hq6 : q ≤ 6 := by
    by_contra hq7
    have hr2 : r = 2 ∨ 3 ≤ r := by omega
    interval_cases p
    · rcases hr2 with rfl | hr3
      · omega
      · nlinarith
    · rcases hr2 with rfl | hr3
      · omega
      · nlinarith
  interval_cases p <;> interval_cases q <;> omega

private lemma mem_of_cone_sum_eq_two {orders : List ℕ} (hp : ∀ p ∈ orders, 1 < p)
    (h : (orders.map fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ)).sum = 2) :
    orders ∈ [[2, 2, 2, 2], [3, 3, 3], [2, 4, 4], [4, 2, 4], [4, 4, 2], [2, 3, 6], [2, 6, 3],
      [3, 2, 6], [3, 6, 2], [6, 2, 3], [6, 3, 2]] := by
  rcases orders with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, l⟩⟩⟩⟩⟩
  · norm_num at h
  · have h1 := (cone_term_bounds (hp p (by simp))).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    linarith
  · have h1 := (cone_term_bounds (hp p (by simp))).2
    have h2 := (cone_term_bounds (hp q (by simp))).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    linarith
  · have hp1 := hp p (by simp)
    have hq1 := hp q (by simp)
    have hr1 := hp r (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    have h1 : (p : ℚ) * q + q * r + p * r = p * q * r := by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans hp1).ne'
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans hq1).ne'
      have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans hr1).ne'
      field_simp at h
      linarith
    have h2 : p * q + q * r + p * r = p * q * r := by exact_mod_cast h1
    have hsmall : p ≤ 3 ∨ q ≤ 3 ∨ r ≤ 3 := by
      by_contra hbig
      push Not at hbig
      obtain ⟨hp4, hq4, hr4⟩ := hbig
      have e1 : p * q * 4 ≤ p * q * r := Nat.mul_le_mul_left _ hr4
      have e2 : q * r * 4 ≤ q * r * p := Nat.mul_le_mul_left _ hp4
      have e3 : p * r * 4 ≤ p * r * q := Nat.mul_le_mul_left _ hq4
      have e4 : 0 < p * q := by positivity
      nlinarith
    rcases hsmall with hs | hs | hs
    · rcases triangle_orders_aux hp1 hq1 hr1 h2 hs with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;> decide
    · rcases triangle_orders_aux hq1 hp1 hr1 (by linarith) hs with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;> decide
    · rcases triangle_orders_aux hr1 hp1 hq1 (by linarith) hs with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;> decide
  · have h1 := (cone_term_bounds (hp p (by simp))).1
    have h2 := (cone_term_bounds (hp q (by simp))).1
    have h3 := (cone_term_bounds (hp r (by simp))).1
    have h4 := (cone_term_bounds (hp s (by simp))).1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [eq_two_of_cone_term_le (hp p (by simp)) (by linarith),
      eq_two_of_cone_term_le (hp q (by simp)) (by linarith),
      eq_two_of_cone_term_le (hp r (by simp)) (by linarith),
      eq_two_of_cone_term_le (hp s (by simp)) (by linarith)]
    decide
  · have h1 := (cone_term_bounds (hp p (by simp))).1
    have h2 := (cone_term_bounds (hp q (by simp))).1
    have h3 := (cone_term_bounds (hp r (by simp))).1
    have h4 := (cone_term_bounds (hp s (by simp))).1
    have h5 := (cone_term_bounds (hp t (by simp))).1
    have h6 := cone_sum_nonneg (orders := l) fun t ht => hp t (by simp [ht])
    simp only [List.map_cons, List.sum_cons] at h
    linarith

private lemma coneClauses_of_euclidean (hEuc : EuclideanLatticeInput)
    (base : BaseSurface) (orders : List ℕ) (hp : ∀ p ∈ orders, 1 < p)
    (h0 : orbChi base orders = 0)
    (hord : ∀ i : Fin orders.length,
      orderOf (PresentedGroup.of (.a i) : OrbifoldGroup base orders) = orders.get i) :
    ConeClauses base orders := by
  have hsum : (orders.map fun p : ℕ => (1 : ℚ) - 1 / (p : ℚ)).sum = (base.eulerChar : ℚ) :=
    (sub_eq_zero.mp h0).symm
  have hnonneg := cone_sum_nonneg hp
  rcases base with g | ⟨k, hk⟩
  · simp only [BaseSurface.eulerChar] at hsum
    push_cast at hsum
    obtain rfl | rfl | hg : g = 0 ∨ g = 1 ∨ 2 ≤ g := by omega
    · have hmem := mem_of_cone_sum_eq_two hp (hsum.trans (by norm_num))
      have hs := coneClauses_sphere hEuc orders hp h0 hord
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs separated_2222
      · exact hs (separated_333 hord)
      · exact hs separated_244
      · exact hs separated_424
      · exact hs separated_442
      · exact hs separated_236
      · exact hs separated_263
      · exact hs separated_326
      · exact hs separated_362
      · exact hs separated_623
      · exact hs separated_632
    · obtain rfl := eq_nil_of_cone_sum_le hp (hsum.trans (by norm_num)).le
      exact coneClauses_torus hEuc h0
    · have hg' : (2 : ℚ) ≤ g := by exact_mod_cast hg
      linarith
  · simp only [BaseSurface.eulerChar] at hsum
    push_cast at hsum
    obtain rfl | rfl | hk3 : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    · obtain rfl := eq_two_two_of_cone_sum hp (hsum.trans (by norm_num))
      exact coneClauses_projective hEuc hk h0 hord
    · obtain rfl := eq_nil_of_cone_sum_le hp (hsum.trans (by norm_num)).le
      exact coneClauses_klein hEuc hk h0
    · have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk3
      linarith

/-- **Cone clauses for Euclidean bases (`orbChi = 0`):** in the orientation-preserving subgroup
`P` of a closed Euclidean 2-orbifold group `B`, each `⟨a_i⟩` is maximal finite, every nontrivial
maximal finite subgroup of `P` is `B`-conjugate to some `⟨a_i⟩`, and distinct `⟨a_i⟩`, `⟨a_j⟩`
are not `B`-conjugate. -/
theorem euclidean_cone_clauses
    (hEuc : EuclideanLatticeInput)
    (base : BaseSurface) (orders : List ℕ) (hp : ∀ p ∈ orders, 1 < p)
    (h0 : orbChi base orders = 0)
    (hord : ∀ i : Fin orders.length,
      orderOf (PresentedGroup.of (.a i) : OrbifoldGroup base orders) = orders.get i) :
    let B := OrbifoldGroup base orders
    let P := (orbifoldOrientationChar base orders).ker
    (∀ i : Fin orders.length,
      let ai : P := ⟨PresentedGroup.of (.a i), orbifoldConeGen_mem_oriChar_ker base orders i⟩
      Maximal (fun D : Subgroup P => Finite D) (Subgroup.zpowers ai)) ∧
    (∀ C : Subgroup P, C ≠ ⊥ → Maximal (fun D : Subgroup P => Finite D) C →
      ∃ (i : Fin orders.length) (b : B),
        (C.map P.subtype).map (MulAut.conj b).toMonoidHom =
          Subgroup.zpowers (PresentedGroup.of (.a i) : B)) ∧
    (∀ i₁ i₂ : Fin orders.length,
      (∃ b : B,
        (Subgroup.zpowers (PresentedGroup.of (.a i₁) : B)).map (MulAut.conj b).toMonoidHom =
          Subgroup.zpowers (PresentedGroup.of (.a i₂) : B)) →
      i₁ = i₂) :=
  coneClauses_of_euclidean hEuc base orders hp h0 hord

end BridsonSeifertProfinite.Proofs
