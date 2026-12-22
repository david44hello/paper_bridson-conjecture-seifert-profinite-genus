-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nakayama
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix
open Filter Topology

/-! ### Helper 6: Lemma 2.2 Commutative-Algebra & Lang–Weil Core (Pieces P2, P3, P5)
No completed local rings or smoothness required — purely Krull height + `det W = 1` + Lang–Weil! -/

/-- If a prime `m` of a Noetherian ring is minimal over `J`, then some element `u ∉ m`
multiplies a power of `m` into `J`. -/
private lemma exists_notMem_mul_pow_le {S : Type*} [CommRing S] [IsNoetherianRing S]
    {J m : Ideal S} (hm : m ∈ J.minimalPrimes) :
    ∃ u : S, u ∉ m ∧ ∃ N : ℕ, ∀ a ∈ m ^ N, u * a ∈ J := by
  have hmp : m.IsPrime := hm.1.1
  have hfin : J.minimalPrimes.Finite := J.finite_minimalPrimes_of_isNoetherianRing
  have hnot : ¬ (hfin.toFinset.erase m).inf id ≤ m := by
    rw [hmp.inf_le']
    rintro ⟨q, hq, hqm⟩
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hq
    exact hq.1 (le_antisymm hqm (hm.2 hq.2.1 hqm))
  obtain ⟨v, hv, hvm⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hrad : Ideal.span {v} * m ≤ J.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun q hq => ?_
    by_cases hqm : q = m
    · exact hqm ▸ Ideal.mul_le_right
    · refine Ideal.mul_le_left.trans ?_
      rw [Ideal.span_singleton_le_iff_mem]
      exact (Finset.inf_le (f := id)
        (Finset.mem_erase.mpr ⟨hqm, hfin.mem_toFinset.mpr hq⟩) : _ ≤ q) hv
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨v ^ N, fun h => hvm (hmp.mem_of_pow_mem N h), N, fun a ha => hN ?_⟩
  rw [mul_pow, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ha

/-- **Piece P2 (Comparing Heights Through Finite Quotients `T ⧸ t^k`):**
Let `S, T` be commutative Noetherian rings with maximal ideals `m ⊂ S`, `t ⊂ T`.
If for every `k : ℕ` there is a surjective ring homomorphism `φ k : S →+* T ⧸ t ^ k` such that
for `k ≥ 1`, the preimage of `t / t^k` under `φ k` equals `m`, then **`t.height ≤ m.height`**! -/
theorem height_le_height_of_surjective_quotient_pow
    {S T : Type*} [CommRing S] [CommRing T]
    [IsNoetherianRing S] [IsNoetherianRing T]
    (m : Ideal S) [m.IsMaximal] (t : Ideal T) [t.IsMaximal]
    (φ : ∀ k : ℕ, S →+* T ⧸ t ^ k)
    (hφ : ∀ k, Function.Surjective (φ k))
    (hm : ∀ k, 1 ≤ k → (t.map (Ideal.Quotient.mk (t ^ k))).comap (φ k) = m) :
    t.height ≤ m.height := by
  obtain ⟨X, hX, hXcard⟩ := m.exists_finset_card_eq_height_of_isNoetherianRing
  obtain ⟨u, hu, N, hN⟩ := exists_notMem_mul_pow_le hX
  have hk := hm (N + 1) (Nat.le_add_left 1 N)
  have hmap : m.map (φ (N + 1)) = t.map (Ideal.Quotient.mk (t ^ (N + 1))) := by
    rw [← hk, Ideal.map_comap_of_surjective _ (hφ (N + 1))]
  have hcomap : (t.map (Ideal.Quotient.mk (t ^ (N + 1)))).comap
      (Ideal.Quotient.mk (t ^ (N + 1))) = t :=
    Ideal.comap_map_mk (Ideal.pow_le_self (Nat.succ_ne_zero N))
  choose lift hlift using fun x : S =>
    Ideal.Quotient.mk_surjective (I := t ^ (N + 1)) (φ (N + 1) x)
  have hmem : ∀ x, lift x ∈ t ↔ x ∈ m := fun x => by
    rw [← hk, Ideal.mem_comap, ← hlift x, ← Ideal.mem_comap, hcomap]
  set Y : Finset T := X.image lift with hY
  have hYt : Ideal.span (Y : Set T) ≤ t := by
    rw [Ideal.span_le]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (hmem x).mpr (hX.1.2 (Ideal.subset_span hx))
  have hspan : (Ideal.span (X : Set S)).map (φ (N + 1)) =
      (Ideal.span (Y : Set T)).map (Ideal.Quotient.mk (t ^ (N + 1))) := by
    rw [Ideal.map_span, Ideal.map_span, hY, Finset.coe_image, Set.image_image]
    congr 1
    exact Set.image_congr fun x _ => (hlift x).symm
  -- the image of `u` is a unit modulo `t ^ (N + 1)`, so `t ^ N ≤ span Y + t ^ (N + 1)`
  have hmul : ∀ b ∈ t ^ N, lift u * b ∈ Ideal.span (Y : Set T) ⊔ t ^ (N + 1) := by
    intro b hb
    have hb' : Ideal.Quotient.mk (t ^ (N + 1)) b ∈ (m ^ N).map (φ (N + 1)) := by
      rw [Ideal.map_pow, hmap, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hb
    obtain ⟨a, ha, hab⟩ := (Ideal.mem_map_iff_of_surjective _ (hφ (N + 1))).mp hb'
    rw [sup_comm, ← Ideal.comap_map_quotientMk, Ideal.mem_comap, ← hspan, map_mul, hlift, ← hab,
      ← map_mul]
    exact Ideal.mem_map_of_mem _ (hN a ha)
  have hle : t ^ N ≤ Ideal.span (Y : Set T) ⊔ t • t ^ N := by
    intro b hb
    obtain ⟨v, i, hi, hvi⟩ := Ideal.IsMaximal.exists_inv ‹t.IsMaximal›
      (fun h => hu ((hmem u).mp h))
    have hsplit : b = v * (lift u * b) + i * b := by
      rw [← mul_assoc, ← add_mul, hvi, one_mul]
    rw [hsplit, smul_eq_mul, ← pow_succ']
    refine add_mem (Ideal.mul_mem_left _ _ (hmul b hb)) (Ideal.mem_sup_right ?_)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hi hb
  obtain ⟨r, hr, hrle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian (t ^ N)) le_rfl hle
  have hrt : r ∉ t := fun h => (Ideal.ne_top_iff_one t).mp Ideal.IsPrime.ne_top'
    (by simpa using sub_mem h hr)
  have hmin : t ∈ (Ideal.span (Y : Set T)).minimalPrimes := by
    refine ⟨⟨inferInstance, hYt⟩, fun P hP hPt => ?_⟩
    have hPprime : P.IsPrime := hP.1
    refine hPprime.le_of_pow_le (n := N) fun b hb => ?_
    have hrb : r * b ∈ P := hP.2 (hrle (Submodule.smul_mem_pointwise_smul b r _ hb))
    exact (hPprime.mem_or_mem hrb).resolve_left fun h => hrt (hPt h)
  calc t.height ≤ Y.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    _ ≤ X.card := by exact_mod_cast Finset.card_image_le
    _ = m.height := hXcard

/-- Coordinate polynomial ring `𝔽₂[X_{s, i, j}]` (`s : Fin r₀`, `i j : Fin n`) for `r₀` tuples of
`n × n` matrices over `𝔽₂`. -/
abbrev MatTuplePoly (r₀ n : ℕ) := MvPolynomial (Fin r₀ × Fin n × Fin n) (ZMod 2)

/-- Tautological `s`-th `n × n` matrix over `MatTuplePoly r₀ n`. -/
noncomputable def tautMat (r₀ n : ℕ) (s : Fin r₀) :
    Matrix (Fin n) (Fin n) (MatTuplePoly r₀ n) :=
  Matrix.of fun i j => MvPolynomial.X (s, i, j)

/-- Inverse of a matrix of determinant `1` over any commutative ring via `Matrix.adjugate`. -/
noncomputable def slAdj {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  M.adjugate

/-- Tautological product-of-commutators matrix `W = ∏_{j < g} A_j B_j A_j^{adj} B_j^{adj}`
over `MatTuplePoly (2 * g) n`. -/
noncomputable def tautSurfaceWord (g n : ℕ) :
    Matrix (Fin n) (Fin n) (MatTuplePoly (2 * g) n) :=
  (List.ofFn fun j : Fin g =>
    let A := tautMat (2 * g) n ⟨2 * j.1, by omega⟩
    let B := tautMat (2 * g) n ⟨2 * j.1 + 1, by omega⟩
    A * B * A.adjugate * B.adjugate).prod

/-- Ideal of the representation scheme of `FreeGroup (Fin r₀)` into `SL_n` over `𝔽₂`:
generated by the `r₀` determinant equations `det(X_s) - 1 = 0`. -/
noncomputable def freeSLIdeal (r₀ n : ℕ) : Ideal (MatTuplePoly r₀ n) :=
  Ideal.span (Set.range fun s : Fin r₀ => (tautMat r₀ n s).det - 1)

/-- Ideal of the representation scheme of `OrientableSurfaceGroup g` into `SL_n` over `𝔽₂`:
generated by the `2g` determinant equations `det(X_s) - 1 = 0` AND all entries of `W - 1`. -/
noncomputable def surfaceSLIdeal (g n : ℕ) : Ideal (MatTuplePoly (2 * g) n) :=
  freeSLIdeal (2 * g) n ⊔
    Ideal.span (Set.range fun p : Fin n × Fin n => (tautSurfaceWord g n - 1) p.1 p.2)

/-- Every maximal ideal of a polynomial ring in finitely many variables over a field has height
equal to the number of variables. -/
private lemma mvPolynomial_height_eq_card {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (M : Ideal (MvPolynomial ι K)) [M.IsMaximal] : M.height = Nat.card ι := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have := ih (M.comap (MvPolynomial.renameEquiv K e).toRingEquiv)
    rw [RingEquiv.height_comap, Nat.card_congr e] at this
    exact this
  | h_empty =>
    have hfield : IsField (MvPolynomial PEmpty K) :=
      (MvPolynomial.isEmptyRingEquiv K PEmpty).toMulEquiv.isField (Field.toIsField K)
    let _ := hfield.toField
    have hbot : M = ⊥ := (Ideal.eq_bot_or_top M).resolve_right Ideal.IsPrime.ne_top'
    simp [hbot]
  | @h_option α _ ih =>
    let e := (MvPolynomial.optionEquivLeft K α).toRingEquiv
    let P : Ideal (Polynomial (MvPolynomial α K)) := M.comap e.symm
    have hP : P.IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
    have hq : (P.comap Polynomial.C).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have hlies : P.LiesOver (P.comap Polynomial.C) := ⟨rfl⟩
    rw [← RingEquiv.height_comap e.symm M, Polynomial.height_eq_height_add_one
      (P.comap Polynomial.C) P, ih (P.comap Polynomial.C), Finite.card_option]
    push_cast
    rfl

/-- Krull height bound at a rational point of a closed subscheme of the space of matrix tuples
cut out by at most `N` equations. -/
private lemma card_le_height_ker_add {r₀ n N : ℕ} (I : Ideal (MatTuplePoly r₀ n))
    (hI : I.spanFinrank ≤ N) (ev : (MatTuplePoly r₀ n ⧸ I) →ₐ[ZMod 2] ZMod 2) :
    ((r₀ * n ^ 2 : ℕ) : ℕ∞) ≤ (RingHom.ker ev.toRingHom).height + N := by
  let M : Ideal (MatTuplePoly r₀ n) :=
    (RingHom.ker ev.toRingHom).comap (Ideal.Quotient.mk I)
  have hsurj : Function.Surjective ev.toRingHom := fun c =>
    ⟨algebraMap (ZMod 2) _ c, ev.commutes c⟩
  have hker : (RingHom.ker ev.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  have hM : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hIM : I ≤ M := fun x hx => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hmap : M.map (Ideal.Quotient.mk I) = RingHom.ker ev.toRingHom :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  have hcard : Nat.card (Fin r₀ × Fin n × Fin n) = r₀ * n ^ 2 := by
    simp [sq]
  calc ((r₀ * n ^ 2 : ℕ) : ℕ∞) = M.height := by rw [mvPolynomial_height_eq_card M, hcard]
    _ ≤ (M.map (Ideal.Quotient.mk I)).height + I.spanFinrank :=
        Ideal.height_le_height_add_spanFinrank_of_le hIM
    _ ≤ (RingHom.ker ev.toRingHom).height + N := by
        rw [hmap]
        gcongr

/-- Cancelling a natural number in an inequality of extended natural numbers. -/
private lemma natCast_le_of_add_le {a b c : ℕ} {h : ℕ∞} (habc : a + c ≤ b)
    (hb : (b : ℕ∞) ≤ h + c) : (a : ℕ∞) ≤ h := by
  have h1 : (a : ℕ∞) + c ≤ h + c := le_trans (by exact_mod_cast habc) hb
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top c)).mp h1

/-- A matrix of determinant one that agrees with the identity away from one diagonal entry
is the identity at that entry too. -/
private lemma apply_eq_one_of_det_eq_one {Q : Type*} [CommRing Q] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) Q) (i₀ : Fin n) (hdet : W.det = 1)
    (hW : ∀ p : Fin n × Fin n, p ≠ (i₀, i₀) → W p.1 p.2 = (1 : Matrix (Fin n) (Fin n) Q) p.1 p.2) :
    W i₀ i₀ = 1 := by
  have hdiag : W = Matrix.diagonal fun i => W i i := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have hp : (i, j) ≠ (i₀, i₀) := fun h =>
        hij ((Prod.ext_iff.mp h).1.trans (Prod.ext_iff.mp h).2.symm)
      rw [Matrix.diagonal_apply_ne _ hij, hW (i, j) hp, Matrix.one_apply_ne hij]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single i₀] at hdet
  · exact hdet
  · intro i _ hi
    rw [hW (i, i) (fun h => hi (Prod.ext_iff.mp h).1), Matrix.one_apply_eq]
  · simp

/-- The generators of the surface ideal with one redundant diagonal equation removed. -/
private def surfaceGens (g n : ℕ) (i₀ : Fin n) : Set (MatTuplePoly (2 * g) n) :=
  (Set.range fun s : Fin (2 * g) => (tautMat (2 * g) n s).det - 1) ∪
    (fun p : Fin n × Fin n => (tautSurfaceWord g n - 1) p.1 p.2) '' {(i₀, i₀)}ᶜ

private lemma surfaceSLIdeal_eq_span (g n : ℕ) (i₀ : Fin n) :
    surfaceSLIdeal g n = Ideal.span (surfaceGens g n i₀) := by
  have hle : Ideal.span (surfaceGens g n i₀) ≤ surfaceSLIdeal g n := by
    rw [surfaceSLIdeal, freeSLIdeal, ← Ideal.span_union]
    exact Ideal.span_mono (Set.union_subset_union_right _ (Set.image_subset_range _ _))
  refine le_antisymm ?_ hle
  set J := Ideal.span (surfaceGens g n i₀) with hJ
  have hdetJ : ∀ s, Ideal.Quotient.mk J (tautMat (2 * g) n s).det = 1 := fun s => by
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl ⟨s, rfl⟩)
  have hentry : ∀ p : Fin n × Fin n, p ≠ (i₀, i₀) → (tautSurfaceWord g n - 1) p.1 p.2 ∈ J :=
    fun p hp => Ideal.subset_span (Or.inr ⟨p, hp, rfl⟩)
  have hdetW : Ideal.Quotient.mk J (tautSurfaceWord g n).det = 1 := by
    let δ : Matrix (Fin n) (Fin n) (MatTuplePoly (2 * g) n) →* (MatTuplePoly (2 * g) n ⧸ J) :=
      (Ideal.Quotient.mk J : _ →* _).comp Matrix.detMonoidHom
    change δ (tautSurfaceWord g n) = 1
    rw [tautSurfaceWord, map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    change Ideal.Quotient.mk J (Matrix.det _) = 1
    simp only [Matrix.det_mul, Matrix.det_adjugate, map_mul, map_pow, hdetJ, one_pow, mul_one]
  have hlast : (tautSurfaceWord g n - 1) i₀ i₀ ∈ J := by
    have key := apply_eq_one_of_det_eq_one
      ((Ideal.Quotient.mk J).mapMatrix (tautSurfaceWord g n)) i₀
      (by rw [← RingHom.map_det, hdetW]) (fun p hp => by
        have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hentry p hp)
        rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, h,
          ← Matrix.map_apply (f := Ideal.Quotient.mk J), ← RingHom.mapMatrix_apply, map_one])
    rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, Matrix.one_apply_eq, map_one,
      sub_eq_zero]
    exact key
  rw [surfaceSLIdeal, freeSLIdeal, ← Ideal.span_union, Ideal.span_le]
  rintro x (⟨s, rfl⟩ | ⟨p, rfl⟩)
  · exact Ideal.subset_span (Or.inl ⟨s, rfl⟩)
  · by_cases hp : p = (i₀, i₀)
    · subst hp
      exact hlast
    · exact hentry p hp

private lemma spanFinrank_surfaceSLIdeal_le (g n : ℕ) (hn : 1 ≤ n) :
    (surfaceSLIdeal g n).spanFinrank ≤ 2 * g + (n ^ 2 - 1) := by
  have hfin : (surfaceGens g n ⟨0, hn⟩).Finite :=
    (Set.finite_range _).union (Set.toFinite _)
  rw [surfaceSLIdeal_eq_span g n ⟨0, hn⟩]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite hfin).trans ?_
  refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    simp [Set.ncard_univ]
  · refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_compl, Set.ncard_singleton]
    simp [sq]

/-- **Piece P3a (Free Model Representation-Ring Height Bound, No Smoothness Needed):**
Let `T := MatTuplePoly r₀ n ⧸ freeSLIdeal r₀ n` (`n ≥ 1`). Every `𝔽₂`-rational maximal ideal
`t : Ideal T` (arising as the kernel of an `𝔽₂`-algebra map `T →ₐ[ZMod 2] ZMod 2`) satisfies
**`((r₀ * (n ^ 2 - 1) : ℕ) : WithBot ℕ∞) ≤ t.height`** (i.e. `r₀ * (n² - 1) ≤ t.height`)! -/
theorem freeSLRing_f2_point_height_ge
    (r₀ n : ℕ) (hn : 1 ≤ n)
    (ev : (MatTuplePoly r₀ n ⧸ freeSLIdeal r₀ n) →ₐ[ZMod 2] ZMod 2) :
    ((r₀ * (n ^ 2 - 1) : ℕ) : ℕ∞) ≤ (RingHom.ker ev.toRingHom).height := by
  have hrank : (freeSLIdeal r₀ n).spanFinrank ≤ r₀ := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    simp [Set.ncard_univ]
  refine natCast_le_of_add_le (c := r₀) (b := r₀ * n ^ 2) ?_ (card_le_height_ker_add _ hrank ev)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.one_le_pow 2 n hn)
  rw [hk, Nat.add_sub_cancel_left]
  exact le_of_eq (by ring)

/-- **Piece P3b (Surface Model Representation-Ring Height Bound via `det W = 1`, No Smoothness Needed):**
Let `T := MatTuplePoly (2 * g) n ⧸ surfaceSLIdeal g n` (`n ≥ 1`, `g ≥ 1`). Every `𝔽₂`-rational
maximal ideal `t : Ideal T` (kernel of `ev : T →ₐ[ZMod 2] ZMod 2`) satisfies
**`(((2 * g - 1) * (n ^ 2 - 1) : ℕ) : ℕ∞) ≤ t.height`**!
(Key trick: modulo the `2g` determinant equations, `det W = 1`, so the `(0, 0)` entry of `W - 1`
lies in the ideal generated by the `n² - 1` OTHER entries of `W - 1`! Thus `surfaceSLIdeal g n`
is generated by at most `2g + (n² - 1)` elements, giving height `≥ 2g n² - 2g - (n² - 1) = (2g - 1)(n² - 1)`
by Krull's height theorem alone!) -/
theorem surfaceSLRing_f2_point_height_ge
    (g n : ℕ) (hg : 1 ≤ g) (hn : 1 ≤ n)
    (ev : (MatTuplePoly (2 * g) n ⧸ surfaceSLIdeal g n) →ₐ[ZMod 2] ZMod 2) :
    (((2 * g - 1) * (n ^ 2 - 1) : ℕ) : ℕ∞) ≤ (RingHom.ker ev.toRingHom).height := by
  refine natCast_le_of_add_le (c := 2 * g + (n ^ 2 - 1)) (b := 2 * g * n ^ 2) ?_
    (card_le_height_ker_add _ (spanFinrank_surfaceSLIdeal_le g n hn) ev)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.one_le_pow 2 n hn)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2 * g by omega)
  rw [hk, hl, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact le_of_eq (by ring)

/-- **Textbook Affine Lang–Weil Lower Bound & Standard Upper Bound over `𝔽₂` (`[LW, TaoLW Thm 9.0.3]`):**
1. For any prime ideal `p` of a finitely generated `𝔽₂`-algebra `S` with `ringKrullDim (S ⧸ p) = c`,
   there exists a common field-of-definition degree `e ≥ 1` such that along `q = 2 ^ (e * (a + 1))`,
   the point count `#(S ⧸ p →ₐ[ZMod 2] GaloisField 2 (e * (a + 1))) / q ^ c` is eventually `≥ 3/4`
   (in fact has `liminf ≥ 1` — we state the exact textbook `∀ ε > 0, ∀ᶠ a, 1 - ε ≤ ...` form!).
2. For any finitely generated `𝔽₂`-algebra `S'` with `ringKrullDim S' ≤ c` (`c : ℕ`), there exists
   `C ≥ 0` such that `#(S' →ₐ[ZMod 2] GaloisField 2 (a + 1)) ≤ C * (2 ^ (a + 1)) ^ c` for all `a`. -/
def AffineLangWeilInput : Prop :=
  (∀ (S : Type) [CommRing S] [Algebra (ZMod 2) S] [Algebra.FiniteType (ZMod 2) S]
    (p : Ideal S) [p.IsPrime] (c : ℕ),
    ringKrullDim (S ⧸ p) = (c : WithBot ℕ∞) →
    ∃ e : ℕ, 1 ≤ e ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ a : ℕ in atTop,
          1 - ε ≤
            (Nat.card ((S ⧸ p) →ₐ[ZMod 2] GaloisField 2 (e * (a + 1))) : ℝ) /
              ((2 : ℝ) ^ (e * (a + 1))) ^ c) ∧
  (∀ (S' : Type) [CommRing S'] [Algebra (ZMod 2) S'] [Algebra.FiniteType (ZMod 2) S']
    (c : ℕ),
    ringKrullDim S' ≤ (c : WithBot ℕ∞) →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℕ,
        (Nat.card (S' →ₐ[ZMod 2] GaloisField 2 (a + 1)) : ℝ) ≤
          C * ((2 : ℝ) ^ (a + 1)) ^ c)

/-- Below a prime of height at least `D` there is a prime of coheight at least `D`. -/
private lemma exists_le_coheight {R : Type*} [CommRing R] (m : PrimeSpectrum R) {D : ℕ}
    (hD : (D : ℕ∞) ≤ m.asIdeal.height) :
    ∃ p : PrimeSpectrum R, p ≤ m ∧ (D : ℕ∞) ≤ Order.coheight p := by
  rw [PrimeSpectrum.height_eq_orderHeight] at hD
  obtain ⟨l, hlast, hlen⟩ := Order.exists_series_of_le_height m hD
  refine ⟨l.head, hlast ▸ l.head_le_last, ?_⟩
  rw [← hlen]
  exact Order.length_le_coheight_head

private lemma ringKrullDim_quotient_eq_coheight {R : Type*} [CommRing R] (p : PrimeSpectrum R) :
    ringKrullDim (R ⧸ p.asIdeal) = (Order.coheight p : WithBot ℕ∞) := by
  have hset : PrimeSpectrum.zeroLocus (p.asIdeal : Set R) = Set.Ici p := by
    ext q
    rfl
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici, hset]

/-- Two distinct primes of the same coheight `D` have a sum of strictly smaller dimension. -/
private lemma ringKrullDim_quotient_sup_lt {R : Type*} [CommRing R] {p₀ p₁ : PrimeSpectrum R}
    {D : ℕ} (hne : p₀ ≠ p₁) (h₀ : Order.coheight p₀ = D) (h₁ : Order.coheight p₁ = D) :
    ringKrullDim (R ⧸ (p₀.asIdeal ⊔ p₁.asIdeal)) < (D : WithBot ℕ∞) := by
  have hself : ¬ ((D : ℕ∞) + 1 ≤ D) := by
    exact_mod_cast Nat.not_succ_le_self D
  rw [ringKrullDim_quotient]
  refine Order.krullDim_lt_coe_iff.mpr fun l => ?_
  have hmem : p₀.asIdeal ⊔ p₁.asIdeal ≤ l.head.1.asIdeal := l.head.2
  have hle₀ : p₀ ≤ l.head.1 := le_sup_left.trans hmem
  have hle₁ : p₁ ≤ l.head.1 := le_sup_right.trans hmem
  have hlt : p₀ < l.head.1 := by
    refine lt_of_le_of_ne hle₀ fun h => hself ?_
    have hlt' : p₁ < p₀ := lt_of_le_of_ne (h ▸ hle₁) hne.symm
    simpa only [h₀, h₁] using Order.coheight_add_one_le hlt'
  have hlen : (l.length : ℕ∞) ≤ Order.coheight l.head.1 :=
    Order.length_le_coheight (p := l.map Subtype.val fun _ _ h => h) le_rfl
  have hbound : (l.length : ℕ∞) + 1 ≤ D :=
    (add_le_add_left hlen 1).trans (h₀ ▸ Order.coheight_add_one_le hlt)
  exact_mod_cast hbound

/-- Number of points over the field with `2 ^ d` elements, normalized by `(2 ^ d) ^ D`. -/
private noncomputable def pointRatio (A : Type) [CommRing A] [Algebra (ZMod 2) A] (D d : ℕ) : ℝ :=
  (Nat.card (A →ₐ[ZMod 2] GaloisField 2 d) : ℝ) / ((2 : ℝ) ^ d) ^ D

private lemma pointRatio_nonneg (A : Type) [CommRing A] [Algebra (ZMod 2) A] (D d : ℕ) :
    0 ≤ pointRatio A D d := by
  unfold pointRatio
  positivity

/-- A finitely generated algebra has only finitely many points over a finite field. -/
private lemma finite_algHom (S F : Type) [CommRing S] [Algebra (ZMod 2) S]
    [Algebra.FiniteType (ZMod 2) S] [Field F] [Algebra (ZMod 2) F] [Finite F] :
    Finite (S →ₐ[ZMod 2] F) := by
  obtain ⟨s, hs⟩ := (‹Algebra.FiniteType (ZMod 2) S›).out
  refine Finite.of_injective (fun f : S →ₐ[ZMod 2] F => fun x : s => f x) fun f f' h => ?_
  exact AlgHom.ext_of_adjoin_eq_top hs fun x hx => congrFun h ⟨x, hx⟩

private lemma comp_mk_injective {S F : Type} [CommRing S] [Algebra (ZMod 2) S]
    [Field F] [Algebra (ZMod 2) F] (I : Ideal S) :
    Function.Injective fun f : (S ⧸ I) →ₐ[ZMod 2] F => f.comp (Ideal.Quotient.mkₐ (ZMod 2) I) :=
  fun _ _ h => (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective (ZMod 2) I)).mp h

private lemma card_quotient_algHom {S F : Type} [CommRing S] [Algebra (ZMod 2) S]
    [Field F] [Algebra (ZMod 2) F] (I : Ideal S) :
    Nat.card ((S ⧸ I) →ₐ[ZMod 2] F) = {f : S →ₐ[ZMod 2] F | I ≤ RingHom.ker f}.ncard := by
  rw [← Nat.card_range_of_injective (comp_mk_injective I), Nat.card_coe_set_eq]
  congr 1
  ext f
  constructor
  · rintro ⟨f', rfl⟩ x hx
    rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · exact fun hf => ⟨Ideal.Quotient.liftₐ I f fun a ha => hf ha, Ideal.Quotient.liftₐ_comp I f _⟩

/-- Inclusion–exclusion for points on two closed subschemes. -/
private lemma card_add_card_le {S F : Type} [CommRing S] [Algebra (ZMod 2) S]
    [Field F] [Algebra (ZMod 2) F] [Finite (S →ₐ[ZMod 2] F)] (I J : Ideal S) :
    Nat.card ((S ⧸ I) →ₐ[ZMod 2] F) + Nat.card ((S ⧸ J) →ₐ[ZMod 2] F) ≤
      Nat.card (S →ₐ[ZMod 2] F) + Nat.card ((S ⧸ (I ⊔ J)) →ₐ[ZMod 2] F) := by
  have hinter : {f : S →ₐ[ZMod 2] F | I ⊔ J ≤ RingHom.ker f} =
      {f | I ≤ RingHom.ker f} ∩ {f | J ≤ RingHom.ker f} :=
    Set.ext fun f => sup_le_iff (a := I) (b := J) (c := RingHom.ker f)
  rw [card_quotient_algHom, card_quotient_algHom, card_quotient_algHom, hinter,
    ← Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _), ← Set.ncard_univ]
  exact Nat.add_le_add_right (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)) _

private lemma pointRatio_add_le {S : Type} [CommRing S] [Algebra (ZMod 2) S]
    [Algebra.FiniteType (ZMod 2) S] (I J : Ideal S) (D d : ℕ) :
    pointRatio (S ⧸ I) D d + pointRatio (S ⧸ J) D d ≤
      pointRatio S D d + pointRatio (S ⧸ (I ⊔ J)) D d := by
  have hfin : Finite (S →ₐ[ZMod 2] GaloisField 2 d) := finite_algHom S _
  unfold pointRatio
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_add_card_le (F := GaloisField 2 d) I J

/-- The normalized number of points of an algebra of dimension less than `D` tends to zero. -/
private lemma tendsto_pointRatio_zero (hLW : AffineLangWeilInput)
    (A : Type) [CommRing A] [Algebra (ZMod 2) A] [Algebra.FiniteType (ZMod 2) A] {D : ℕ}
    (hdim : ringKrullDim A < (D : WithBot ℕ∞)) :
    Tendsto (fun d : ℕ => pointRatio A D d) atTop (nhds 0) := by
  cases D with
  | zero =>
    have hsub : Subsingleton A := by
      by_contra h
      have := not_subsingleton_iff_nontrivial.mp h
      exact absurd ringKrullDim_nonneg_of_nontrivial (not_le.mpr (by simpa using hdim))
    have hzero : ∀ d : ℕ, pointRatio A 0 d = 0 := fun d => by
      have : IsEmpty (A →ₐ[ZMod 2] GaloisField 2 d) := ⟨fun f => one_ne_zero (α := GaloisField 2 d)
        (by rw [← map_one f, Subsingleton.elim (1 : A) 0, map_zero])⟩
      simp [pointRatio]
    simp [hzero]
  | succ c =>
    have hle : ringKrullDim A ≤ (c : WithBot ℕ∞) :=
      ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast hdim)
    obtain ⟨C, hC, hbound⟩ := hLW.2 A c hle
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun a : ℕ => C * (1 / 2 : ℝ) ^ (a + 1)) atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul C
      rw [mul_zero] at h
      exact (tendsto_add_atTop_iff_nat (f := fun a : ℕ => C * (1 / 2 : ℝ) ^ a) 1).mpr h
    refine squeeze_zero (fun a => pointRatio_nonneg _ _ _) (fun a => ?_) hlim
    unfold pointRatio
    have hq : (0 : ℝ) < 2 ^ (a + 1) := by positivity
    rw [div_le_iff₀ (by positivity)]
    refine (hbound a).trans (le_of_eq ?_)
    rw [pow_succ ((2 : ℝ) ^ (a + 1)) c, one_div, inv_pow]
    field_simp

/-- A point count of order `q ^ D` forces every irreducible closed subscheme to have dimension
at most `D`. -/
private lemma dim_le_of_tendsto (hLW : AffineLangWeilInput)
    (S : Type) [CommRing S] [Algebra (ZMod 2) S] [Algebra.FiniteType (ZMod 2) S] {D c : ℕ}
    (hcount : Tendsto (fun d : ℕ => pointRatio S D d) atTop (nhds 1))
    (p : Ideal S) [p.IsPrime] (hp : ringKrullDim (S ⧸ p) = (c : WithBot ℕ∞)) : c ≤ D := by
  by_contra! hDc
  obtain ⟨e, he, hlow⟩ := hLW.1 S p c hp
  have hd : Tendsto (fun a : ℕ => e * (a + 1)) atTop atTop :=
    tendsto_atTop_mono (fun a => (Nat.le_succ a).trans (Nat.le_mul_of_pos_left _ he)) tendsto_id
  have hupper := (hcount.comp hd).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨a, ha₁, ha₂, ha₃⟩ :=
    ((hlow (1 / 2) (by norm_num)).and (hupper.and (hd.eventually_ge_atTop 2))).exists
  have hfin : Finite (S →ₐ[ZMod 2] GaloisField 2 (e * (a + 1))) := finite_algHom S _
  have hcard : (Nat.card ((S ⧸ p) →ₐ[ZMod 2] GaloisField 2 (e * (a + 1))) : ℝ) ≤
      Nat.card (S →ₐ[ZMod 2] GaloisField 2 (e * (a + 1))) := by
    exact_mod_cast Nat.card_le_card_of_injective _ (comp_mk_injective p)
  simp only [Function.comp_apply, pointRatio] at ha₂
  have hq4 : (4 : ℝ) ≤ 2 ^ (e * (a + 1)) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e * (a + 1)) := pow_le_pow_right₀ (by norm_num) ha₃
  set q : ℝ := 2 ^ (e * (a + 1)) with hq
  have hq0 : 0 < q := by linarith
  rw [le_div_iff₀ (by positivity)] at ha₁
  rw [div_lt_iff₀ (by positivity)] at ha₂
  have hpow : q ^ D * 4 ≤ q ^ c :=
    calc q ^ D * 4 ≤ q ^ D * q := by gcongr
      _ = q ^ (D + 1) := (pow_succ q D).symm
      _ ≤ q ^ c := pow_le_pow_right₀ (by linarith) hDc
  linarith

/-- The lower Lang–Weil bound for a prime of coheight `D`, in terms of `pointRatio`. -/
private lemma exists_pointRatio_ge (hLW : AffineLangWeilInput)
    (S : Type) [CommRing S] [Algebra (ZMod 2) S] [Algebra.FiniteType (ZMod 2) S] {D : ℕ}
    (p : Ideal S) [p.IsPrime] (hp : ringKrullDim (S ⧸ p) = (D : WithBot ℕ∞)) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ A : ℕ, ∀ b : ℕ, A < b → 3 / 4 ≤ pointRatio (S ⧸ p) D (e * b) := by
  obtain ⟨e, he, hlow⟩ := hLW.1 S p D hp
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hlow (1 / 4) (by norm_num))
  refine ⟨e, he, A, fun b hb => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have h := hA a (by omega)
  unfold pointRatio
  linarith

/-- The dimension of a quotient of a finitely generated algebra by a prime is finite. -/
private lemma exists_ringKrullDim_quotient_eq (S : Type) [CommRing S] [Algebra (ZMod 2) S]
    [Algebra.FiniteType (ZMod 2) S] (p : PrimeSpectrum S) :
    ∃ c : ℕ, Order.coheight p = c := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    ‹Algebra.FiniteType (ZMod 2) S›
  have h : (Order.coheight p : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    calc (Order.coheight p : WithBot ℕ∞) ≤ ringKrullDim S := Order.coheight_le_krullDim p
      _ ≤ ringKrullDim (MvPolynomial (Fin n) (ZMod 2)) :=
          ringKrullDim_le_of_surjective f.toRingHom hf
      _ = n := by simp
  have h' : Order.coheight p ≤ (n : ℕ∞) := by exact_mod_cast h
  exact ⟨_, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h')).symm⟩

/-- **Piece P5 (Uniqueness of Top-Dimensional Prime & Final Lemma 2.2 Contradiction):**
Let `S` be a finitely generated `𝔽₂`-algebra whose point count satisfies
`#(S →ₐ[ZMod 2] GaloisField 2 (a + 1)) / (2 ^ (a + 1)) ^ D → 1` (`a → ∞`).
Assuming `AffineLangWeilInput` (`[LW, TaoLW Thm 9.0.3]`):
If `I : Ideal S`, `m₀ m₁ : Ideal S` are maximal ideals with `I ≤ m₀`, `¬ I ≤ m₁`,
`(D : ℕ∞) ≤ m₁.height` in `S`, and `(D : ℕ∞) ≤ (m₀.map (Ideal.Quotient.mk I)).height` in `S ⧸ I`,
then **`False`**! -/
theorem lemma22_unique_top_prime_contradiction
    (hLW : AffineLangWeilInput)
    (S : Type) [CommRing S] [Algebra (ZMod 2) S] [Algebra.FiniteType (ZMod 2) S]
    (D : ℕ)
    (hcount : Tendsto
      (fun a : ℕ =>
        (Nat.card (S →ₐ[ZMod 2] GaloisField 2 (a + 1)) : ℝ) / ((2 : ℝ) ^ (a + 1)) ^ D)
      atTop (nhds 1))
    (I m₀ m₁ : Ideal S) [m₀.IsMaximal] [m₁.IsMaximal]
    (hIm₀ : I ≤ m₀) (hnotIm₁ : ¬ I ≤ m₁)
    (hm₁_ht : (D : ℕ∞) ≤ m₁.height)
    (hm₀_ht : (D : ℕ∞) ≤ (m₀.map (Ideal.Quotient.mk I)).height) :
    False := by
  have hcount' : Tendsto (fun d : ℕ => pointRatio S D d) atTop (nhds 1) :=
    (tendsto_add_atTop_iff_nat 1).mp hcount
  -- a prime of coheight at least `D` has coheight exactly `D`
  have hcoheight : ∀ p : PrimeSpectrum S, (D : ℕ∞) ≤ Order.coheight p → Order.coheight p = D := by
    intro p hp
    obtain ⟨c, hc⟩ := exists_ringKrullDim_quotient_eq S p
    have hcD : c ≤ D := dim_le_of_tendsto hLW S hcount' p.asIdeal
      (by rw [ringKrullDim_quotient_eq_coheight, hc]; rfl)
    exact le_antisymm (hc ▸ by exact_mod_cast hcD) hp
  obtain ⟨p₁, hp₁m, hp₁⟩ := exists_le_coheight ⟨m₁, inferInstance⟩ hm₁_ht
  have hprime : (m₀.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hIm₀
  obtain ⟨p, -, hp⟩ := exists_le_coheight ⟨m₀.map (Ideal.Quotient.mk I), hprime⟩ hm₀_ht
  let p₀ : PrimeSpectrum S := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
  have hmono : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
    Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
      (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  have hp₀ : (D : ℕ∞) ≤ Order.coheight p₀ :=
    hp.trans (Order.coheight_le_coheight_apply_of_strictMono _ hmono p)
  have hIp₀ : I ≤ p₀.asIdeal := fun x hx => by
    change Ideal.Quotient.mk I x ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hne : p₀ ≠ p₁ := fun h => hnotIm₁ (hIp₀.trans (h ▸ hp₁m))
  have h₀ := hcoheight p₀ hp₀
  have h₁ := hcoheight p₁ hp₁
  have hJ := tendsto_pointRatio_zero hLW (S ⧸ (p₀.asIdeal ⊔ p₁.asIdeal))
    (ringKrullDim_quotient_sup_lt hne h₀ h₁)
  obtain ⟨e₀, he₀, A₀, hA₀⟩ := exists_pointRatio_ge hLW S p₀.asIdeal (D := D)
    (by rw [ringKrullDim_quotient_eq_coheight, h₀]; rfl)
  obtain ⟨e₁, he₁, A₁, hA₁⟩ := exists_pointRatio_ge hLW S p₁.asIdeal (D := D)
    (by rw [ringKrullDim_quotient_eq_coheight, h₁]; rfl)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((hcount'.eventually (gt_mem_nhds (show (1 : ℝ) < 5 / 4 by norm_num))).and
      (hJ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))))
  -- a common multiple of both field degrees, beyond all thresholds
  let k := A₀ + A₁ + B + 1
  have hk₀ : k ≤ e₁ * k := Nat.le_mul_of_pos_left k he₁
  have hk₁ : k ≤ e₀ * k := Nat.le_mul_of_pos_left k he₀
  have hk : k ≤ e₀ * (e₁ * k) := hk₀.trans (Nat.le_mul_of_pos_left _ he₀)
  have r₀ := hA₀ (e₁ * k) (by omega)
  have r₁ := hA₁ (e₀ * k) (by omega)
  rw [Nat.mul_left_comm] at r₁
  obtain ⟨rS, rJ⟩ := hB (e₀ * (e₁ * k)) (by omega)
  have hsum := pointRatio_add_le p₀.asIdeal p₁.asIdeal D (e₀ * (e₁ * k))
  linarith

end BridsonSeifertProfinite.Proofs
