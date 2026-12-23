-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import BridsonSeifertProfinite.Proofs.Section2Main
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix
open Filter Topology

/-! ### 100% Unconditional Lemma 2.3 via Fox Derivatives and Shapiro's Lemma -/

/-- `ℚ`-vector space `Hom(N, ℚ)`. For finitely generated `N` its dimension is the rational first Betti number `b₁(N; ℚ)`. -/
abbrev HomToRat (N : Type*) [Group N] := Additive (N →* Multiplicative ℚ)

noncomputable instance instModuleRatHomToRat (N : Type*) [Group N] :
    Module ℚ (HomToRat N) where
  smul c f := Additive.ofMul
    { toFun := fun n => Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul f n))
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [map_mul, toAdd_mul, mul_add, ofAdd_add] }
  one_smul f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd (1 * Multiplicative.toAdd (Additive.toMul f n)) = Additive.toMul f n
    simp
  mul_smul c d f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd ((c * d) * Multiplicative.toAdd (Additive.toMul f n)) =
      Multiplicative.ofAdd (c * (d * Multiplicative.toAdd (Additive.toMul f n)))
    rw [mul_assoc]
  smul_zero c := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd (c * 0) = 1
    simp
  smul_add c f g := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd (c * (Multiplicative.toAdd (Additive.toMul f n) +
      Multiplicative.toAdd (Additive.toMul g n))) =
      Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul f n)) *
      Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul g n))
    rw [mul_add, ofAdd_add]
  add_smul c d f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd ((c + d) * Multiplicative.toAdd (Additive.toMul f n)) =
      Multiplicative.ofAdd (c * Multiplicative.toAdd (Additive.toMul f n)) *
      Multiplicative.ofAdd (d * Multiplicative.toAdd (Additive.toMul f n))
    rw [add_mul, ofAdd_add]
  zero_smul f := by
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd (0 * Multiplicative.toAdd (Additive.toMul f n)) = 1
    simp

/-- `Module.finrank` of `Hom(N, ℚ)` over `ℚ`. For finitely generated `N` this is the dimension, the rational first Betti number `b₁(N; ℚ)`. -/
noncomputable def rationalB1 (N : Type*) [Group N] : ℕ :=
  Module.finrank ℚ (HomToRat N)

/-- Homological rational first Betti number using the standard tensor-product description
of rational `H₁`: `Module.finrank ℚ (ℚ ⊗_ℤ N^{ab})` (finite-dimensional for f.g. `N`,
where `Module.finrank` agrees with the full vector-space dimension `b₁(N; ℚ)`). -/
noncomputable def homologicalB1 (N : Type*) [Group N] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Abelianization N)))

/-- Exact `Module.finrank` equality between `Hom(N, ℚ)` and the standard tensor-product
description `ℚ ⊗_ℤ N^{ab}` of rational `H₁` (valid for every group `N` at the level of
`Module.finrank`, and matching the true vector-space dimension whenever `N` is finitely
generated, in particular for every finite-index subgroup of a finitely presented group). -/
theorem rationalB1_eq_homologicalB1 (N : Type*) [Group N] :
    rationalB1 N = homologicalB1 N := by
  let e1 : HomToRat N ≃ₗ[ℚ] (Additive (Abelianization N) →ₗ[ℤ] ℚ) :=
    { toFun := fun φ =>
        AddMonoidHom.toIntLinearMap
          { toFun := fun x =>
              Multiplicative.toAdd (Abelianization.lift (Additive.toMul φ) (Additive.toMul x))
            map_zero' := by
              change Multiplicative.toAdd (Abelianization.lift (Additive.toMul φ) 1) = 0
              simp
            map_add' := fun x y => by
              change Multiplicative.toAdd
                (Abelianization.lift (Additive.toMul φ) (Additive.toMul x * Additive.toMul y)) = _
              rw [map_mul, toAdd_mul] }
      invFun := fun ψ =>
        Additive.ofMul
          { toFun := fun n => Multiplicative.ofAdd (ψ (Additive.ofMul (Abelianization.of n)))
            map_one' := by
              change Multiplicative.ofAdd (ψ (Additive.ofMul (Abelianization.of (1 : N)))) = 1
              rw [map_one]
              change Multiplicative.ofAdd (ψ 0) = 1
              rw [map_zero]; rfl
            map_mul' := fun a b => by
              rw [map_mul]
              change Multiplicative.ofAdd
                (ψ (Additive.ofMul (Abelianization.of a) + Additive.ofMul (Abelianization.of b))) = _
              rw [map_add, ofAdd_add] }
      left_inv := fun φ => by
        apply Additive.toMul.injective; apply MonoidHom.ext; intro n
        change Multiplicative.ofAdd
          (Multiplicative.toAdd (Abelianization.lift (Additive.toMul φ) (Abelianization.of n))) =
          Additive.toMul φ n
        simp
      right_inv := fun ψ => by
        ext x
        change Multiplicative.toAdd (Abelianization.lift
          { toFun := fun n => Multiplicative.ofAdd (ψ (Additive.ofMul (Abelianization.of n)))
            map_one' := _
            map_mul' := _ } (Additive.toMul x)) = ψ x
        obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
        have hx : x = Additive.ofMul (Abelianization.of n) := by
          apply Additive.toMul.injective; exact hn.symm
        rw [hx]
        change Multiplicative.toAdd (Abelianization.lift _ (Abelianization.of n)) = _
        simp
      map_add' := fun φ₁ φ₂ => by
        ext x
        change Multiplicative.toAdd
          (Abelianization.lift (Additive.toMul (φ₁ + φ₂)) (Additive.toMul x)) =
          Multiplicative.toAdd (Abelianization.lift (Additive.toMul φ₁) (Additive.toMul x)) +
          Multiplicative.toAdd (Abelianization.lift (Additive.toMul φ₂) (Additive.toMul x))
        obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
        have h : Additive.toMul x = Abelianization.of n := hn.symm
        rw [h]; simp
      map_smul' := fun c φ => by
        ext x
        change Multiplicative.toAdd
          (Abelianization.lift (Additive.toMul (c • φ)) (Additive.toMul x)) =
          c * Multiplicative.toAdd (Abelianization.lift (Additive.toMul φ) (Additive.toMul x))
        obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
        have h : Additive.toMul x = Abelianization.of n := hn.symm
        rw [h]; simp; rfl }
  let e2 : (Additive (Abelianization N) →ₗ[ℤ] ℚ) ≃ₗ[ℚ]
      Module.Dual ℚ (TensorProduct ℤ ℚ (Additive (Abelianization N))) :=
    LinearMap.liftBaseChangeEquiv ℚ
  calc rationalB1 N = Module.finrank ℚ (HomToRat N) := rfl
    _ = Module.finrank ℚ (Module.Dual ℚ (TensorProduct ℤ ℚ (Additive (Abelianization N)))) :=
        LinearEquiv.finrank_eq (e1.trans e2)
    _ = Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Abelianization N))) :=
        Subspace.dual_finrank_eq

/-! ### Fox Derivatives over `ℤ[J]` via Twisted Semidirect Product -/

@[ext]
private structure FoxGroup (J : Type*) (m : ℕ) where
  g : J
  v : Fin m → MonoidAlgebra ℤ J

private noncomputable instance instGroupFoxGroup (J : Type*) [Group J] (m : ℕ) :
    Group (FoxGroup J m) where
  mul x y := ⟨x.g * y.g, fun i => x.v i + MonoidAlgebra.single x.g 1 * y.v i⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.g⁻¹, fun i => -(MonoidAlgebra.single x.g⁻¹ 1 * x.v i)⟩
  mul_assoc x y z := by
    apply FoxGroup.ext
    · exact mul_assoc x.g y.g z.g
    · funext i
      change x.v i + MonoidAlgebra.single x.g 1 * y.v i +
          MonoidAlgebra.single (x.g * y.g) 1 * z.v i =
        x.v i + MonoidAlgebra.single x.g 1 * (y.v i + MonoidAlgebra.single y.g 1 * z.v i)
      simp only [mul_add, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one, add_assoc]
  one_mul x := by
    apply FoxGroup.ext
    · exact one_mul x.g
    · funext i
      change (0 : MonoidAlgebra ℤ J) + MonoidAlgebra.single (1 : J) (1 : ℤ) * x.v i = x.v i
      rw [zero_add, ← MonoidAlgebra.one_def, one_mul]
  mul_one x := by
    apply FoxGroup.ext
    · exact mul_one x.g
    · funext i
      change x.v i + MonoidAlgebra.single x.g (1 : ℤ) * 0 = x.v i
      simp
  inv_mul_cancel x := by
    apply FoxGroup.ext
    · exact inv_mul_cancel x.g
    · funext i
      change -(MonoidAlgebra.single x.g⁻¹ (1 : ℤ) * x.v i) +
        MonoidAlgebra.single x.g⁻¹ (1 : ℤ) * x.v i = 0
      exact neg_add_cancel _

/-- Fox derivative `∂w / ∂x_i ∈ ℤ[J]` for a word `w ∈ FreeGroup (Fin m)` mapped into `J = PresentedGroup R`. -/
private noncomputable def foxDeriv {m : ℕ} {R : Set (FreeGroup (Fin m))}
    (w : FreeGroup (Fin m)) (i : Fin m) : MonoidAlgebra ℤ (PresentedGroup R) :=
  (FreeGroup.lift
    (fun j : Fin m => (⟨PresentedGroup.of j, fun k => if k = j then 1 else 0⟩ :
      FoxGroup (PresentedGroup R) m)) w).v i

/-! ### Twisted Derivation Group `J ⋉ (J ⧸ N → ℚ)` and Exact Matrix-Action Match -/

@[ext]
private structure DerGroup (J : Type*) [Group J] (N : Subgroup J) [N.Normal] where
  g : J
  f : (J ⧸ N) → ℚ

private def derAct {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (g : J) (f : (J ⧸ N) → ℚ) : (J ⧸ N) → ℚ :=
  fun q => f ((QuotientGroup.mk g)⁻¹ * q)

private lemma derAct_one {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (f : (J ⧸ N) → ℚ) : derAct (N := N) (1 : J) f = f := by
  funext q; simp [derAct]

private lemma derAct_mul {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (g h : J) (f : (J ⧸ N) → ℚ) :
    derAct (N := N) (g * h) f = derAct g (derAct h f) := by
  funext q; simp [derAct, mul_inv_rev, mul_assoc]

private lemma derAct_add {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (g : J) (f₁ f₂ : (J ⧸ N) → ℚ) :
    derAct (N := N) g (f₁ + f₂) = derAct g f₁ + derAct g f₂ := rfl

private lemma derAct_zero {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (g : J) : derAct (N := N) g 0 = 0 := rfl

private instance instGroupDerGroup (J : Type*) [Group J] (N : Subgroup J) [N.Normal] :
    Group (DerGroup J N) where
  mul x y := ⟨x.g * y.g, x.f + derAct x.g y.f⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.g⁻¹, -derAct x.g⁻¹ x.f⟩
  mul_assoc x y z := by
    apply DerGroup.ext
    · exact mul_assoc x.g y.g z.g
    · change x.f + derAct x.g y.f + derAct (x.g * y.g) z.f =
        x.f + derAct x.g (y.f + derAct y.g z.f)
      rw [derAct_add, derAct_mul, add_assoc]
  one_mul x := by
    apply DerGroup.ext
    · exact one_mul x.g
    · change 0 + derAct (1 : J) x.f = x.f
      rw [derAct_one, zero_add]
  mul_one x := by
    apply DerGroup.ext
    · exact mul_one x.g
    · change x.f + derAct x.g 0 = x.f
      rw [derAct_zero, add_zero]
  inv_mul_cancel x := by
    apply DerGroup.ext
    · exact inv_mul_cancel x.g
    · change -derAct x.g⁻¹ x.f + derAct x.g⁻¹ x.f = 0
      exact neg_add_cancel _

/-- Action of `a ∈ ℤ[J]` on `f : (J ⧸ N) → ℚ` by `∑ c_g g • f`. -/
private noncomputable def algAct {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (a : MonoidAlgebra ℤ J) (f : (J ⧸ N) → ℚ) : (J ⧸ N) → ℚ :=
  fun q => ∑ g ∈ a.coeff.support, (a.coeff g : ℚ) * f ((QuotientGroup.mk g)⁻¹ * q)

private lemma algAct_zero {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (f : (J ⧸ N) → ℚ) : algAct (N := N) 0 f = 0 := by
  funext q; simp [algAct]

private lemma algAct_one {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (f : (J ⧸ N) → ℚ) : algAct (N := N) 1 f = f := by
  funext q; simp [algAct, MonoidAlgebra.one_def]

private lemma algAct_add {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (a b : MonoidAlgebra ℤ J) (f : (J ⧸ N) → ℚ) :
    algAct (N := N) (a + b) f = algAct a f + algAct b f := by
  funext q
  simp only [algAct, Pi.add_apply]
  let S := a.coeff.support ∪ b.coeff.support
  have h1 : ∑ g ∈ (a + b).coeff.support, ((a + b).coeff g : ℚ) * f ((QuotientGroup.mk g)⁻¹ * q) =
      ∑ g ∈ S, ((a.coeff g + b.coeff g : ℤ) : ℚ) * f ((QuotientGroup.mk g)⁻¹ * q) := by
    refine Finset.sum_subset (fun g hg => ?_) (fun g _ hg => ?_)
    · rw [Finsupp.mem_support_iff] at hg
      by_contra hnot
      simp only [S, Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hnot
      exact hg (by simp [hnot.1, hnot.2])
    · rw [Finsupp.mem_support_iff, not_not] at hg
      simp only [MonoidAlgebra.coeff_add] at hg
      simp [hg]
  have h2 : ∑ g ∈ a.coeff.support, (a.coeff g : ℚ) * f ((QuotientGroup.mk g)⁻¹ * q) =
      ∑ g ∈ S, (a.coeff g : ℚ) * f ((QuotientGroup.mk g)⁻¹ * q) :=
    Finset.sum_subset Finset.subset_union_left fun g _ hg => by
      rw [Finsupp.mem_support_iff, not_not] at hg; simp [hg]
  have h3 : ∑ g ∈ b.coeff.support, (b.coeff g : ℚ) * f ((QuotientGroup.mk g)⁻¹ * q) =
      ∑ g ∈ S, (b.coeff g : ℚ) * f ((QuotientGroup.mk g)⁻¹ * q) :=
    Finset.sum_subset Finset.subset_union_right fun g _ hg => by
      rw [Finsupp.mem_support_iff, not_not] at hg; simp [hg]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  push_cast; ring

private lemma algAct_single_mul {J : Type*} [Group J] {N : Subgroup J} [N.Normal]
    (x : J) (a : MonoidAlgebra ℤ J) (f : (J ⧸ N) → ℚ) :
    algAct (N := N) (MonoidAlgebra.single x 1 * a) f = derAct x (algAct a f) := by
  funext q
  simp only [algAct, derAct]
  have hcoeff : ∀ g : J, (MonoidAlgebra.single x (1 : ℤ) * a).coeff g = a.coeff (x⁻¹ * g) := by
    intro g
    rw [MonoidAlgebra.coeff_single_mul_apply]
    simp
  refine Finset.sum_bij (fun g _ => x⁻¹ * g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finsupp.mem_support_iff] at hg ⊢
    rwa [hcoeff] at hg
  · intro g₁ _ g₂ _ h
    exact mul_left_cancel h
  · intro g hg
    refine ⟨x * g, ?_, by group⟩
    rw [Finsupp.mem_support_iff, hcoeff]
    simpa [mul_assoc] using (Finsupp.mem_support_iff.mp hg)
  · intro g _
    rw [hcoeff]
    congr 2
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, inv_inv, mul_assoc]
    group

/-- Fundamental Fox-derivation identity: `derLift d w` has `J`-component `mk R w` and
`V`-component `∑ i, foxDeriv w i • d_i`. -/
private lemma derLift_eq_fox {m : ℕ} {R : Set (FreeGroup (Fin m))}
    (N : Subgroup (PresentedGroup R)) [N.Normal]
    (d : Fin m × (PresentedGroup R ⧸ N) → ℚ) (w : FreeGroup (Fin m)) :
    let liftD : FreeGroup (Fin m) →* DerGroup (PresentedGroup R) N :=
      FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => d (i, q)⟩ :
        DerGroup (PresentedGroup R) N))
    (liftD w).g = PresentedGroup.mk R w ∧
    (liftD w).f = ∑ i : Fin m, algAct (N := N) (foxDeriv (R := R) w i) (fun q => d (i, q)) := by
  intro liftD
  let liftF : FreeGroup (Fin m) →* FoxGroup (PresentedGroup R) m :=
    FreeGroup.lift (fun j : Fin m => (⟨PresentedGroup.of j, fun k => if k = j then 1 else 0⟩ :
      FoxGroup (PresentedGroup R) m))
  have hFg : ∀ u : FreeGroup (Fin m), (liftF u).g = PresentedGroup.mk R u := by
    intro u
    refine FreeGroup.induction_on u rfl (fun _ => rfl)
      (fun j _ => by
        rw [map_inv, map_inv]
        change ((liftF (FreeGroup.of j))⁻¹).g = (PresentedGroup.of j)⁻¹
        rfl)
      (fun a b ha hb => by
        rw [map_mul, map_mul]
        change (liftF a).g * (liftF b).g = PresentedGroup.mk R a * PresentedGroup.mk R b
        rw [ha, hb])
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · refine ⟨rfl, ?_⟩
    have hfox1 : ∀ i : Fin m, foxDeriv (R := R) 1 i = 0 := fun i => by
      simp [foxDeriv]; rfl
    simp only [map_one, hfox1, algAct_zero, Finset.sum_const_zero]
    rfl
  · intro j
    refine ⟨rfl, ?_⟩
    have hfoxj : ∀ i : Fin m, foxDeriv (R := R) (FreeGroup.of j) i = if i = j then 1 else 0 :=
      fun i => by simp [foxDeriv]
    have hof : liftD (FreeGroup.of j) = ⟨PresentedGroup.of j, fun q => d (j, q)⟩ := by simp [liftD]
    rw [hof]
    change (fun q => d (j, q)) = ∑ i : Fin m, algAct (foxDeriv (R := R) (FreeGroup.of j) i) (fun q => d (i, q))
    rw [Finset.sum_eq_single j]
    · rw [hfoxj j]; simp [algAct_one]
    · intro i _ hij; rw [hfoxj i]; simp [hij, algAct_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro j ih
    rcases ih with ⟨_, _⟩
    have hgj : (liftD (FreeGroup.of j)⁻¹).g = (PresentedGroup.of j)⁻¹ := by
      rw [map_inv]; change ((liftD (FreeGroup.of j))⁻¹).g = (PresentedGroup.of j)⁻¹; rfl
    refine ⟨hgj, ?_⟩
    have hLHS : (liftD (FreeGroup.of j)⁻¹).f = -derAct (PresentedGroup.of j)⁻¹ (fun q => d (j, q)) := by
      simp [liftD]; rfl
    rw [hLHS]
    have hfox_inv : ∀ i : Fin m, foxDeriv (R := R) (FreeGroup.of j)⁻¹ i =
        if i = j then -(MonoidAlgebra.single (PresentedGroup.of j)⁻¹ 1) else 0 := by
      intro i
      unfold foxDeriv
      rw [map_inv]
      have hof : FreeGroup.lift (fun j : Fin m => (⟨PresentedGroup.of j, fun k => if k = j then 1 else 0⟩ :
          FoxGroup (PresentedGroup R) m)) (FreeGroup.of j) =
          ⟨PresentedGroup.of j, fun k => if k = j then 1 else 0⟩ := by simp
      rw [hof]
      change (-(MonoidAlgebra.single (PresentedGroup.of j)⁻¹ 1 *
        (if i = j then (1 : MonoidAlgebra ℤ (PresentedGroup R)) else 0))) = _
      split_ifs <;> simp
    rw [Finset.sum_eq_single j]
    · rw [hfox_inv j]; simp only [↓reduceIte]
      have hneg : algAct (N := N) (-(MonoidAlgebra.single (PresentedGroup.of j)⁻¹ 1)) (fun q => d (j, q)) =
          -algAct (MonoidAlgebra.single (PresentedGroup.of j)⁻¹ 1) (fun q => d (j, q)) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← algAct_add, neg_add_cancel, algAct_zero]
      rw [hneg]
      congr 1
      have h1' : MonoidAlgebra.single (PresentedGroup.of (rels := R) j)⁻¹ (1 : ℤ) =
          MonoidAlgebra.single (PresentedGroup.of (rels := R) j)⁻¹ 1 * 1 := by simp
      rw [h1', algAct_single_mul, algAct_one]
    · intro i _ hij; rw [hfox_inv i]; simp [hij, algAct_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro u v ⟨hgu, hfu⟩ ⟨hgv, hfv⟩
    refine ⟨?_, ?_⟩
    · rw [map_mul, map_mul]
      change (liftD u).g * (liftD v).g = PresentedGroup.mk R u * PresentedGroup.mk R v
      rw [hgu, hgv]
    · rw [map_mul]
      change (liftD u).f + derAct (liftD u).g (liftD v).f = _
      rw [hgu, hfu, hfv]
      have hder_sum : ∀ (S : Finset (Fin m)) (F : Fin m → (PresentedGroup R ⧸ N) → ℚ),
          derAct (N := N) (PresentedGroup.mk R u) (∑ i ∈ S, F i) =
          ∑ i ∈ S, derAct (PresentedGroup.mk R u) (F i) := by
        intro S F
        induction S using Finset.induction with
        | empty => simp [derAct_zero]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, derAct_add, ihs]
      rw [hder_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfox_mul : foxDeriv (R := R) (u * v) i =
          foxDeriv u i + MonoidAlgebra.single (PresentedGroup.mk R u) 1 * foxDeriv v i := by
        simp only [foxDeriv, map_mul]
        change (liftF u).v i + MonoidAlgebra.single (liftF u).g 1 * (liftF v).v i = _
        rw [hFg u]
      rw [hfox_mul, algAct_add, algAct_single_mul]

/-- Exact match between `inducedIntMatrix N M *ᵥ d` (over `ℚ`) and `∑ j, algAct (M i j) d_j`. -/
private lemma inducedIntMatrix_mulVec_eq_algAct
    {J : Type*} [Group J] (N : Subgroup J) [N.Normal] [Fintype (J ⧸ N)]
    {r s : ℕ} (M : Matrix (Fin r) (Fin s) (MonoidAlgebra ℤ J))
    (d : Fin s × (J ⧸ N) → ℚ) (i : Fin r) (p : J ⧸ N) :
    ((inducedIntMatrix N M).map (Int.cast : ℤ → ℚ) *ᵥ d) (i, p) =
      ∑ j : Fin s, algAct (N := N) (M i j) (fun q => d (j, q)) p := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, inducedIntMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, algAct]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ q : J ⧸ N,
        ((∑ g ∈ (M i j).coeff.support,
          if (QuotientGroup.mk g : J ⧸ N) * q = p then (M i j).coeff g else 0 : ℤ) : ℚ) * d (j, q)
      = ∑ q : J ⧸ N, ∑ g ∈ (M i j).coeff.support,
          (if (QuotientGroup.mk g : J ⧸ N) * q = p then ((M i j).coeff g : ℚ) * d (j, q) else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> simp
    _ = ∑ g ∈ (M i j).coeff.support, ∑ q : J ⧸ N,
          (if (QuotientGroup.mk g : J ⧸ N) * q = p then ((M i j).coeff g : ℚ) * d (j, q) else 0) :=
        Finset.sum_comm
    _ = ∑ g ∈ (M i j).coeff.support, ((M i j).coeff g : ℚ) * d (j, (QuotientGroup.mk g)⁻¹ * p) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single ((QuotientGroup.mk g : J ⧸ N)⁻¹ * p)]
        · simp
        · intro q _ hq
          have hne : (QuotientGroup.mk g : J ⧸ N) * q ≠ p := by
            intro heq; apply hq; rw [← heq, inv_mul_cancel_left]
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Padding a rectangular matrix `A` into a square block matrix `fromBlocks 0 A 0 0` preserves rank. -/
private lemma rank_fromBlocks_zero_upperRight {α β K : Type*} [Fintype α] [Fintype β] [Field K]
    (A : Matrix α β K) :
    (Matrix.fromBlocks (0 : Matrix α α K) A (0 : Matrix β α K) (0 : Matrix β β K)).rank = A.rank := by
  let B : Matrix (α ⊕ β) (α ⊕ β) K := Matrix.fromBlocks 0 A 0 0
  have hmul : ∀ v : α ⊕ β → K, B.mulVecLin v = Sum.elim (A.mulVecLin (v ∘ Sum.inr)) 0 := by
    intro v
    funext x
    cases x with
    | inl a =>
      simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr b =>
      simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let e : LinearMap.range B.mulVecLin ≃ₗ[K] LinearMap.range A.mulVecLin :=
    { toFun := fun ⟨y, hy⟩ =>
        ⟨fun a => y (Sum.inl a), by
          rcases hy with ⟨v, rfl⟩
          exact ⟨v ∘ Sum.inr, by funext a; simp [hmul]⟩⟩
      invFun := fun ⟨z, hz⟩ =>
        ⟨Sum.elim z 0, by
          rcases hz with ⟨w, rfl⟩
          exact ⟨Sum.elim 0 w, by rw [hmul]; rfl⟩⟩
      left_inv := fun ⟨y, hy⟩ => by
        rcases hy with ⟨v, rfl⟩
        apply Subtype.ext
        funext x
        cases x <;> simp [hmul]
      right_inv := fun ⟨z, hz⟩ => by
        apply Subtype.ext; rfl
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  exact LinearEquiv.finrank_eq e

/-- Rank of a square matrix over a field is invariant under any field homomorphism `f : K →+* L`. -/
private lemma rank_map_eq_square {γ K L : Type*} [Fintype γ] [DecidableEq γ] [Field K] [Field L]
    (f : K →+* L) (B : Matrix γ γ K) : (B.map f).rank = B.rank := by
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form B
  have hV' : IsUnit (V.map f).det := by
    change IsUnit (f.mapMatrix V).det
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV).map f
  have hU' : IsUnit (U.map f).det := by
    change IsUnit (f.mapMatrix U).det
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map f
  have hVU_map : (V.map f) * (B.map f) * (U.map f) =
      Matrix.diagonal (fun i : γ => if (e i).isLeft then (1 : L) else 0) := by
    have h1 : (V * B * U).map f = (V.map f) * (B.map f) * (U.map f) := by
      simp [Matrix.map_mul]
    rw [← h1, hVU]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
    cases hi : e i with
    | inl a =>
      cases hj : e j with
      | inl b =>
        have hij : i = j ↔ a = b := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; exact e.injective (hi.trans hj.symm)
        simp [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hij]
      | inr b =>
        have hne : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
        simp [Matrix.fromBlocks_apply₁₂, hne]
    | inr a =>
      cases hj : e j with
      | inl b =>
        have hne : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
        simp [Matrix.fromBlocks_apply₂₁, hne]
      | inr b =>
        simp [Matrix.fromBlocks_apply₂₂]
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det (V.map f) (B.map f) hV',
    ← Matrix.rank_mul_eq_left_of_isUnit_det (U.map f) ((V.map f) * (B.map f)) hU',
    hVU_map, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : γ // (if (e i).isLeft then (1 : L) else 0) ≠ 0} = B.rank := by
    let eSub : {i : γ // (if (e i).isLeft then (1 : L) else 0) ≠ 0} ≃ Fin B.rank :=
      { toFun := fun ⟨i, hi⟩ =>
          match h : e i with
          | Sum.inl a => a
          | Sum.inr _ => False.elim (by simp [h] at hi)
        invFun := fun a => ⟨e.symm (Sum.inl a), by simp⟩
        left_inv := fun ⟨i, hi⟩ => by
          apply Subtype.ext
          dsimp only
          split
          · rename_i a h
            exact e.symm_apply_eq.mpr h.symm
          · rename_i h
            exfalso; simp [h] at hi
        right_inv := fun a => by
          dsimp only
          split
          · rename_i h
            exact Sum.inl.inj (h.symm.trans (e.apply_symm_apply _))
          · rename_i h
            exfalso
            have h' := h.symm.trans (e.apply_symm_apply _)
            cases h' }
    rw [Fintype.card_congr eSub, Fintype.card_fin]
  exact hcard

/-- `Matrix.rank` over `ℚ` equals `Matrix.rank` over `ℝ` (via `algebraMap ℚ ℝ`). -/
private lemma matrix_rank_rat_eq_real {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).rank = (A.map (Int.cast : ℤ → ℝ)).rank := by
  let Aq : Matrix α β ℚ := A.map (Int.cast : ℤ → ℚ)
  let Bq : Matrix (α ⊕ β) (α ⊕ β) ℚ := Matrix.fromBlocks 0 Aq 0 0
  have hmap : Bq.map (algebraMap ℚ ℝ) =
      Matrix.fromBlocks (0 : Matrix α α ℝ) (A.map (Int.cast : ℤ → ℝ)) 0 0 := by
    ext x y
    cases x <;> cases y <;> simp [Bq, Aq]
  calc Aq.rank = Bq.rank := (rank_fromBlocks_zero_upperRight Aq).symm
    _ = (Bq.map (algebraMap ℚ ℝ)).rank := (rank_map_eq_square (algebraMap ℚ ℝ) Bq).symm
    _ = (A.map (Int.cast : ℤ → ℝ)).rank := by rw [hmap]; exact rank_fromBlocks_zero_upperRight _

/-- **Main Fox–Shapiro Cellular Betti Theorem (100% Pure Mathlib, ZERO External Inputs):**
For ANY finite presentation `J = PresentedGroup (R_fin : Set (FreeGroup (Fin m)))`, there exist
two fixed `ℤ[J]` matrices `M1` (`m × 1`) and `M2` (`|R_fin| × m`) such that for EVERY
finite-index normal subgroup `N ◁ J`:
`rationalB1 N + inducedRealRank N M1 + inducedRealRank N M2 = m * N.index` (no truncated `ℕ`
subtraction), and equivalently over `ℝ`,
`(rationalB1 N : ℝ) = (m : ℝ) * (N.index : ℝ) - (inducedRealRank N M1 : ℝ) - (inducedRealRank N M2 : ℝ)`! -/
theorem presentedGroup_rationalB1_add_ranks_eq
    {m : ℕ} (R_fin : Finset (FreeGroup (Fin m))) :
    let J := PresentedGroup (R_fin : Set (FreeGroup (Fin m)))
    ∃ (M1 : Matrix (Fin m) (Fin 1) (MonoidAlgebra ℤ J))
      (M2 : Matrix (Fin R_fin.card) (Fin m) (MonoidAlgebra ℤ J)),
      ∀ (N : Subgroup J) [N.Normal] [N.FiniteIndex],
        rationalB1 N + inducedRealRank N M1 + inducedRealRank N M2 = m * N.index := by
  intro J
  let eR : Fin R_fin.card ≃ R_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe R_fin)).symm
  let M1 : Matrix (Fin m) (Fin 1) (MonoidAlgebra ℤ J) :=
    Matrix.of fun i _ => MonoidAlgebra.single (PresentedGroup.of i) 1 - 1
  let M2 : Matrix (Fin R_fin.card) (Fin m) (MonoidAlgebra ℤ J) :=
    Matrix.of fun k i => foxDeriv (R := (R_fin : Set (FreeGroup (Fin m)))) (eR k).1 i
  refine ⟨M1, M2, fun N hN hFin => ?_⟩
  let _ : Fintype (J ⧸ N) := Fintype.ofFinite (J ⧸ N)
  let A1 : Matrix (Fin m × (J ⧸ N)) (Fin 1 × (J ⧸ N)) ℚ :=
    (inducedIntMatrix N M1).map (Int.cast : ℤ → ℚ)
  let A2 : Matrix (Fin R_fin.card × (J ⧸ N)) (Fin m × (J ⧸ N)) ℚ :=
    (inducedIntMatrix N M2).map (Int.cast : ℤ → ℚ)
  let D1 : (Fin 1 × (J ⧸ N) → ℚ) →ₗ[ℚ] (Fin m × (J ⧸ N) → ℚ) := Matrix.mulVecLin A1
  let D2 : (Fin m × (J ⧸ N) → ℚ) →ₗ[ℚ] (Fin R_fin.card × (J ⧸ N) → ℚ) := Matrix.mulVecLin A2
  have hD1_apply : ∀ (v : Fin 1 × (J ⧸ N) → ℚ) (i : Fin m) (p : J ⧸ N),
      D1 v (i, p) = derAct (N := N) (PresentedGroup.of i) (fun q => v (0, q)) p - v (0, p) := by
    intro v i p
    change (A1 *ᵥ v) (i, p) = _
    rw [inducedIntMatrix_mulVec_eq_algAct, Fin.sum_univ_one]
    simp only [M1, Matrix.of_apply]
    have hsub : MonoidAlgebra.single (PresentedGroup.of i : J) (1 : ℤ) - 1 =
        MonoidAlgebra.single (PresentedGroup.of i : J) 1 + (-1) := sub_eq_add_neg _ _
    rw [hsub, algAct_add]
    have hneg1 : algAct (N := N) (-1 : MonoidAlgebra ℤ J) (fun q => v (0, q)) = -(fun q => v (0, q)) := by
      apply eq_neg_of_add_eq_zero_left
      calc algAct (N := N) (-1 : MonoidAlgebra ℤ J) (fun q => v (0, q)) + (fun q => v (0, q))
          = algAct (N := N) (-1 : MonoidAlgebra ℤ J) (fun q => v (0, q)) +
            algAct (N := N) 1 (fun q => v (0, q)) := by rw [algAct_one]
        _ = algAct (N := N) (-1 + 1 : MonoidAlgebra ℤ J) (fun q => v (0, q)) := (algAct_add _ _ _).symm
        _ = 0 := by rw [neg_add_cancel, algAct_zero]
    rw [hneg1]
    have hsing : MonoidAlgebra.single (PresentedGroup.of i : J) (1 : ℤ) =
        MonoidAlgebra.single (PresentedGroup.of i : J) 1 * 1 := by simp
    rw [hsing, algAct_single_mul, algAct_one]
    simp [sub_eq_add_neg]
  have hD2_apply : ∀ (d : Fin m × (J ⧸ N) → ℚ) (k : Fin R_fin.card) (p : J ⧸ N),
      D2 d (k, p) = (FreeGroup.lift
        (fun i => (⟨PresentedGroup.of i, fun q => d (i, q)⟩ : DerGroup J N)) (eR k).1).f p := by
    intro d k p
    change (A2 *ᵥ d) (k, p) = _
    rw [inducedIntMatrix_mulVec_eq_algAct]
    have hfox := (derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N d (eR k).1).2
    have hp := congrFun hfox p
    rw [Finset.sum_apply] at hp
    exact hp.symm
  have hker_desc : ∀ d : LinearMap.ker D2,
      ∀ r ∈ (R_fin : Set (FreeGroup (Fin m))),
        FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => d.1 (i, q)⟩ : DerGroup J N)) r = 1 := by
    intro d r hr
    let k : Fin R_fin.card := eR.symm ⟨r, hr⟩
    have hr_eq : (eR k).1 = r := congrArg Subtype.val (eR.apply_symm_apply ⟨r, hr⟩)
    have hfox := derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N d.1 r
    have hmk1 : PresentedGroup.mk (R_fin : Set (FreeGroup (Fin m))) r = 1 :=
      PresentedGroup.one_of_mem hr
    have hf0 : (FreeGroup.lift
        (fun i => (⟨PresentedGroup.of i, fun q => d.1 (i, q)⟩ : DerGroup J N)) r).f = 0 := by
      funext p
      rw [← hr_eq, ← hD2_apply d.1 k p]
      exact congrFun d.2 (k, p)
    apply DerGroup.ext
    · exact hfox.1.trans hmk1
    · exact hf0
  let derHom (d : LinearMap.ker D2) : J →* DerGroup J N :=
    PresentedGroup.toGroup (hker_desc d)
  have hderHom_g : ∀ (d : LinearMap.ker D2) (x : J), (derHom d x).g = x := by
    intro d x
    induction x using QuotientGroup.induction_on with | H w =>
    exact (derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N d.1 w).1
  have hderHom_add : ∀ (d₁ d₂ : LinearMap.ker D2) (x : J),
      (derHom (d₁ + d₂) x).f = (derHom d₁ x).f + (derHom d₂ x).f := by
    intro d₁ d₂ x
    induction x using QuotientGroup.induction_on with | H w =>
    have h1 := (derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N (d₁ + d₂).1 w).2
    have h2 := (derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N d₁.1 w).2
    have h3 := (derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N d₂.1 w).2
    change (FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => (d₁ + d₂).1 (i, q)⟩ : DerGroup J N)) w).f =
      (FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => d₁.1 (i, q)⟩ : DerGroup J N)) w).f +
      (FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => d₂.1 (i, q)⟩ : DerGroup J N)) w).f
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext p
    simp only [algAct, Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
  have hderHom_smul : ∀ (c : ℚ) (d : LinearMap.ker D2) (x : J),
      (derHom (c • d) x).f = c • (derHom d x).f := by
    intro c d x
    induction x using QuotientGroup.induction_on with | H w =>
    have h1 := (derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N (c • d).1 w).2
    have h2 := (derLift_eq_fox (R := (R_fin : Set (FreeGroup (Fin m)))) N d.1 w).2
    change (FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => (c • d).1 (i, q)⟩ : DerGroup J N)) w).f =
      c • (FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => d.1 (i, q)⟩ : DerGroup J N)) w).f
    rw [h1, h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext p
    simp only [algAct, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  have hD1_le_ker : LinearMap.range D1 ≤ LinearMap.ker D2 := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    funext ⟨k, p⟩
    rw [hD2_apply]
    let innerHom : J →* DerGroup J N :=
      { toFun := fun x => ⟨x, derAct x (fun q => v (0, q)) - (fun q => v (0, q))⟩
        map_one' := by
          apply DerGroup.ext; rfl
          change derAct (1 : J) (fun q => v (0, q)) - (fun q => v (0, q)) = 0
          rw [derAct_one, sub_self]
        map_mul' := fun x y => by
          apply DerGroup.ext; rfl
          funext q
          change derAct (x * y) (fun q => v (0, q)) q - v (0, q) =
            (derAct x (fun q => v (0, q)) q - v (0, q)) +
            derAct x (derAct y (fun q => v (0, q)) - fun q => v (0, q)) q
          simp [derAct, mul_inv_rev, mul_assoc] }
    have heq : FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => D1 v (i, q)⟩ : DerGroup J N)) =
        innerHom.comp (PresentedGroup.mk (R_fin : Set (FreeGroup (Fin m)))) := by
      apply FreeGroup.ext_hom
      intro i
      apply DerGroup.ext
      · simp [innerHom]; rfl
      · funext q
        have hof : FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => D1 v (i, q)⟩ : DerGroup J N))
            (FreeGroup.of i) = ⟨PresentedGroup.of i, fun q => D1 v (i, q)⟩ := by simp
        rw [hof]
        change D1 v (i, q) = derAct (PresentedGroup.of i) (fun q => v (0, q)) q - v (0, q)
        exact hD1_apply v i q
    rw [heq, MonoidHom.comp_apply, PresentedGroup.one_of_mem (eR k).2, map_one]; rfl
  let Φ : LinearMap.ker D2 →ₗ[ℚ] HomToRat N :=
    { toFun := fun d => Additive.ofMul
        { toFun := fun n => Multiplicative.ofAdd ((derHom d n.1).f 1)
          map_one' := by change Multiplicative.ofAdd ((derHom d 1).f 1) = 1; simp [map_one]; rfl
          map_mul' := fun n₁ n₂ => by
            have hmul := congrArg DerGroup.f (map_mul (derHom d) n₁.1 n₂.1)
            have h1 : (derHom d (n₁.1 * n₂.1)).f 1 =
                (derHom d n₁.1).f 1 + derAct (derHom d n₁.1).g (derHom d n₂.1).f 1 :=
              congrFun hmul 1
            have hn1 : (QuotientGroup.mk n₁.1 : J ⧸ N) = 1 := (QuotientGroup.eq_one_iff n₁.1).mpr n₁.2
            rw [hderHom_g] at h1
            simp only [derAct, hn1, inv_one, one_mul] at h1
            change Multiplicative.ofAdd ((derHom d (n₁.1 * n₂.1)).f 1) = _
            rw [h1, ofAdd_add] }
      map_add' := fun d₁ d₂ => by
        apply Additive.toMul.injective; apply MonoidHom.ext; intro n
        change Multiplicative.ofAdd ((derHom (d₁ + d₂) n.1).f 1) =
          Multiplicative.ofAdd ((derHom d₁ n.1).f 1) * Multiplicative.ofAdd ((derHom d₂ n.1).f 1)
        rw [hderHom_add, Pi.add_apply, ofAdd_add]
      map_smul' := fun c d => by
        apply Additive.toMul.injective; apply MonoidHom.ext; intro n
        change Multiplicative.ofAdd ((derHom (c • d) n.1).f 1) =
          Multiplicative.ofAdd (c * (derHom d n.1).f 1)
        rw [hderHom_smul, Pi.smul_apply, smul_eq_mul] }
  have hΦ_surj : Function.Surjective Φ := by
    intro φ
    let φM : N →* Multiplicative ℚ := Additive.toMul φ
    let s : (J ⧸ N) → J := fun q =>
      if q = 1 then 1 else Classical.choose (QuotientGroup.mk_surjective q)
    have hs_mk : ∀ q : J ⧸ N, QuotientGroup.mk (s q) = q := fun q => by
      by_cases hq : q = 1
      · subst hq; simp [s]
      · simp only [s, hq, ↓reduceIte]; exact Classical.choose_spec (QuotientGroup.mk_surjective q)
    have hs1 : s 1 = 1 := by simp [s]
    have hcocyc_mem : ∀ (g : J) (q : J ⧸ N),
        (s q)⁻¹ * g * s ((QuotientGroup.mk g)⁻¹ * q) ∈ N := fun g q => by
      rw [← QuotientGroup.eq_one_iff]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs_mk]
      group
    let δ (g : J) (q : J ⧸ N) : ℚ :=
      Multiplicative.toAdd (φM ⟨(s q)⁻¹ * g * s ((QuotientGroup.mk g)⁻¹ * q), hcocyc_mem g q⟩)
    let δHom : J →* DerGroup J N :=
      { toFun := fun g => ⟨g, δ g⟩
        map_one' := by
          apply DerGroup.ext; rfl
          funext q
          have h1 : (⟨(s q)⁻¹ * 1 * s ((QuotientGroup.mk (1 : J))⁻¹ * q), hcocyc_mem 1 q⟩ : N) = 1 :=
            Subtype.ext (by simp)
          change Multiplicative.toAdd (φM _) = 0
          rw [h1, map_one]; rfl
        map_mul' := fun g₁ g₂ => by
          apply DerGroup.ext; rfl
          funext q
          have hmulN :
              (⟨(s q)⁻¹ * (g₁ * g₂) * s ((QuotientGroup.mk (g₁ * g₂))⁻¹ * q), hcocyc_mem (g₁ * g₂) q⟩ : N) =
              ⟨(s q)⁻¹ * g₁ * s ((QuotientGroup.mk g₁)⁻¹ * q), hcocyc_mem g₁ q⟩ *
              ⟨(s ((QuotientGroup.mk g₁)⁻¹ * q))⁻¹ * g₂ *
                s ((QuotientGroup.mk g₂)⁻¹ * ((QuotientGroup.mk g₁)⁻¹ * q)),
                hcocyc_mem g₂ ((QuotientGroup.mk g₁)⁻¹ * q)⟩ := by
            apply Subtype.ext
            simp only [Subgroup.coe_mul, QuotientGroup.mk_mul, mul_inv_rev, mul_assoc]
            group
          change Multiplicative.toAdd (φM _) = _ + _
          rw [hmulN, map_mul, toAdd_mul]; rfl }
    let d : Fin m × (J ⧸ N) → ℚ := fun p => δ (PresentedGroup.of p.1) p.2
    have hlift_eq : FreeGroup.lift
        (fun i => (⟨PresentedGroup.of i, fun q => d (i, q)⟩ : DerGroup J N)) =
        δHom.comp (PresentedGroup.mk (R_fin : Set (FreeGroup (Fin m)))) := by
      apply FreeGroup.ext_hom; intro i
      have hof : FreeGroup.lift (fun i => (⟨PresentedGroup.of i, fun q => d (i, q)⟩ : DerGroup J N))
          (FreeGroup.of i) = ⟨PresentedGroup.of i, fun q => d (i, q)⟩ := by simp
      rw [hof]
      rfl
    have hd_ker : d ∈ LinearMap.ker D2 := by
      rw [LinearMap.mem_ker]
      funext ⟨k, p⟩
      rw [hD2_apply, hlift_eq, MonoidHom.comp_apply, PresentedGroup.one_of_mem (eR k).2, map_one]; rfl
    refine ⟨⟨d, hd_ker⟩, ?_⟩
    have hder_eq : derHom ⟨d, hd_ker⟩ = δHom := by
      apply PresentedGroup.ext; intro i
      change PresentedGroup.toGroup (hker_desc ⟨d, hd_ker⟩) (PresentedGroup.of i) = _
      rw [PresentedGroup.toGroup.of]
      rfl
    apply Additive.toMul.injective; apply MonoidHom.ext; intro n
    change Multiplicative.ofAdd ((derHom ⟨d, hd_ker⟩ n.1).f 1) = φM n
    rw [hder_eq]
    have hn1 : (QuotientGroup.mk n.1 : J ⧸ N) = 1 := (QuotientGroup.eq_one_iff n.1).mpr n.2
    have hval : (⟨(s 1)⁻¹ * n.1 * s ((QuotientGroup.mk n.1)⁻¹ * 1), hcocyc_mem n.1 1⟩ : N) = n :=
      Subtype.ext (by simp [hn1, hs1])
    change Multiplicative.ofAdd (Multiplicative.toAdd (φM _)) = φM n
    rw [hval, ofAdd_toAdd]
  have hker_Φ : LinearMap.ker Φ = (LinearMap.range D1).comap (LinearMap.ker D2).subtype := by
    ext ⟨d, hd⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · intro hΦ0
      have hkillN : ∀ n ∈ N, (derHom ⟨d, hd⟩ n).f 1 = 0 := fun n hn => by
        have h1 := congrArg (fun f : HomToRat N => Multiplicative.toAdd (Additive.toMul f ⟨n, hn⟩)) hΦ0
        simpa [Φ] using h1
      have hwelldef : ∀ g₁ g₂ : J, (QuotientGroup.mk g₁ : J ⧸ N) = QuotientGroup.mk g₂ →
          (derHom ⟨d, hd⟩ g₁⁻¹).f 1 = (derHom ⟨d, hd⟩ g₂⁻¹).f 1 := by
        intro g₁ g₂ heq
        have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.eq.mp heq
        have hmem_inv : g₂⁻¹ * g₁ ∈ N := by
          have := Subgroup.inv_mem N hmem
          rw [mul_inv_rev, inv_inv] at this
          exact this
        have hg2 : g₂⁻¹ = (g₂⁻¹ * g₁) * g₁⁻¹ := by group
        have hmul := congrArg DerGroup.f (map_mul (derHom ⟨d, hd⟩) (g₂⁻¹ * g₁) g₁⁻¹)
        have h1 : (derHom ⟨d, hd⟩ g₂⁻¹).f 1 =
            (derHom ⟨d, hd⟩ (g₂⁻¹ * g₁)).f 1 +
            derAct (derHom ⟨d, hd⟩ (g₂⁻¹ * g₁)).g (derHom ⟨d, hd⟩ g₁⁻¹).f 1 := by
          have := congrFun hmul 1
          rw [← hg2] at this
          exact this
        rw [hderHom_g] at h1
        have hq1 : (QuotientGroup.mk (g₂⁻¹ * g₁) : J ⧸ N) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem_inv
        simp only [derAct, hq1, inv_one, one_mul, hkillN _ hmem_inv, zero_add] at h1
        exact h1.symm
      let v : Fin 1 × (J ⧸ N) → ℚ := fun ⟨_, q⟩ =>
        (derHom ⟨d, hd⟩ (Classical.choose (QuotientGroup.mk_surjective q))⁻¹).f 1
      have hv_mk : ∀ g : J, v (0, QuotientGroup.mk g) = (derHom ⟨d, hd⟩ g⁻¹).f 1 := fun g =>
        hwelldef _ g (Classical.choose_spec (QuotientGroup.mk_surjective (QuotientGroup.mk g)))
      refine ⟨v, ?_⟩
      funext ⟨i, q⟩
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      rw [hD1_apply]
      change v (0, QuotientGroup.mk ((PresentedGroup.of i)⁻¹ * h)) - v (0, QuotientGroup.mk h) =
        d (i, QuotientGroup.mk h)
      rw [hv_mk, hv_mk]
      have hinv_eq : ((PresentedGroup.of i : J)⁻¹ * h)⁻¹ = h⁻¹ * PresentedGroup.of i := by group
      rw [hinv_eq]
      have hmul := congrArg DerGroup.f (map_mul (derHom ⟨d, hd⟩) h⁻¹ (PresentedGroup.of i))
      have h1 : (derHom ⟨d, hd⟩ (h⁻¹ * PresentedGroup.of i)).f 1 =
          (derHom ⟨d, hd⟩ h⁻¹).f 1 +
          derAct (derHom ⟨d, hd⟩ h⁻¹).g (derHom ⟨d, hd⟩ (PresentedGroup.of i)).f 1 :=
        congrFun hmul 1
      rw [hderHom_g] at h1
      simp only [derAct, QuotientGroup.mk_inv, inv_inv, mul_one] at h1
      have hgen : (derHom ⟨d, hd⟩ (PresentedGroup.of i)).f (QuotientGroup.mk h) =
          d (i, QuotientGroup.mk h) := by
        change (PresentedGroup.toGroup (hker_desc ⟨d, hd⟩) (PresentedGroup.of i)).f _ = _
        rw [PresentedGroup.toGroup.of]
      linarith
    · rintro ⟨v, hv⟩
      apply Additive.toMul.injective; apply MonoidHom.ext; intro n
      let innerHom : J →* DerGroup J N :=
        { toFun := fun x => ⟨x, derAct x (fun q => v (0, q)) - (fun q => v (0, q))⟩
          map_one' := by
            apply DerGroup.ext; rfl
            change derAct (1 : J) (fun q => v (0, q)) - (fun q => v (0, q)) = 0
            rw [derAct_one, sub_self]
          map_mul' := fun x y => by
            apply DerGroup.ext; rfl
            funext q
            change derAct (x * y) (fun q => v (0, q)) q - v (0, q) =
              (derAct x (fun q => v (0, q)) q - v (0, q)) +
              derAct x (derAct y (fun q => v (0, q)) - fun q => v (0, q)) q
            simp [derAct, mul_inv_rev, mul_assoc] }
      have hder_eq : derHom ⟨d, hd⟩ = innerHom := by
        apply PresentedGroup.ext
        intro i
        apply DerGroup.ext
        · exact hderHom_g ⟨d, hd⟩ (PresentedGroup.of i)
        · funext q
          have hdi : (derHom ⟨d, hd⟩ (PresentedGroup.of i)).f q = d (i, q) := by
            change (PresentedGroup.toGroup (hker_desc ⟨d, hd⟩) (PresentedGroup.of i)).f q = _
            rw [PresentedGroup.toGroup.of]
          rw [hdi, ← hv, hD1_apply]
          rfl
      change Multiplicative.ofAdd ((derHom ⟨d, hd⟩ n.1).f 1) = 1
      rw [hder_eq]
      have hn1 : (QuotientGroup.mk n.1 : J ⧸ N) = 1 := (QuotientGroup.eq_one_iff n.1).mpr n.2
      change Multiplicative.ofAdd (v (0, (QuotientGroup.mk n.1)⁻¹ * 1) - v (0, 1)) = 1
      simp [hn1]
  have hfin_ker : Module.finrank ℚ (LinearMap.ker D2) =
      m * Fintype.card (J ⧸ N) - A2.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker D2
    have hdom : Module.finrank ℚ (Fin m × (J ⧸ N) → ℚ) = m * Fintype.card (J ⧸ N) := by
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    have hrk : Module.finrank ℚ (LinearMap.range D2) = A2.rank := rfl
    omega
  have hfin_im : Module.finrank ℚ ((LinearMap.range D1).comap (LinearMap.ker D2).subtype) = A1.rank := by
    have heq_sub : Submodule.map (LinearMap.ker D2).subtype
        ((LinearMap.range D1).comap (LinearMap.ker D2).subtype) = LinearMap.range D1 := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hD1_le_ker]
    have h1 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (LinearMap.ker D2).subtype (LinearMap.ker D2).subtype_injective
        ((LinearMap.range D1).comap (LinearMap.ker D2).subtype))
    rw [heq_sub] at h1
    exact h1
  have hfin_Φ : Module.finrank ℚ (HomToRat N) + A1.rank = Module.finrank ℚ (LinearMap.ker D2) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, hker_Φ, hfin_im] at hrn
    exact hrn
  have hcard_idx : Fintype.card (J ⧸ N) = N.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hrk1 : A1.rank = inducedRealRank N M1 := matrix_rank_rat_eq_real (inducedIntMatrix N M1)
  have hrk2 : A2.rank = inducedRealRank N M2 := matrix_rank_rat_eq_real (inducedIntMatrix N M2)
  have hnat : rationalB1 N + inducedRealRank N M1 + inducedRealRank N M2 = m * N.index := by
    unfold rationalB1
    rw [← hrk1, ← hrk2, ← hcard_idx]
    have hle2 : A2.rank ≤ m * Fintype.card (J ⧸ N) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker D2
      have hdom : Module.finrank ℚ (Fin m × (J ⧸ N) → ℚ) = m * Fintype.card (J ⧸ N) := by
        rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
      have hrk : Module.finrank ℚ (LinearMap.range D2) = A2.rank := rfl
      omega
    omega
  exact hnat

/-- Real-valued form of `presentedGroup_rationalB1_add_ranks_eq` matching `TowerComparisonModel`. -/
theorem presentedGroup_rationalB1_eq_cellular_ranks
    {m : ℕ} (R_fin : Finset (FreeGroup (Fin m))) :
    let J := PresentedGroup (R_fin : Set (FreeGroup (Fin m)))
    ∃ (M1 : Matrix (Fin m) (Fin 1) (MonoidAlgebra ℤ J))
      (M2 : Matrix (Fin R_fin.card) (Fin m) (MonoidAlgebra ℤ J)),
      ∀ (N : Subgroup J) [N.Normal] [N.FiniteIndex],
        (rationalB1 N : ℝ) =
          (m : ℝ) * (N.index : ℝ) - (inducedRealRank N M1 : ℝ) - (inducedRealRank N M2 : ℝ) := by
  intro J
  obtain ⟨M1, M2, hnat⟩ := presentedGroup_rationalB1_add_ranks_eq R_fin
  refine ⟨M1, M2, fun N hN hFin => ?_⟩
  have hreal : (rationalB1 N : ℝ) + (inducedRealRank N M1 : ℝ) + (inducedRealRank N M2 : ℝ) =
      (m : ℝ) * (N.index : ℝ) := by
    exact_mod_cast @hnat N hN hFin
  linarith

/-- **100% Unconditional Lemma 2.3 (ZERO Interface, ZERO External Citations, ZERO Assumptions):**
For ANY finitely presented group `J` (`[Group.IsFinitelyPresented J]`) and ANY family of
descending sequences of finite-index normal subgroups `J_seq T i ◁ J`, the normalized rational
first Betti limit `lim_i rationalB1 (J_seq T i) / (J_seq T i).index` exists and depends ONLY
on the intersection `⨅ i, J_seq T i`! -/
theorem lem_compare_towers_unconditional
    (J : Type) [Group J] [Group.IsFinitelyPresented J]
    {Tower : Type}
    (J_seq : Tower → ℕ → Subgroup J)
    [∀ T i, (J_seq T i).Normal]
    [∀ T i, (J_seq T i).FiniteIndex]
    (hdesc : ∀ T i, J_seq T (i + 1) ≤ J_seq T i) :
    (∀ T : Tower, ∃ L : ℝ,
      Tendsto (fun i => (rationalB1 (J_seq T i) : ℝ) / ((J_seq T i).index : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : Tower, (⨅ i, J_seq T₁ i) = (⨅ i, J_seq T₂ i) →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (rationalB1 (J_seq T₁ i) : ℝ) / ((J_seq T₁ i).index : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (rationalB1 (J_seq T₂ i) : ℝ) / ((J_seq T₂ i).index : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) := by
  obtain ⟨m, R_set, hR_fin, ⟨eJ0⟩⟩ :=
    Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := J)
  let R_fin : Finset (FreeGroup (Fin m)) := hR_fin.toFinset
  have hR_eq : (R_fin : Set (FreeGroup (Fin m))) = R_set := hR_fin.coe_toFinset
  let eJ : J ≃* PresentedGroup (R_fin : Set (FreeGroup (Fin m))) :=
    eJ0.trans (MulEquiv.cast (by rw [hR_eq]))
  set Jp := PresentedGroup (R_fin : Set (FreeGroup (Fin m)))
  obtain ⟨M1, M2, hcell⟩ := presentedGroup_rationalB1_eq_cellular_ranks R_fin
  let Jp_seq : Tower → ℕ → Subgroup Jp := fun T i => (J_seq T i).map eJ.toMonoidHom
  have hJp_norm : ∀ T i, (Jp_seq T i).Normal := fun T i =>
    { conj_mem := fun y hy g => by
        rcases hy with ⟨x, hx, rfl⟩
        refine ⟨eJ.symm g * x * (eJ.symm g)⁻¹, Subgroup.Normal.conj_mem (inferInstance) x hx (eJ.symm g), ?_⟩
        simp }
  have hJp_fin : ∀ T i, (Jp_seq T i).FiniteIndex := fun T i => by
    have hidx : (Jp_seq T i).index = (J_seq T i).index := Subgroup.index_map_equiv (J_seq T i) eJ
    exact ⟨by rw [hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hJp_desc : ∀ T i, Jp_seq T (i + 1) ≤ Jp_seq T i := fun T i =>
    Subgroup.map_mono (hdesc T i)
  have hJp_idx : ∀ T i, (Jp_seq T i).index = (J_seq T i).index := fun T i =>
    Subgroup.index_map_equiv (J_seq T i) eJ
  have hJp_b1 : ∀ T i, rationalB1 (Jp_seq T i) = rationalB1 (J_seq T i) := fun T i => by
    let eSub : J_seq T i ≃* Jp_seq T i :=
      { toFun := fun x => ⟨eJ x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨eJ.symm y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩
          have : eJ.symm y.1 = x := by rw [← hxy]; exact eJ.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (eJ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eJ.apply_symm_apply y.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul eJ _ _) }
    let eHom : HomToRat (Jp_seq T i) ≃ₗ[ℚ] HomToRat (J_seq T i) :=
      { toFun := fun φ => Additive.ofMul ((Additive.toMul φ).comp eSub.toMonoidHom)
        invFun := fun ψ => Additive.ofMul ((Additive.toMul ψ).comp eSub.symm.toMonoidHom)
        left_inv := fun φ => by
          apply Additive.toMul.injective; apply MonoidHom.ext; intro y
          change Additive.toMul φ (eSub (eSub.symm y)) = Additive.toMul φ y; simp
        right_inv := fun ψ => by
          apply Additive.toMul.injective; apply MonoidHom.ext; intro x
          change Additive.toMul ψ (eSub.symm (eSub x)) = Additive.toMul ψ x; simp
        map_add' := fun _ _ => by apply Additive.toMul.injective; apply MonoidHom.ext; intro x; rfl
        map_smul' := fun _ _ => by apply Additive.toMul.injective; apply MonoidHom.ext; intro x; rfl }
    exact LinearEquiv.finrank_eq eHom
  let TC : TowerComparisonModel :=
    { J := Jp
      r1 := m
      s1 := 1
      r2 := R_fin.card
      s2 := m
      d1 := m
      M1 := M1
      M2 := M2
      Tower := Tower
      J_seq := Jp_seq
      instNormal := hJp_norm
      instFinIdx := hJp_fin
      hdesc := hJp_desc
      towerB1Q := fun T i => rationalB1 (Jp_seq T i)
      hb1Q_cellular := fun T i => @hcell (Jp_seq T i) (hJp_norm T i) (hJp_fin T i) }
  have hTC := lem_compare_towers TC
  have hfun_eq : ∀ T : Tower,
      (fun i => (rationalB1 (J_seq T i) : ℝ) / ((J_seq T i).index : ℝ)) =
      (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) := fun T => by
    funext i
    change (rationalB1 (J_seq T i) : ℝ) / ((J_seq T i).index : ℝ) =
      (rationalB1 (Jp_seq T i) : ℝ) / ((Jp_seq T i).index : ℝ)
    rw [hJp_b1 T i, hJp_idx T i]
  refine ⟨fun T => ?_, fun T₁ T₂ hinter L₁ L₂ hL₁ hL₂ => ?_⟩
  · rw [hfun_eq T]; exact hTC.1 T
  · rw [hfun_eq T₁] at hL₁
    rw [hfun_eq T₂] at hL₂
    have hinter' : TC.towerIntersection T₁ = TC.towerIntersection T₂ := by
      ext y
      simp only [TowerComparisonModel.towerIntersection, Subgroup.mem_iInf, TC, Jp_seq,
        Subgroup.mem_map]
      constructor
      · intro h i
        have hy : eJ.symm y ∈ ⨅ j, J_seq T₁ j := by
          rw [Subgroup.mem_iInf]
          intro j
          rcases h j with ⟨x, hx, hxy⟩
          have : eJ.symm y = x := by rw [← hxy]; exact eJ.symm_apply_apply x
          rwa [this]
        rw [hinter, Subgroup.mem_iInf] at hy
        exact ⟨eJ.symm y, hy i, eJ.apply_symm_apply y⟩
      · intro h i
        have hy : eJ.symm y ∈ ⨅ j, J_seq T₂ j := by
          rw [Subgroup.mem_iInf]
          intro j
          rcases h j with ⟨x, hx, hxy⟩
          have : eJ.symm y = x := by rw [← hxy]; exact eJ.symm_apply_apply x
          rwa [this]
        rw [← hinter, Subgroup.mem_iInf] at hy
        exact ⟨eJ.symm y, hy i, eJ.apply_symm_apply y⟩
    exact hTC.2 T₁ T₂ hinter' L₁ L₂ hL₁ hL₂

/-- **100% Unconditional Lemma 2.3 (Standard Tensor-Product Description of Rational `H₁`):**
Identical unconditional statement phrased directly in terms of
`homologicalB1 N = Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Abelianization N)))`
(note each `J_seq T i` has finite index in the finitely presented group `J`, hence is
finitely generated, so `Module.finrank` equals the full `ℚ`-dimension of `H₁(J_seq T i; ℚ)`). -/
theorem lem_compare_towers_homological_unconditional
    (J : Type) [Group J] [Group.IsFinitelyPresented J]
    {Tower : Type}
    (J_seq : Tower → ℕ → Subgroup J)
    [∀ T i, (J_seq T i).Normal]
    [∀ T i, (J_seq T i).FiniteIndex]
    (hdesc : ∀ T i, J_seq T (i + 1) ≤ J_seq T i) :
    (∀ T : Tower, ∃ L : ℝ,
      Tendsto (fun i => (homologicalB1 (J_seq T i) : ℝ) / ((J_seq T i).index : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : Tower, (⨅ i, J_seq T₁ i) = (⨅ i, J_seq T₂ i) →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (homologicalB1 (J_seq T₁ i) : ℝ) / ((J_seq T₁ i).index : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (homologicalB1 (J_seq T₂ i) : ℝ) / ((J_seq T₂ i).index : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) := by
  have h := lem_compare_towers_unconditional J J_seq hdesc
  simpa only [← rationalB1_eq_homologicalB1] using h

end BridsonSeifertProfinite.Proofs
