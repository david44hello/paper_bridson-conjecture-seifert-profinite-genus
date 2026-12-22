-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Lemma22SLnCore
public import BridsonSeifertProfinite.Proofs.Lemma22SurfaceAndPro2Core
public import BridsonSeifertProfinite.Proofs.Section2Core
public import BridsonSeifertProfinite.Proofs.Section2Deep
public import BridsonSeifertProfinite.Proofs.SurfaceIndex2Core
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Section 1 (Prep 1): 2-Power-Index Large Normal Covers for Free and Surface Models
Iterates `index2_subgroup_freeGroup_iso` and `SurfaceIndex2Core.index2_subgroup_orientableSurfaceGroup_iso`
along the cyclic quotient chain `M →* ZMod (2^t)` so the resulting cover `M₀` is NORMAL in `M`
with `M₀.index = 2^t` and ZERO external surface-cover assumptions. -/

section TwoPowerCovers

/-- Twisted `ℤ/2ℤ` Schreier extension `K × Bool` for `(K, t, τ)` with `τ t = t` and `τ² = conj t`. -/
@[ext]
private structure FreeZMod2Ext (K : Type*) [Group K] (t : K) (τ : K ≃* K) where
  val : K
  parity : Bool

private def fzMul {K : Type*} [Group K] {t : K} {τ : K ≃* K}
    (a b : FreeZMod2Ext K t τ) : FreeZMod2Ext K t τ :=
  match a.parity, b.parity with
  | false, false => ⟨a.val * b.val, false⟩
  | false, true => ⟨a.val * b.val, true⟩
  | true, false => ⟨a.val * τ b.val, true⟩
  | true, true => ⟨a.val * τ b.val * t, false⟩

private def fzInv {K : Type*} [Group K] {t : K} {τ : K ≃* K}
    (a : FreeZMod2Ext K t τ) : FreeZMod2Ext K t τ :=
  match a.parity with
  | false => ⟨a.val⁻¹, false⟩
  | true => ⟨t⁻¹ * τ a.val⁻¹, true⟩

private lemma fzMul_assoc {K : Type*} [Group K] {t : K} {τ : K ≃* K}
    (hτ_t : τ t = t) (hτ_sq : ∀ x : K, τ (τ x) = t * x * t⁻¹)
    (a b c : FreeZMod2Ext K t τ) : fzMul (fzMul a b) c = fzMul a (fzMul b c) := by
  cases a with | mk av ap =>
  cases b with | mk bv bp =>
  cases c with | mk cv cp =>
  cases ap <;> cases bp <;> cases cp <;>
    apply FreeZMod2Ext.ext <;>
    simp [fzMul, map_mul, hτ_t, hτ_sq, mul_assoc]

private lemma fzOne_mul {K : Type*} [Group K] {t : K} {τ : K ≃* K}
    (a : FreeZMod2Ext K t τ) : fzMul ⟨1, false⟩ a = a := by
  cases a with | mk av ap =>
  cases ap <;> apply FreeZMod2Ext.ext <;> simp [fzMul]

private lemma fzMul_one {K : Type*} [Group K] {t : K} {τ : K ≃* K}
    (a : FreeZMod2Ext K t τ) : fzMul a ⟨1, false⟩ = a := by
  cases a with | mk av ap =>
  cases ap <;> apply FreeZMod2Ext.ext <;> simp [fzMul]

private lemma fzInv_mul {K : Type*} [Group K] {t : K} {τ : K ≃* K}
    (a : FreeZMod2Ext K t τ) : fzMul (fzInv a) a = ⟨1, false⟩ := by
  cases a with | mk av ap =>
  cases ap <;> apply FreeZMod2Ext.ext <;>
    simp [fzMul, fzInv, map_inv, mul_assoc]

@[instance_reducible]
private def freeZMod2ExtGroup {K : Type*} [Group K] (t : K) (τ : K ≃* K)
    (hτ_t : τ t = t) (hτ_sq : ∀ x : K, τ (τ x) = t * x * t⁻¹) :
    Group (FreeZMod2Ext K t τ) where
  mul := fzMul
  one := ⟨1, false⟩
  inv := fzInv
  mul_assoc := fzMul_assoc hτ_t hτ_sq
  one_mul := fzOne_mul
  mul_one := fzMul_one
  inv_mul_cancel := fzInv_mul

/-- Standard surjection `FreeGroup (Fin r) →* Multiplicative (ZMod 2)` sending `0 ↦ 1`, `j ≠ 0 ↦ 0`. -/
private def stdFreeZMod2 (r : ℕ) : FreeGroup (Fin r) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun j : Fin r => if j.1 = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1

/-- Explicit Schreier isomorphism `(stdFreeZMod2 r).ker ≃* FreeGroup (Fin (2 * r - 1))` for `r ≥ 1`. -/
private theorem stdFreeZMod2_ker_iso (r : ℕ) (hr : 1 ≤ r) :
    Nonempty ((stdFreeZMod2 r).ker ≃* FreeGroup (Fin (2 * r - 1))) := by
  let Gen := Option (Fin (r - 1) × Bool)
  let F' := FreeGroup Gen
  let t : F' := FreeGroup.of none
  let τFun : Gen → F' := fun g =>
    match g with
    | none => t
    | some (j, false) => FreeGroup.of (some (j, true))
    | some (j, true) => t * FreeGroup.of (some (j, false)) * t⁻¹
  let τInvFun : Gen → F' := fun g =>
    match g with
    | none => t
    | some (j, true) => FreeGroup.of (some (j, false))
    | some (j, false) => t⁻¹ * FreeGroup.of (some (j, true)) * t
  let τ : F' ≃* F' :=
    { toFun := FreeGroup.lift τFun
      invFun := FreeGroup.lift τInvFun
      left_inv := fun x => by
        have hEq : (FreeGroup.lift τInvFun).comp (FreeGroup.lift τFun) = MonoidHom.id F' := by
          apply FreeGroup.ext_hom; intro g
          change FreeGroup.lift τInvFun (FreeGroup.lift τFun (FreeGroup.of g)) = FreeGroup.of g
          rcases g with _ | ⟨j, b⟩
          · simp [τFun, τInvFun, t]
          · cases b
            · simp [τFun, τInvFun, t]
            · simp only [FreeGroup.lift_apply_of, τFun, map_mul, map_inv, τInvFun, t]
              group
              rw [mul_inv_cancel, one_mul]
        exact congrArg (fun f : F' →* F' => f x) hEq
      right_inv := fun x => by
        have hEq : (FreeGroup.lift τFun).comp (FreeGroup.lift τInvFun) = MonoidHom.id F' := by
          apply FreeGroup.ext_hom; intro g
          change FreeGroup.lift τFun (FreeGroup.lift τInvFun (FreeGroup.of g)) = FreeGroup.of g
          rcases g with _ | ⟨j, b⟩
          · simp [τFun, τInvFun, t]
          · cases b
            · simp only [FreeGroup.lift_apply_of, τInvFun, map_mul, map_inv, τFun, t]
              group
              rw [mul_assoc, inv_mul_cancel, mul_one]
            · simp [τFun, τInvFun, t]
        exact congrArg (fun f : F' →* F' => f x) hEq
      map_mul' := map_mul (FreeGroup.lift τFun) }
  have hτ_t : τ t = t := by simp [τ, τFun, t]
  have hτ_sq : ∀ x : F', τ (τ x) = t * x * t⁻¹ := by
    let conjT : F' →* F' := (MulAut.conj t).toMonoidHom
    have hEq : (τ.toMonoidHom.comp τ.toMonoidHom) = conjT := by
      apply FreeGroup.ext_hom; intro g
      rcases g with _ | ⟨j, b⟩
      · simp [τ, τFun, conjT, t]
      · cases b <;> simp [τ, τFun, conjT, t, mul_assoc]
    intro x
    exact congrArg (fun f : F' →* F' => f x) hEq
  let _ : Group (FreeZMod2Ext F' t τ) := freeZMod2ExtGroup t τ hτ_t hτ_sq
  let x0 : FreeGroup (Fin r) := FreeGroup.of ⟨0, hr⟩
  let toExt : FreeGroup (Fin r) →* FreeZMod2Ext F' t τ :=
    FreeGroup.lift fun j : Fin r =>
      if hj : j.1 = 0 then ⟨1, true⟩
      else ⟨FreeGroup.of (some (⟨j.1 - 1, by omega⟩, false)), false⟩
  let fromF' : F' →* FreeGroup (Fin r) :=
    FreeGroup.lift fun g : Gen =>
      match g with
      | none => x0 * x0
      | some (j, false) => FreeGroup.of ⟨j.1 + 1, by omega⟩
      | some (j, true) => x0 * FreeGroup.of ⟨j.1 + 1, by omega⟩ * x0⁻¹
  have hfrom_none : fromF' (FreeGroup.of none) = x0 * x0 := by
    dsimp only [fromF']; rw [FreeGroup.lift_apply_of]
  have hfrom_f : ∀ j : Fin (r - 1), fromF' (FreeGroup.of (some (j, false))) =
      FreeGroup.of ⟨j.1 + 1, by have := j.2; omega⟩ := fun j => by
    dsimp only [fromF']; rw [FreeGroup.lift_apply_of]
  have hfrom_t : ∀ j : Fin (r - 1), fromF' (FreeGroup.of (some (j, true))) =
      x0 * FreeGroup.of ⟨j.1 + 1, by have := j.2; omega⟩ * x0⁻¹ := fun j => by
    dsimp only [fromF']; rw [FreeGroup.lift_apply_of]
  have htoExt_of : ∀ j : Fin r, toExt (FreeGroup.of j) =
      if hj : j.1 = 0 then ⟨1, true⟩
      else ⟨FreeGroup.of (some (⟨j.1 - 1, by have := j.2; omega⟩, false)), false⟩ := fun j => by
    dsimp only [toExt]; rw [FreeGroup.lift_apply_of]
  have hfrom_τ : ∀ y : F', fromF' (τ y) = x0 * fromF' y * x0⁻¹ := by
    let conjX0 : FreeGroup (Fin r) →* FreeGroup (Fin r) := (MulAut.conj x0).toMonoidHom
    have hEq : fromF'.comp τ.toMonoidHom = conjX0.comp fromF' := by
      apply FreeGroup.ext_hom; intro g
      change fromF' (τ (FreeGroup.of g)) = x0 * fromF' (FreeGroup.of g) * x0⁻¹
      rcases g with _ | ⟨j, b⟩
      · have hτ0 : τ (FreeGroup.of none) = FreeGroup.of none := by simp [τ, τFun, t]
        rw [hτ0, hfrom_none, mul_assoc, mul_inv_cancel_right]
      · cases b
        · have hτf : τ (FreeGroup.of (some (j, false))) = FreeGroup.of (some (j, true)) := by
            simp [τ, τFun]
          rw [hτf, hfrom_f, hfrom_t]
        · have hτt : τ (FreeGroup.of (some (j, true))) =
              t * FreeGroup.of (some (j, false)) * t⁻¹ := by simp [τ, τFun]
          rw [hτt, map_mul, map_mul, map_inv, hfrom_none, hfrom_f, hfrom_t]
          group
    intro y
    exact congrArg (fun f : F' →* FreeGroup (Fin r) => f y) hEq
  let fromExt : FreeZMod2Ext F' t τ →* FreeGroup (Fin r) :=
    { toFun := fun a => fromF' a.val * if a.parity then x0 else 1
      map_one' := by change fromF' 1 * 1 = 1; simp
      map_mul' := fun a b => by
        cases a with | mk av ap =>
        cases b with | mk bv bp =>
        cases ap <;> cases bp
        · change fromF' (av * bv) * 1 = (fromF' av * 1) * (fromF' bv * 1)
          simp [map_mul]
        · change fromF' (av * bv) * x0 = (fromF' av * 1) * (fromF' bv * x0)
          simp [map_mul, mul_assoc]
        · change fromF' (av * τ bv) * x0 = (fromF' av * x0) * (fromF' bv * 1)
          simp [map_mul, hfrom_τ, mul_assoc]
        · change fromF' (av * τ bv * t) * 1 = (fromF' av * x0) * (fromF' bv * x0)
          rw [mul_one, map_mul, map_mul, hfrom_τ, hfrom_none]
          group }
  have hcomp_L : fromExt.comp toExt = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro j
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, hr⟩ := Fin.ext hj
      subst hj0
      change fromExt (toExt (FreeGroup.of ⟨0, hr⟩)) = FreeGroup.of ⟨0, hr⟩
      rw [htoExt_of]
      change fromF' 1 * x0 = FreeGroup.of ⟨0, hr⟩
      simp [x0]
    · have hj_lt : j.1 < r := j.2
      have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
      change fromExt (toExt (FreeGroup.of j)) = FreeGroup.of j
      rw [htoExt_of, dite_eq_right hj]
      change fromF' (FreeGroup.of (some (⟨j.1 - 1, by omega⟩, false))) * 1 = FreeGroup.of j
      rw [mul_one, hfrom_f, hidx]
  have htoExt_fromF' : ∀ y : F', toExt (fromF' y) = ⟨y, false⟩ := by
    let incl : F' →* FreeZMod2Ext F' t τ :=
      { toFun := fun y => ⟨y, false⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hEq : toExt.comp fromF' = incl := by
      apply FreeGroup.ext_hom; intro g
      rcases g with _ | ⟨j, b⟩
      · change toExt (fromF' (FreeGroup.of none)) = ⟨t, false⟩
        rw [hfrom_none, map_mul]
        have hx0 : toExt x0 = ⟨1, true⟩ := by dsimp only [x0]; rw [htoExt_of]; simp
        rw [hx0]
        apply FreeZMod2Ext.ext
        · change (1 : F') * τ 1 * t = t; simp
        · rfl
      · have hj_lt : j.1 < r - 1 := j.2
        have hjlt : j.1 + 1 < r := by omega
        have hj0 : (⟨j.1 + 1, hjlt⟩ : Fin r).1 ≠ 0 := by dsimp only; omega
        have hsub : (⟨(j.1 + 1) - 1, by omega⟩ : Fin (r - 1)) = j := Fin.ext (by dsimp only; omega)
        cases b
        · change toExt (fromF' (FreeGroup.of (some (j, false)))) = ⟨FreeGroup.of (some (j, false)), false⟩
          rw [hfrom_f, htoExt_of, dite_eq_right hj0]
          simp
        · have hx0 : toExt x0 = ⟨1, true⟩ := by dsimp only [x0]; rw [htoExt_of]; simp
          have hxj : toExt (FreeGroup.of ⟨j.1 + 1, hjlt⟩) =
              ⟨FreeGroup.of (some (j, false)), false⟩ := by
            rw [htoExt_of, dite_eq_right hj0]; simp
          have hx0inv : toExt x0⁻¹ = ⟨t⁻¹, true⟩ := by
            rw [map_inv, hx0]
            apply FreeZMod2Ext.ext
            · change t⁻¹ * τ (1 : F')⁻¹ = t⁻¹; simp
            · rfl
          change toExt (fromF' (FreeGroup.of (some (j, true)))) =
            ⟨FreeGroup.of (some (j, true)), false⟩
          rw [hfrom_t, map_mul, map_mul, hx0, hxj, hx0inv]
          apply FreeZMod2Ext.ext
          · change ((1 : F') * τ (FreeGroup.of (some (j, false)))) * τ t⁻¹ * t =
              FreeGroup.of (some (j, true))
            have hτf : τ (FreeGroup.of (some (j, false))) = FreeGroup.of (some (j, true)) := by
              simp [τ, τFun]
            rw [one_mul, hτf, map_inv, hτ_t, mul_assoc, inv_mul_cancel, mul_one]
          · rfl
    intro y
    exact congrArg (fun f : F' →* FreeZMod2Ext F' t τ => f y) hEq
  have hparity_eq : ∀ w : FreeGroup (Fin r),
      (toExt w).parity = decide (stdFreeZMod2 r w ≠ 1) := by
    let pHom : FreeZMod2Ext F' t τ →* Multiplicative (ZMod 2) :=
      { toFun := fun a => if a.parity then Multiplicative.ofAdd (1 : ZMod 2) else 1
        map_one' := rfl
        map_mul' := fun a b => by
          cases a with | mk av ap =>
          cases b with | mk bv bp =>
          cases ap <;> cases bp
          · change (1 : Multiplicative (ZMod 2)) = 1 * 1; rfl
          · change Multiplicative.ofAdd (1 : ZMod 2) = 1 * Multiplicative.ofAdd (1 : ZMod 2); simp
          · change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (1 : ZMod 2) * 1; simp
          · change (1 : Multiplicative (ZMod 2)) =
              Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2); decide }
    have hEq : pHom.comp toExt = stdFreeZMod2 r := by
      apply FreeGroup.ext_hom; intro j
      change pHom (toExt (FreeGroup.of j)) = stdFreeZMod2 r (FreeGroup.of j)
      rw [htoExt_of]
      by_cases hj : j.1 = 0
      · rw [dite_eq_left hj]; simp [pHom, stdFreeZMod2, hj]
      · rw [dite_eq_right hj]; simp [pHom, stdFreeZMod2, hj]
    intro w
    have hw : pHom (toExt w) = stdFreeZMod2 r w :=
      congrArg (fun f : FreeGroup (Fin r) →* Multiplicative (ZMod 2) => f w) hEq
    rw [← hw]
    cases hp : (toExt w).parity
    · simp [pHom, hp]
    · simp only [pHom, MonoidHom.coe_mk, OneHom.coe_mk, hp, ↓reduceIte]
      symm
      rw [decide_eq_true_iff]
      intro h1
      exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  have hker_iff : ∀ w : FreeGroup (Fin r), w ∈ (stdFreeZMod2 r).ker ↔ (toExt w).parity = false := by
    intro w
    rw [MonoidHom.mem_ker, hparity_eq w]
    cases h : decide (stdFreeZMod2 r w ≠ 1)
    · simp only [decide_eq_false_iff_not, not_not] at h; simp [h]
    · simp only [decide_eq_true_eq] at h; simp [h]
  let eKerF' : (stdFreeZMod2 r).ker ≃* F' :=
    { toFun := fun w => (toExt w.1).val
      invFun := fun y => ⟨fromF' y, (hker_iff _).mpr (by rw [htoExt_fromF'])⟩
      left_inv := fun w => by
        apply Subtype.ext
        have hp : (toExt w.1).parity = false := (hker_iff w.1).mp w.2
        have h1 := congrArg (fun f : FreeGroup (Fin r) →* FreeGroup (Fin r) => f w.1) hcomp_L
        change fromF' (toExt w.1).val * (if (toExt w.1).parity then x0 else 1) = w.1 at h1
        rw [hp] at h1
        simpa using h1
      right_inv := fun y => by
        change (toExt (fromF' y)).val = y
        rw [htoExt_fromF']
      map_mul' := fun u v => by
        have hu : (toExt u.1).parity = false := (hker_iff u.1).mp u.2
        have hv : (toExt v.1).parity = false := (hker_iff v.1).mp v.2
        change (toExt (u.1 * v.1)).val = (toExt u.1).val * (toExt v.1).val
        rw [map_mul]
        cases h1 : toExt u.1 with | mk uv up =>
        cases h2 : toExt v.1 with | mk vv vp =>
        rw [h1] at hu; rw [h2] at hv; subst hu; subst hv; rfl }
  have hcard : Fintype.card Gen = 2 * r - 1 := by
    simp only [Gen, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  let eGen : Gen ≃ Fin (2 * r - 1) := Fintype.equivFinOfCardEq hcard
  exact ⟨eKerF'.trans (FreeGroup.freeGroupCongr eGen)⟩

/-- **Unconditional Index-2 Schreier Theorem for `FreeGroup (Fin r)` (`r ≥ 1`):**
Every index-2 subgroup of `FreeGroup (Fin r)` is isomorphic to `FreeGroup (Fin (2 * r - 1))`. -/
theorem index2_subgroup_freeGroup_iso {r : ℕ} (hr : 1 ≤ r)
    (Y : Subgroup (FreeGroup (Fin r))) (hY_idx : Y.index = 2) :
    Nonempty (Y ≃* FreeGroup (Fin (2 * r - 1))) := by
  have hcard : Nat.card (FreeGroup (Fin r) ⧸ Y) = 2 := by
    rw [← Subgroup.index_eq_card, hY_idx]
  have _ : Finite (FreeGroup (Fin r) ⧸ Y) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (FreeGroup (Fin r) ⧸ Y) := Fintype.ofFinite _
  have hfcard : Fintype.card (FreeGroup (Fin r) ⧸ Y) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hY_norm : Y.Normal := by
    constructor
    intro y hy g
    by_cases hg : g ∈ Y
    · exact Y.mul_mem (Y.mul_mem hg hy) (Y.inv_mem hg)
    · by_contra hnot
      have h1 : (QuotientGroup.mk (s := Y) (g * y * g⁻¹) : FreeGroup (Fin r) ⧸ Y) ≠
          QuotientGroup.mk (1 : FreeGroup (Fin r)) := by
        intro hEq
        have hmem : (g * y * g⁻¹)⁻¹ * 1 ∈ Y := QuotientGroup.eq.mp hEq
        have hinv := Y.inv_mem hmem
        exact hnot (by simpa [mul_assoc] using hinv)
      have h2 : (QuotientGroup.mk (s := Y) g : FreeGroup (Fin r) ⧸ Y) ≠
          QuotientGroup.mk (1 : FreeGroup (Fin r)) := by
        intro hEq
        have hmem : g⁻¹ * 1 ∈ Y := QuotientGroup.eq.mp hEq
        have hinv := Y.inv_mem hmem
        exact hg (by simpa using hinv)
      have h3 : (QuotientGroup.mk (s := Y) (g * y * g⁻¹) : FreeGroup (Fin r) ⧸ Y) =
          QuotientGroup.mk g := by
        by_contra hne
        have hle : ({QuotientGroup.mk (1 : FreeGroup (Fin r)), QuotientGroup.mk g,
            QuotientGroup.mk (g * y * g⁻¹)} : Finset (FreeGroup (Fin r) ⧸ Y)).card ≤ 2 := by
          rw [← hfcard]; exact Finset.card_le_univ _
        have hc3 : ({QuotientGroup.mk (1 : FreeGroup (Fin r)), QuotientGroup.mk g,
            QuotientGroup.mk (g * y * g⁻¹)} : Finset (FreeGroup (Fin r) ⧸ Y)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hne]
          · simp [Ne.symm h2, Ne.symm h1]
        omega
      have hmem : (g * y * g⁻¹)⁻¹ * g ∈ Y := QuotientGroup.eq.mp h3
      have hgy : g * y⁻¹ ∈ Y := by simpa [mul_assoc] using hmem
      exact hg (by simpa [mul_assoc] using Y.mul_mem hgy hy)
  -- Pick the unique nonidentity element of `FreeGroup (Fin r) ⧸ Y` and map it to `1 ∈ ZMod 2`.
  let ψ : (FreeGroup (Fin r) ⧸ Y) →* Multiplicative (ZMod 2) :=
    { toFun := fun q => if q = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp
      map_mul' := fun a b => by
        have htwo : ∀ x y : FreeGroup (Fin r) ⧸ Y, x ≠ 1 → y ≠ 1 → x = y := by
          intro x y hx hy
          by_contra hne
          have h3 : 3 ≤ Fintype.card (FreeGroup (Fin r) ⧸ Y) := by
            have hsub : ({1, x, y} : Finset (FreeGroup (Fin r) ⧸ Y)).card ≤
                Fintype.card (FreeGroup (Fin r) ⧸ Y) := Finset.card_le_univ _
            have hc3 : ({1, x, y} : Finset (FreeGroup (Fin r) ⧸ Y)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hne]
              · simp [Ne.symm hx, Ne.symm hy]
            omega
          omega
        by_cases ha : a = 1
        · subst ha; simp
        · by_cases hb : b = 1
          · subst hb; simp
          · have hab : a = b := htwo a b ha hb
            subst hab
            have ha2 : a * a = 1 := by
              by_contra hne1
              have hEq : a * a = a := htwo (a * a) a hne1 ha
              exact ha (mul_left_cancel (hEq.trans (mul_one a).symm))
            simp [ha, ha2]; decide }
  have hψ_inj : Function.Injective ψ := by
    intro a b hEq
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · rw [ha, hb]
    · simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, ha, hb, ↓reduceIte] at hEq
      exact absurd hEq (by decide)
    · simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, ha, hb, ↓reduceIte] at hEq
      exact absurd hEq (by decide)
    · by_contra hne
      have h3 : 3 ≤ Fintype.card (FreeGroup (Fin r) ⧸ Y) := by
        have hsub : ({1, a, b} : Finset (FreeGroup (Fin r) ⧸ Y)).card ≤
            Fintype.card (FreeGroup (Fin r) ⧸ Y) := Finset.card_le_univ _
        have hc3 : ({1, a, b} : Finset (FreeGroup (Fin r) ⧸ Y)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne]
          · simp [Ne.symm ha, Ne.symm hb]
        omega
      omega
  let φ : FreeGroup (Fin r) →* Multiplicative (ZMod 2) := ψ.comp (QuotientGroup.mk' Y)
  have hφ_ker : φ.ker = Y := by
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply]
    constructor
    · intro h
      have h1 : QuotientGroup.mk' Y x = 1 := hψ_inj (h.trans (map_one ψ).symm)
      exact (QuotientGroup.eq_one_iff x).mp h1
    · intro hx
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  have hφ_nontriv : ∃ i₀ : Fin r, φ (FreeGroup.of i₀) ≠ 1 := by
    by_contra hall
    push Not at hall
    have htriv : φ = 1 := by
      apply FreeGroup.ext_hom; intro j; exact hall j
    have htop : Y = ⊤ := by
      rw [← hφ_ker, htriv]; exact MonoidHom.ker_one
    rw [htop, Subgroup.index_top] at hY_idx
    omega
  obtain ⟨i₀, hi₀⟩ := hφ_nontriv
  let j0 : Fin r := ⟨0, hr⟩
  let α₁ : FreeGroup (Fin r) ≃* FreeGroup (Fin r) :=
    FreeGroup.freeGroupCongr (Equiv.swap j0 i₀)
  let φ₁ : FreeGroup (Fin r) →* Multiplicative (ZMod 2) := φ.comp α₁.toMonoidHom
  have hφ₁_j0 : φ₁ (FreeGroup.of j0) ≠ 1 := by
    simpa [φ₁, α₁] using hi₀
  have hzmod2_eq : ∀ z : Multiplicative (ZMod 2), z ≠ 1 → z = Multiplicative.ofAdd (1 : ZMod 2) := by
    intro z hz
    have h1 : Multiplicative.toAdd z ≠ 0 := fun h0 => hz (by
      calc z = Multiplicative.ofAdd (Multiplicative.toAdd z) := (ofAdd_toAdd z).symm
        _ = Multiplicative.ofAdd 0 := by rw [h0]
        _ = 1 := rfl)
    have h2 : Multiplicative.toAdd z = 1 := by
      have h01 : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
        generalize Multiplicative.toAdd z = u
        fin_cases u <;> (first | exact Or.inl rfl | exact Or.inr rfl)
      exact h01.resolve_left h1
    calc z = Multiplicative.ofAdd (Multiplicative.toAdd z) := (ofAdd_toAdd z).symm
      _ = Multiplicative.ofAdd (1 : ZMod 2) := by rw [h2]
  have hφ₁_j0_val : φ₁ (FreeGroup.of j0) = Multiplicative.ofAdd (1 : ZMod 2) :=
    hzmod2_eq _ hφ₁_j0
  let α₂Fun : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun j : Fin r =>
      if j ≠ j0 ∧ φ₁ (FreeGroup.of j) ≠ 1 then FreeGroup.of j * FreeGroup.of j0
      else FreeGroup.of j
  let α₂InvFun : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun j : Fin r =>
      if j ≠ j0 ∧ φ₁ (FreeGroup.of j) ≠ 1 then FreeGroup.of j * (FreeGroup.of j0)⁻¹
      else FreeGroup.of j
  let α₂ : FreeGroup (Fin r) ≃* FreeGroup (Fin r) :=
    { toFun := α₂Fun
      invFun := α₂InvFun
      left_inv := fun x => by
        have hEq : α₂InvFun.comp α₂Fun = MonoidHom.id _ := by
          apply FreeGroup.ext_hom; intro j
          by_cases h : j ≠ j0 ∧ φ₁ (FreeGroup.of j) ≠ 1 <;> simp [α₂Fun, α₂InvFun, h]
        exact congrArg (fun f : FreeGroup (Fin r) →* FreeGroup (Fin r) => f x) hEq
      right_inv := fun x => by
        have hEq : α₂Fun.comp α₂InvFun = MonoidHom.id _ := by
          apply FreeGroup.ext_hom; intro j
          by_cases h : j ≠ j0 ∧ φ₁ (FreeGroup.of j) ≠ 1 <;> simp [α₂Fun, α₂InvFun, h]
        exact congrArg (fun f : FreeGroup (Fin r) →* FreeGroup (Fin r) => f x) hEq
      map_mul' := map_mul α₂Fun }
  let α : FreeGroup (Fin r) ≃* FreeGroup (Fin r) := α₂.trans α₁
  have hcomp_std : φ.comp α.toMonoidHom = stdFreeZMod2 r := by
    apply FreeGroup.ext_hom; intro j
    change φ₁ (α₂Fun (FreeGroup.of j)) = stdFreeZMod2 r (FreeGroup.of j)
    by_cases hj : j = j0
    · subst hj
      simp [α₂Fun, stdFreeZMod2, j0, hφ₁_j0_val]
    · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      by_cases hφj : φ₁ (FreeGroup.of j) = 1
      · simp [α₂Fun, stdFreeZMod2, hj, hj0, hφj]
      · have hval : φ₁ (FreeGroup.of j) = Multiplicative.ofAdd (1 : ZMod 2) := hzmod2_eq _ hφj
        have hcond : j ≠ j0 ∧ φ₁ (FreeGroup.of j) ≠ 1 := ⟨hj, hφj⟩
        have hα2 : α₂Fun (FreeGroup.of j) = FreeGroup.of j * FreeGroup.of j0 := by
          simp [α₂Fun, hcond]
        rw [hα2, map_mul, hval, hφ₁_j0_val]
        simp only [stdFreeZMod2, FreeGroup.lift_apply_of, hj0, ↓reduceIte]
        decide
  have hker_map : (stdFreeZMod2 r).ker = Y.comap α.toMonoidHom := by
    ext x
    change stdFreeZMod2 r x = 1 ↔ α x ∈ Y
    rw [← hcomp_std, ← hφ_ker]
    rfl
  let eKerY : (stdFreeZMod2 r).ker ≃* Y :=
    { toFun := fun x => ⟨α x.1, by have hx : x.1 ∈ Y.comap α.toMonoidHom := hker_map ▸ x.2; exact hx⟩
      invFun := fun y => ⟨α.symm y.1, by
        rw [hker_map, Subgroup.mem_comap]; simp [y.2]⟩
      left_inv := fun x => Subtype.ext (α.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (α.apply_symm_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul α _ _) }
  obtain ⟨eStd⟩ := stdFreeZMod2_ker_iso r hr
  exact ⟨eKerY.symm.trans eStd⟩

/-- Reduction homomorphism `Multiplicative (ZMod (2^b)) →* Multiplicative (ZMod (2^a))` for `a ≤ b`. -/
private def mod2PowHom {a b : ℕ} (hab : a ≤ b) :
    Multiplicative (ZMod (2 ^ b)) →* Multiplicative (ZMod (2 ^ a)) where
  toFun x := Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a)) (Multiplicative.toAdd x))
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a)) 0) = 1
    rw [map_zero]; rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a))
      (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add]; rfl

private lemma mod2PowHom_surjective {a b : ℕ} (hab : a ≤ b) :
    Function.Surjective (mod2PowHom hab) := by
  intro y
  let z : ZMod (2 ^ a) := Multiplicative.toAdd y
  have _ : NeZero (2 ^ a) := ⟨by positivity⟩
  have _ : NeZero (2 ^ b) := ⟨by positivity⟩
  refine ⟨Multiplicative.ofAdd (z.val : ZMod (2 ^ b)), ?_⟩
  change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a))
    (z.val : ZMod (2 ^ b))) = y
  rw [map_natCast, ZMod.natCast_zmod_val]
  exact ofAdd_toAdd y

/-- Given ANY surjective homomorphism `ψ : G →* Multiplicative (ZMod (2^t))`, the descending chain
`H k = ker(mod2PowHom ∘ ψ)` consists of normal subgroups of `G` with `(H k).index = 2^k` and
each consecutive step `H (k+1) ≤ H k` of index `2`. -/
private lemma cyclic_two_pow_chain {G : Type*} [Group G] (t : ℕ)
    (ψ : G →* Multiplicative (ZMod (2 ^ t))) (hψ : Function.Surjective ψ) :
    let H : ∀ k ≤ t, Subgroup G := fun _k hk => ((mod2PowHom hk).comp ψ).ker
    H 0 (Nat.zero_le t) = ⊤ ∧
    H t (le_refl t) = ψ.ker ∧
    (∀ k (hk : k ≤ t), (H k hk).Normal ∧ (H k hk).FiniteIndex ∧ (H k hk).index = 2 ^ k) ∧
    (∀ k (hk : k + 1 ≤ t),
      H (k + 1) hk ≤ H k (Nat.le_of_succ_le hk) ∧
      ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))).index = 2) := by
  intro H
  have hH_idx : ∀ k (hk : k ≤ t), (H k hk).Normal ∧ (H k hk).FiniteIndex ∧ (H k hk).index = 2 ^ k := by
    intro k hk
    have hsurj : Function.Surjective ((mod2PowHom hk).comp ψ) := (mod2PowHom_surjective hk).comp hψ
    have hnorm : (H k hk).Normal := MonoidHom.normal_ker _
    let eQ : G ⧸ H k hk ≃* Multiplicative (ZMod (2 ^ k)) :=
      QuotientGroup.quotientKerEquivOfSurjective _ hsurj
    have _ : NeZero (2 ^ k) := ⟨by positivity⟩
    have hcard : Nat.card (G ⧸ H k hk) = 2 ^ k := by
      rw [Nat.card_congr eQ.toEquiv]
      change Nat.card (ZMod (2 ^ k)) = 2 ^ k
      rw [Nat.card_zmod]
    have hidx : (H k hk).index = 2 ^ k := by
      rw [Subgroup.index_eq_card, hcard]
    have hfin : (H k hk).FiniteIndex := ⟨by rw [hidx]; positivity⟩
    exact ⟨hnorm, hfin, hidx⟩
  refine ⟨?_, ?_, hH_idx, ?_⟩
  · rw [eq_top_iff]; intro g _
    rw [MonoidHom.mem_ker]
    have hsub : Subsingleton (Multiplicative (ZMod (2 ^ 0))) := by
      change Subsingleton (ZMod 1); infer_instance
    exact Subsingleton.elim _ _
  · ext g
    simp only [H, MonoidHom.mem_ker, MonoidHom.comp_apply]
    change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 (le_refl t)) (ZMod (2 ^ t))
      (Multiplicative.toAdd (ψ g))) = 1 ↔ ψ g = 1
    rw [ZMod.castHom_self, RingHom.id_apply, ofAdd_toAdd]
  · intro k hk
    have hle : H (k + 1) hk ≤ H k (Nat.le_of_succ_le hk) := by
      intro g hg
      simp only [H, MonoidHom.mem_ker, MonoidHom.comp_apply] at hg ⊢
      have hg0 : ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ (k + 1))) (Multiplicative.toAdd (ψ g)) = 0 :=
        Multiplicative.ofAdd.injective hg
      have hcomp : ZMod.castHom (pow_dvd_pow 2 (Nat.le_of_succ_le hk)) (ZMod (2 ^ k)) =
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))).comp
            (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ (k + 1)))) :=
        (ZMod.castHom_comp (pow_dvd_pow 2 (Nat.le_succ k)) (pow_dvd_pow 2 hk)).symm
      change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 (Nat.le_of_succ_le hk)) (ZMod (2 ^ k))
        (Multiplicative.toAdd (ψ g))) = 1
      rw [hcomp, RingHom.comp_apply, hg0, map_zero]; rfl
    refine ⟨hle, ?_⟩
    have hmul : (H (k + 1) hk).relIndex (H k (Nat.le_of_succ_le hk)) *
        (H k (Nat.le_of_succ_le hk)).index = (H (k + 1) hk).index :=
      Subgroup.relIndex_mul_index hle
    rw [(hH_idx k (Nat.le_of_succ_le hk)).2.2, (hH_idx (k + 1) hk).2.2] at hmul
    have hpos : 0 < 2 ^ k := by positivity
    have hrel : (H (k + 1) hk).relIndex (H k (Nat.le_of_succ_le hk)) = 2 := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h2] at hmul
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    exact hrel

/-- **Prep 1a (2-Power-Index Large Normal Cover for `FreeGroup (Fin r)`, `r ≥ 2`):**
For any `r ≥ 2` and threshold `R₀ : ℕ`, there exists a NORMAL finite-index subgroup
`M₀ ◁ FreeGroup (Fin r)` of 2-power index `M₀.index = 2 ^ t` with
`M₀ ≃* FreeGroup (Fin (1 + 2 ^ t * (r - 1)))` and `R₀ < 1 + 2 ^ t * (r - 1)`. -/
theorem exists_two_power_normal_cover_free (r : ℕ) (hr : 2 ≤ r) (R₀ : ℕ) :
    ∃ (t : ℕ) (M₀ : Subgroup (FreeGroup (Fin r))) (_ : M₀.Normal) (_ : M₀.FiniteIndex),
      M₀.index = 2 ^ t ∧
      R₀ < 1 + 2 ^ t * (r - 1) ∧
      Nonempty (M₀ ≃* FreeGroup (Fin (1 + 2 ^ t * (r - 1)))) := by
  let t : ℕ := R₀ + 1
  let ψ : FreeGroup (Fin r) →* Multiplicative (ZMod (2 ^ t)) :=
    FreeGroup.lift fun j : Fin r => if j.1 = 0 then Multiplicative.ofAdd (1 : ZMod (2 ^ t)) else 1
  have hψ_surj : Function.Surjective ψ := by
    intro y
    have _ : NeZero (2 ^ t) := ⟨by positivity⟩
    let k : ℕ := (Multiplicative.toAdd y).val
    refine ⟨(FreeGroup.of ⟨0, by omega⟩) ^ k, ?_⟩
    rw [map_pow]
    have h0 : ψ (FreeGroup.of ⟨0, by omega⟩) = Multiplicative.ofAdd (1 : ZMod (2 ^ t)) := by
      simp [ψ]
    rw [h0, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    exact ofAdd_toAdd y
  obtain ⟨hH0, hHt, hH_idx, hH_step⟩ := cyclic_two_pow_chain t ψ hψ_surj
  let H : ∀ k ≤ t, Subgroup (FreeGroup (Fin r)) := fun k hk => ((mod2PowHom hk).comp ψ).ker
  have hiso_chain : ∀ k (hk : k ≤ t),
      Nonempty (H k hk ≃* FreeGroup (Fin (1 + 2 ^ k * (r - 1)))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have htop : H 0 hk = ⊤ := hH0
      have hr_eq : 1 + 2 ^ 0 * (r - 1) = r := by omega
      let eTop : H 0 hk ≃* FreeGroup (Fin r) :=
        (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
      exact ⟨eTop.trans (FreeGroup.freeGroupCongr (finCongr hr_eq.symm))⟩
    | succ k ih =>
      intro hk
      obtain ⟨e_prev⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hle, hidx2⟩ := hH_step k hk
      let Y : Subgroup (FreeGroup (Fin (1 + 2 ^ k * (r - 1)))) :=
        ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))).map e_prev.toMonoidHom
      have hY_idx : Y.index = 2 :=
        (Subgroup.index_map_equiv ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))) e_prev).trans hidx2
      have hrank_pos : 1 ≤ 1 + 2 ^ k * (r - 1) := by omega
      obtain ⟨eY⟩ := index2_subgroup_freeGroup_iso hrank_pos Y hY_idx
      let eSub : H (k + 1) hk ≃* ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))) :=
        { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      let eMap : ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))) ≃* Y :=
        MulEquiv.subgroupMap e_prev _
      have hrank_eq : 2 * (1 + 2 ^ k * (r - 1)) - 1 = 1 + 2 ^ (k + 1) * (r - 1) := by
        have : 2 * (1 + 2 ^ k * (r - 1)) = 2 + 2 ^ (k + 1) * (r - 1) := by ring
        omega
      exact ⟨((eSub.trans eMap).trans eY).trans (FreeGroup.freeGroupCongr (finCongr hrank_eq))⟩
  obtain ⟨hnorm, hfin, hidx⟩ := hH_idx t (le_refl t)
  refine ⟨t, H t (le_refl t), hnorm, hfin, hidx, ?_, hiso_chain t (le_refl t)⟩
  have hlt : R₀ < 2 ^ t := by
    have := Nat.lt_two_pow_self (n := R₀)
    have hpow : 2 ^ R₀ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega : R₀ ≤ t)
    omega
  have hr1 : 1 ≤ r - 1 := by omega
  nlinarith

/-- **Prep 1b (2-Power-Index Large Normal Cover for `OrientableSurfaceGroup g`, `g ≥ 2`):**
100% UNCONDITIONAL (zero external surface-cover assumptions!): iterates
`SurfaceIndex2Core.index2_subgroup_orientableSurfaceGroup_iso` along the cyclic `ZMod (2^t)`
quotient chain to construct `M₀ ◁ OrientableSurfaceGroup g` of index `2^t` with
`M₀ ≃* OrientableSurfaceGroup (1 + 2^t * (g - 1))` and `R₀ < 2 * (1 + 2^t * (g - 1))`. -/
theorem exists_two_power_normal_cover_surface (g : ℕ) (hg : 2 ≤ g) (R₀ : ℕ) :
    ∃ (t : ℕ) (M₀ : Subgroup (OrientableSurfaceGroup g)) (_ : M₀.Normal) (_ : M₀.FiniteIndex),
      M₀.index = 2 ^ t ∧
      R₀ < 2 * (1 + 2 ^ t * (g - 1)) ∧
      Nonempty (M₀ ≃* OrientableSurfaceGroup (1 + 2 ^ t * (g - 1))) := by
  let t : ℕ := R₀ + 1
  let fGen : OrientableSurfaceGen g → Multiplicative (ZMod (2 ^ t)) := fun x =>
    match x with
    | .a j => if j.1 = 0 then Multiplicative.ofAdd (1 : ZMod (2 ^ t)) else 1
    | .b _ => 1
  let ψ : OrientableSurfaceGroup g →* Multiplicative (ZMod (2 ^ t)) :=
    PresentedGroup.toGroup (f := fGen) (by
      intro r hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      simp only [orientableSurfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
        map_mul, map_inv, FreeGroup.lift_apply_of]
      have hcomm : ∀ j : Fin g,
          fGen (.a j) * fGen (.b j) * (fGen (.a j))⁻¹ * (fGen (.b j))⁻¹ = 1 := fun j => by
        simp [fGen]
      simp)
  have hψ_surj : Function.Surjective ψ := by
    intro y
    have _ : NeZero (2 ^ t) := ⟨by positivity⟩
    let k : ℕ := (Multiplicative.toAdd y).val
    refine ⟨(PresentedGroup.of (.a ⟨0, by omega⟩)) ^ k, ?_⟩
    rw [map_pow]
    have h1 : ψ (PresentedGroup.of (.a ⟨0, by omega⟩)) = Multiplicative.ofAdd (1 : ZMod (2 ^ t)) := by
      rw [PresentedGroup.toGroup.of]
      simp [fGen]
    rw [h1, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    exact ofAdd_toAdd y
  obtain ⟨hH0, _, hH_idx, hH_step⟩ := cyclic_two_pow_chain t ψ hψ_surj
  let H : ∀ k ≤ t, Subgroup (OrientableSurfaceGroup g) := fun k hk => ((mod2PowHom hk).comp ψ).ker
  have hiso_chain : ∀ k (hk : k ≤ t),
      Nonempty (H k hk ≃* OrientableSurfaceGroup (1 + 2 ^ k * (g - 1))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have htop : H 0 hk = ⊤ := hH0
      have hg_eq : 1 + 2 ^ 0 * (g - 1) = g := by omega
      rw [hg_eq]
      exact ⟨(MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv⟩
    | succ k ih =>
      intro hk
      obtain ⟨e_prev⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hle, hidx2⟩ := hH_step k hk
      let Y : Subgroup (OrientableSurfaceGroup (1 + 2 ^ k * (g - 1))) :=
        ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))).map e_prev.toMonoidHom
      have hY_idx : Y.index = 2 :=
        (Subgroup.index_map_equiv ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))) e_prev).trans hidx2
      have hg_pos : 1 ≤ 1 + 2 ^ k * (g - 1) := by omega
      obtain ⟨_, ⟨eY⟩⟩ := index2_subgroup_orientableSurfaceGroup_iso hg_pos Y hY_idx
      let eSub : H (k + 1) hk ≃* ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))) :=
        { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      let eMap : ((H (k + 1) hk).subgroupOf (H k (Nat.le_of_succ_le hk))) ≃* Y :=
        MulEquiv.subgroupMap e_prev _
      have hg_eq : 2 * (1 + 2 ^ k * (g - 1)) - 1 = 1 + 2 ^ (k + 1) * (g - 1) := by
        have : 2 * (1 + 2 ^ k * (g - 1)) = 2 + 2 ^ (k + 1) * (g - 1) := by ring
        omega
      rw [← hg_eq]
      exact ⟨(eSub.trans eMap).trans eY⟩
  obtain ⟨hnorm, hfin, hidx⟩ := hH_idx t (le_refl t)
  refine ⟨t, H t (le_refl t), hnorm, hfin, hidx, ?_, hiso_chain t (le_refl t)⟩
  have hlt : R₀ < 2 ^ t := by
    have := Nat.lt_two_pow_self (n := R₀)
    have hpow : 2 ^ R₀ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega : R₀ ≤ t)
    omega
  have hg1 : 1 ≤ g - 1 := by omega
  nlinarith

end TwoPowerCovers

/-! ### Section 2 (Prep 2): Core Argument — `h ∈ P₀` Still Dies in `P₀^{(2)}` (Paper Lines 214–218) -/

section CoreArgumentPro2

/-- Universe-0 carrier wrapper to avoid typeclass clashes when transporting a finite group structure. -/
private def TransportGroup (α : Type) : Type := α

/-- **Prep 2 (Paper Lines 214–218):**
If `P` is a topological group, `P₀ ◁ P` is an open normal subgroup of `2`-power index
(`P₀.index = 2 ^ t₀`), and `h ∈ P` dies in every open-kernel finite `2`-group quotient of `P`,
then:
1. `h ∈ P₀`, and
2. `⟨h, hh⟩` dies in every open-kernel finite `2`-group quotient of `P₀` (because the normal core
   in `P` of an open normal `2`-power-index subgroup of `P₀` is a finite intersection of its
   conjugates inside `P₀`, hence open normal in `P` of `2`-power index!). -/
theorem dies_pro2_of_open_normal_two_power_index
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (P₀ : Subgroup P) [P₀.Normal] (hP₀_open : IsOpen (P₀ : Set P))
    (t₀ : ℕ) (hP₀_idx : P₀.index = 2 ^ t₀)
    (h : P)
    (h_dies : ∀ (Q : Type) [Group Q] [Finite Q],
      (∃ t : ℕ, Nat.card Q = 2 ^ t) →
      ∀ φ : P →* Q, IsOpen (φ.ker : Set P) → φ h = 1) :
    ∃ hh : h ∈ P₀,
      ∀ (Q : Type) [Group Q] [Finite Q],
        (∃ s : ℕ, Nat.card Q = 2 ^ s) →
        ∀ q : P₀ →* Q, IsOpen (q.ker : Set P₀) → q ⟨h, hh⟩ = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP₀_card : Nat.card (P ⧸ P₀) = 2 ^ t₀ := by
    rw [← Subgroup.index_eq_card, hP₀_idx]
  have _ : Finite (P ⧸ P₀) := Nat.finite_of_card_ne_zero (by rw [hP₀_card]; positivity)
  let _ : Fintype (P ⧸ P₀) := Fintype.ofFinite _
  -- Step 1: `h ∈ P₀` via the open-kernel finite 2-group quotient isomorphic to `P ⧸ P₀` in `Type 0`.
  let Q₀ : Type := TransportGroup (Fin (Fintype.card (P ⧸ P₀)))
  have _ : Finite Q₀ := inferInstanceAs (Finite (Fin (Fintype.card (P ⧸ P₀))))
  let eQ₀ : (P ⧸ P₀) ≃ Q₀ := Fintype.equivFin (P ⧸ P₀)
  let _ : Group Q₀ := eQ₀.symm.group
  let eQ₀_mul : (P ⧸ P₀) ≃* Q₀ :=
    { toEquiv := eQ₀
      map_mul' := fun a b => by
        change eQ₀ (a * b) = eQ₀ (eQ₀.symm (eQ₀ a) * eQ₀.symm (eQ₀ b))
        simp }
  have hQ₀_card : Nat.card Q₀ = 2 ^ t₀ := by
    rw [← Nat.card_congr eQ₀, hP₀_card]
  have hker_Q₀ : ((eQ₀_mul.toMonoidHom.comp (QuotientGroup.mk' P₀)).ker : Set P) = (P₀ : Set P) := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
    constructor
    · intro hx
      have h1 : QuotientGroup.mk' P₀ x = 1 := eQ₀_mul.injective (hx.trans (map_one _).symm)
      exact (QuotientGroup.eq_one_iff x).mp h1
    · intro hx
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  have hh : h ∈ P₀ := by
    have h1 := h_dies Q₀ ⟨t₀, hQ₀_card⟩ (eQ₀_mul.toMonoidHom.comp (QuotientGroup.mk' P₀))
      (hker_Q₀.symm ▸ hP₀_open)
    have h2 : QuotientGroup.mk' P₀ h = 1 := eQ₀_mul.injective (h1.trans (map_one _).symm)
    exact (QuotientGroup.eq_one_iff h).mp h2
  refine ⟨hh, ?_⟩
  -- Step 2: For any open-kernel `q : P₀ →* Q` into a finite 2-group `Q`, form the normal core `K ◁ P`.
  intro Q _ _ ⟨s, hQ_card⟩ q hq_open
  let N : Subgroup P := q.ker.map P₀.subtype
  have hN_le : N ≤ P₀ := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hN_open : IsOpen (N : Set P) := by
    have himg : (N : Set P) = Subtype.val '' (q.ker : Set P₀) := by
      ext x; simp [N]
    rw [himg]
    exact hP₀_open.isOpenMap_subtype_val _ hq_open
  have hN_sub : N.subgroupOf P₀ = q.ker := by
    ext x
    simp only [Subgroup.mem_subgroupOf, N, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨y, hy, hEq⟩ => (Subtype.ext hEq) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hN_norm_P₀ : ∀ (p : P) (hp : p ∈ P₀) (x : P), x ∈ N → p * x * p⁻¹ ∈ N := by
    rintro p hp _ ⟨y, hy, rfl⟩
    refine ⟨⟨p, hp⟩ * y * ⟨p, hp⟩⁻¹, ?_, rfl⟩
    exact Subgroup.Normal.conj_mem inferInstance y hy ⟨p, hp⟩
  let conjSub (g : P) : Subgroup P := N.map (MulAut.conj g).toMonoidHom
  have hconj_mem : ∀ (g x : P), x ∈ conjSub g ↔ g⁻¹ * x * g ∈ N := by
    intro g x
    simp only [conjSub, Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change g⁻¹ * (g * y * g⁻¹) * g ∈ N
      simpa [mul_assoc] using hy
    · intro hx
      exact ⟨g⁻¹ * x * g, hx, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
  have hconj_le : ∀ g : P, conjSub g ≤ P₀ := by
    intro g x hx
    rw [hconj_mem] at hx
    have h1 : g * (g⁻¹ * x * g) * g⁻¹ ∈ P₀ :=
      Subgroup.Normal.conj_mem inferInstance _ (hN_le hx) g
    simpa [mul_assoc] using h1
  have hconj_open : ∀ g : P, IsOpen (conjSub g : Set P) := by
    intro g
    have hpre : (conjSub g : Set P) = (fun x : P => g⁻¹ * x * g) ⁻¹' (N : Set P) := by
      ext x; exact hconj_mem g x
    rw [hpre]
    exact hN_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hconj_eq_of_coset : ∀ g₁ g₂ : P,
      (QuotientGroup.mk g₁ : P ⧸ P₀) = QuotientGroup.mk g₂ → conjSub g₁ = conjSub g₂ := by
    intro g₁ g₂ hEq
    have hmem : g₁⁻¹ * g₂ ∈ P₀ := QuotientGroup.eq.mp hEq
    ext x
    rw [hconj_mem, hconj_mem]
    constructor
    · intro hx
      have h1 := hN_norm_P₀ (g₁⁻¹ * g₂)⁻¹ (P₀.inv_mem hmem) (g₁⁻¹ * x * g₁) hx
      simpa [mul_assoc] using h1
    · intro hx
      have h1 := hN_norm_P₀ (g₁⁻¹ * g₂) hmem (g₂⁻¹ * x * g₂) hx
      simpa [mul_assoc] using h1
  let K : Subgroup P := ⨅ c : P ⧸ P₀, conjSub (Quotient.out c)
  have hK_le_conj : ∀ g : P, K ≤ conjSub g := by
    intro g x hx
    have hc : x ∈ conjSub (Quotient.out (QuotientGroup.mk g : P ⧸ P₀)) :=
      (Subgroup.mem_iInf.mp hx) (QuotientGroup.mk g)
    have hcos : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk g : P ⧸ P₀)) : P ⧸ P₀) =
        QuotientGroup.mk g := Quotient.out_eq _
    rwa [hconj_eq_of_coset _ _ hcos] at hc
  have hK_le_N : K ≤ N := by
    intro x hx
    have h1 := hK_le_conj 1 hx
    rw [hconj_mem] at h1
    simpa using h1
  have hK_le_P₀ : K ≤ P₀ := le_trans hK_le_N hN_le
  have hK_open : IsOpen (K : Set P) := by
    have hset : (K : Set P) = ⋂ c : P ⧸ P₀, (conjSub (Quotient.out c) : Set P) := by
      ext x; simp [K]
    rw [hset]
    exact isOpen_iInter_of_finite fun c => hconj_open (Quotient.out c)
  have hK_norm : K.Normal := by
    constructor
    intro x hx g
    rw [Subgroup.mem_iInf]
    intro c
    rw [hconj_mem]
    have h1 : x ∈ conjSub (g⁻¹ * Quotient.out c) := hK_le_conj (g⁻¹ * Quotient.out c) hx
    rw [hconj_mem] at h1
    simpa [mul_assoc] using h1
  -- Show `P₀ ⧸ K.subgroupOf P₀` embeds into `∏_{c : P ⧸ P₀} Q` (a finite 2-group!).
  let conjQ (g : P) : P₀ →* Q :=
    { toFun := fun p => q ⟨g⁻¹ * p.1 * g, by
        have h1 := Subgroup.Normal.conj_mem inferInstance p.1 p.2 g⁻¹
        simpa [mul_assoc] using h1⟩
      map_one' := by
        have h1 : (⟨g⁻¹ * (1 : P₀).1 * g, by simp⟩ : P₀) = 1 := Subtype.ext (by simp)
        rw [h1, map_one]
      map_mul' := fun a b => by
        rw [← map_mul]; congr 1; apply Subtype.ext
        change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group }
  let πProd : P₀ →* (P ⧸ P₀ → Q) := MonoidHom.pi fun c => conjQ (Quotient.out c)
  have hπProd_ker : πProd.ker = K.subgroupOf P₀ := by
    ext p
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]
    constructor
    · intro hp c
      rw [hconj_mem]
      have hc : conjQ (Quotient.out c) p = 1 := congrFun hp c
      have hmem : (⟨(Quotient.out c)⁻¹ * p.1 * Quotient.out c, by
          have h1 := Subgroup.Normal.conj_mem inferInstance p.1 p.2 (Quotient.out c)⁻¹
          simpa [mul_assoc] using h1⟩ : P₀) ∈ N.subgroupOf P₀ := by
        rw [hN_sub]; exact hc
      exact hmem
    · intro hp
      funext c
      have hc := hp c
      rw [hconj_mem] at hc
      change q ⟨(Quotient.out c)⁻¹ * p.1 * Quotient.out c, _⟩ = 1
      have hmem : (⟨(Quotient.out c)⁻¹ * p.1 * Quotient.out c, by
          have h1 := Subgroup.Normal.conj_mem inferInstance p.1 p.2 (Quotient.out c)⁻¹
          simpa [mul_assoc] using h1⟩ : P₀) ∈ q.ker := by
        rw [← hN_sub]; exact hc
      exact hmem
  have hP₀K_pg : IsPGroup 2 (P₀ ⧸ K.subgroupOf P₀) := by
    have hrange_le : Nat.card πProd.range ∣ Nat.card (P ⧸ P₀ → Q) :=
      Subgroup.card_subgroup_dvd_card πProd.range
    have hprod_card : Nat.card (P ⧸ P₀ → Q) = 2 ^ (Fintype.card (P ⧸ P₀) * s) := by
      rw [Nat.card_fun, hQ_card, Nat.card_eq_fintype_card, ← pow_mul, mul_comm]
    rw [hprod_card] at hrange_le
    have hquot_card : Nat.card (P₀ ⧸ K.subgroupOf P₀) = Nat.card πProd.range := by
      rw [← hπProd_ker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange πProd).toEquiv
    exact IsPGroup.of_card_dvd_pow (hquot_card ▸ hrange_le)
  have _ : Finite (P₀ ⧸ K.subgroupOf P₀) := by
    rw [← hπProd_ker]
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange πProd).toEquiv.symm
  obtain ⟨t₁, ht₁⟩ := (IsPGroup.iff_card (p := 2)).mp hP₀K_pg
  have hK_idx : K.index = 2 ^ (t₁ + t₀) := by
    have hmul := Subgroup.relIndex_mul_index hK_le_P₀
    have hrel : K.relIndex P₀ = 2 ^ t₁ := by
      change (K.subgroupOf P₀).index = 2 ^ t₁
      rw [Subgroup.index_eq_card, ht₁]
    rw [hrel, hP₀_idx, ← pow_add] at hmul
    exact hmul.symm
  have hK_card : Nat.card (P ⧸ K) = 2 ^ (t₁ + t₀) := by
    rw [← Subgroup.index_eq_card, hK_idx]
  have _ : Finite (P ⧸ K) := Nat.finite_of_card_ne_zero (by rw [hK_card]; positivity)
  let _ : Fintype (P ⧸ K) := Fintype.ofFinite _
  let QK : Type := TransportGroup (Fin (Fintype.card (P ⧸ K)))
  have _ : Finite QK := inferInstanceAs (Finite (Fin (Fintype.card (P ⧸ K))))
  let eQK : (P ⧸ K) ≃ QK := Fintype.equivFin (P ⧸ K)
  let _ : Group QK := eQK.symm.group
  let eQK_mul : (P ⧸ K) ≃* QK :=
    { toEquiv := eQK
      map_mul' := fun a b => by
        change eQK (a * b) = eQK (eQK.symm (eQK a) * eQK.symm (eQK b))
        simp }
  have hQK_card : Nat.card QK = 2 ^ (t₁ + t₀) := by
    rw [← Nat.card_congr eQK, hK_card]
  have hker_QK : ((eQK_mul.toMonoidHom.comp (QuotientGroup.mk' K)).ker : Set P) = (K : Set P) := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
    constructor
    · intro hx
      have h1 : QuotientGroup.mk' K x = 1 := eQK_mul.injective (hx.trans (map_one _).symm)
      exact (QuotientGroup.eq_one_iff x).mp h1
    · intro hx
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  have hhK : h ∈ K := by
    have h1 := h_dies QK ⟨t₁ + t₀, hQK_card⟩ (eQK_mul.toMonoidHom.comp (QuotientGroup.mk' K))
      (hker_QK.symm ▸ hK_open)
    have h2 : QuotientGroup.mk' K h = 1 := eQK_mul.injective (h1.trans (map_one _).symm)
    exact (QuotientGroup.eq_one_iff h).mp h2
  have hhN : h ∈ N := hK_le_N hhK
  have hh_ker : (⟨h, hh⟩ : P₀) ∈ q.ker := by
    rw [← hN_sub]; exact hhN
  exact hh_ker

end CoreArgumentPro2

/-! ### Section 3 (Prep 3): Detecting Any Finite Quotient in `SL_{2^k}(𝔽₂)` (Paper Lines 200–208) -/

section PermMatrixDetection

/-- **Prep 3 (Paper Lines 200–208):**
Any open-kernel homomorphism `ψ : P →* Q` into a finite group `Q` with `ψ h ≠ 1` embeds via
Cayley permutation matrices into `SL_{2^k}(ZMod 2)` for some `k ≥ 1`, preserving openness of the
kernel and `ρ₁ h ≠ 1`. -/
theorem exists_sl_pow_two_zmod2_detecting
    {P : Type*} [Group P] [TopologicalSpace P] (h : P)
    {Q : Type*} [Group Q] [Finite Q]
    (ψ : P →* Q) (hψ_open : IsOpen (ψ.ker : Set P)) (hψ_ne : ψ h ≠ 1) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (ρ₁ : P →* Matrix.SpecialLinearGroup (Fin (2 ^ k)) (ZMod 2)),
      IsOpen (ρ₁.ker : Set P) ∧ ρ₁ h ≠ 1 := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let k : ℕ := max 1 (Fintype.card Q)
  have hk : 1 ≤ k := le_max_left _ _
  have hle : Fintype.card Q ≤ 2 ^ k := by
    have h1 : Fintype.card Q ≤ k := le_max_right _ _
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let emb : Fin (Fintype.card Q) ↪ Fin (2 ^ k) := Fin.castLEEmb hle
  -- Extend left-multiplication permutation on `Q` to `Fin (2^k)` (fixing elements outside `emb`).
  let permOf (q : Q) : Equiv.Perm (Fin (2 ^ k)) :=
    { toFun := fun i =>
        if hi : i.1 < Fintype.card Q then
          emb (eQ (q * eQ.symm ⟨i.1, hi⟩))
        else i
      invFun := fun i =>
        if hi : i.1 < Fintype.card Q then
          emb (eQ (q⁻¹ * eQ.symm ⟨i.1, hi⟩))
        else i
      left_inv := fun i => by
        by_cases hi : i.1 < Fintype.card Q
        · have hlt : (emb (eQ (q * eQ.symm ⟨i.1, hi⟩))).1 < Fintype.card Q :=
            (eQ (q * eQ.symm ⟨i.1, hi⟩)).2
          simp only [hi, hlt, ↓reduceDIte]
          apply Fin.ext
          change (eQ (q⁻¹ * eQ.symm (eQ (q * eQ.symm ⟨i.1, hi⟩)))).1 = i.1
          simp
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i.1 < Fintype.card Q
        · have hlt : (emb (eQ (q⁻¹ * eQ.symm ⟨i.1, hi⟩))).1 < Fintype.card Q :=
            (eQ (q⁻¹ * eQ.symm ⟨i.1, hi⟩)).2
          simp only [hi, hlt, ↓reduceDIte]
          apply Fin.ext
          change (eQ (q * eQ.symm (eQ (q⁻¹ * eQ.symm ⟨i.1, hi⟩)))).1 = i.1
          simp
        · simp [hi] }
  let toPerm : Q →* Equiv.Perm (Fin (2 ^ k)) :=
    { toFun := permOf
      map_one' := by
        ext i
        by_cases hi : i.1 < Fintype.card Q <;> simp [permOf, emb]
      map_mul' := fun q₁ q₂ => by
        ext i
        by_cases hi : i.1 < Fintype.card Q
        · have hlt : (emb (eQ (q₂ * eQ.symm ⟨i.1, hi⟩))).1 < Fintype.card Q :=
            (eQ (q₂ * eQ.symm ⟨i.1, hi⟩)).2
          simp only [permOf, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
            hi, hlt, ↓reduceDIte]
          have hfin : (⟨(emb (eQ (q₂ * eQ.symm ⟨i.1, hi⟩))).1, hlt⟩ : Fin (Fintype.card Q)) =
              eQ (q₂ * eQ.symm ⟨i.1, hi⟩) := Fin.ext rfl
          rw [hfin, Equiv.symm_apply_apply, mul_assoc]
        · simp [permOf, hi] }
  have hdet_one : ∀ σ : Equiv.Perm (Fin (2 ^ k)), (σ.permMatrix (ZMod 2)).det = 1 := fun σ => by
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> decide
  let toSL : Q →* Matrix.SpecialLinearGroup (Fin (2 ^ k)) (ZMod 2) :=
    { toFun := fun q => ⟨(toPerm q)⁻¹.permMatrix (ZMod 2), hdet_one (toPerm q)⁻¹⟩
      map_one' := by apply Subtype.ext; simp [Matrix.permMatrix_one]
      map_mul' := fun q₁ q₂ => by
        apply Subtype.ext
        change ((toPerm (q₁ * q₂))⁻¹).permMatrix (ZMod 2) =
          (toPerm q₁)⁻¹.permMatrix (ZMod 2) * (toPerm q₂)⁻¹.permMatrix (ZMod 2)
        rw [map_mul, mul_inv_rev, Matrix.permMatrix_mul] }
  have htoSL_inj : Function.Injective toSL := by
    intro q₁ q₂ hEq
    have hmat : (toPerm q₁)⁻¹.permMatrix (ZMod 2) = (toPerm q₂)⁻¹.permMatrix (ZMod 2) :=
      congrArg Subtype.val hEq
    have hperm_entry : ∀ (σ : Equiv.Perm (Fin (2 ^ k))) (r c : Fin (2 ^ k)),
        (σ.permMatrix (ZMod 2)) r c = if σ r = c then 1 else 0 := fun σ r c => by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hidx : (emb (eQ (1 : Q))).1 < Fintype.card Q := (eQ 1).2
    have hEntry' := congrFun (congrFun hmat (emb (eQ 1))) ((toPerm q₁)⁻¹ (emb (eQ 1)))
    rw [hperm_entry, hperm_entry] at hEntry'
    have hne01 : (1 : ZMod 2) ≠ 0 := by decide
    have hperm_eq : (toPerm q₁)⁻¹ (emb (eQ 1)) = (toPerm q₂)⁻¹ (emb (eQ 1)) := by
      by_contra hne
      have hne' : (toPerm q₂)⁻¹ (emb (eQ 1)) ≠ (toPerm q₁)⁻¹ (emb (eQ 1)) := Ne.symm hne
      simp only [↓reduceIte, hne'] at hEntry'
      exact hne01 hEntry'
    have h1 : (toPerm q₁)⁻¹ (emb (eQ 1)) = emb (eQ q₁⁻¹) := by
      change (permOf q₁).symm (emb (eQ 1)) = emb (eQ q₁⁻¹)
      simp only [permOf, Equiv.symm_mk, Equiv.coe_fn_mk, hidx, ↓reduceDIte]
      congr 1; simp [emb]
    have h2 : (toPerm q₂)⁻¹ (emb (eQ 1)) = emb (eQ q₂⁻¹) := by
      change (permOf q₂).symm (emb (eQ 1)) = emb (eQ q₂⁻¹)
      simp only [permOf, Equiv.symm_mk, Equiv.coe_fn_mk, hidx, ↓reduceDIte]
      congr 1; simp [emb]
    rw [h1, h2] at hperm_eq
    exact inv_injective (eQ.injective (emb.injective hperm_eq))
  let ρ₁ : P →* Matrix.SpecialLinearGroup (Fin (2 ^ k)) (ZMod 2) := toSL.comp ψ
  have hker : (ρ₁.ker : Set P) = (ψ.ker : Set P) := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, ρ₁, MonoidHom.comp_apply]
    exact ⟨fun hx => htoSL_inj (hx.trans (map_one toSL).symm), fun hx => by rw [hx, map_one]⟩
  refine ⟨k, hk, ρ₁, hker.symm ▸ hψ_open, ?_⟩
  intro h1
  exact hψ_ne (htoSL_inj (h1.trans (map_one toSL).symm))

end PermMatrixDetection

/-! ### Section 4 (Piece P1): Exact Point-Count Limit `#Hom(A₀, SL_{2^k}(𝔽_{2^(a+1)})) / q^D → 1` -/

section PointCountLimit

/-- Unique continuous extension of a homomorphism `ρ : G →* J` (into a finite group `J : Type`)
to `completion (GrpCat.of G) ⟶ ProfiniteGrp.ofFiniteGrp (FiniteGrp.of J)`. -/
noncomputable def completionLiftFinite {G J : Type} [Group G] [Group J] [Finite J]
    (ρ : G →* J) :
    completion (GrpCat.of G) ⟶ ProfiniteGrp.ofFiniteGrp (FiniteGrp.of J) :=
  (ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of G)
    (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of J))).symm (GrpCat.ofHom ρ)

lemma completionLiftFinite_eta {G J : Type} [Group G] [Group J] [Finite J]
    (ρ : G →* J) (g : G) :
    profHom (completionLiftFinite ρ) (etaFn (GrpCat.of G) g) = ρ g := by
  let PQ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of J)
  have h := (ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of G) PQ).apply_symm_apply
    (GrpCat.ofHom ρ)
  exact congrArg (fun f : GrpCat.of G ⟶ (CategoryTheory.forget₂ ProfiniteGrp GrpCat).obj PQ =>
    f.hom g) h

lemma completionLiftFinite_ker_isOpen {G J : Type} [Group G] [Group J] [Finite J]
    (ρ : G →* J) :
    IsOpen ((profHom (completionLiftFinite ρ)).ker : Set (completion (GrpCat.of G))) := by
  let PQ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of J)
  have _ : Finite PQ := ‹Finite J›
  have _ : DiscreteTopology PQ := Finite.instDiscreteTopology
  have hcont : Continuous (profHom (completionLiftFinite ρ)) :=
    (completionLiftFinite ρ).hom.continuous
  have hpre : ((profHom (completionLiftFinite ρ)).ker : Set (completion (GrpCat.of G))) =
      (profHom (completionLiftFinite ρ)) ⁻¹' {(1 : J)} := by
    ext x; exact Iff.rfl
  rw [hpre]
  exact hcont.isOpen_preimage _ (isOpen_discrete _)

/-- Dense image of `etaFn (GrpCat.of G)` inside `completion (GrpCat.of G)`. -/
private lemma denseRange_etaFn (G : Type) [Group G] :
    DenseRange (etaFn (GrpCat.of G)) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)

/-- A continuous homomorphism from a compact group to a discrete finite group that vanishes on
the kernel of a continuous surjection `f₀` factors continuously through `f₀`. -/
private lemma factor_through_profinite_surj {A₀ M₀ J : Type} [Group A₀] [Group M₀]
    [Group J] [Finite J]
    (f₀ : completion (GrpCat.of A₀) ⟶ completion (GrpCat.of M₀))
    (hf₀_surj : Function.Surjective (profHom f₀))
    (ρ : A₀ →* J)
    (hkill : ∀ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c = 1) :
    ∃ ψ : M₀ →* J, f₀ ≫ completionLiftFinite ψ = completionLiftFinite ρ := by
  let PQ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of J)
  have _ : Finite PQ := ‹Finite J›
  have _ : DiscreteTopology PQ := Finite.instDiscreteTopology
  let gFun : completion (GrpCat.of M₀) → J := fun y =>
    profHom (completionLiftFinite ρ) (Classical.choose (hf₀_surj y))
  have hg_eq : ∀ x : completion (GrpCat.of A₀),
      gFun (profHom f₀ x) = profHom (completionLiftFinite ρ) x := by
    intro x
    let x' := Classical.choose (hf₀_surj (profHom f₀ x))
    have hx' : profHom f₀ x' = profHom f₀ x := Classical.choose_spec (hf₀_surj (profHom f₀ x))
    have hker : x' * x⁻¹ ∈ (profHom f₀).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx', mul_inv_cancel]
    have h1 := hkill (x' * x⁻¹) hker
    rw [map_mul, map_inv] at h1
    exact eq_of_mul_inv_eq_one h1
  let gHom : completion (GrpCat.of M₀) →* PQ :=
    { toFun := gFun
      map_one' := by
        have h1 := hg_eq 1
        rw [map_one, map_one] at h1
        exact h1
      map_mul' := fun y₁ y₂ => by
        obtain ⟨x₁, rfl⟩ := hf₀_surj y₁
        obtain ⟨x₂, rfl⟩ := hf₀_surj y₂
        rw [← map_mul, hg_eq, hg_eq, hg_eq, map_mul] }
  have hg_cont : Continuous gHom := by
    rw [continuous_discrete_rng]
    intro q
    have hcompl : (gHom ⁻¹' {q})ᶜ = (profHom f₀) '' ((profHom (completionLiftFinite ρ)) ⁻¹' {q})ᶜ := by
      ext y
      obtain ⟨x, rfl⟩ := hf₀_surj y
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · intro hne
        exact ⟨x, fun hx => hne (by rw [← hg_eq x] at hx; exact hx), rfl⟩
      · rintro ⟨x', hx', hfx⟩
        have hEq : gFun (profHom f₀ x') = gFun (profHom f₀ x) := congrArg gFun hfx
        rw [hg_eq x', hg_eq x] at hEq
        intro h
        exact hx' (by rw [hEq, ← hg_eq x]; exact h)
    have hopen_pre : IsOpen ((profHom (completionLiftFinite ρ)) ⁻¹' {q}) :=
      (completionLiftFinite ρ).hom.continuous.isOpen_preimage _ (isOpen_discrete _)
    have hclosed_compl : IsClosed ((gHom ⁻¹' {q})ᶜ) := by
      rw [hcompl]
      exact (hopen_pre.isClosed_compl.isCompact.image f₀.hom.continuous).isClosed
    exact compl_compl (gHom ⁻¹' {q}) ▸ hclosed_compl.isOpen_compl
  let gProf : completion (GrpCat.of M₀) ⟶ PQ :=
    ProfiniteGrp.ofHom (X := completion (GrpCat.of M₀)) (Y := PQ) ⟨gHom, hg_cont⟩
  let ψ : M₀ →* J := (ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of M₀) PQ gProf).hom
  have hlift_ψ : completionLiftFinite ψ = gProf :=
    (ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of M₀) PQ).symm_apply_apply gProf
  refine ⟨ψ, ?_⟩
  rw [hlift_ψ]
  apply ConcreteCategory.hom_ext
  intro x
  change gFun (profHom f₀ x) = profHom (completionLiftFinite ρ) x
  exact hg_eq x

/-- **Finite-Quotient Split & Nontrivial-on-`C` Bound for Topologically Finitely Generated Kernel:**
Reduces the counting bound via the finite quotient `Q := Â₀ ⧸ ⨅ ρ, ker(ρ̂)` and
`Lemma22SLnCore.card_hom_sl_nontrivial_on_normal_le`. -/
theorem card_hom_sl_split_and_nontrivial_le
    {A₀ M₀ : Type} [Group A₀] [Group.FG A₀] [Group M₀]
    (f₀ : completion (GrpCat.of A₀) ⟶ completion (GrpCat.of M₀))
    (hf₀_surj : Function.Surjective (profHom f₀))
    {d r₀ : ℕ}
    (cGen : Fin d → (profHom f₀).ker)
    (hcGen : Subgroup.topologicalClosure
      (Subgroup.closure (Set.range fun i => (cGen i : completion (GrpCat.of A₀)))) =
      (profHom f₀).ker)
    (mGen : Fin r₀ → M₀)
    (hmGen : Subgroup.closure (Set.range mGen) = ⊤)
    (K : Type) [Field K] [Fintype K] [CharP K 2] (k : ℕ) (hk : 1 ≤ k) :
    let J := Matrix.SpecialLinearGroup (Fin (2 ^ k)) K
    Nat.card (A₀ →* J) =
      Nat.card (M₀ →* J) +
        Nat.card { ρ : A₀ →* J // ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } ∧
    Nat.card { ρ : A₀ →* J // ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } ≤
      (Nat.card J) ^ d * (2 ^ k * (Fintype.card K) ^ ((2 ^ k) ^ 2 - 2)) ^ r₀ := by
  intro J
  have _ : Finite (A₀ →* J) := by
    obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp ‹Group.FG A₀›
    have _ : Finite S := hS_fin.to_subtype
    have hinj : Function.Injective (fun (ρ : A₀ →* J) (s : S) => ρ s.1) := by
      intro ρ₁ ρ₂ hEq
      apply MonoidHom.ext; intro a
      have htop : (⊤ : Subgroup A₀) ≤ MonoidHom.eqLocus ρ₁ ρ₂ := by
        rw [← hS_gen, Subgroup.closure_le]
        intro s hs; exact congrFun hEq ⟨s, hs⟩
      exact htop (Subgroup.mem_top a)
    exact Finite.of_injective _ hinj
  have _ : Finite (M₀ →* J) := by
    have hinj : Function.Injective (fun (ψ : M₀ →* J) (i : Fin r₀) => ψ (mGen i)) := by
      intro ψ₁ ψ₂ hEq
      apply MonoidHom.ext; intro m
      have htop : (⊤ : Subgroup M₀) ≤ MonoidHom.eqLocus ψ₁ ψ₂ := by
        rw [← hmGen, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩; exact congrFun hEq i
      exact htop (Subgroup.mem_top m)
    exact Finite.of_injective _ hinj
  -- Bijection between factoring maps `A₀ →* J` and `M₀ →* J`.
  have _ : Finite (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of J)) := inferInstanceAs (Finite J)
  let Factoring := { ρ : A₀ →* J // ∀ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c = 1 }
  let Nontriv := { ρ : A₀ →* J // ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 }
  let pullHom (ψ : M₀ →* J) : A₀ →* J :=
    { toFun := fun a => profHom (f₀ ≫ completionLiftFinite ψ) (etaFn (GrpCat.of A₀) a)
      map_one' := by
        change profHom (f₀ ≫ completionLiftFinite ψ) ((eta (GrpCat.of A₀)).hom 1) = 1
        rw [map_one, map_one]
      map_mul' := fun a₁ a₂ => by
        change profHom (f₀ ≫ completionLiftFinite ψ) ((eta (GrpCat.of A₀)).hom (a₁ * a₂)) = _
        rw [map_mul, map_mul]; rfl }
  have hpull_lift : ∀ ψ : M₀ →* J,
      completionLiftFinite (pullHom ψ) = f₀ ≫ completionLiftFinite ψ := fun ψ => by
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    apply GrpCat.hom_ext; ext a
    exact completionLiftFinite_eta (pullHom ψ) a
  let eFac : (M₀ →* J) ≃ Factoring :=
    { toFun := fun ψ =>
        ⟨pullHom ψ, fun c hc => by
          rw [hpull_lift ψ]
          change profHom (completionLiftFinite ψ) (profHom f₀ c) = 1
          rw [MonoidHom.mem_ker.mp hc, map_one]⟩
      invFun := fun ρ => Classical.choose (factor_through_profinite_surj f₀ hf₀_surj ρ.1 ρ.2)
      left_inv := fun ψ => by
        have hspec := Classical.choose_spec (factor_through_profinite_surj f₀ hf₀_surj (pullHom ψ)
          (fun c hc => by
            rw [hpull_lift ψ]
            change profHom (completionLiftFinite ψ) (profHom f₀ c) = 1
            rw [MonoidHom.mem_ker.mp hc, map_one]))
        have hspec' := hspec.trans (hpull_lift ψ)
        apply MonoidHom.ext; intro m
        obtain ⟨x, hx⟩ := hf₀_surj (etaFn (GrpCat.of M₀) m)
        have h1 := congrArg (fun u => profHom u x) hspec'
        change profHom (completionLiftFinite _) (profHom f₀ x) =
          profHom (completionLiftFinite ψ) (profHom f₀ x) at h1
        rw [hx, completionLiftFinite_eta, completionLiftFinite_eta] at h1
        exact h1
      right_inv := fun ρ => by
        apply Subtype.ext
        have hspec := Classical.choose_spec (factor_through_profinite_surj f₀ hf₀_surj ρ.1 ρ.2)
        apply MonoidHom.ext; intro a
        have h1 := congrArg (fun u => profHom u (etaFn (GrpCat.of A₀) a)) hspec
        exact h1.trans (completionLiftFinite_eta ρ.1 a) }
  have hsplit : Nat.card (A₀ →* J) = Nat.card (M₀ →* J) + Nat.card Nontriv := by
    let eSum : (A₀ →* J) ≃ Factoring ⊕ Nontriv :=
      { toFun := fun ρ =>
          if h : ∀ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c = 1 then
            Sum.inl ⟨ρ, h⟩
          else
            Sum.inr ⟨ρ, by push Not at h; exact h⟩
        invFun := fun s => Sum.elim Subtype.val Subtype.val s
        left_inv := fun ρ => by
          by_cases h : ∀ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c = 1
          · change Sum.elim Subtype.val Subtype.val (if h' : _ then Sum.inl ⟨ρ, h'⟩ else _) = ρ
            rw [dite_eq_left h]; rfl
          · change Sum.elim Subtype.val Subtype.val (if h' : _ then Sum.inl ⟨ρ, h'⟩ else _) = ρ
            rw [dite_eq_right h]; rfl
        right_inv := fun s => by
          rcases s with ⟨ρ, h⟩ | ⟨ρ, hne_ex⟩
          · change (if h' : _ then (Sum.inl ⟨ρ, h'⟩ : Factoring ⊕ Nontriv) else _) = Sum.inl ⟨ρ, h⟩
            rw [dite_eq_left h]
          · have hnot : ¬ ∀ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c = 1 := by
              obtain ⟨c, hc, hne⟩ := hne_ex
              exact fun hall => hne (hall c hc)
            change (if h' : _ then (Sum.inl ⟨ρ, h'⟩ : Factoring ⊕ Nontriv) else _) = Sum.inr ⟨ρ, hne_ex⟩
            rw [dite_eq_right hnot]; rfl }
    rw [Nat.card_congr eSum, Nat.card_sum, Nat.card_congr eFac]
  refine ⟨hsplit, ?_⟩
  -- Build finite quotient `Q := Â₀ ⧸ U` where `U = ⨅ ρ : A₀ →* J, ker(ρ̂)`.
  let U : Subgroup (completion (GrpCat.of A₀)) :=
    ⨅ ρ : A₀ →* J, (profHom (completionLiftFinite ρ)).ker
  have hU_norm : U.Normal := Subgroup.normal_iInf_normal fun ρ => MonoidHom.normal_ker _
  have hU_open : IsOpen (U : Set (completion (GrpCat.of A₀))) := by
    have hset : (U : Set (completion (GrpCat.of A₀))) =
        ⋂ ρ : A₀ →* J, ((profHom (completionLiftFinite ρ)).ker : Set _) := by
      ext x; simp [U]
    rw [hset]
    exact isOpen_iInter_of_finite fun ρ => completionLiftFinite_ker_isOpen ρ
  let Q := completion (GrpCat.of A₀) ⧸ U
  let π : completion (GrpCat.of A₀) →* Q := QuotientGroup.mk' U
  -- Every subgroup of `Q` has open (hence closed!) preimage under `π` since `U ≤ ker π`.
  have hcomap_closed : ∀ S : Subgroup Q,
      IsClosed (S.comap π : Set (completion (GrpCat.of A₀))) := by
    intro S
    have hopen : IsOpen (S.comap π : Set (completion (GrpCat.of A₀))) := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      refine ⟨(fun y => x⁻¹ * y) ⁻¹' (U : Set _), ?_,
        hU_open.preimage (continuous_const.mul continuous_id), by simp⟩
      intro y hy
      have hxy : x⁻¹ * y ∈ U := hy
      have hπy : π y = π x := by
        have h1 : π (x⁻¹ * y) = 1 := (QuotientGroup.eq_one_iff _).mpr hxy
        rw [map_mul, map_inv] at h1
        exact (eq_of_inv_mul_eq_one h1).symm
      change π y ∈ S
      rw [hπy]
      exact hx
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (S.comap π : Set (completion (GrpCat.of A₀))),
      ?_, hopen.preimage (continuous_const.mul continuous_id), by simp⟩
    intro y hy hyS
    apply hx
    have hy' : x⁻¹ * y ∈ S.comap π := hy
    have hyS' : y ∈ S.comap π := hyS
    have hmem : y * (x⁻¹ * y)⁻¹ ∈ S.comap π := (S.comap π).mul_mem hyS' ((S.comap π).inv_mem hy')
    simpa [mul_assoc] using hmem
  let CQ : Subgroup Q := (profHom f₀).ker.map π
  have hCQ_norm : CQ.Normal := by
    constructor
    rintro _ ⟨c, hc, rfl⟩ q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U q
    exact ⟨x * c * x⁻¹, Subgroup.Normal.conj_mem inferInstance c hc x, by simp [map_mul, map_inv]; rfl⟩
  -- `CQ` is abstractly generated by `{π (cGen i) | i : Fin d}`!
  let cGenQ : Fin d → CQ := fun i => ⟨π (cGen i).1, ⟨(cGen i).1, (cGen i).2, rfl⟩⟩
  have hcGenQ : Subgroup.closure (Set.range cGenQ) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨q, ⟨c, hc, rfl⟩⟩ _
    let Hsub : Subgroup Q := (Subgroup.closure (Set.range cGenQ)).map CQ.subtype
    have hHsub_closed : IsClosed ((Hsub.comap π : Subgroup _) : Set (completion (GrpCat.of A₀))) :=
      hcomap_closed Hsub
    have hle_pre : Subgroup.closure (Set.range fun i => (cGen i : completion (GrpCat.of A₀))) ≤
        Hsub.comap π := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨cGenQ i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
    have hcl_le : Subgroup.topologicalClosure
        (Subgroup.closure (Set.range fun i => (cGen i : completion (GrpCat.of A₀)))) ≤
        Hsub.comap π :=
      closure_minimal hle_pre hHsub_closed
    rw [hcGen] at hcl_le
    obtain ⟨y, hy, hEq⟩ := hcl_le hc
    have hsubEq : y = ⟨π c, ⟨c, hc, rfl⟩⟩ := Subtype.ext hEq
    exact hsubEq ▸ hy
  -- Lift `mGen : Fin r₀ → M₀` along `f₀` to `lifts : Fin r₀ → Q` generating `Q` modulo `CQ`!
  let lifts : Fin r₀ → Q := fun j =>
    π (Classical.choose (hf₀_surj (etaFn (GrpCat.of M₀) (mGen j))))
  have hQ_gen : CQ ⊔ Subgroup.closure (Set.range lifts) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U q
    let Ssub : Subgroup Q := CQ ⊔ Subgroup.closure (Set.range lifts)
    let Pre : Subgroup (completion (GrpCat.of A₀)) := Ssub.comap π
    have hPre_closed : IsClosed (Pre : Set (completion (GrpCat.of A₀))) := hcomap_closed Ssub
    have hker_le : (profHom f₀).ker ≤ Pre := fun c hc =>
      le_sup_left (α := Subgroup Q) ⟨c, hc, rfl⟩
    have himg_closed : IsClosed ((profHom f₀) '' (Pre : Set (completion (GrpCat.of A₀)))) :=
      (hPre_closed.isCompact.image f₀.hom.continuous).isClosed
    have hM₀_le : ∀ m : M₀, etaFn (GrpCat.of M₀) m ∈ (profHom f₀) '' (Pre : Set _) := by
      have hsub : (⊤ : Subgroup M₀) ≤
          (Pre.map (profHom f₀)).comap (eta (GrpCat.of M₀)).hom := by
        rw [← hmGen, Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Classical.choose (hf₀_surj (etaFn (GrpCat.of M₀) (mGen j))), ?_,
          Classical.choose_spec (hf₀_surj (etaFn (GrpCat.of M₀) (mGen j)))⟩
        exact le_sup_right (α := Subgroup Q) (Subgroup.subset_closure ⟨j, rfl⟩)
      intro m
      exact hsub (Subgroup.mem_top m)
    have himg_univ : (profHom f₀) '' (Pre : Set (completion (GrpCat.of A₀))) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro y
      have hdense := denseRange_etaFn M₀
      have hsub : Set.range (etaFn (GrpCat.of M₀)) ⊆ (profHom f₀) '' (Pre : Set _) := by
        rintro _ ⟨m, rfl⟩; exact hM₀_le m
      have hcl : closure (Set.range (etaFn (GrpCat.of M₀))) ⊆ (profHom f₀) '' (Pre : Set _) :=
        closure_minimal hsub himg_closed
      rw [hdense.closure_eq] at hcl
      exact hcl trivial
    obtain ⟨x', hx'Pre, hfx'⟩ : ∃ x' ∈ Pre, profHom f₀ x' = profHom f₀ x := by
      have hmem : profHom f₀ x ∈ (profHom f₀) '' (Pre : Set _) := by rw [himg_univ]; trivial
      exact hmem
    have hdiff : x * x'⁻¹ ∈ (profHom f₀).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfx', mul_inv_cancel]
    have hx_pre : x ∈ Pre := by
      have hprod := Pre.mul_mem (hker_le hdiff) hx'Pre
      simpa [mul_assoc] using hprod
    exact hx_pre
  -- Inject `Nontriv` into `{ ρ̄ : Q →* J // ∃ c : CQ, ρ̄ c.1 ≠ 1 }` and apply `Lemma22SLnCore`!
  let liftQ (ρ : A₀ →* J) : Q →* J :=
    QuotientGroup.lift U (profHom (completionLiftFinite ρ)) fun u hu =>
      (Subgroup.mem_iInf.mp hu) ρ
  have htoQ_ex : ∀ x : Nontriv, ∃ c : CQ, liftQ x.1 c.1 ≠ 1 := by
    intro x
    obtain ⟨c, hc, hne⟩ := x.2
    exact ⟨⟨π c, ⟨c, hc, rfl⟩⟩, hne⟩
  let toQHom : Nontriv → { ρQ : Q →* J // ∃ c : CQ, ρQ c.1 ≠ 1 } :=
    fun x => ⟨liftQ x.1, htoQ_ex x⟩
  have htoQHom_inj : Function.Injective toQHom := by
    intro ⟨ρ₁, _⟩ ⟨ρ₂, _⟩ hEq
    apply Subtype.ext; apply MonoidHom.ext; intro a
    have h1 := congrArg (fun f : { ρQ : Q →* J // ∃ c : CQ, ρQ c.1 ≠ 1 } =>
      f.1 (π (etaFn (GrpCat.of A₀) a))) hEq
    change profHom (completionLiftFinite ρ₁) (etaFn (GrpCat.of A₀) a) =
      profHom (completionLiftFinite ρ₂) (etaFn (GrpCat.of A₀) a) at h1
    rwa [completionLiftFinite_eta, completionLiftFinite_eta] at h1
  have hQ_bound := card_hom_sl_nontrivial_on_normal_le CQ cGenQ hcGenQ lifts hQ_gen K k hk
  have _ : Finite { ρQ : Q →* J // ∃ c : CQ, ρQ c.1 ≠ 1 } := by
    have _ : Finite Q := by
      have hinj : Function.Injective (fun q : Q =>
          fun ρ : A₀ →* J => QuotientGroup.lift U (profHom (completionLiftFinite ρ))
            (fun u hu => (Subgroup.mem_iInf.mp hu) ρ) q) := by
        intro q₁ q₂ hEq
        obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective U q₁
        obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective U q₂
        apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_iInf]
        intro ρ
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        have h1 := congrFun hEq ρ
        change profHom (completionLiftFinite ρ) x₁ = profHom (completionLiftFinite ρ) x₂ at h1
        rw [h1, inv_mul_cancel]
      exact Finite.of_injective _ hinj
    have _ : Finite (Q →* J) := Finite.of_injective (fun f : Q →* J => (f : Q → J)) DFunLike.coe_injective
    exact inferInstance
  exact le_trans (Nat.card_le_card_of_injective toQHom htoQHom_inj) hQ_bound

/-- Helper: any sequence `f : ℕ → ℝ` converging to `1` is uniformly bounded above by a constant `C ≥ 0`. -/
private lemma exists_upper_bound_of_tendsto_one (f : ℕ → ℝ) (hf : Tendsto f atTop (nhds 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ, f a ≤ C := by
  have hev : ∀ᶠ a in atTop, f a < 2 := hf.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let C : ℝ := 2 + ∑ i ∈ Finset.range N, |f i|
  refine ⟨C, by positivity, fun a => ?_⟩
  by_cases ha : N ≤ a
  · have h1 := le_of_lt (hN a ha)
    have h2 : 0 ≤ ∑ i ∈ Finset.range N, |f i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have ha_mem : a ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have h1 : f a ≤ |f a| := le_abs_self _
    have h2 : |f a| ≤ ∑ i ∈ Finset.range N, |f i| :=
      Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) ha_mem
    linarith

/-- **Piece P1a (Free Model Exact Point-Count Limit, Paper Eq. `(eq:top-count)`, `δ = 0`):**
If `A₀` is finitely generated, `f₀ : completion (GrpCat.of A₀) ⟶ completion (GrpCat.of (FreeGroup (Fin r₀)))`
is surjective with kernel topologically generated by `d` elements, `k ≥ 1`, `n = 2^k`,
`m = n^2 - 1`, and `(d + 1) * m + 2 < r₀`, then:
`#(A₀ →* SL_n(𝔽_{2^(a+1)})) / (2^(a+1))^(r₀ * m) → 1` as `a → ∞`! -/
theorem lemma22_point_count_tendsto_one_free
    {A₀ : Type} [Group A₀] [Group.FG A₀]
    {d r₀ : ℕ}
    (f₀ : completion (GrpCat.of A₀) ⟶ completion (GrpCat.of (FreeGroup (Fin r₀))))
    (hf₀_surj : Function.Surjective (profHom f₀))
    (cGen : Fin d → (profHom f₀).ker)
    (hcGen : Subgroup.topologicalClosure
      (Subgroup.closure (Set.range fun i => (cGen i : completion (GrpCat.of A₀)))) =
      (profHom f₀).ker)
    (k : ℕ) (hk : 1 ≤ k)
    (hr₀ : (d + 1) * ((2 ^ k) ^ 2 - 1) + 2 < r₀) :
    Tendsto
      (fun a : ℕ =>
        (Nat.card (A₀ →* Matrix.SpecialLinearGroup (Fin (2 ^ k)) (GaloisField 2 (a + 1))) : ℝ) /
          ((2 : ℝ) ^ (a + 1)) ^ (r₀ * ((2 ^ k) ^ 2 - 1)))
      atTop (nhds 1) := by
  set n : ℕ := 2 ^ k
  set m : ℕ := n ^ 2 - 1
  have hn : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa [n] using this
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_fin : ∀ a : ℕ, Finite (GaloisField 2 (a + 1)) := fun a =>
    Nat.finite_of_card_ne_zero (by rw [GaloisField.card 2 (a + 1) (Nat.succ_ne_zero a)]; positivity)
  let _ : ∀ a : ℕ, Fintype (GaloisField 2 (a + 1)) := fun a => Fintype.ofFinite _
  have hK_card : ∀ a : ℕ, Fintype.card (GaloisField 2 (a + 1)) = 2 ^ (a + 1) := fun a => by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (a + 1) (Nat.succ_ne_zero a)
  let SLnCard : ℕ → ℝ := fun a =>
    (Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ)
  have hSL_pos : ∀ a : ℕ, 0 < SLnCard a := fun a =>
    Nat.cast_pos.mpr (@Nat.card_pos _ ⟨1⟩ _)
  have hSL_asymp : Tendsto (fun a : ℕ => SLnCard a / ((2 : ℝ) ^ (a + 1)) ^ m) atTop (nhds 1) := by
    have hK_inf : Tendsto (fun a : ℕ => (Fintype.card (GaloisField 2 (a + 1)) : ℝ)) atTop atTop := by
      have hpow : Tendsto (fun a : ℕ => ((2 : ℝ) ^ (a + 1))) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
      exact hpow.congr fun a => by rw [hK_card a]; push_cast; rfl
    refine (card_sl_div_pow_tendsto_one n hn (fun a => GaloisField 2 (a + 1)) hK_inf).congr fun a => ?_
    dsimp only [SLnCard]
    let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, hK_card a]; push_cast; rfl
  obtain ⟨C_J, hC_J_nn, hC_J⟩ := exists_upper_bound_of_tendsto_one _ hSL_asymp
  have hmGen : Subgroup.closure (Set.range (FreeGroup.of : Fin r₀ → FreeGroup (Fin r₀))) = ⊤ := by
    rw [eq_top_iff]; intro x _
    exact FreeGroup.induction_on x (Subgroup.one_mem _)
      (fun j => Subgroup.subset_closure ⟨j, rfl⟩)
      (fun j _ => Subgroup.inv_mem _ (Subgroup.subset_closure ⟨j, rfl⟩))
      (fun _ _ ha hb => Subgroup.mul_mem _ ha hb)
  let Ycount : ℕ → ℝ := fun a =>
    (Nat.card (A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ)
  let fac : ℕ → ℝ := fun a => (SLnCard a) ^ r₀
  let nt : ℕ → ℝ := fun a => Ycount a - fac a
  let C_err : ℝ := C_J ^ d * (n : ℝ) ^ r₀
  have hSLn_le : ∀ a : ℕ, SLnCard a ≤ C_J * ((2 : ℝ) ^ (a + 1)) ^ m := fun a => by
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (a + 1)) ^ m := by positivity
    exact (div_le_iff₀ hpos).mp (hC_J a)
  have hfac_eq : ∀ a : ℕ,
      (Nat.card (FreeGroup (Fin r₀) →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ) =
        fac a := fun a => by
    have h1 : Nat.card (FreeGroup (Fin r₀) →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) =
        (Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)))) ^ r₀ := by
      rw [Nat.card_congr FreeGroup.lift.symm, Nat.card_fun, Nat.card_fin]
    rw [h1]; push_cast; rfl
  have hnt_bound : ∀ a : ℕ,
      0 ≤ nt a ∧ nt a ≤ C_err * ((2 : ℝ) ^ (a + 1)) ^ (d * m + (n ^ 2 - 2) * r₀) := by
    intro a
    obtain ⟨hsp, hbd⟩ := card_hom_sl_split_and_nontrivial_le f₀ hf₀_surj cGen hcGen
      FreeGroup.of hmGen (GaloisField 2 (a + 1)) k hk
    have hnt_eq : nt a =
        (Nat.card { ρ : A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)) //
          ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } : ℝ) := by
      dsimp only [nt, Ycount]
      rw [hsp, Nat.cast_add, hfac_eq a]
      ring
    rw [hnt_eq]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hbdR : (Nat.card { ρ : A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)) //
          ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } : ℝ) ≤
        (SLnCard a) ^ d * ((n : ℝ) * ((2 : ℝ) ^ (a + 1)) ^ (n ^ 2 - 2)) ^ r₀ := by
      have hcast : ((Nat.card { ρ : A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)) //
            ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } : ℕ) : ℝ) ≤
          (((Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)))) ^ d *
            (n * (Fintype.card (GaloisField 2 (a + 1))) ^ (n ^ 2 - 2)) ^ r₀ : ℕ) : ℝ) := by
        exact_mod_cast hbd
      simpa [SLnCard, hK_card a] using hcast
    calc _ ≤ (SLnCard a) ^ d * ((n : ℝ) * ((2 : ℝ) ^ (a + 1)) ^ (n ^ 2 - 2)) ^ r₀ := hbdR
      _ ≤ (C_J * ((2 : ℝ) ^ (a + 1)) ^ m) ^ d *
            ((n : ℝ) * ((2 : ℝ) ^ (a + 1)) ^ (n ^ 2 - 2)) ^ r₀ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_left₀ (le_of_lt (hSL_pos a)) (hSLn_le a) d
      _ = C_err * ((2 : ℝ) ^ (a + 1)) ^ (d * m + (n ^ 2 - 2) * r₀) := by
          dsimp only [C_err]
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
          have h1 : m * d = d * m := mul_comm m d
          rw [h1]
          ring
  let SLnCard' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => SLnCard a
  let Ycount' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => Ycount a
  let fac' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => fac a
  let nt' : ℕ → ℝ := fun a => match a with | 0 => 0 | a + 1 => nt a
  have hasymp' := (pro_two_top_count_asymptotic n d r₀ 0 hn (by omega) hr₀
    Ycount' fac' nt' SLnCard' C_err (by positivity)
    (fun a => by cases a with | zero => norm_num [Ycount', fac', nt'] | succ a => simp [Ycount', fac', nt', nt])
    (fun a => by cases a with | zero => exact ⟨le_refl 0, by positivity⟩ | succ a => exact hnt_bound a)
    (fun a => by cases a with | zero => norm_num [SLnCard'] | succ a => exact hSL_pos a)
    ((tendsto_add_atTop_iff_nat 1).mp hSL_asymp)
    (Or.inl ⟨rfl, fun a => by cases a with | zero => simp [fac', SLnCard'] | succ a => rfl⟩)).2
  simpa using (tendsto_add_atTop_iff_nat 1).mpr hasymp'

/-- **Piece P1b (Surface Model Exact Point-Count Limit, Paper Eq. `(eq:top-count)`, `δ = 1`):**
Combines `Lemma22SLnCore.card_hom_sl_nontrivial_on_normal_le`, `Lemma22SLnCore.sl_pow_two_min_nontriv_rep_dim`,
`Lemma22SurfaceAndPro2Core.frobenius_surface_hom_count_bound`, `Section2Deep.card_sl_div_pow_tendsto_one`,
and `Section2Core.pro_two_top_count_asymptotic` to prove:
`#(A₀ →* SL_n(𝔽_{2^(a+1)})) / (2^(a+1))^((2*g - 1) * m) → 1` as `a → ∞`! -/
theorem lemma22_point_count_tendsto_one_surface
    {A₀ : Type} [Group A₀] [Group.FG A₀]
    {d g : ℕ} (hg : 1 ≤ g)
    (f₀ : completion (GrpCat.of A₀) ⟶ completion (GrpCat.of (OrientableSurfaceGroup g)))
    (hf₀_surj : Function.Surjective (profHom f₀))
    (cGen : Fin d → (profHom f₀).ker)
    (hcGen : Subgroup.topologicalClosure
      (Subgroup.closure (Set.range fun i => (cGen i : completion (GrpCat.of A₀)))) =
      (profHom f₀).ker)
    (k : ℕ) (hk : 1 ≤ k)
    (hr₀ : (d + 1) * ((2 ^ k) ^ 2 - 1) + 2 < 2 * g) :
    Tendsto
      (fun a : ℕ =>
        (Nat.card (A₀ →* Matrix.SpecialLinearGroup (Fin (2 ^ k)) (GaloisField 2 (a + 1))) : ℝ) /
          ((2 : ℝ) ^ (a + 1)) ^ ((2 * g - 1) * ((2 ^ k) ^ 2 - 1)))
      atTop (nhds 1) := by
  set n : ℕ := 2 ^ k
  set m : ℕ := n ^ 2 - 1
  have hn : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa [n] using this
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_fin : ∀ a : ℕ, Finite (GaloisField 2 (a + 1)) := fun a =>
    Nat.finite_of_card_ne_zero (by rw [GaloisField.card 2 (a + 1) (Nat.succ_ne_zero a)]; positivity)
  let _ : ∀ a : ℕ, Fintype (GaloisField 2 (a + 1)) := fun a => Fintype.ofFinite _
  have hK_card : ∀ a : ℕ, Fintype.card (GaloisField 2 (a + 1)) = 2 ^ (a + 1) := fun a => by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (a + 1) (Nat.succ_ne_zero a)
  let SLnCard : ℕ → ℝ := fun a =>
    (Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ)
  have hSL_pos : ∀ a : ℕ, 0 < SLnCard a := fun a =>
    Nat.cast_pos.mpr (@Nat.card_pos _ ⟨1⟩ _)
  have hSL_asymp : Tendsto (fun a : ℕ => SLnCard a / ((2 : ℝ) ^ (a + 1)) ^ m) atTop (nhds 1) := by
    have hK_inf : Tendsto (fun a : ℕ => (Fintype.card (GaloisField 2 (a + 1)) : ℝ)) atTop atTop := by
      have hpow : Tendsto (fun a : ℕ => ((2 : ℝ) ^ (a + 1))) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
      exact hpow.congr fun a => by rw [hK_card a]; push_cast; rfl
    refine (card_sl_div_pow_tendsto_one n hn (fun a => GaloisField 2 (a + 1)) hK_inf).congr fun a => ?_
    dsimp only [SLnCard]
    let _ : Fintype (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, hK_card a]; push_cast; rfl
  obtain ⟨C_J, hC_J_nn, hC_J⟩ := exists_upper_bound_of_tendsto_one _ hSL_asymp
  -- `2g` generators of `OrientableSurfaceGroup g`.
  let mGen : Fin (2 * g) → OrientableSurfaceGroup g := fun i =>
    if h : i.1 < g then PresentedGroup.of (.a ⟨i.1, h⟩)
    else PresentedGroup.of (.b ⟨i.1 - g, by omega⟩)
  have hmGen : Subgroup.closure (Set.range mGen) = ⊤ := by
    suffices hall : ∀ w : FreeGroup (OrientableSurfaceGen g),
        QuotientGroup.mk' (Subgroup.normalClosure ({ orientableSurfaceRelator g } :
          Set (FreeGroup (OrientableSurfaceGen g)))) w ∈ Subgroup.closure (Set.range mGen) by
      rw [eq_top_iff]; intro x _
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact hall w
    intro w
    induction w using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of s =>
      cases s with
      | a j =>
        refine Subgroup.subset_closure ⟨⟨j.1, by have := j.2; omega⟩, ?_⟩
        simp only [mGen, j.2, ↓reduceDIte, PresentedGroup.of, PresentedGroup.mk]; rfl
      | b j =>
        refine Subgroup.subset_closure ⟨⟨j.1 + g, by have := j.2; omega⟩, ?_⟩
        have hnot : ¬ (j.1 + g < g) := by omega
        have hsub : (⟨j.1 + g - g, by have := j.2; omega⟩ : Fin g) = j := Fin.ext (by dsimp only; omega)
        simp only [mGen, hnot, ↓reduceDIte, hsub, PresentedGroup.of, PresentedGroup.mk]; rfl
    | inv_of s _ =>
      rw [map_inv]
      apply Subgroup.inv_mem
      cases s with
      | a j =>
        refine Subgroup.subset_closure ⟨⟨j.1, by have := j.2; omega⟩, ?_⟩
        simp only [mGen, j.2, ↓reduceDIte, PresentedGroup.of, PresentedGroup.mk]; rfl
      | b j =>
        refine Subgroup.subset_closure ⟨⟨j.1 + g, by have := j.2; omega⟩, ?_⟩
        have hnot : ¬ (j.1 + g < g) := by omega
        have hsub : (⟨j.1 + g - g, by have := j.2; omega⟩ : Fin g) = j := Fin.ext (by dsimp only; omega)
        simp only [mGen, hnot, ↓reduceDIte, hsub, PresentedGroup.of, PresentedGroup.mk]; rfl
    | mul w₁ w₂ ih₁ ih₂ =>
      rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
  -- Frobenius surface count bound at each `a : ℕ`, using `Lemma22SLnCore.sl_pow_two_min_nontriv_rep_dim`!
  have hsurf_spec : ∀ a : ℕ, ∃ surfErr : ℝ,
      (Nat.card (OrientableSurfaceGroup g →*
        Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ) =
        (SLnCard a) ^ (2 * g - 1) * (1 + surfErr) ∧
      |surfErr| ≤ SLnCard a / (((2 : ℝ) ^ (a + 1) - 1) ^ (2 * g - 2)) := by
    intro a
    have hd_min : 1 ≤ Fintype.card (GaloisField 2 (a + 1)) - 1 := by
      rw [hK_card a]
      have : 2 ≤ 2 ^ (a + 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_pos a)
        simpa using this
      omega
    obtain ⟨surfErr, heq, _, habs⟩ := frobenius_surface_hom_count_bound
      (J := Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)))
      g hg (Fintype.card (GaloisField 2 (a + 1)) - 1) hd_min
      (fun dim ρ hnt => by
        have h := sl_pow_two_min_nontriv_rep_dim (GaloisField 2 (a + 1)) k hk (Fin dim → ℂ) ρ hnt
        simpa [Module.finrank_fin_fun] using h)
    refine ⟨surfErr, heq, ?_⟩
    have hcast_d : ((Fintype.card (GaloisField 2 (a + 1)) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (a + 1) - 1 := by
      rw [hK_card a]
      have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1]; push_cast; rfl
    rw [hcast_d] at habs
    exact habs
  let surfErr : ℕ → ℝ := fun a => Classical.choose (hsurf_spec a)
  have hsurfErr_eq : ∀ a,
      (Nat.card (OrientableSurfaceGroup g →*
        Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ) =
        (SLnCard a) ^ (2 * g - 1) * (1 + surfErr a) := fun a => (Classical.choose_spec (hsurf_spec a)).1
  have hsurfErr_abs : ∀ a, |surfErr a| ≤ SLnCard a / (((2 : ℝ) ^ (a + 1) - 1) ^ (2 * g - 2)) :=
    fun a => (Classical.choose_spec (hsurf_spec a)).2
  let Ycount : ℕ → ℝ := fun a =>
    (Nat.card (A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1))) : ℝ)
  let fac : ℕ → ℝ := fun a => (SLnCard a) ^ (2 * g - 1) * (1 + surfErr a)
  let nt : ℕ → ℝ := fun a => Ycount a - fac a
  let C_err : ℝ := C_J ^ d * (n : ℝ) ^ (2 * g)
  have hSLn_le : ∀ a : ℕ, SLnCard a ≤ C_J * ((2 : ℝ) ^ (a + 1)) ^ m := fun a => by
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (a + 1)) ^ m := by positivity
    exact (div_le_iff₀ hpos).mp (hC_J a)
  have hnt_bound : ∀ a : ℕ,
      0 ≤ nt a ∧ nt a ≤ C_err * ((2 : ℝ) ^ (a + 1)) ^ (d * m + (n ^ 2 - 2) * (2 * g)) := by
    intro a
    obtain ⟨hsp, hbd⟩ := card_hom_sl_split_and_nontrivial_le f₀ hf₀_surj cGen hcGen
      mGen hmGen (GaloisField 2 (a + 1)) k hk
    have hnt_eq : nt a =
        (Nat.card { ρ : A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)) //
          ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } : ℝ) := by
      dsimp only [nt, Ycount, fac]
      rw [hsp, Nat.cast_add, hsurfErr_eq a]
      ring
    rw [hnt_eq]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hbdR : (Nat.card { ρ : A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)) //
          ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } : ℝ) ≤
        (SLnCard a) ^ d * ((n : ℝ) * ((2 : ℝ) ^ (a + 1)) ^ (n ^ 2 - 2)) ^ (2 * g) := by
      have hcast : ((Nat.card { ρ : A₀ →* Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)) //
            ∃ c ∈ (profHom f₀).ker, profHom (completionLiftFinite ρ) c ≠ 1 } : ℕ) : ℝ) ≤
          (((Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField 2 (a + 1)))) ^ d *
            (n * (Fintype.card (GaloisField 2 (a + 1))) ^ (n ^ 2 - 2)) ^ (2 * g) : ℕ) : ℝ) := by
        exact_mod_cast hbd
      simpa [SLnCard, hK_card a] using hcast
    calc _ ≤ (SLnCard a) ^ d * ((n : ℝ) * ((2 : ℝ) ^ (a + 1)) ^ (n ^ 2 - 2)) ^ (2 * g) := hbdR
      _ ≤ (C_J * ((2 : ℝ) ^ (a + 1)) ^ m) ^ d *
            ((n : ℝ) * ((2 : ℝ) ^ (a + 1)) ^ (n ^ 2 - 2)) ^ (2 * g) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_left₀ (le_of_lt (hSL_pos a)) (hSLn_le a) d
      _ = C_err * ((2 : ℝ) ^ (a + 1)) ^ (d * m + (n ^ 2 - 2) * (2 * g)) := by
          dsimp only [C_err]
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
          have h1 : m * d = d * m := mul_comm m d
          rw [h1]
          ring
  let SLnCard' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => SLnCard a
  let Ycount' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => Ycount a
  let fac' : ℕ → ℝ := fun a => match a with | 0 => 1 | a + 1 => fac a
  let nt' : ℕ → ℝ := fun a => match a with | 0 => 0 | a + 1 => nt a
  let surfErr' : ℕ → ℝ := fun a => match a with | 0 => 0 | a + 1 => surfErr a
  have hasymp' := (pro_two_top_count_asymptotic n d (2 * g) 1 hn (by omega) hr₀
    Ycount' fac' nt' SLnCard' C_err (by positivity)
    (fun a => by cases a with | zero => norm_num [Ycount', fac', nt'] | succ a => simp [Ycount', fac', nt', nt])
    (fun a => by cases a with | zero => exact ⟨le_refl 0, by positivity⟩ | succ a => exact hnt_bound a)
    (fun a => by cases a with | zero => norm_num [SLnCard'] | succ a => exact hSL_pos a)
    ((tendsto_add_atTop_iff_nat 1).mp hSL_asymp)
    (Or.inr ⟨rfl, surfErr',
      fun a => by cases a with | zero => simp [fac', SLnCard', surfErr'] | succ a => rfl,
      fun a ha => by cases a with | zero => omega | succ a => exact hsurfErr_abs a⟩)).2
  simpa using (tendsto_add_atTop_iff_nat 1).mpr hasymp'

end PointCountLimit

/-! ### Section 5 (Piece P4): Universal `𝔽₂`-Coordinate Ring `RepSLRing` & Surjective Maps `φ_k : S →+* T ⧸ t^k`
(Placed in sub-namespace `RepScheme` to avoid any name collision with `Helper6_Lemma22CommAlg`.) -/

namespace RepScheme

/-- Polynomial ring `𝔽₂[X_{s, i, j}]` (`s : Fin r`, `i j : Fin n`). -/
abbrev Poly (r n : ℕ) := MvPolynomial (Fin r × Fin n × Fin n) (ZMod 2)

/-- Tautological `s`-th `n × n` matrix over `Poly r n`. -/
noncomputable def tautM (r n : ℕ) (s : Fin r) : Matrix (Fin n) (Fin n) (Poly r n) :=
  Matrix.of fun i j => MvPolynomial.X (s, i, j)

/-- Ideal of `FreeGroup (Fin r) →* SL_n` over `𝔽₂`. -/
noncomputable def freeIdeal (r n : ℕ) : Ideal (Poly r n) :=
  Ideal.span (Set.range fun s : Fin r => (tautM r n s).det - 1)

/-- Universal `SL_n`-valued homomorphism of `FreeGroup (Fin r)` over `Poly r n ⧸ freeIdeal r n`. -/
noncomputable def univFreeSL (r n : ℕ) :
    FreeGroup (Fin r) →* Matrix.SpecialLinearGroup (Fin n) (Poly r n ⧸ freeIdeal r n) :=
  FreeGroup.lift fun s : Fin r =>
    ⟨(tautM r n s).map (Ideal.Quotient.mk (freeIdeal r n)), by
      have hdet : ((tautM r n s).map (Ideal.Quotient.mk (freeIdeal r n))).det =
          Ideal.Quotient.mk (freeIdeal r n) (tautM r n s).det :=
        (RingHom.map_det (Ideal.Quotient.mk (freeIdeal r n)) (tautM r n s)).symm
      rw [hdet]
      have h0 : Ideal.Quotient.mk (freeIdeal r n) ((tautM r n s).det - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨s, rfl⟩)
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0⟩

lemma freeIdeal_le_ker_aeval (r n : ℕ)
    {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (ρ : FreeGroup (Fin r) →* Matrix.SpecialLinearGroup (Fin n) B) :
    ∀ x ∈ freeIdeal r n,
      (MvPolynomial.aeval (R := ZMod 2) fun p : Fin r × Fin n × Fin n =>
        (ρ (FreeGroup.of p.1)).1 p.2.1 p.2.2) x = 0 := by
  intro x hx
  have hle : freeIdeal r n ≤
      RingHom.ker (MvPolynomial.aeval (R := ZMod 2)
        (fun p : Fin r × Fin n × Fin n => (ρ (FreeGroup.of p.1)).1 p.2.1 p.2.2)).toRingHom := by
    rw [freeIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_one, sub_eq_zero]
    let evP : Poly r n →+* B :=
      (MvPolynomial.aeval (R := ZMod 2)
        fun p : Fin r × Fin n × Fin n => (ρ (FreeGroup.of p.1)).1 p.2.1 p.2.2).toRingHom
    have hmap : (tautM r n s).map evP = (ρ (FreeGroup.of s)).1 := by
      ext i j; simp [evP, tautM]
    have hdet : evP (tautM r n s).det = ((tautM r n s).map evP).det :=
      RingHom.map_det evP (tautM r n s)
    change evP (tautM r n s).det = 1
    rw [hdet, hmap]
    exact (ρ (FreeGroup.of s)).2
  exact hle hx

/-- Universal property of `Poly r n ⧸ freeIdeal r n`: `ZMod 2`-algebra maps into `B` correspond
bijectively to homomorphisms `FreeGroup (Fin r) →* SL_n(B)`. -/
noncomputable def freeRingHomEquiv (r n : ℕ)
    (B : Type*) [CommRing B] [Algebra (ZMod 2) B] :
    ((Poly r n ⧸ freeIdeal r n) →ₐ[ZMod 2] B) ≃
      (FreeGroup (Fin r) →* Matrix.SpecialLinearGroup (Fin n) B) where
  toFun f := (Matrix.SpecialLinearGroup.map f.toRingHom).comp (univFreeSL r n)
  invFun ρ :=
    Ideal.Quotient.liftₐ (freeIdeal r n)
      (MvPolynomial.aeval fun p : Fin r × Fin n × Fin n => (ρ (FreeGroup.of p.1)).1 p.2.1 p.2.2)
      (freeIdeal_le_ker_aeval r n ρ)
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨s, i, j⟩
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
    erw [Ideal.Quotient.lift_mk, MvPolynomial.aeval_X]
    dsimp only [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe, univFreeSL]
    erw [FreeGroup.lift_apply_of]
    rfl
  right_inv ρ := by
    apply FreeGroup.ext_hom; intro s
    apply Subtype.ext; ext i j
    dsimp only [MonoidHom.comp_apply, univFreeSL]
    erw [FreeGroup.lift_apply_of, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply,
      Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk, MvPolynomial.aeval_X]

/-- Relation ideal in `Poly sA n ⧸ freeIdeal sA n` cutting out `Hom(A₀, SL_n)` for a generating
tuple `genA : Fin sA → A₀`. -/
noncomputable def repRelIdeal {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀) (n : ℕ) :
    Ideal (Poly sA n ⧸ freeIdeal sA n) :=
  Ideal.span { x | ∃ (w : FreeGroup (Fin sA)) (_ : FreeGroup.lift genA w = 1) (i j : Fin n),
    x = ((univFreeSL sA n w).1 - 1) i j }

/-- Finitely generated `ZMod 2`-coordinate ring `S` of `Hom(A₀, SL_n)` (works even when `A₀`
has infinitely many relators!). -/
abbrev RepSLRing {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀) (n : ℕ) : Type :=
  (Poly sA n ⧸ freeIdeal sA n) ⧸ repRelIdeal genA n

/-- `RepSLRing genA n` is always a finite-type (hence Noetherian) `ZMod 2`-algebra! -/
instance instFiniteTypeRepSLRing {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀) (n : ℕ) :
    Algebra.FiniteType (ZMod 2) (RepSLRing genA n) := by
  have _ : Algebra.FiniteType (ZMod 2) (Poly sA n) := inferInstance
  have _ : Algebra.FiniteType (ZMod 2) (Poly sA n ⧸ freeIdeal sA n) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ZMod 2) (freeIdeal sA n))
      Ideal.Quotient.mk_surjective
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ZMod 2) (repRelIdeal genA n))
    Ideal.Quotient.mk_surjective

lemma freeGroup_lift_gen_surjective {A₀ : Type*} [Group A₀] {sA : ℕ}
    (genA : Fin sA → A₀) (hgenA : Subgroup.closure (Set.range genA) = ⊤) :
    Function.Surjective (FreeGroup.lift genA) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro a _
  have hle : Subgroup.closure (Set.range genA) ≤ (FreeGroup.lift genA).range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩; exact ⟨FreeGroup.of s, by simp⟩
  exact hle (hgenA ▸ Subgroup.mem_top a)

/-- Universal representation `A₀ →* SL_n(RepSLRing genA n)`. -/
noncomputable def univRep {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀)
    (hgenA : Subgroup.closure (Set.range genA) = ⊤) (n : ℕ) :
    A₀ →* Matrix.SpecialLinearGroup (Fin n) (RepSLRing genA n) :=
  let π : FreeGroup (Fin sA) →* A₀ := FreeGroup.lift genA
  let qSL : FreeGroup (Fin sA) →* Matrix.SpecialLinearGroup (Fin n) (RepSLRing genA n) :=
    (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (repRelIdeal genA n))).comp (univFreeSL sA n)
  let eQ : (FreeGroup (Fin sA) ⧸ π.ker) ≃* A₀ :=
    QuotientGroup.quotientKerEquivOfSurjective π (freeGroup_lift_gen_surjective genA hgenA)
  (QuotientGroup.lift π.ker qSL (fun w hw => by
    apply Subtype.ext; ext i j
    have h0 : Ideal.Quotient.mk (repRelIdeal genA n) (((univFreeSL sA n w).1 - 1) i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨w, hw, i, j, rfl⟩)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    change Ideal.Quotient.mk (repRelIdeal genA n) ((univFreeSL sA n w).1 i j) =
      (1 : Matrix (Fin n) (Fin n) (RepSLRing genA n)) i j
    rw [h0]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij])).comp eQ.symm.toMonoidHom

lemma univRep_gen {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀)
    (hgenA : Subgroup.closure (Set.range genA) = ⊤) (n : ℕ) (s : Fin sA) :
    univRep genA hgenA n (genA s) =
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (repRelIdeal genA n))
        (univFreeSL sA n (FreeGroup.of s)) := by
  let eQ := QuotientGroup.quotientKerEquivOfSurjective (FreeGroup.lift genA)
    (freeGroup_lift_gen_surjective genA hgenA)
  have hsymm : eQ.symm (genA s) = QuotientGroup.mk (FreeGroup.of s) := by
    apply eQ.injective
    rw [MulEquiv.apply_symm_apply]
    symm
    change FreeGroup.lift genA (FreeGroup.of s) = genA s
    simp
  dsimp only [univRep]
  rw [MonoidHom.comp_apply]
  change QuotientGroup.lift _ _ _ (eQ.symm (genA s)) = _
  rw [hsymm]
  rfl

/-- **Universal Property of `RepSLRing genA n`:**
For EVERY commutative `ZMod 2`-algebra `B`, `(RepSLRing genA n →ₐ[ZMod 2] B) ≃ (A₀ →* SL_n(B))`. -/
noncomputable def repSLRingHomEquiv {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀)
    (hgenA : Subgroup.closure (Set.range genA) = ⊤) (n : ℕ)
    (B : Type*) [CommRing B] [Algebra (ZMod 2) B] :
    (RepSLRing genA n →ₐ[ZMod 2] B) ≃ (A₀ →* Matrix.SpecialLinearGroup (Fin n) B) where
  toFun f := (Matrix.SpecialLinearGroup.map f.toRingHom).comp (univRep genA hgenA n)
  invFun ρ :=
    let fFree : (Poly sA n ⧸ freeIdeal sA n) →ₐ[ZMod 2] B :=
      (freeRingHomEquiv sA n B).symm (ρ.comp (FreeGroup.lift genA))
    Ideal.Quotient.liftₐ (repRelIdeal genA n) fFree (by
      intro x hx
      have hle : repRelIdeal genA n ≤ RingHom.ker fFree.toRingHom := by
        rw [repRelIdeal, Ideal.span_le]
        rintro _ ⟨w, hw, i, j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Matrix.sub_apply, map_sub, sub_eq_zero]
        have hcomp := (freeRingHomEquiv sA n B).apply_symm_apply (ρ.comp (FreeGroup.lift genA))
        have hw_eval := congrArg (fun φ : FreeGroup (Fin sA) →* Matrix.SpecialLinearGroup (Fin n) B =>
          (φ w).1 i j) hcomp
        change fFree ((univFreeSL sA n w).1 i j) = (ρ (FreeGroup.lift genA w)).1 i j at hw_eval
        rw [hw, map_one] at hw_eval
        simpa [Matrix.one_apply] using hw_eval
      exact hle hx)
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply (freeRingHomEquiv sA n B).injective
    apply FreeGroup.ext_hom; intro s
    have h1 := (freeRingHomEquiv sA n B).apply_symm_apply
      (((Matrix.SpecialLinearGroup.map f.toRingHom).comp (univRep genA hgenA n)).comp
        (FreeGroup.lift genA))
    have h2 := congrArg (fun φ : FreeGroup (Fin sA) →* Matrix.SpecialLinearGroup (Fin n) B =>
      φ (FreeGroup.of s)) h1
    change (freeRingHomEquiv sA n B)
        ((freeRingHomEquiv sA n B).symm
          (((Matrix.SpecialLinearGroup.map f.toRingHom).comp (univRep genA hgenA n)).comp
            (FreeGroup.lift genA))) (FreeGroup.of s) =
      (freeRingHomEquiv sA n B) (f.comp (Ideal.Quotient.mkₐ (ZMod 2) (repRelIdeal genA n)))
        (FreeGroup.of s)
    rw [h2]
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rw [univRep_gen genA hgenA n s]
    apply Subtype.ext; ext i j; rfl
  right_inv ρ := by
    let fFree : (Poly sA n ⧸ freeIdeal sA n) →ₐ[ZMod 2] B :=
      (freeRingHomEquiv sA n B).symm (ρ.comp (FreeGroup.lift genA))
    have hRel : ∀ x ∈ repRelIdeal genA n, fFree x = 0 := by
      intro x hx
      have hle : repRelIdeal genA n ≤ RingHom.ker fFree.toRingHom := by
        rw [repRelIdeal, Ideal.span_le]
        rintro _ ⟨w, hw, i, j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Matrix.sub_apply, map_sub, sub_eq_zero]
        have hcomp := (freeRingHomEquiv sA n B).apply_symm_apply (ρ.comp (FreeGroup.lift genA))
        have hw_eval := congrArg (fun φ : FreeGroup (Fin sA) →* Matrix.SpecialLinearGroup (Fin n) B =>
          (φ w).1 i j) hcomp
        change fFree ((univFreeSL sA n w).1 i j) = (ρ (FreeGroup.lift genA w)).1 i j at hw_eval
        rw [hw, map_one] at hw_eval
        by_cases hij : i = j
        · subst hij; simpa using hw_eval
        · simpa [hij] using hw_eval
      exact hle hx
    apply MonoidHom.ext; intro a
    have htop : (⊤ : Subgroup A₀) ≤ MonoidHom.eqLocus
        ((Matrix.SpecialLinearGroup.map
          (Ideal.Quotient.liftₐ (repRelIdeal genA n) fFree hRel).toRingHom).comp
          (univRep genA hgenA n)) ρ := by
      rw [← hgenA, Subgroup.closure_le]
      rintro _ ⟨s, rfl⟩
      change Matrix.SpecialLinearGroup.map (Ideal.Quotient.liftₐ (repRelIdeal genA n) fFree hRel).toRingHom
        (univRep genA hgenA n (genA s)) = ρ (genA s)
      rw [univRep_gen genA hgenA n s]
      apply Subtype.ext; ext i j
      have h1 := (freeRingHomEquiv sA n B).apply_symm_apply (ρ.comp (FreeGroup.lift genA))
      have h2 := congrArg (fun φ : FreeGroup (Fin sA) →* Matrix.SpecialLinearGroup (Fin n) B =>
        (φ (FreeGroup.of s)).1 i j) h1
      change fFree ((univFreeSL sA n (FreeGroup.of s)).1 i j) =
        (ρ (FreeGroup.lift genA (FreeGroup.of s))).1 i j at h2
      change fFree ((univFreeSL sA n (FreeGroup.of s)).1 i j) = (ρ (genA s)).1 i j
      simpa only [FreeGroup.lift_apply_of] using h2
    exact htop (Subgroup.mem_top a)

/-- Naturality of `repSLRingHomEquiv` under postcomposition with a `ZMod 2`-algebra map `g : B →ₐ C`. -/
lemma repSLRingHomEquiv_comp {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀)
    (hgenA : Subgroup.closure (Set.range genA) = ⊤) (n : ℕ)
    {B C : Type*} [CommRing B] [Algebra (ZMod 2) B] [CommRing C] [Algebra (ZMod 2) C]
    (g : B →ₐ[ZMod 2] C) (f : RepSLRing genA n →ₐ[ZMod 2] B) :
    repSLRingHomEquiv genA hgenA n C (g.comp f) =
      (Matrix.SpecialLinearGroup.map g.toRingHom).comp (repSLRingHomEquiv genA hgenA n B f) := by
  apply MonoidHom.ext; intro a
  apply Subtype.ext; ext i j; rfl

/-- The ideal `I_h` in `RepSLRing genA n` cutting out the closed locus `ρ(h) = 1`. -/
noncomputable def evalEqOneIdeal {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀)
    (hgenA : Subgroup.closure (Set.range genA) = ⊤) (n : ℕ) (h : A₀) :
    Ideal (RepSLRing genA n) :=
  Ideal.span (Set.range fun p : Fin n × Fin n => ((univRep genA hgenA n h).1 - 1) p.1 p.2)

/-- `f : RepSLRing genA n →ₐ[ZMod 2] B` vanishes on `evalEqOneIdeal genA hgenA n h` iff
the corresponding representation sends `h` to `1`. -/
lemma evalEqOneIdeal_le_ker_iff {A₀ : Type*} [Group A₀] {sA : ℕ} (genA : Fin sA → A₀)
    (hgenA : Subgroup.closure (Set.range genA) = ⊤) (n : ℕ) (h : A₀)
    {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (f : RepSLRing genA n →ₐ[ZMod 2] B) :
    evalEqOneIdeal genA hgenA n h ≤ RingHom.ker f.toRingHom ↔
      repSLRingHomEquiv genA hgenA n B f h = 1 := by
  rw [evalEqOneIdeal, Ideal.span_le]
  constructor
  · intro hle
    apply Subtype.ext; ext i j
    have h0 : f (((univRep genA hgenA n h).1 - 1) i j) = 0 := hle ⟨(i, j), rfl⟩
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    change f ((univRep genA hgenA n h).1 i j) = (1 : Matrix (Fin n) (Fin n) B) i j
    rw [h0]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · rintro h1 _ ⟨⟨i, j⟩, rfl⟩
    change f (((univRep genA hgenA n h).1 - 1) i j) = 0
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    have hij := congrFun (congrFun (congrArg Subtype.val h1) i) j
    change f ((univRep genA hgenA n h).1 i j) = (1 : Matrix (Fin n) (Fin n) B) i j at hij
    rw [hij]
    by_cases heq : i = j
    · subst heq; simp
    · simp [heq]

/-- For any finite-type `ZMod 2`-algebra `T` and `ev : T →ₐ[ZMod 2] ZMod 2` with
`t = RingHom.ker ev.toRingHom`, every quotient `T ⧸ t ^ k` is FINITE, and for `k ≥ 1`,
`T ⧸ t ^ k` is a finite local ring with maximal ideal `t.map mk` and residue field `≃+* ZMod 2`! -/
theorem finite_quotient_pow_of_f2_point
    {T : Type*} [CommRing T] [Algebra (ZMod 2) T] [Algebra.FiniteType (ZMod 2) T]
    (ev : T →ₐ[ZMod 2] ZMod 2) :
    let t : Ideal T := RingHom.ker ev.toRingHom
    (∀ k : ℕ, Finite (T ⧸ t ^ k)) ∧
    (∀ k : ℕ, 1 ≤ k →
      IsLocalRing (T ⧸ t ^ k) ∧
      ∃ e : ((T ⧸ t ^ k) ⧸ t.map (Ideal.Quotient.mk (t ^ k))) ≃+* ZMod 2,
        ∀ x : T, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk (t ^ k) x)) = ev x) := by
  intro t
  have _ : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing (ZMod 2) T
  have hev_surj : Function.Surjective ev := fun z => ⟨algebraMap (ZMod 2) T z, by simp⟩
  have hfin : ∀ k : ℕ, Finite (T ⧸ t ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      have _ : Subsingleton (T ⧸ (1 : Ideal T)) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact Ideal.Quotient.eq.mpr ((Ideal.one_eq_top (R := T)) ▸ Submodule.mem_top)
      exact inferInstance
    | succ k ih =>
      -- Kernel of `T ⧸ t^(k+1) → T ⧸ t^k` is finite (spanned over `ZMod 2` by finite generators of `t^k`).
      have hfg : (t ^ k).FG := IsNoetherian.noetherian (t ^ k)
      obtain ⟨G, hG⟩ := hfg
      let π : (T ⧸ t ^ (k + 1)) →+* (T ⧸ t ^ k) :=
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k))
      let mapG : (G → ZMod 2) → (T ⧸ t ^ (k + 1)) := fun c =>
        Ideal.Quotient.mk (t ^ (k + 1)) (∑ g : G, algebraMap (ZMod 2) T (c g) * g.1)
      -- Every element of `T ⧸ t^(k+1)` splits as `lift(π x) + mapG c` for some `c : G → ZMod 2`.
      let liftK : (T ⧸ t ^ k) → T := fun q => Classical.choose (Ideal.Quotient.mk_surjective q)
      have hsurj : Function.Surjective (fun p : (T ⧸ t ^ k) × (G → ZMod 2) =>
          Ideal.Quotient.mk (t ^ (k + 1)) (liftK p.1) + mapG p.2) := by
        intro q
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        let y : T := liftK (Ideal.Quotient.mk (t ^ k) x)
        have hy : Ideal.Quotient.mk (t ^ k) y = Ideal.Quotient.mk (t ^ k) x :=
          Classical.choose_spec (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (t ^ k) x))
        have hdiff : x - y ∈ t ^ k := Ideal.Quotient.eq.mp hy.symm
        rw [← hG, Submodule.mem_span_finset] at hdiff
        obtain ⟨r, _, hsum⟩ := hdiff
        refine ⟨(Ideal.Quotient.mk (t ^ k) x, fun g => ev (r g.1)), ?_⟩
        dsimp only [mapG]
        rw [← map_add]
        apply Ideal.Quotient.eq.mpr
        have hsub : y + (∑ g : G, algebraMap (ZMod 2) T (ev (r g.1)) * g.1) - x =
            ∑ g : G, (algebraMap (ZMod 2) T (ev (r g.1)) - r g.1) * g.1 := by
          have hsum' : ∑ g : G, r g.1 * g.1 = x - y := by
            simp only [smul_eq_mul] at hsum
            rw [← Finset.sum_attach G (fun g => r g * g)] at hsum
            exact hsum
          calc y + (∑ g : G, algebraMap (ZMod 2) T (ev (r g.1)) * g.1) - x
              = (∑ g : G, algebraMap (ZMod 2) T (ev (r g.1)) * g.1) - (x - y) := by ring
            _ = (∑ g : G, algebraMap (ZMod 2) T (ev (r g.1)) * g.1) - ∑ g : G, r g.1 * g.1 := by
                rw [hsum']
            _ = ∑ g : G, (algebraMap (ZMod 2) T (ev (r g.1)) - r g.1) * g.1 := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun g _ => by ring
        rw [hsub]
        refine Ideal.sum_mem _ fun g _ => ?_
        have hr_mem : algebraMap (ZMod 2) T (ev (r g.1)) - r g.1 ∈ t := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
            AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        have hg_mem : g.1 ∈ t ^ k := by rw [← hG]; exact Ideal.subset_span g.2
        rw [pow_succ']
        exact Ideal.mul_mem_mul hr_mem hg_mem
      exact Finite.of_surjective _ hsurj
  refine ⟨hfin, fun k hk => ?_⟩
  let evK : (T ⧸ t ^ k) →+* ZMod 2 :=
    Ideal.Quotient.lift (t ^ k) ev.toRingHom (fun x hx => by
      have hle : t ^ k ≤ t := Ideal.pow_le_self (by omega)
      exact hle hx)
  have hnil_of_ev0 : ∀ x : T ⧸ t ^ k, evK x = 0 → x ^ k = 0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ t := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow ha k
  have hunit_of_pow0 : ∀ x : T ⧸ t ^ k, x ^ k = 0 → IsUnit (1 - x) := by
    intro x hx
    refine ⟨⟨1 - x, ∑ j ∈ Finset.range k, x ^ j, ?_, ?_⟩, rfl⟩
    · have hgeom := geom_sum_mul_neg x k
      rw [hx, sub_zero] at hgeom
      rw [mul_comm]
      exact hgeom
    · have hgeom := geom_sum_mul_neg x k
      rw [hx, sub_zero] at hgeom
      exact hgeom
  have hnt : Nontrivial (T ⧸ t ^ k) := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have h1 := congrArg evK h01
    rw [map_zero, map_one] at h1
    exact absurd h1 (by decide)
  have hloc : IsLocalRing (T ⧸ t ^ k) :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
      have h01 : evK x = 0 ∨ evK x = 1 := by
        generalize evK x = u; fin_cases u <;> (first | exact Or.inl rfl | exact Or.inr rfl)
      rcases h01 with h | h
      · exact Or.inr (hunit_of_pow0 x (hnil_of_ev0 x h))
      · left
        have h1x : evK (1 - x) = 0 := by rw [map_sub, map_one, h]; decide
        have hu := hunit_of_pow0 (1 - x) (hnil_of_ev0 (1 - x) h1x)
        simpa using hu
  have hevK_ker : RingHom.ker evK = t.map (Ideal.Quotient.mk (t ^ k)) := by
    ext q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, hba⟩
      have hdiff : b - a ∈ t ^ k := Ideal.Quotient.eq.mp hba
      have hle : t ^ k ≤ t := Ideal.pow_le_self (by omega)
      have ha_mem : a ∈ t := by
        have hsub := t.sub_mem hb (hle hdiff)
        simpa using hsub
      exact ha_mem
  have hevK_surj : Function.Surjective evK := fun z =>
    let ⟨a, ha⟩ := hev_surj z; ⟨Ideal.Quotient.mk (t ^ k) a, ha⟩
  let eRes : ((T ⧸ t ^ k) ⧸ t.map (Ideal.Quotient.mk (t ^ k))) ≃+* ZMod 2 :=
    (Ideal.quotientEquivAlgOfEq (ZMod 2) hevK_ker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hevK_surj)
  exact ⟨hloc, eRes, fun x => rfl⟩

/-- **Piece P4 (Surjective Quotient-Power Maps `φ_k : S →+* T ⧸ t^k` + Pro-2 Trivial-Point Factoring):**
Given:
- `M₀ A₀ : Type` with generating tuples `genM : Fin r₀ → M₀` and `genA : Fin sA → A₀`,
- a dense-image homomorphism `ι : A₀ →* completion (GrpCat.of M₀)` (`DenseRange ι`),
- any finite-type `ZMod 2`-algebra `T` representing `M₀ →* SL_n` (equipped with its tautological
  representation `τT : M₀ →* SL_n(T)` whose generator entries generate `T` as a `ZMod 2`-algebra),
- an `𝔽₂`-point `ev : T →ₐ[ZMod 2] ZMod 2` (`t = RingHom.ker ev.toRingHom`),
constructs `φ : ∀ k : ℕ, RepSLRing genA n →ₐ[ZMod 2] (T ⧸ t ^ k)` such that:
1. `∀ k, Function.Surjective (φ k)`!
2. `∀ k, 1 ≤ k → (t.map (Ideal.Quotient.mk (t ^ k))).comap (φ k).toRingHom = m_S`, where
   `m_S = RingHom.ker ev_S.toRingHom` is the pullback `𝔽₂`-point of `ev` on `RepSLRing genA n`!
3. **Trivial-point factoring (`S ⧸ I_h →+* T ⧸ t ^ k`):** If `ev` gives the trivial representation
   of `M₀` and `h : A₀` satisfies that `ι h` dies in every open-kernel finite 2-group quotient of
   `completion (GrpCat.of M₀)`, then `evalEqOneIdeal genA hgenA n h ≤ RingHom.ker (φ k).toRingHom`
   for EVERY `k : ℕ`, yielding surjective `φ̄ k : (RepSLRing genA n ⧸ evalEqOneIdeal genA hgenA n h) →+* T ⧸ t ^ k`
   with preimage `m_S.map mk` for all `k ≥ 1`!
4. **Detecting-point separation:** If `(completionLiftFinite ρ_pt) (ι h) ≠ 1`, then
   `¬ evalEqOneIdeal genA hgenA n h ≤ m_S`! -/
theorem exists_surjective_quotient_pow_maps
    {M₀ A₀ : Type} [Group M₀] [Group A₀]
    {r₀ sA n : ℕ}
    (genM : Fin r₀ → M₀)
    (genA : Fin sA → A₀) (hgenA : Subgroup.closure (Set.range genA) = ⊤)
    (ι : A₀ →* completion (GrpCat.of M₀)) (hι_dense : DenseRange ι)
    {T : Type} [CommRing T] [Algebra (ZMod 2) T] [Algebra.FiniteType (ZMod 2) T]
    (τT : M₀ →* Matrix.SpecialLinearGroup (Fin n) T)
    (hT_gen : Algebra.adjoin (ZMod 2)
      { x : T | ∃ (s : Fin r₀) (i j : Fin n), x = (τT (genM s)).1 i j } = ⊤)
    (ev : T →ₐ[ZMod 2] ZMod 2) :
    let t : Ideal T := RingHom.ker ev.toRingHom
    let ρ_pt : M₀ →* Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
      (Matrix.SpecialLinearGroup.map ev.toRingHom).comp τT
    let ev_S : RepSLRing genA n →ₐ[ZMod 2] ZMod 2 :=
      (repSLRingHomEquiv genA hgenA n (ZMod 2)).symm
        ((profHom (completionLiftFinite ρ_pt)).comp ι)
    let m_S : Ideal (RepSLRing genA n) := RingHom.ker ev_S.toRingHom
    ∃ φ : ∀ k : ℕ, RepSLRing genA n →ₐ[ZMod 2] (T ⧸ t ^ k),
      (∀ k : ℕ, Function.Surjective (φ k)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (t.map (Ideal.Quotient.mk (t ^ k))).comap (φ k).toRingHom = m_S) ∧
      (∀ h : A₀,
        (∀ m : M₀, ρ_pt m = 1) →
        (∀ (Q : Type) [Group Q] [Finite Q],
          (∃ e : ℕ, Nat.card Q = 2 ^ e) →
          ∀ q : completion (GrpCat.of M₀) →* Q,
            IsOpen (q.ker : Set (completion (GrpCat.of M₀))) → q (ι h) = 1) →
        ∀ k : ℕ, evalEqOneIdeal genA hgenA n h ≤ RingHom.ker (φ k).toRingHom) ∧
      (∀ h : A₀,
        profHom (completionLiftFinite ρ_pt) (ι h) ≠ 1 →
        ¬ evalEqOneIdeal genA hgenA n h ≤ m_S) := by
  intro t ρ_pt ev_S m_S
  obtain ⟨hfin_T, hloc_T⟩ := finite_quotient_pow_of_f2_point ev
  -- For each `k`, extend `τ_k : M₀ →* SL_n(T ⧸ t^k)` to `completion M₀`, restrict via `ι`,
  -- and convert via `repSLRingHomEquiv` to `φ k : RepSLRing genA n →ₐ[ZMod 2] T ⧸ t^k`.
  let τk (k : ℕ) : M₀ →* Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k) :=
    (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (t ^ k))).comp τT
  have hSL_fin : ∀ k : ℕ, Finite (Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k)) := fun k => by
    have _ : Finite (T ⧸ t ^ k) := hfin_T k
    exact inferInstance
  let τhat (k : ℕ) : completion (GrpCat.of M₀) ⟶
      ProfiniteGrp.ofFiniteGrp (@FiniteGrp.of (Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k)) _ (hSL_fin k)) :=
    @completionLiftFinite M₀ (Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k)) _ _ (hSL_fin k) (τk k)
  let φ : ∀ k : ℕ, RepSLRing genA n →ₐ[ZMod 2] (T ⧸ t ^ k) := fun k =>
    (repSLRingHomEquiv genA hgenA n (T ⧸ t ^ k)).symm ((profHom (τhat k)).comp ι)
  have hφ_rep : ∀ k : ℕ,
      repSLRingHomEquiv genA hgenA n (T ⧸ t ^ k) (φ k) = (profHom (τhat k)).comp ι := fun k =>
    (repSLRingHomEquiv genA hgenA n (T ⧸ t ^ k)).apply_symm_apply _
  -- 1. Surjectivity of `φ k` for every `k : ℕ`.
  have hφ_surj : ∀ k : ℕ, Function.Surjective (φ k) := by
    intro k
    have _ : Finite (Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k)) := hSL_fin k
    let PQ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k)))
    have _ : Finite PQ := hSL_fin k
    have _ : DiscreteTopology PQ := Finite.instDiscreteTopology
    -- Dense `ι` + continuous `τhat k` into discrete `SL_n(T ⧸ t^k)` implies every `τk k (genM s)` is hit by some `a : A₀`.
    have hhit : ∀ s : Fin r₀, ∃ a : A₀, profHom (τhat k) (ι a) = τk k (genM s) := by
      intro s
      let target : Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k) := τk k (genM s)
      have hopen : IsOpen ((profHom (τhat k)) ⁻¹' {target}) :=
        (τhat k).hom.continuous.isOpen_preimage _ (isOpen_discrete _)
      have hne : ((profHom (τhat k)) ⁻¹' {target}).Nonempty :=
        ⟨etaFn (GrpCat.of M₀) (genM s), by
          change profHom (τhat k) (etaFn (GrpCat.of M₀) (genM s)) = τk k (genM s)
          exact @completionLiftFinite_eta M₀ _ _ _ (hSL_fin k) (τk k) (genM s)⟩
      obtain ⟨_, ha, ⟨a, rfl⟩⟩ := hι_dense.inter_open_nonempty _ hopen hne
      exact ⟨a, ha⟩
    -- Therefore `(φ k).range` contains all algebra generators of `T ⧸ t^k`, hence is `⊤`.
    have hrange_top : (φ k).range = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hmem : x ∈ (⊤ : Subalgebra (ZMod 2) T) := trivial
      rw [← hT_gen] at hmem
      have hle : Algebra.adjoin (ZMod 2)
          { y : T | ∃ (s : Fin r₀) (i j : Fin n), y = (τT (genM s)).1 i j } ≤
          ((φ k).range).comap (Ideal.Quotient.mkₐ (ZMod 2) (t ^ k)) := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨s, i, j, rfl⟩
        obtain ⟨a, ha⟩ := hhit s
        refine ⟨(univRep genA hgenA n a).1 i j, ?_⟩
        have h1 := congrArg (fun m : A₀ →* Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k) =>
          (m a).1 i j) (hφ_rep k)
        change φ k ((univRep genA hgenA n a).1 i j) = (profHom (τhat k) (ι a)).1 i j at h1
        change φ k ((univRep genA hgenA n a).1 i j) = Ideal.Quotient.mk (t ^ k) ((τT (genM s)).1 i j)
        rw [h1, ha]
        rfl
      exact hle hmem
    intro q
    have hq : q ∈ (φ k).range := by rw [hrange_top]; trivial
    exact hq
  -- 2. Preimage condition for `k ≥ 1`.
  have hφ_pre : ∀ k : ℕ, 1 ≤ k →
      (t.map (Ideal.Quotient.mk (t ^ k))).comap (φ k).toRingHom = m_S := by
    intro k hk
    have _ : Finite (Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k)) := hSL_fin k
    let evK : (T ⧸ t ^ k) →ₐ[ZMod 2] ZMod 2 :=
      Ideal.Quotient.liftₐ (t ^ k) ev (fun x hx => (Ideal.pow_le_self (by omega) : t ^ k ≤ t) hx)
    have hcomp_eq : evK.comp (φ k) = ev_S := by
      apply (repSLRingHomEquiv genA hgenA n (ZMod 2)).injective
      rw [repSLRingHomEquiv_comp, hφ_rep k]
      have hev_S_rep : repSLRingHomEquiv genA hgenA n (ZMod 2) ev_S =
          (profHom (completionLiftFinite ρ_pt)).comp ι :=
        (repSLRingHomEquiv genA hgenA n (ZMod 2)).apply_symm_apply _
      rw [hev_S_rep]
      -- Show `SL_n(evK) ∘ τhat k = completionLiftFinite ρ_pt` by uniqueness of profinite lift!
      let θ : Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k) →*
          Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
        Matrix.SpecialLinearGroup.map evK.toRingHom
      let θP : ProfiniteGrp.ofFiniteGrp (@FiniteGrp.of _ _ (hSL_fin k)) ⟶
          ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))) :=
        ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom θ)
      have hlift_eq : τhat k ≫ θP = completionLiftFinite ρ_pt := by
        apply ProfiniteGrp.ProfiniteCompletion.lift_unique
        apply GrpCat.hom_ext; ext m
        change θ (profHom (τhat k) (etaFn (GrpCat.of M₀) m)) =
          profHom (completionLiftFinite ρ_pt) (etaFn (GrpCat.of M₀) m)
        rw [@completionLiftFinite_eta M₀ _ _ _ (hSL_fin k) (τk k) m, completionLiftFinite_eta]
        apply Subtype.ext; ext i j; rfl
      apply MonoidHom.ext; intro a
      exact congrArg (fun u => profHom u (ι a)) hlift_eq
    ext x
    simp only [Ideal.mem_comap, m_S, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hcomp_eq, AlgHom.comp_apply]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ k x)
    rw [← hy, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have hdiff : z - y ∈ t ^ k := Ideal.Quotient.eq.mp hzy
      have hy_t : y ∈ t := by
        have h1 := t.sub_mem hz ((Ideal.pow_le_self (by omega) : t ^ k ≤ t) hdiff)
        simpa using h1
      exact hy_t
    · intro hy_t
      exact ⟨y, hy_t, rfl⟩
  -- 3. Trivial-point factoring through `S ⧸ evalEqOneIdeal genA hgenA n h` using Lemma 2.2 open-kernel pro-2 theorem!
  have htriv_fac : ∀ h : A₀,
      (∀ m : M₀, ρ_pt m = 1) →
      (∀ (Q : Type) [Group Q] [Finite Q],
        (∃ e : ℕ, Nat.card Q = 2 ^ e) →
        ∀ q : completion (GrpCat.of M₀) →* Q,
          IsOpen (q.ker : Set (completion (GrpCat.of M₀))) → q (ι h) = 1) →
      ∀ k : ℕ, evalEqOneIdeal genA hgenA n h ≤ RingHom.ker (φ k).toRingHom := by
    intro h hρ_triv h_dies k
    rw [evalEqOneIdeal_le_ker_iff, hφ_rep k]
    by_cases hk0 : k = 0
    · subst hk0
      have _ : Subsingleton (T ⧸ t ^ 0) := by
        rw [pow_zero]
        refine ⟨fun a b => ?_⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact Ideal.Quotient.eq.mpr ((Ideal.one_eq_top (R := T)) ▸ Submodule.mem_top)
      apply Subtype.ext; ext i j; exact Subsingleton.elim _ _
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have _ : Finite (T ⧸ t ^ k) := hfin_T k
      obtain ⟨hloc, eRes, heRes⟩ := hloc_T k hk1
      have _ : IsLocalRing (T ⧸ t ^ k) := hloc
      -- Identify `IsLocalRing.maximalIdeal (T ⧸ t^k) = t.map (Ideal.Quotient.mk (t^k))`.
      have hmax_eq : IsLocalRing.maximalIdeal (T ⧸ t ^ k) = t.map (Ideal.Quotient.mk (t ^ k)) := by
        have hmax_t : (t.map (Ideal.Quotient.mk (t ^ k))).IsMaximal := by
          rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
          exact eRes.toMulEquiv.isField (Field.toIsField (ZMod 2))
        exact IsLocalRing.eq_maximalIdeal hmax_t |>.symm
      let eLocal : ((T ⧸ t ^ k) ⧸ IsLocalRing.maximalIdeal (T ⧸ t ^ k)) ≃+* ZMod 2 :=
        (Ideal.quotientEquivAlgOfEq (ZMod 2) hmax_eq).toRingEquiv.trans eRes
      have _ : Finite ((T ⧸ t ^ k) ⧸ IsLocalRing.maximalIdeal (T ⧸ t ^ k)) :=
        Finite.of_equiv (ZMod 2) eLocal.toEquiv.symm
      let SLRes := Matrix.SpecialLinearGroup (Fin n)
        ((T ⧸ t ^ k) ⧸ IsLocalRing.maximalIdeal (T ⧸ t ^ k))
      have _ : Finite SLRes := inferInstance
      have hτhat_open : IsOpen ((profHom (τhat k)).ker : Set (completion (GrpCat.of M₀))) :=
        @completionLiftFinite_ker_isOpen M₀ _ _ _ (hSL_fin k) (τk k)
      -- Show `profHom (τhat k)` reduces trivially modulo `IsLocalRing.maximalIdeal (T ⧸ t^k)`.
      have htriv_mod : ∀ p : completion (GrpCat.of M₀),
          Matrix.SpecialLinearGroup.map
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (T ⧸ t ^ k))) (profHom (τhat k) p) = 1 := by
        let redHom : Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k) →* SLRes :=
          Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (T ⧸ t ^ k)))
        have _ : Finite (Matrix.SpecialLinearGroup (Fin n) (T ⧸ t ^ k)) := hSL_fin k
        let redP : ProfiniteGrp.ofFiniteGrp (@FiniteGrp.of _ _ (hSL_fin k)) ⟶
            ProfiniteGrp.ofFiniteGrp (FiniteGrp.of SLRes) :=
          ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom redHom)
        have htriv_M₀ : ∀ m : M₀, redHom (τk k m) = 1 := by
          intro m
          apply Subtype.ext; ext i j
          apply eLocal.injective
          have heLocal_mk : ∀ y : T ⧸ t ^ k,
              eLocal (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (T ⧸ t ^ k)) y) =
                eRes (Ideal.Quotient.mk (t.map (Ideal.Quotient.mk (t ^ k))) y) := fun y => by
            dsimp only [eLocal]
            rw [RingEquiv.trans_apply]
            change eRes (Ideal.quotientEquivAlgOfEq (ZMod 2) hmax_eq
              (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (T ⧸ t ^ k)) y)) = _
            rw [Ideal.quotientEquivAlgOfEq_mk]
          change eLocal (Ideal.Quotient.mk _ (Ideal.Quotient.mk (t ^ k) ((τT m).1 i j))) =
            eLocal ((1 : Matrix (Fin n) (Fin n) _) i j)
          rw [heLocal_mk, heRes]
          have hm1 := congrFun (congrFun (congrArg Subtype.val (hρ_triv m)) i) j
          change ev ((τT m).1 i j) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j at hm1
          rw [hm1]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        have hcomp_one : τhat k ≫ redP = completionLiftFinite (1 : M₀ →* SLRes) := by
          apply ProfiniteGrp.ProfiniteCompletion.lift_unique
          apply GrpCat.hom_ext; ext m
          change redHom (profHom (τhat k) (etaFn (GrpCat.of M₀) m)) =
            profHom (completionLiftFinite (1 : M₀ →* SLRes)) (etaFn (GrpCat.of M₀) m)
          rw [@completionLiftFinite_eta M₀ _ _ _ (hSL_fin k) (τk k) m, completionLiftFinite_eta]
          exact htriv_M₀ m
        have hlift_one : completionLiftFinite (1 : M₀ →* SLRes) =
            ProfiniteGrp.ofHom (X := completion (GrpCat.of M₀))
              (Y := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of SLRes)) ⟨1, continuous_const⟩ := by
          apply ProfiniteGrp.ProfiniteCompletion.lift_unique
          apply GrpCat.hom_ext; ext m
          exact completionLiftFinite_eta (1 : M₀ →* SLRes) m
        intro p
        have h1 := congrArg (fun u => profHom u p) (hcomp_one.trans hlift_one)
        exact h1
      exact hom_into_sl_local_ring_zmod2_factoring_kills_pro2_kernel
        ι h h_dies eLocal n (profHom (τhat k)) hτhat_open htriv_mod
  -- 4. Detecting-point separation.
  have hdet_sep : ∀ h : A₀,
      profHom (completionLiftFinite ρ_pt) (ι h) ≠ 1 →
      ¬ evalEqOneIdeal genA hgenA n h ≤ m_S := by
    intro h hne hle
    rw [evalEqOneIdeal_le_ker_iff] at hle
    have hrep : repSLRingHomEquiv genA hgenA n (ZMod 2) ev_S =
        (profHom (completionLiftFinite ρ_pt)).comp ι :=
      (repSLRingHomEquiv genA hgenA n (ZMod 2)).apply_symm_apply _
    rw [hrep] at hle
    exact hne hle
  exact ⟨φ, hφ_surj, hφ_pre, htriv_fac, hdet_sep⟩

end RepScheme

end BridsonSeifertProfinite.Proofs
