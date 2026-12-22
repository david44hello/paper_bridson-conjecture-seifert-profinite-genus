-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical

/-! ### 1. Concrete Closed Orientable Seifert Group `SeifertGroup S` via `PresentedGroup` -/

private def mulEquivOfInv {G H : Type*} [Group G] [Group H]
    (f : G →* H) (g : H →* G)
    (hfg : f.comp g = MonoidHom.id H) (hgf : g.comp f = MonoidHom.id G) : G ≃* H where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun hgf x
  right_inv y := DFunLike.congr_fun hfg y
  map_mul' := f.map_mul

instance (S : SeifertSymbol) : Finite (SeifertGen S) := by
  let e : SeifertGen S ≃ Unit ⊕ Fin S.cones.length ⊕ Fin S.base.orientGenus ⊕
      Fin S.base.orientGenus ⊕ Fin S.base.crosscapCount :=
    { toFun := fun
        | .h => Sum.inl ()
        | .a i => Sum.inr (Sum.inl i)
        | .surfU j => Sum.inr (Sum.inr (Sum.inl j))
        | .surfV j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
        | .crosscap j => Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))
      invFun := fun
        | Sum.inl () => .h
        | Sum.inr (Sum.inl i) => .a i
        | Sum.inr (Sum.inr (Sum.inl j)) => .surfU j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .surfV j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => .crosscap j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | i | j | j | j <;> rfl }
  exact Finite.of_equiv _ e.symm

namespace SeifertGroup

/-- Fibre generator `h ∈ SeifertGroup S`. -/
def h (S : SeifertSymbol) : SeifertGroup S := PresentedGroup.of .h

/-- `i`-th cone generator `a_i ∈ SeifertGroup S`. -/
def a (S : SeifertSymbol) (i : Fin S.cones.length) : SeifertGroup S := PresentedGroup.of (.a i)

/-- Orientable-base handle generators `u_j, v_j`. -/
def surfU (S : SeifertSymbol) (j : Fin S.base.orientGenus) : SeifertGroup S := PresentedGroup.of (.surfU j)
def surfV (S : SeifertSymbol) (j : Fin S.base.orientGenus) : SeifertGroup S := PresentedGroup.of (.surfV j)

/-- Nonorientable-base crosscap generator `c_j`. -/
def crosscap (S : SeifertSymbol) (j : Fin S.base.crosscapCount) : SeifertGroup S := PresentedGroup.of (.crosscap j)

/-- Universal property of `SeifertGroup S`: a homomorphism into any group `G` is uniquely
specified by images of `h, a_i, u_j, v_j, c_j` satisfying the Seifert presentation relations. -/
def lift {S : SeifertSymbol} {G : Type*} [Group G]
    (hG : G)
    (aG : Fin S.cones.length → G)
    (uG : Fin S.base.orientGenus → G)
    (vG : Fin S.base.orientGenus → G)
    (cG : Fin S.base.crosscapCount → G)
    (ha_comm : ∀ i, aG i * hG = hG * aG i)
    (ha_pow : ∀ i, (aG i) ^ (S.cones.get i).p = hG ^ (-((S.cones.get i).q : ℤ)))
    (hu_comm : ∀ j, uG j * hG = hG * uG j)
    (hv_comm : ∀ j, vG j * hG = hG * vG j)
    (hc_inv : ∀ j, cG j * hG * (cG j)⁻¹ = hG⁻¹)
    (hsurf : (List.ofFn aG).prod *
      ((List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
       (List.ofFn fun j => (cG j) ^ 2).prod) = hG ^ S.b) :
    SeifertGroup S →* G :=
  PresentedGroup.toGroup (f := fun
    | .h => hG
    | .a i => aG i
    | .surfU j => uG j
    | .surfV j => vG j
    | .crosscap j => cG j) <| by
    intro r hr
    cases hr with
    | coneComm i =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [ha_comm i]; group
    | conePow i =>
      simp only [map_mul, map_pow, map_zpow, FreeGroup.lift_apply_of]
      rw [ha_pow i, ← zpow_add, neg_add_cancel, zpow_zero]
    | surfUComm j =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hu_comm j]; group
    | surfVComm j =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hv_comm j]; group
    | crosscapInv j =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hc_inv j, inv_mul_cancel]
    | surfRel =>
      simp only [seifertSurfaceWord, map_mul, map_zpow, map_list_prod, List.map_ofFn,
        Function.comp_def, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [hsurf, ← zpow_add, add_neg_cancel, zpow_zero]

lemma coneComm (S : SeifertSymbol) (i : Fin S.cones.length) :
    a S i * h S = h S * a S i := by
  have h1 : PresentedGroup.mk { r | SeifertRel S r }
      (FreeGroup.of (.a i) * FreeGroup.of .h * (FreeGroup.of (.a i))⁻¹ * (FreeGroup.of .h)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (SeifertRel.coneComm i)
  simp only [map_mul, map_inv] at h1
  change a S i * h S * (a S i)⁻¹ * (h S)⁻¹ = 1 at h1
  calc a S i * h S = (a S i * h S * (a S i)⁻¹ * (h S)⁻¹) * (h S * a S i) := by group
    _ = 1 * (h S * a S i) := by rw [h1]
    _ = h S * a S i := one_mul _

lemma conePow (S : SeifertSymbol) (i : Fin S.cones.length) :
    (a S i) ^ (S.cones.get i).p = (h S) ^ (-((S.cones.get i).q : ℤ)) := by
  have h1 : PresentedGroup.mk { r | SeifertRel S r }
      ((FreeGroup.of (.a i)) ^ (S.cones.get i).p * (FreeGroup.of .h) ^ ((S.cones.get i).q : ℤ)) = 1 :=
    PresentedGroup.one_of_mem (SeifertRel.conePow i)
  simp only [map_mul, map_pow, map_zpow] at h1
  change (a S i) ^ (S.cones.get i).p * (h S) ^ ((S.cones.get i).q : ℤ) = 1 at h1
  calc (a S i) ^ (S.cones.get i).p
      = ((a S i) ^ (S.cones.get i).p * (h S) ^ ((S.cones.get i).q : ℤ)) *
          (h S) ^ (-((S.cones.get i).q : ℤ)) := by
        rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = (h S) ^ (-((S.cones.get i).q : ℤ)) := by rw [h1, one_mul]

lemma surfUComm (S : SeifertSymbol) (j : Fin S.base.orientGenus) :
    surfU S j * h S = h S * surfU S j := by
  have h1 : PresentedGroup.mk { r | SeifertRel S r }
      (FreeGroup.of (.surfU j) * FreeGroup.of .h * (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of .h)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (SeifertRel.surfUComm j)
  simp only [map_mul, map_inv] at h1
  change surfU S j * h S * (surfU S j)⁻¹ * (h S)⁻¹ = 1 at h1
  calc surfU S j * h S = (surfU S j * h S * (surfU S j)⁻¹ * (h S)⁻¹) * (h S * surfU S j) := by group
    _ = h S * surfU S j := by rw [h1, one_mul]

lemma surfVComm (S : SeifertSymbol) (j : Fin S.base.orientGenus) :
    surfV S j * h S = h S * surfV S j := by
  have h1 : PresentedGroup.mk { r | SeifertRel S r }
      (FreeGroup.of (.surfV j) * FreeGroup.of .h * (FreeGroup.of (.surfV j))⁻¹ * (FreeGroup.of .h)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (SeifertRel.surfVComm j)
  simp only [map_mul, map_inv] at h1
  change surfV S j * h S * (surfV S j)⁻¹ * (h S)⁻¹ = 1 at h1
  calc surfV S j * h S = (surfV S j * h S * (surfV S j)⁻¹ * (h S)⁻¹) * (h S * surfV S j) := by group
    _ = h S * surfV S j := by rw [h1, one_mul]

lemma crosscapInv (S : SeifertSymbol) (j : Fin S.base.crosscapCount) :
    crosscap S j * h S * (crosscap S j)⁻¹ = (h S)⁻¹ := by
  have h1 : PresentedGroup.mk { r | SeifertRel S r }
      (FreeGroup.of (.crosscap j) * FreeGroup.of .h * (FreeGroup.of (.crosscap j))⁻¹ * FreeGroup.of .h) = 1 :=
    PresentedGroup.one_of_mem (SeifertRel.crosscapInv j)
  simp only [map_mul, map_inv] at h1
  change crosscap S j * h S * (crosscap S j)⁻¹ * h S = 1 at h1
  exact mul_eq_one_iff_eq_inv.mp h1

lemma surfRel (S : SeifertSymbol) :
    (List.ofFn (a S)).prod *
      ((List.ofFn fun j : Fin S.base.orientGenus =>
          surfU S j * surfV S j * (surfU S j)⁻¹ * (surfV S j)⁻¹).prod *
       (List.ofFn fun j : Fin S.base.crosscapCount => (crosscap S j) ^ 2).prod) =
      (h S) ^ S.b := by
  have h1 : PresentedGroup.mk { r | SeifertRel S r }
      ((List.ofFn fun i : Fin S.cones.length => FreeGroup.of (.a i)).prod *
        seifertSurfaceWord S * (FreeGroup.of .h) ^ (-S.b)) = 1 :=
    PresentedGroup.one_of_mem SeifertRel.surfRel
  simp only [seifertSurfaceWord, map_mul, map_zpow, map_list_prod, List.map_ofFn,
    Function.comp_def, map_inv, map_pow] at h1
  change (List.ofFn (a S)).prod *
      ((List.ofFn fun j => surfU S j * surfV S j * (surfU S j)⁻¹ * (surfV S j)⁻¹).prod *
       (List.ofFn fun j => (crosscap S j) ^ 2).prod) * (h S) ^ (-S.b) = 1 at h1
  calc (List.ofFn (a S)).prod *
        ((List.ofFn fun j => surfU S j * surfV S j * (surfU S j)⁻¹ * (surfV S j)⁻¹).prod *
         (List.ofFn fun j => (crosscap S j) ^ 2).prod)
      = ((List.ofFn (a S)).prod *
          ((List.ofFn fun j => surfU S j * surfV S j * (surfU S j)⁻¹ * (surfV S j)⁻¹).prod *
           (List.ofFn fun j => (crosscap S j) ^ 2).prod) * (h S) ^ (-S.b)) * (h S) ^ S.b := by
        rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    _ = (h S) ^ S.b := by rw [h1, one_mul]

/-- Unconditional finite generation of `SeifertGroup S`. -/
theorem fg (S : SeifertSymbol) : Group.FG (SeifertGroup S) := by
  refine Group.fg_iff.mpr ⟨Set.range (@PresentedGroup.of _ { r | SeifertRel S r }),
    PresentedGroup.closure_range_of _, Set.finite_range _⟩

/-- Unconditional `IsRP2SeifertPresentation (SeifertGroup S) S` whenever `S.base = ℝP²`. -/
def rp2Presentation (S : SeifertSymbol) (hb : S.base = .nonorientable 1 (Nat.le_refl 1)) :
    IsRP2SeifertPresentation (SeifertGroup S) S := by
  have hcc : S.base.crosscapCount = 1 := by simp [hb, BaseSurface.crosscapCount]
  have hog : S.base.orientGenus = 0 := by simp [hb, BaseSurface.orientGenus]
  let c0 : Fin S.base.crosscapCount := ⟨0, by omega⟩
  refine
    { h := h S
      c := crosscap S c0
      a := a S
      hgen := ?_
      hconj := crosscapInv S c0
      hcone := conePow S
      hsurf := ?_ }
  · rw [eq_top_iff, ← PresentedGroup.closure_range_of { r | SeifertRel S r }, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    cases x with
    | h => exact Subgroup.subset_closure (by simp [h])
    | a i => exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
    | surfU j => exact (Nat.not_lt_zero j.1 (hog ▸ j.isLt)).elim
    | surfV j => exact (Nat.not_lt_zero j.1 (hog ▸ j.isLt)).elim
    | crosscap j =>
      have hj : j = c0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      exact Subgroup.subset_closure (by simp [crosscap])
  · have hs := surfRel S
    have hU_nil : (List.ofFn fun j : Fin S.base.orientGenus =>
        surfU S j * surfV S j * (surfU S j)⁻¹ * (surfV S j)⁻¹).prod = 1 := by
      have : IsEmpty (Fin S.base.orientGenus) := ⟨fun j => Nat.not_lt_zero j.1 (hog ▸ j.isLt)⟩
      have hlen : (List.ofFn fun j : Fin S.base.orientGenus =>
          surfU S j * surfV S j * (surfU S j)⁻¹ * (surfV S j)⁻¹).length = 0 := by simp [hog]
      rw [List.eq_nil_of_length_eq_zero hlen, List.prod_nil]
    have hC_one : (List.ofFn fun j : Fin S.base.crosscapCount => (crosscap S j) ^ 2).prod =
        (crosscap S c0) ^ 2 := by
      have hL : (List.ofFn fun j : Fin S.base.crosscapCount => (crosscap S j) ^ 2) =
          [(crosscap S c0) ^ 2] := by
        refine List.ext_getElem (by simp [hcc]) fun i hi1 _ => ?_
        have hi0 : i = 0 := by simp [hcc] at hi1; omega
        subst hi0
        simp [c0]
      rw [hL, List.prod_singleton]
    rw [hU_nil, one_mul, hC_one] at hs
    exact hs

end SeifertGroup

/-! ### 2. Hurwitz Braid Permutations & Simultaneous Negation (`DiscreteEquiv → MulEquiv`) -/

private lemma zpow_comm_of_comm {G : Type*} [Group G] {x y : G} (h : x * y = y * x) (k : ℤ) :
    x * y ^ k = y ^ k * x :=
  (Commute.zpow_right h k)

private lemma list_prod_mul_zpow_comm {G : Type*} [Group G] {n : ℕ}
    (f : Fin n → G) (z : G) (e : Fin n → ℤ)
    (hcomm : ∀ i, f i * z = z * f i) :
    (List.ofFn fun i => f i * z ^ e i).prod = (List.ofFn f).prod * z ^ (∑ i, e i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
      ih (fun i => f i.succ) (fun i => e i.succ) (fun i => hcomm i.succ)]
    have hprod_comm : (List.ofFn fun i : Fin n => f i.succ).prod * z ^ e 0 =
        z ^ e 0 * (List.ofFn fun i : Fin n => f i.succ).prod := by
      have hlist : ∀ (L : List G), (∀ x ∈ L, x * z = z * x) → L.prod * z ^ e 0 = z ^ e 0 * L.prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons x t iht =>
          rw [List.prod_cons, mul_assoc, iht (fun y hy => hL y (List.mem_cons_of_mem x hy)),
            ← mul_assoc, zpow_comm_of_comm (hL x (List.mem_cons_self)), mul_assoc]
      refine hlist _ ?_
      intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact hcomm i.succ
    calc f 0 * z ^ e 0 * ((List.ofFn fun i : Fin n => f i.succ).prod * z ^ ∑ i : Fin n, e i.succ)
        = f 0 * (z ^ e 0 * (List.ofFn fun i : Fin n => f i.succ).prod) * z ^ ∑ i : Fin n, e i.succ := by
            group
      _ = f 0 * ((List.ofFn fun i : Fin n => f i.succ).prod * z ^ e 0) * z ^ ∑ i : Fin n, e i.succ := by
            rw [← hprod_comm]
      _ = f 0 * (List.ofFn fun i : Fin n => f i.succ).prod * (z ^ e 0 * z ^ ∑ i : Fin n, e i.succ) := by
            group
      _ = f 0 * (List.ofFn fun i : Fin n => f i.succ).prod * z ^ (e 0 + ∑ i : Fin n, e i.succ) := by
            rw [← zpow_add]

private lemma surfWord_comm_h {G : Type*} [Group G] {g1 g2 : ℕ}
    (hG : G) (uG vG : Fin g1 → G) (cG : Fin g2 → G)
    (hu : ∀ j, uG j * hG = hG * uG j)
    (hv : ∀ j, vG j * hG = hG * vG j)
    (hc : ∀ j, cG j * hG * (cG j)⁻¹ = hG⁻¹) :
    ((List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
     (List.ofFn fun j => (cG j) ^ 2).prod) * hG =
    hG * ((List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
          (List.ofFn fun j => (cG j) ^ 2).prod) := by
  have hlist_comm : ∀ (L : List G), (∀ x ∈ L, x * hG = hG * x) → L.prod * hG = hG * L.prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons x t iht =>
      rw [List.prod_cons, mul_assoc, iht (fun y hy => hL y (List.mem_cons_of_mem x hy)),
        ← mul_assoc, hL x (List.mem_cons_self), mul_assoc]
  have h1 : (List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod * hG =
      hG * (List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod := by
    refine hlist_comm _ ?_
    intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
    have hui : (uG j)⁻¹ * hG = hG * (uG j)⁻¹ := by
      calc (uG j)⁻¹ * hG = (uG j)⁻¹ * (hG * uG j) * (uG j)⁻¹ := by group
        _ = (uG j)⁻¹ * (uG j * hG) * (uG j)⁻¹ := by rw [hu j]
        _ = hG * (uG j)⁻¹ := by group
    have hvi : (vG j)⁻¹ * hG = hG * (vG j)⁻¹ := by
      calc (vG j)⁻¹ * hG = (vG j)⁻¹ * (hG * vG j) * (vG j)⁻¹ := by group
        _ = (vG j)⁻¹ * (vG j * hG) * (vG j)⁻¹ := by rw [hv j]
        _ = hG * (vG j)⁻¹ := by group
    calc uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹ * hG
        = uG j * vG j * (uG j)⁻¹ * (hG * (vG j)⁻¹) := by rw [mul_assoc, hvi]
      _ = uG j * vG j * ((uG j)⁻¹ * hG) * (vG j)⁻¹ := by group
      _ = uG j * vG j * (hG * (uG j)⁻¹) * (vG j)⁻¹ := by rw [hui]
      _ = uG j * (vG j * hG) * (uG j)⁻¹ * (vG j)⁻¹ := by group
      _ = uG j * (hG * vG j) * (uG j)⁻¹ * (vG j)⁻¹ := by rw [hv j]
      _ = (uG j * hG) * vG j * (uG j)⁻¹ * (vG j)⁻¹ := by group
      _ = (hG * uG j) * vG j * (uG j)⁻¹ * (vG j)⁻¹ := by rw [hu j]
      _ = hG * (uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹) := by group
  have h2 : (List.ofFn fun j => (cG j) ^ 2).prod * hG =
      hG * (List.ofFn fun j => (cG j) ^ 2).prod := by
    refine hlist_comm _ ?_
    intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
    have hc1 : cG j * hG = hG⁻¹ * cG j := by
      calc cG j * hG = (cG j * hG * (cG j)⁻¹) * cG j := by group
        _ = hG⁻¹ * cG j := by rw [hc j]
    have hc2' : cG j * hG⁻¹ = hG * cG j := by
      have hi : cG j * hG⁻¹ * (cG j)⁻¹ = hG := by
        calc cG j * hG⁻¹ * (cG j)⁻¹ = (cG j * hG * (cG j)⁻¹)⁻¹ := by group
          _ = (hG⁻¹)⁻¹ := by rw [hc j]
          _ = hG := inv_inv hG
      calc cG j * hG⁻¹ = (cG j * hG⁻¹ * (cG j)⁻¹) * cG j := by group
        _ = hG * cG j := by rw [hi]
    rw [sq, mul_assoc, hc1, ← mul_assoc, hc2', mul_assoc]
  calc (List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
        (List.ofFn fun j => (cG j) ^ 2).prod * hG
      = (List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
        ((List.ofFn fun j => (cG j) ^ 2).prod * hG) := by group
    _ = (List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
        (hG * (List.ofFn fun j => (cG j) ^ 2).prod) := by rw [h2]
    _ = ((List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod * hG) *
        (List.ofFn fun j => (cG j) ^ 2).prod := by group
    _ = (hG * (List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod) *
        (List.ofFn fun j => (cG j) ^ 2).prod := by rw [h1]
    _ = hG * ((List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
        (List.ofFn fun j => (cG j) ^ 2).prod) := by group

/-- Simultaneous negation isomorphism `SeifertGroup S.negate ≃* SeifertGroup S` via
`h ↦ h⁻¹`, `a_i ↦ a_i * h`, surface generators fixed. -/
theorem seifertGroup_iso_negate (S : SeifertSymbol) :
    Nonempty (SeifertGroup S.negate ≃* SeifertGroup S) := by
  have hlen : S.negate.cones.length = S.cones.length := by simp [SeifertSymbol.negate]
  have hget : ∀ i : Fin S.negate.cones.length,
      (S.negate.cones.get i).p = (S.cones.get (i.cast hlen)).p ∧
      (S.negate.cones.get i).q = (S.cones.get (i.cast hlen)).p - (S.cones.get (i.cast hlen)).q := by
    intro i
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [SeifertSymbol.negate, ConeData.negate]
    exact ⟨rfl, rfl⟩
  let fwd : SeifertGroup S.negate →* SeifertGroup S :=
    SeifertGroup.lift (S := S.negate)
      ((SeifertGroup.h S)⁻¹)
      (fun i => SeifertGroup.a S (i.cast hlen) * SeifertGroup.h S)
      (fun j => SeifertGroup.surfU S j)
      (fun j => SeifertGroup.surfV S j)
      (fun j => SeifertGroup.crosscap S j)
      (fun i => by
        have hc := SeifertGroup.coneComm S (i.cast hlen)
        calc SeifertGroup.a S (i.cast hlen) * SeifertGroup.h S * (SeifertGroup.h S)⁻¹
            = SeifertGroup.a S (i.cast hlen) := by group
          _ = (SeifertGroup.h S)⁻¹ * (SeifertGroup.h S * SeifertGroup.a S (i.cast hlen)) := by group
          _ = (SeifertGroup.h S)⁻¹ * (SeifertGroup.a S (i.cast hlen) * SeifertGroup.h S) := by rw [hc])
      (fun i => by
        rcases hget i with ⟨hp, hq⟩
        rw [hp, hq]
        set c := S.cones.get (i.cast hlen)
        have hcomm : Commute (SeifertGroup.a S (i.cast hlen)) (SeifertGroup.h S) :=
          SeifertGroup.coneComm S (i.cast hlen)
        rw [hcomm.mul_pow, SeifertGroup.conePow S (i.cast hlen), ← zpow_natCast, ← zpow_add,
          inv_zpow, ← zpow_neg]
        congr 1
        have hlt : c.q ≤ c.p := le_of_lt c.hq_lt
        zify [hlt]
        ring)
      (fun j => by
        have hc := SeifertGroup.surfUComm S j
        calc SeifertGroup.surfU S j * (SeifertGroup.h S)⁻¹
            = (SeifertGroup.h S)⁻¹ * (SeifertGroup.h S * SeifertGroup.surfU S j) * (SeifertGroup.h S)⁻¹ := by group
          _ = (SeifertGroup.h S)⁻¹ * (SeifertGroup.surfU S j * SeifertGroup.h S) * (SeifertGroup.h S)⁻¹ := by rw [hc]
          _ = (SeifertGroup.h S)⁻¹ * SeifertGroup.surfU S j := by group)
      (fun j => by
        have hc := SeifertGroup.surfVComm S j
        calc SeifertGroup.surfV S j * (SeifertGroup.h S)⁻¹
            = (SeifertGroup.h S)⁻¹ * (SeifertGroup.h S * SeifertGroup.surfV S j) * (SeifertGroup.h S)⁻¹ := by group
          _ = (SeifertGroup.h S)⁻¹ * (SeifertGroup.surfV S j * SeifertGroup.h S) * (SeifertGroup.h S)⁻¹ := by rw [hc]
          _ = (SeifertGroup.h S)⁻¹ * SeifertGroup.surfV S j := by group)
      (fun j => by
        calc SeifertGroup.crosscap S j * (SeifertGroup.h S)⁻¹ * (SeifertGroup.crosscap S j)⁻¹
            = (SeifertGroup.crosscap S j * SeifertGroup.h S * (SeifertGroup.crosscap S j)⁻¹)⁻¹ := by group
          _ = ((SeifertGroup.h S)⁻¹)⁻¹ := by rw [SeifertGroup.crosscapInv S j])
      (by
        have hprod := list_prod_mul_zpow_comm
          (fun i : Fin S.negate.cones.length => SeifertGroup.a S (i.cast hlen))
          (SeifertGroup.h S) (fun _ => (1 : ℤ))
          (fun i => SeifertGroup.coneComm S (i.cast hlen))
        simp only [zpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at hprod
        have hofFn : (List.ofFn fun i : Fin S.negate.cones.length => SeifertGroup.a S (i.cast hlen)) =
            List.ofFn (SeifertGroup.a S) := by
          refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp
        rw [hprod, hofFn, hlen]
        have hWcomm := surfWord_comm_h (SeifertGroup.h S) (SeifertGroup.surfU S) (SeifertGroup.surfV S)
          (SeifertGroup.crosscap S) (SeifertGroup.surfUComm S) (SeifertGroup.surfVComm S)
          (SeifertGroup.crosscapInv S)
        have hWcomm_pow : ((List.ofFn fun j : Fin S.base.orientGenus => SeifertGroup.surfU S j * SeifertGroup.surfV S j *
              (SeifertGroup.surfU S j)⁻¹ * (SeifertGroup.surfV S j)⁻¹).prod *
            (List.ofFn fun j : Fin S.base.crosscapCount => (SeifertGroup.crosscap S j) ^ 2).prod) *
            (SeifertGroup.h S) ^ (S.cones.length : ℤ) =
          (SeifertGroup.h S) ^ (S.cones.length : ℤ) *
            ((List.ofFn fun j : Fin S.base.orientGenus => SeifertGroup.surfU S j * SeifertGroup.surfV S j *
              (SeifertGroup.surfU S j)⁻¹ * (SeifertGroup.surfV S j)⁻¹).prod *
            (List.ofFn fun j : Fin S.base.crosscapCount => (SeifertGroup.crosscap S j) ^ 2).prod) :=
          zpow_comm_of_comm hWcomm (S.cones.length : ℤ)
        change (List.ofFn (SeifertGroup.a S)).prod * (SeifertGroup.h S) ^ (S.cones.length : ℤ) *
            ((List.ofFn fun j : Fin S.base.orientGenus => SeifertGroup.surfU S j * SeifertGroup.surfV S j *
              (SeifertGroup.surfU S j)⁻¹ * (SeifertGroup.surfV S j)⁻¹).prod *
            (List.ofFn fun j : Fin S.base.crosscapCount => (SeifertGroup.crosscap S j) ^ 2).prod) =
          ((SeifertGroup.h S)⁻¹) ^ S.negate.b
        rw [mul_assoc, ← hWcomm_pow, ← mul_assoc, SeifertGroup.surfRel S, ← zpow_add,
          inv_zpow, ← zpow_neg]
        congr 1
        simp only [SeifertSymbol.negate]
        ring)
  -- Inverse map: `S.negate.negate = S` on cone data, apply same formula backwards.
  let bwd : SeifertGroup S →* SeifertGroup S.negate :=
    SeifertGroup.lift (S := S)
      ((SeifertGroup.h S.negate)⁻¹)
      (fun i => SeifertGroup.a S.negate (i.cast hlen.symm) * SeifertGroup.h S.negate)
      (fun j => SeifertGroup.surfU S.negate j)
      (fun j => SeifertGroup.surfV S.negate j)
      (fun j => SeifertGroup.crosscap S.negate j)
      (fun i => by
        have hc := SeifertGroup.coneComm S.negate (i.cast hlen.symm)
        calc SeifertGroup.a S.negate (i.cast hlen.symm) * SeifertGroup.h S.negate *
              (SeifertGroup.h S.negate)⁻¹
            = SeifertGroup.a S.negate (i.cast hlen.symm) := by group
          _ = (SeifertGroup.h S.negate)⁻¹ *
              (SeifertGroup.h S.negate * SeifertGroup.a S.negate (i.cast hlen.symm)) := by group
          _ = (SeifertGroup.h S.negate)⁻¹ *
              (SeifertGroup.a S.negate (i.cast hlen.symm) * SeifertGroup.h S.negate) := by rw [hc])
      (fun i => by
        rcases hget (i.cast hlen.symm) with ⟨hp, hq⟩
        have hcast : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
        rw [hcast] at hp hq
        have hcomm : Commute (SeifertGroup.a S.negate (i.cast hlen.symm)) (SeifertGroup.h S.negate) :=
          SeifertGroup.coneComm S.negate (i.cast hlen.symm)
        rw [hcomm.mul_pow, ← hp, SeifertGroup.conePow S.negate (i.cast hlen.symm), hp, hq,
          ← zpow_natCast, ← zpow_add, inv_zpow, ← zpow_neg]
        congr 1
        have hlt : (S.cones.get i).q ≤ (S.cones.get i).p := le_of_lt (S.cones.get i).hq_lt
        zify [hlt]
        ring)
      (fun j => by
        have hc := SeifertGroup.surfUComm S.negate j
        calc SeifertGroup.surfU S.negate j * (SeifertGroup.h S.negate)⁻¹
            = (SeifertGroup.h S.negate)⁻¹ *
              (SeifertGroup.h S.negate * SeifertGroup.surfU S.negate j) *
              (SeifertGroup.h S.negate)⁻¹ := by group
          _ = (SeifertGroup.h S.negate)⁻¹ *
              (SeifertGroup.surfU S.negate j * SeifertGroup.h S.negate) *
              (SeifertGroup.h S.negate)⁻¹ := by rw [hc]
          _ = (SeifertGroup.h S.negate)⁻¹ * SeifertGroup.surfU S.negate j := by group)
      (fun j => by
        have hc := SeifertGroup.surfVComm S.negate j
        calc SeifertGroup.surfV S.negate j * (SeifertGroup.h S.negate)⁻¹
            = (SeifertGroup.h S.negate)⁻¹ *
              (SeifertGroup.h S.negate * SeifertGroup.surfV S.negate j) *
              (SeifertGroup.h S.negate)⁻¹ := by group
          _ = (SeifertGroup.h S.negate)⁻¹ *
              (SeifertGroup.surfV S.negate j * SeifertGroup.h S.negate) *
              (SeifertGroup.h S.negate)⁻¹ := by rw [hc]
          _ = (SeifertGroup.h S.negate)⁻¹ * SeifertGroup.surfV S.negate j := by group)
      (fun j => by
        calc SeifertGroup.crosscap S.negate j * (SeifertGroup.h S.negate)⁻¹ *
              (SeifertGroup.crosscap S.negate j)⁻¹
            = (SeifertGroup.crosscap S.negate j * SeifertGroup.h S.negate *
              (SeifertGroup.crosscap S.negate j)⁻¹)⁻¹ := by group
          _ = ((SeifertGroup.h S.negate)⁻¹)⁻¹ := by rw [SeifertGroup.crosscapInv S.negate j])
      (by
        have hprod := list_prod_mul_zpow_comm
          (fun i : Fin S.cones.length => SeifertGroup.a S.negate (i.cast hlen.symm))
          (SeifertGroup.h S.negate) (fun _ => (1 : ℤ))
          (fun i => SeifertGroup.coneComm S.negate (i.cast hlen.symm))
        simp only [zpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at hprod
        have hofFn : (List.ofFn fun i : Fin S.cones.length =>
            SeifertGroup.a S.negate (i.cast hlen.symm)) =
            List.ofFn (SeifertGroup.a S.negate) := by
          refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp
        rw [hprod, hofFn]
        have hWcomm := surfWord_comm_h (SeifertGroup.h S.negate) (SeifertGroup.surfU S.negate)
          (SeifertGroup.surfV S.negate) (SeifertGroup.crosscap S.negate)
          (SeifertGroup.surfUComm S.negate) (SeifertGroup.surfVComm S.negate)
          (SeifertGroup.crosscapInv S.negate)
        have hWcomm_pow : ((List.ofFn fun j : Fin S.negate.base.orientGenus => SeifertGroup.surfU S.negate j *
              SeifertGroup.surfV S.negate j * (SeifertGroup.surfU S.negate j)⁻¹ *
              (SeifertGroup.surfV S.negate j)⁻¹).prod *
            (List.ofFn fun j : Fin S.negate.base.crosscapCount => (SeifertGroup.crosscap S.negate j) ^ 2).prod) *
            (SeifertGroup.h S.negate) ^ (S.cones.length : ℤ) =
          (SeifertGroup.h S.negate) ^ (S.cones.length : ℤ) *
            ((List.ofFn fun j : Fin S.negate.base.orientGenus => SeifertGroup.surfU S.negate j *
              SeifertGroup.surfV S.negate j * (SeifertGroup.surfU S.negate j)⁻¹ *
              (SeifertGroup.surfV S.negate j)⁻¹).prod *
            (List.ofFn fun j : Fin S.negate.base.crosscapCount => (SeifertGroup.crosscap S.negate j) ^ 2).prod) :=
          zpow_comm_of_comm hWcomm (S.cones.length : ℤ)
        change (List.ofFn (SeifertGroup.a S.negate)).prod * (SeifertGroup.h S.negate) ^ (S.cones.length : ℤ) *
            ((List.ofFn fun j : Fin S.negate.base.orientGenus => SeifertGroup.surfU S.negate j *
              SeifertGroup.surfV S.negate j * (SeifertGroup.surfU S.negate j)⁻¹ *
              (SeifertGroup.surfV S.negate j)⁻¹).prod *
            (List.ofFn fun j : Fin S.negate.base.crosscapCount => (SeifertGroup.crosscap S.negate j) ^ 2).prod) =
          ((SeifertGroup.h S.negate)⁻¹) ^ S.b
        rw [mul_assoc, ← hWcomm_pow, ← mul_assoc, SeifertGroup.surfRel S.negate, ← zpow_add,
          inv_zpow, ← zpow_neg]
        congr 1
        simp only [SeifertSymbol.negate]
        ring)
  refine ⟨mulEquivOfInv fwd bwd ?_ ?_⟩
  · apply PresentedGroup.ext
    intro x
    cases x with
    | h => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.h]
    | a i =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, SeifertGroup.lift,
        PresentedGroup.toGroup.of, map_mul, SeifertGroup.a, SeifertGroup.h]
      have hcast : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
      rw [hcast]; group
    | surfU j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfU]
    | surfV j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfV]
    | crosscap j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.crosscap]
  · apply PresentedGroup.ext
    intro x
    cases x with
    | h => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.h]
    | a i =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, SeifertGroup.lift,
        PresentedGroup.toGroup.of, map_mul, SeifertGroup.a, SeifertGroup.h]
      have hcast : (i.cast hlen).cast hlen.symm = i := Fin.ext rfl
      rw [hcast]; group
    | surfU j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfU]
    | surfV j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfV]
    | crosscap j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.crosscap]

/-- Adjacent Hurwitz braid move: swapping two adjacent cones at positions `k, k+1` preserves
`SeifertGroup` up to isomorphism (`a'_k = a_k * a_{k+1} * a_k⁻¹`, `a'_{k+1} = a_k`). -/
private lemma seifertGroup_iso_swap_adj (b : ℤ) (base : BaseSurface)
    (l₁ l₂ : List ConeData) (c₁ c₂ : ConeData) :
    Nonempty (SeifertGroup ⟨b, base, l₁ ++ c₁ :: c₂ :: l₂⟩ ≃*
              SeifertGroup ⟨b, base, l₁ ++ c₂ :: c₁ :: l₂⟩) := by
  set S₁ : SeifertSymbol := ⟨b, base, l₁ ++ c₁ :: c₂ :: l₂⟩
  set S₂ : SeifertSymbol := ⟨b, base, l₁ ++ c₂ :: c₁ :: l₂⟩
  have hlen : S₁.cones.length = S₂.cones.length := by simp [S₁, S₂]
  set k : ℕ := l₁.length
  have hk1 : k < S₂.cones.length := by simp [S₂, k]
  have hk2 : k + 1 < S₂.cones.length := by simp [S₂, k]
  have hk1' : k < S₁.cones.length := by omega
  have hk2' : k + 1 < S₁.cones.length := by omega
  let idxK₂ : Fin S₂.cones.length := ⟨k, hk1⟩
  let idxK1₂ : Fin S₂.cones.length := ⟨k + 1, hk2⟩
  let idxK₁ : Fin S₁.cones.length := ⟨k, hk1'⟩
  let idxK1₁ : Fin S₁.cones.length := ⟨k + 1, hk2'⟩
  have hget₁_k : S₁.cones.get idxK₁ = c₁ := by simp [S₁, idxK₁, k]
  have hget₁_k1 : S₁.cones.get idxK1₁ = c₂ := by simp [S₁, idxK1₁, k]
  have hget₂_k : S₂.cones.get idxK₂ = c₂ := by simp [S₂, idxK₂, k]
  have hget₂_k1 : S₂.cones.get idxK1₂ = c₁ := by simp [S₂, idxK1₂, k]
  have hget_other : ∀ (i : Fin S₁.cones.length), i.1 ≠ k → i.1 ≠ k + 1 →
      S₁.cones.get i = S₂.cones.get (i.cast hlen) := by
    intro i hi1 hi2
    simp only [S₁, S₂, List.get_eq_getElem, Fin.val_cast]
    by_cases hlt : i.1 < l₁.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · have hge : l₁.length ≤ i.1 := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_append_right hge]
      have hgt2 : 2 ≤ i.1 - l₁.length := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hgt2
      have hsub : i.1 - l₁.length = m + 2 := by omega
      simp [hsub]
  -- Forward map: `a_k ↦ a'_k * a'_{k+1} * (a'_k)⁻¹`? Wait: in S₁, `a_k` has cone `c₁` (at k+1 in S₂),
  -- `a_{k+1}` has cone `c₂` (at k in S₂)! So to preserve `a_k * a_{k+1} = a'_k * a'_{k+1}`:
  -- send `a_k ↦ a'_k * a'_{k+1} * (a'_k)⁻¹` (has cone of `a'_{k+1}` = `c₁`!) and `a_{k+1} ↦ a'_k` (cone `c₂`!)
  -- Check product: `(a'_k * a'_{k+1} * (a'_k)⁻¹) * a'_k = a'_k * a'_{k+1}`! YES!
  let aFwd : Fin S₁.cones.length → SeifertGroup S₂ := fun i =>
    if i.1 = k then
      SeifertGroup.a S₂ idxK₂ * SeifertGroup.a S₂ idxK1₂ * (SeifertGroup.a S₂ idxK₂)⁻¹
    else if i.1 = k + 1 then
      SeifertGroup.a S₂ idxK₂
    else
      SeifertGroup.a S₂ (i.cast hlen)
  -- Inverse map: `a'_k ↦ a_{k+1}` (cone `c₂`), `a'_{k+1} ↦ (a_{k+1})⁻¹ * a_k * a_{k+1}` (cone `c₁`).
  -- Check product: `a_{k+1} * ((a_{k+1})⁻¹ * a_k * a_{k+1}) = a_k * a_{k+1}`! YES!
  let aBwd : Fin S₂.cones.length → SeifertGroup S₁ := fun i =>
    if i.1 = k then
      SeifertGroup.a S₁ idxK1₁
    else if i.1 = k + 1 then
      (SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.a S₁ idxK₁ * SeifertGroup.a S₁ idxK1₁
    else
      SeifertGroup.a S₁ (i.cast hlen.symm)
  have hprod_eq : ∀ {G : Type} [Group G] {m : ℕ} (f g : Fin m → G) (j : ℕ) (hj : j + 1 < m),
      (∀ i : Fin m, i.1 ≠ j → i.1 ≠ j + 1 → f i = g i) →
      f ⟨j, by omega⟩ * f ⟨j + 1, hj⟩ = g ⟨j, by omega⟩ * g ⟨j + 1, hj⟩ →
      (List.ofFn f).prod = (List.ofFn g).prod := by
    intro G _ m f g j hj hoth hpair
    have hsplit : ∀ (u : Fin m → G),
        (List.ofFn u).prod =
          ((List.ofFn u).take j).prod * (u ⟨j, by omega⟩ * u ⟨j + 1, hj⟩) *
            ((List.ofFn u).drop (j + 2)).prod := by
      intro u
      have h1 := List.take_append_drop j (List.ofFn u)
      have hlen_u : (List.ofFn u).length = m := List.length_ofFn
      have hdrop1 : (List.ofFn u).drop j = u ⟨j, by omega⟩ :: (List.ofFn u).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), List.getElem_ofFn]
      have hdrop2 : (List.ofFn u).drop (j + 1) = u ⟨j + 1, hj⟩ :: (List.ofFn u).drop (j + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.getElem_ofFn]
      conv_lhs => rw [← h1]
      rw [hdrop1, hdrop2, List.prod_append, List.prod_cons, List.prod_cons]
      group
    rw [hsplit f, hsplit g, hpair]
    have htake : (List.ofFn f).take j = (List.ofFn g).take j := by
      refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
      have ht_lt : t < j := by
        rw [List.length_take, List.length_ofFn] at ht1
        exact lt_of_lt_of_le ht1 (Nat.min_le_left _ _)
      have ht_m : t < m := by omega
      simp only [List.getElem_take, List.getElem_ofFn]
      exact hoth ⟨t, ht_m⟩ (by dsimp; omega) (by dsimp; omega)
    have hdrop : (List.ofFn f).drop (j + 2) = (List.ofFn g).drop (j + 2) := by
      refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
      have htm : j + 2 + t < m := by
        rw [List.length_drop, List.length_ofFn] at ht1
        omega
      simp only [List.getElem_drop, List.getElem_ofFn]
      exact hoth ⟨j + 2 + t, htm⟩ (by dsimp; omega) (by dsimp; omega)
    rw [htake, hdrop]
  let fwd : SeifertGroup S₁ →* SeifertGroup S₂ :=
    SeifertGroup.lift (S := S₁)
      (SeifertGroup.h S₂) aFwd (SeifertGroup.surfU S₂) (SeifertGroup.surfV S₂)
      (SeifertGroup.crosscap S₂)
      (fun i => by
        dsimp only [aFwd]
        split_ifs
        · have hc1 := SeifertGroup.coneComm S₂ idxK₂
          have hc2 := SeifertGroup.coneComm S₂ idxK1₂
          have hc1i : (SeifertGroup.a S₂ idxK₂)⁻¹ * SeifertGroup.h S₂ =
              SeifertGroup.h S₂ * (SeifertGroup.a S₂ idxK₂)⁻¹ := by
            calc (SeifertGroup.a S₂ idxK₂)⁻¹ * SeifertGroup.h S₂
                = (SeifertGroup.a S₂ idxK₂)⁻¹ * (SeifertGroup.h S₂ * SeifertGroup.a S₂ idxK₂) *
                    (SeifertGroup.a S₂ idxK₂)⁻¹ := by group
              _ = (SeifertGroup.a S₂ idxK₂)⁻¹ * (SeifertGroup.a S₂ idxK₂ * SeifertGroup.h S₂) *
                    (SeifertGroup.a S₂ idxK₂)⁻¹ := by rw [hc1]
              _ = SeifertGroup.h S₂ * (SeifertGroup.a S₂ idxK₂)⁻¹ := by group
          calc SeifertGroup.a S₂ idxK₂ * SeifertGroup.a S₂ idxK1₂ * (SeifertGroup.a S₂ idxK₂)⁻¹ *
                SeifertGroup.h S₂
              = SeifertGroup.a S₂ idxK₂ * SeifertGroup.a S₂ idxK1₂ *
                  (SeifertGroup.h S₂ * (SeifertGroup.a S₂ idxK₂)⁻¹) := by rw [mul_assoc, hc1i]
            _ = SeifertGroup.a S₂ idxK₂ * (SeifertGroup.a S₂ idxK1₂ * SeifertGroup.h S₂) *
                  (SeifertGroup.a S₂ idxK₂)⁻¹ := by group
            _ = SeifertGroup.a S₂ idxK₂ * (SeifertGroup.h S₂ * SeifertGroup.a S₂ idxK1₂) *
                  (SeifertGroup.a S₂ idxK₂)⁻¹ := by rw [hc2]
            _ = (SeifertGroup.a S₂ idxK₂ * SeifertGroup.h S₂) * SeifertGroup.a S₂ idxK1₂ *
                  (SeifertGroup.a S₂ idxK₂)⁻¹ := by group
            _ = (SeifertGroup.h S₂ * SeifertGroup.a S₂ idxK₂) * SeifertGroup.a S₂ idxK1₂ *
                  (SeifertGroup.a S₂ idxK₂)⁻¹ := by rw [hc1]
            _ = SeifertGroup.h S₂ * (SeifertGroup.a S₂ idxK₂ * SeifertGroup.a S₂ idxK1₂ *
                  (SeifertGroup.a S₂ idxK₂)⁻¹) := by group
        · exact SeifertGroup.coneComm S₂ idxK₂
        · exact SeifertGroup.coneComm S₂ (i.cast hlen))
      (fun i => by
        dsimp only [aFwd]
        split_ifs with h1 h2
        · have hi : i = idxK₁ := Fin.ext h1
          subst hi
          rw [hget₁_k, ← hget₂_k1, conj_pow, SeifertGroup.conePow S₂ idxK1₂]
          have hcomm := zpow_comm_of_comm (SeifertGroup.coneComm S₂ idxK₂) (-((S₂.cones.get idxK1₂).q : ℤ))
          rw [hcomm]; group
        · have hi : i = idxK1₁ := Fin.ext h2
          subst hi
          rw [hget₁_k1, ← hget₂_k, SeifertGroup.conePow S₂ idxK₂]
        · rw [hget_other i h1 h2, SeifertGroup.conePow S₂ (i.cast hlen)])
      (SeifertGroup.surfUComm S₂)
      (SeifertGroup.surfVComm S₂)
      (SeifertGroup.crosscapInv S₂)
      (by
        have hlist : (List.ofFn aFwd).prod = (List.ofFn (SeifertGroup.a S₂)).prod := by
          have hcast_fn : (List.ofFn (SeifertGroup.a S₂)).prod =
              (List.ofFn fun i : Fin S₁.cones.length => SeifertGroup.a S₂ (i.cast hlen)).prod := by
            congr 1; refine List.ext_getElem (by simp [hlen]) fun t _ _ => by simp
          rw [hcast_fn]
          refine hprod_eq aFwd (fun i => SeifertGroup.a S₂ (i.cast hlen)) k hk2'
            (fun i hi1 hi2 => by simp [aFwd, hi1, hi2]) ?_
          simp only [aFwd, ↓reduceIte, Nat.add_eq_left, one_ne_zero]
          have hc1 : (⟨k, hk1'⟩ : Fin S₁.cones.length).cast hlen = idxK₂ := Fin.ext rfl
          have hc2 : (⟨k + 1, hk2'⟩ : Fin S₁.cones.length).cast hlen = idxK1₂ := Fin.ext rfl
          rw [hc1, hc2]; group
        rw [hlist]
        exact SeifertGroup.surfRel S₂)
  let bwd : SeifertGroup S₂ →* SeifertGroup S₁ :=
    SeifertGroup.lift (S := S₂)
      (SeifertGroup.h S₁) aBwd (SeifertGroup.surfU S₁) (SeifertGroup.surfV S₁)
      (SeifertGroup.crosscap S₁)
      (fun i => by
        dsimp only [aBwd]
        split_ifs
        · exact SeifertGroup.coneComm S₁ idxK1₁
        · have hc1 := SeifertGroup.coneComm S₁ idxK₁
          have hc2 := SeifertGroup.coneComm S₁ idxK1₁
          have hc2i : (SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.h S₁ =
              SeifertGroup.h S₁ * (SeifertGroup.a S₁ idxK1₁)⁻¹ := by
            calc (SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.h S₁
                = (SeifertGroup.a S₁ idxK1₁)⁻¹ * (SeifertGroup.h S₁ * SeifertGroup.a S₁ idxK1₁) *
                    (SeifertGroup.a S₁ idxK1₁)⁻¹ := by group
              _ = (SeifertGroup.a S₁ idxK1₁)⁻¹ * (SeifertGroup.a S₁ idxK1₁ * SeifertGroup.h S₁) *
                    (SeifertGroup.a S₁ idxK1₁)⁻¹ := by rw [hc2]
              _ = SeifertGroup.h S₁ * (SeifertGroup.a S₁ idxK1₁)⁻¹ := by group
          calc (SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.a S₁ idxK₁ * SeifertGroup.a S₁ idxK1₁ *
                SeifertGroup.h S₁
              = (SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.a S₁ idxK₁ *
                  (SeifertGroup.h S₁ * SeifertGroup.a S₁ idxK1₁) := by rw [mul_assoc, hc2]
            _ = (SeifertGroup.a S₁ idxK1₁)⁻¹ * (SeifertGroup.a S₁ idxK₁ * SeifertGroup.h S₁) *
                  SeifertGroup.a S₁ idxK1₁ := by group
            _ = (SeifertGroup.a S₁ idxK1₁)⁻¹ * (SeifertGroup.h S₁ * SeifertGroup.a S₁ idxK₁) *
                  SeifertGroup.a S₁ idxK1₁ := by rw [hc1]
            _ = ((SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.h S₁) * SeifertGroup.a S₁ idxK₁ *
                  SeifertGroup.a S₁ idxK1₁ := by group
            _ = (SeifertGroup.h S₁ * (SeifertGroup.a S₁ idxK1₁)⁻¹) * SeifertGroup.a S₁ idxK₁ *
                  SeifertGroup.a S₁ idxK1₁ := by rw [hc2i]
            _ = SeifertGroup.h S₁ * ((SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.a S₁ idxK₁ *
                  SeifertGroup.a S₁ idxK1₁) := by group
        · exact SeifertGroup.coneComm S₁ (i.cast hlen.symm))
      (fun i => by
        dsimp only [aBwd]
        split_ifs with h1 h2
        · have hi : i = idxK₂ := Fin.ext h1
          subst hi
          rw [hget₂_k, ← hget₁_k1, SeifertGroup.conePow S₁ idxK1₁]
        · have hi : i = idxK1₂ := Fin.ext h2
          subst hi
          rw [hget₂_k1, ← hget₁_k]
          have hconj : ((SeifertGroup.a S₁ idxK1₁)⁻¹ * SeifertGroup.a S₁ idxK₁ *
              SeifertGroup.a S₁ idxK1₁) ^ (S₁.cones.get idxK₁).p =
              (SeifertGroup.a S₁ idxK1₁)⁻¹ * (SeifertGroup.a S₁ idxK₁) ^ (S₁.cones.get idxK₁).p *
              SeifertGroup.a S₁ idxK1₁ := by
            simpa [inv_inv] using (conj_pow (a := (SeifertGroup.a S₁ idxK1₁)⁻¹)
              (b := SeifertGroup.a S₁ idxK₁) (i := (S₁.cones.get idxK₁).p))
          rw [hconj, SeifertGroup.conePow S₁ idxK₁]
          have hcomm := zpow_comm_of_comm (SeifertGroup.coneComm S₁ idxK1₁) (-((S₁.cones.get idxK₁).q : ℤ))
          calc (SeifertGroup.a S₁ idxK1₁)⁻¹ * (SeifertGroup.h S₁) ^ (-((S₁.cones.get idxK₁).q : ℤ)) *
                SeifertGroup.a S₁ idxK1₁
              = (SeifertGroup.a S₁ idxK1₁)⁻¹ *
                  ((SeifertGroup.h S₁) ^ (-((S₁.cones.get idxK₁).q : ℤ)) * SeifertGroup.a S₁ idxK1₁) := by group
            _ = (SeifertGroup.a S₁ idxK1₁)⁻¹ *
                  (SeifertGroup.a S₁ idxK1₁ * (SeifertGroup.h S₁) ^ (-((S₁.cones.get idxK₁).q : ℤ))) := by rw [← hcomm]
            _ = (SeifertGroup.h S₁) ^ (-((S₁.cones.get idxK₁).q : ℤ)) := by group
        · have hoth := hget_other (i.cast hlen.symm) h1 h2
          have hcast : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
          rw [hcast] at hoth
          rw [← hoth, SeifertGroup.conePow S₁ (i.cast hlen.symm)])
      (SeifertGroup.surfUComm S₁)
      (SeifertGroup.surfVComm S₁)
      (SeifertGroup.crosscapInv S₁)
      (by
        have hlist : (List.ofFn aBwd).prod = (List.ofFn (SeifertGroup.a S₁)).prod := by
          have hcast_fn : (List.ofFn (SeifertGroup.a S₁)).prod =
              (List.ofFn fun i : Fin S₂.cones.length => SeifertGroup.a S₁ (i.cast hlen.symm)).prod := by
            congr 1; refine List.ext_getElem (by simp [hlen]) fun t _ _ => by simp
          rw [hcast_fn]
          refine hprod_eq aBwd (fun i => SeifertGroup.a S₁ (i.cast hlen.symm)) k hk2
            (fun i hi1 hi2 => by simp [aBwd, hi1, hi2]) ?_
          simp only [aBwd, ↓reduceIte, Nat.add_eq_left, one_ne_zero]
          have hc1 : (⟨k, hk1⟩ : Fin S₂.cones.length).cast hlen.symm = idxK₁ := Fin.ext rfl
          have hc2 : (⟨k + 1, hk2⟩ : Fin S₂.cones.length).cast hlen.symm = idxK1₁ := Fin.ext rfl
          rw [hc1, hc2]; group
        rw [hlist]
        exact SeifertGroup.surfRel S₁)
  refine ⟨mulEquivOfInv fwd bwd ?_ ?_⟩
  · apply PresentedGroup.ext
    intro x
    cases x with
    | h => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.h]
    | a i =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, SeifertGroup.lift,
        PresentedGroup.toGroup.of]
      dsimp only [aBwd]
      by_cases h1 : i.1 = k
      · have hi : i = idxK₂ := Fin.ext h1
        subst hi
        simp [SeifertGroup.a, aFwd, idxK1₁, idxK₂, idxK1₂]
      · by_cases h2 : i.1 = k + 1
        · have hi : i = idxK1₂ := Fin.ext h2
          subst hi
          simp [map_mul, map_inv, SeifertGroup.a, aFwd, idxK₁, idxK1₁, idxK₂, idxK1₂]
          group
        · simp only [h1, h2, ↓reduceIte, SeifertGroup.a, PresentedGroup.toGroup.of, aFwd,
            Fin.val_cast]
          have hcast : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
          rw [hcast]
    | surfU j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfU]
    | surfV j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfV]
    | crosscap j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.crosscap]
  · apply PresentedGroup.ext
    intro x
    cases x with
    | h => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.h]
    | a i =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, SeifertGroup.lift,
        PresentedGroup.toGroup.of]
      dsimp only [aFwd]
      by_cases h1 : i.1 = k
      · have hi : i = idxK₁ := Fin.ext h1
        subst hi
        simp [map_mul, map_inv, SeifertGroup.a, aBwd, idxK₁, idxK1₁, idxK₂, idxK1₂]
        group
      · by_cases h2 : i.1 = k + 1
        · have hi : i = idxK1₁ := Fin.ext h2
          subst hi
          simp [SeifertGroup.a, aBwd, idxK₁, idxK1₁, idxK₂]
        · simp only [h1, h2, ↓reduceIte, SeifertGroup.a, PresentedGroup.toGroup.of, aBwd,
            Fin.val_cast]
          have hcast : (i.cast hlen).cast hlen.symm = i := Fin.ext rfl
          rw [hcast]
    | surfU j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfU]
    | surfV j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.surfV]
    | crosscap j => simp [fwd, bwd, SeifertGroup.lift, SeifertGroup.crosscap]

/-- Any permutation of cone data preserves `SeifertGroup` up to isomorphism (induction on `List.Perm`
via adjacent Hurwitz braid moves). -/
theorem seifertGroup_iso_of_perm (b : ℤ) (base : BaseSurface) {L₁ L₂ : List ConeData}
    (hperm : List.Perm L₁ L₂) :
    Nonempty (SeifertGroup ⟨b, base, L₁⟩ ≃* SeifertGroup ⟨b, base, L₂⟩) := by
  have haux : ∀ (pre L₁ L₂ : List ConeData), List.Perm L₁ L₂ →
      Nonempty (SeifertGroup ⟨b, base, pre ++ L₁⟩ ≃* SeifertGroup ⟨b, base, pre ++ L₂⟩) := by
    intro pre L₁ L₂ hp
    induction hp generalizing pre with
    | nil => exact ⟨MulEquiv.refl _⟩
    | @cons c l₁ l₂ _ ih =>
      have h1 : pre ++ c :: l₁ = (pre ++ [c]) ++ l₁ := by simp [List.append_assoc]
      have h2 : pre ++ c :: l₂ = (pre ++ [c]) ++ l₂ := by simp [List.append_assoc]
      rw [h1, h2]
      exact ih (pre ++ [c])
    | swap c₁ c₂ l =>
      exact seifertGroup_iso_swap_adj b base pre l c₂ c₁
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ pre with ⟨e₁⟩
      rcases ih₂ pre with ⟨e₂⟩
      exact ⟨e₁.trans e₂⟩
  simpa using haux [] L₁ L₂ hperm

/-- **Unconditional Section 4.3 Discrete Equivalence Theorem:**
`S.DiscreteEquiv S' → Nonempty (SeifertGroup S' ≃* SeifertGroup S)` for ALL closed orientable
Seifert symbols `S, S'` (both orientable and nonorientable bases). -/
theorem seifertGroup_iso_of_discreteEquiv (S S' : SeifertSymbol) (h : S.DiscreteEquiv S') :
    Nonempty (SeifertGroup S' ≃* SeifertGroup S) := by
  have hperm_cones : ∀ {L₁ L₂ : List ConeData},
      List.Perm (L₁.map fun c => (c.p, c.q)) (L₂.map fun c => (c.p, c.q)) → List.Perm L₁ L₂ := by
    intro L₁ L₂ hp
    have hinj : Function.Injective (fun c : ConeData => (c.p, c.q)) := fun c₁ c₂ heq =>
      coneData_ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    rw [List.perm_iff_count] at hp ⊢
    intro c
    have h1 := hp (c.p, c.q)
    rw [List.count_map_of_injective L₁ (fun c => (c.p, c.q)) hinj c,
        List.count_map_of_injective L₂ (fun c => (c.p, c.q)) hinj c] at h1
    exact h1
  rcases h with ⟨hbase, ⟨hb, hp⟩ | ⟨hb, hp⟩⟩
  · have hpc : List.Perm S'.cones S.cones := hperm_cones hp.symm
    cases S with | mk b₁ base₁ cones₁ =>
    cases S' with | mk b₂ base₂ cones₂ =>
    dsimp only at hbase hb hpc
    subst hbase; subst hb
    exact seifertGroup_iso_of_perm b₁ base₁ hpc
  · have hpc : List.Perm S'.cones S.negate.cones := hperm_cones hp.symm
    rcases seifertGroup_iso_negate S with ⟨eneg⟩
    cases S' with | mk b₂ base₂ cones₂ =>
    dsimp only at hbase hb hpc
    have hbase' : base₂ = S.negate.base := hbase.symm
    have hb' : b₂ = S.negate.b := hb.symm
    subst hbase'; subst hb'
    rcases seifertGroup_iso_of_perm S.negate.b S.negate.base hpc with ⟨ep⟩
    exact ⟨ep.trans eneg⟩

/-! ### 3. Unconditional CRT Presentation Lifting (`CommonUnitRelated → Same Finite Quotients`) -/

/-- Prime-by-prime CRT lift: given `Nat.Coprime u d` with `0 < d, 0 < N`, there exists `k : ℕ`
such that `lam = u + d * k` is coprime to `N`. -/
lemma exists_coprime_lift_mod (u d N : ℕ) (hd : 0 < d) (hN : 0 < N) (hu : Nat.Coprime u d) :
    ∃ k : ℕ, Nat.Coprime (u + d * k) N := by
  let M : ℕ := ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ d), p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hcop_dM : Nat.Coprime d M := by
    rw [Nat.coprime_comm]
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hndvd : ¬ p ∣ d := (Finset.mem_filter.mp hp).2
    exact hprime.coprime_iff_not_dvd.mpr hndvd
  let cr := Nat.chineseRemainder hcop_dM u 1
  let r : ℕ := cr.1
  have hr_d : r ≡ u [MOD d] := cr.2.1
  have hr_M : r ≡ 1 [MOD M] := cr.2.2
  -- Choose `lam = r + (u + 1) * d * M ≥ u` so `lam = u + d * k` for some `k : ℕ`.
  let lam : ℕ := r + (u + 1) * d * M
  have hlam_ge : u ≤ lam := by
    have hdm : 1 ≤ d * M := Nat.mul_pos hd hM_pos
    calc u ≤ u + 1 := Nat.le_succ u
      _ ≤ (u + 1) * (d * M) := Nat.le_mul_of_pos_right _ hdm
      _ = (u + 1) * d * M := by ring
      _ ≤ r + (u + 1) * d * M := Nat.le_add_left _ _
  have hlam_d : lam ≡ u [MOD d] := by
    have hmul : (u + 1) * d * M ≡ 0 [MOD d] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨(u + 1) * M, by ring⟩
    simpa [lam] using hr_d.add hmul
  have hlam_M : lam ≡ 1 [MOD M] := by
    have hmul : (u + 1) * d * M ≡ 0 [MOD M] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨(u + 1) * d, by ring⟩
    simpa [lam] using hr_M.add hmul
  have hdvd_diff : d ∣ lam - u := (Nat.modEq_iff_dvd' hlam_ge).mp hlam_d.symm
  rcases hdvd_diff with ⟨k, hk⟩
  have hlam_eq : u + d * k = lam := by omega
  refine ⟨k, ?_⟩
  rw [hlam_eq]
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hp_lam : p ∣ lam := dvd_trans hp_dvd (Nat.gcd_dvd_left lam N)
  have hp_N : p ∣ N := dvd_trans hp_dvd (Nat.gcd_dvd_right lam N)
  by_cases hp_d : p ∣ d
  · have hmod_p : lam ≡ u [MOD p] := hlam_d.of_dvd hp_d
    have hp_u : p ∣ u := (Nat.modEq_zero_iff_dvd.mp (hmod_p.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_lam)))
    have h1 : p ∣ Nat.gcd u d := Nat.dvd_gcd hp_u hp_d
    rw [hu.gcd_eq_one] at h1
    exact hp_prime.not_dvd_one h1
  · have hp_mem : p ∈ N.primeFactors.filter (fun p => ¬ p ∣ d) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_N, Nat.ne_of_gt hN⟩, hp_d⟩
    have hp_M : p ∣ M := Finset.dvd_prod_of_mem _ hp_mem
    have hmod_p : lam ≡ 1 [MOD p] := hlam_M.of_dvd hp_M
    have hp_1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp (hmod_p.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_lam))
    exact hp_prime.not_dvd_one hp_1

/-- **Unconditional Section 4.3 Presentation-Lifting Theorem:**
Whenever `S.CommonUnitRelated S'`, the concrete Seifert groups `SeifertGroup S'` and
`SeifertGroup S` have the **exact same finite quotients** (every surjection onto a finite group
`Q` transfers with identical range via a prime-by-prime CRT lift `lam = u + d * k` coprime to `|Q|`). -/
theorem seifertGroup_sameFiniteQuotients_of_commonUnit (S S' : SeifertSymbol)
    (hcur : S.CommonUnitRelated S') :
    ∀ (Q : Type) [Group Q] [Finite Q],
      (∃ f : SeifertGroup S' →* Q, Function.Surjective f) ↔
      (∃ g : SeifertGroup S →* Q, Function.Surjective g) := by
  -- Prove one direction for any `CommonUnitRelated S₁ S₂`, then apply symmetrically!
  have hone_dir : ∀ (S₁ S₂ : SeifertSymbol), S₁.CommonUnitRelated S₂ →
      ∀ (Q : Type) [Group Q] [Finite Q],
        (∃ f : SeifertGroup S₂ →* Q, Function.Surjective f) →
        (∃ g : SeifertGroup S₁ →* Q, Function.Surjective g) := by
    intro S₁ S₂ hcur12 Q _ _ ⟨φ₀, hφ₀_surj⟩
    rcases integerLiftData_of_commonUnitRelated hcur12 with ⟨lift⟩
    -- Pass from `S₂` to the reordered symbol `S₂' = ⟨S₂.b, S₁.base, lift.permCones⟩` isomorphic to `S₂`.
    set S₂' : SeifertSymbol := ⟨S₂.b, S₁.base, lift.permCones⟩
    have hde : S₂.DiscreteEquiv S₂' := ⟨lift.hbase.symm, Or.inl ⟨rfl, lift.hperm⟩⟩
    rcases seifertGroup_iso_of_discreteEquiv S₂ S₂' hde with ⟨e₂⟩
    let φ : SeifertGroup S₂' →* Q := φ₀.comp e₂.toMonoidHom
    have hφ_surj : Function.Surjective φ := hφ₀_surj.comp e₂.surjective
    set d : ℕ := S₁.lcmOrders
    have hd_pos : 0 < d := lcmOrders_pos S₁
    let _ : Fintype Q := Fintype.ofFinite Q
    set N : ℕ := Fintype.card Q
    have hN_pos : 0 < N := Fintype.card_pos
    obtain ⟨k, hcop_lam⟩ := exists_coprime_lift_mod lift.u d N hd_pos hN_pos lift.hu_coprime
    set lam : ℕ := lift.u + d * k
    let δ : Fin S₁.cones.length → ℤ := fun i =>
      lift.shifts i - (k : ℤ) * ((d / (S₁.cones.get i).p : ℕ) : ℤ) * ((S₁.cones.get i).q : ℤ)
    have hδ_cone : ∀ i : Fin S₁.cones.length,
        ((S₂'.cones.get (i.cast lift.hlen.symm)).q : ℤ) - (lam : ℤ) * ((S₁.cones.get i).q : ℤ) =
          ((S₁.cones.get i).p : ℤ) * δ i := by
      intro i
      have hsc := lift.hshift_cone i
      have hdvd : (S₁.cones.get i).p ∣ d := dvd_lcmOrders_of_mem (List.get_mem _ _)
      have hmul : ((S₁.cones.get i).p : ℤ) * ((d / (S₁.cones.get i).p : ℕ) : ℤ) = (d : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hlamZ : (lam : ℤ) = (lift.u : ℤ) + (d : ℤ) * (k : ℤ) := by push_cast [lam]; ring
      dsimp only [S₂', δ]
      rw [hlamZ]
      linear_combination hsc + (k : ℤ) * ((S₁.cones.get i).q : ℤ) * hmul
    have hδ_sum : (∑ i : Fin S₁.cones.length, δ i) = (lam : ℤ) * S₁.b - S₂'.b := by
      have hclear : (d : ℤ) * S₁.b + ∑ i : Fin S₁.cones.length,
          ((d / (S₁.cones.get i).p : ℕ) : ℤ) * ((S₁.cones.get i).q : ℤ) = 0 := by
        apply Int.cast_injective (α := ℚ)
        have h1 := cleared_euler_eq_int S₁
        dsimp only at h1
        rw [lift.he0, neg_zero, mul_zero] at h1
        simpa [d] using h1.symm
      have hsum_δ : (∑ i : Fin S₁.cones.length, δ i) =
          (∑ i : Fin S₁.cones.length, lift.shifts i) -
            (k : ℤ) * ∑ i : Fin S₁.cones.length,
              ((d / (S₁.cones.get i).p : ℕ) : ℤ) * ((S₁.cones.get i).q : ℤ) := by
        simp only [δ, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum_δ, lift.hshift_sum]
      have hlamZ : (lam : ℤ) = (lift.u : ℤ) + (d : ℤ) * (k : ℤ) := by push_cast [lam]; ring
      dsimp only [S₂']
      rw [hlamZ]
      linear_combination -(k : ℤ) * hclear
    -- Build `ψ : SeifertGroup S₁ →* Q` via `h ↦ (φ h')^lam`, `a_i ↦ (φ a'_i) * (φ h')^(δ i)`.
    let hQ : Q := φ (SeifertGroup.h S₂')
    let ψ : SeifertGroup S₁ →* Q :=
      SeifertGroup.lift (S := S₁)
        (hQ ^ (lam : ℤ))
        (fun i => φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm)) * hQ ^ δ i)
        (fun j => φ (SeifertGroup.surfU S₂' j))
        (fun j => φ (SeifertGroup.surfV S₂' j))
        (fun j => φ (SeifertGroup.crosscap S₂' j))
        (fun i => by
          have hc : φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm)) * hQ =
              hQ * φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm)) := by
            simpa [hQ, map_mul] using congrArg φ (SeifertGroup.coneComm S₂' (i.cast lift.hlen.symm))
          have h1 := zpow_comm_of_comm hc (lam : ℤ)
          calc φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm)) * hQ ^ δ i * hQ ^ (lam : ℤ)
              = φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm)) * hQ ^ (lam : ℤ) * hQ ^ δ i := by
                rw [mul_assoc, ← zpow_add, add_comm, zpow_add, ← mul_assoc]
            _ = hQ ^ (lam : ℤ) * (φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm)) * hQ ^ δ i) := by
                rw [h1, mul_assoc])
        (fun i => by
          have hc : Commute (φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm))) (hQ ^ δ i) :=
            zpow_comm_of_comm (by simpa [hQ, map_mul] using congrArg φ (SeifertGroup.coneComm S₂' (i.cast lift.hlen.symm))) (δ i)
          rw [hc.mul_pow]
          have hpow' : (φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm))) ^ (S₁.cones.get i).p =
              hQ ^ (-((S₂'.cones.get (i.cast lift.hlen.symm)).q : ℤ)) := by
            have ho : (S₂'.cones.get (i.cast lift.hlen.symm)).p = (S₁.cones.get i).p := lift.horders i
            rw [← ho, ← map_pow, SeifertGroup.conePow S₂' (i.cast lift.hlen.symm), map_zpow]
          rw [hpow', ← zpow_natCast (hQ ^ δ i), ← zpow_mul, ← zpow_add, ← zpow_mul]
          congr 1
          have hsc := hδ_cone i
          linarith)
        (fun j => by
          have hc : φ (SeifertGroup.surfU S₂' j) * hQ = hQ * φ (SeifertGroup.surfU S₂' j) := by
            simpa [hQ, map_mul] using congrArg φ (SeifertGroup.surfUComm S₂' j)
          exact zpow_comm_of_comm hc (lam : ℤ))
        (fun j => by
          have hc : φ (SeifertGroup.surfV S₂' j) * hQ = hQ * φ (SeifertGroup.surfV S₂' j) := by
            simpa [hQ, map_mul] using congrArg φ (SeifertGroup.surfVComm S₂' j)
          exact zpow_comm_of_comm hc (lam : ℤ))
        (fun j => by
          have hc : φ (SeifertGroup.crosscap S₂' j) * hQ * (φ (SeifertGroup.crosscap S₂' j))⁻¹ = hQ⁻¹ := by
            simpa [hQ, map_mul, map_inv] using congrArg φ (SeifertGroup.crosscapInv S₂' j)
          calc φ (SeifertGroup.crosscap S₂' j) * hQ ^ (lam : ℤ) * (φ (SeifertGroup.crosscap S₂' j))⁻¹
              = (φ (SeifertGroup.crosscap S₂' j) * hQ * (φ (SeifertGroup.crosscap S₂' j))⁻¹) ^ (lam : ℤ) := by
                simp
            _ = (hQ⁻¹) ^ (lam : ℤ) := by rw [hc]
            _ = (hQ ^ (lam : ℤ))⁻¹ := inv_zpow hQ _)
        (by
          have hprod := list_prod_mul_zpow_comm
            (fun i : Fin S₁.cones.length => φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm)))
            hQ δ (fun i => by simpa [hQ, map_mul] using congrArg φ (SeifertGroup.coneComm S₂' (i.cast lift.hlen.symm)))
          rw [hprod, hδ_sum]
          have hofFn : (List.ofFn fun i : Fin S₁.cones.length =>
              φ (SeifertGroup.a S₂' (i.cast lift.hlen.symm))) =
              List.ofFn (fun i => φ (SeifertGroup.a S₂' i)) := by
            refine List.ext_getElem (by simp only [List.length_ofFn]; exact lift.hlen.symm) fun t _ _ => by simp
          rw [hofFn]
          have hWcomm := surfWord_comm_h hQ
            (fun j => φ (SeifertGroup.surfU S₂' j))
            (fun j => φ (SeifertGroup.surfV S₂' j))
            (fun j => φ (SeifertGroup.crosscap S₂' j))
            (fun j => by simpa [hQ, map_mul] using congrArg φ (SeifertGroup.surfUComm S₂' j))
            (fun j => by simpa [hQ, map_mul] using congrArg φ (SeifertGroup.surfVComm S₂' j))
            (fun j => by simpa [hQ, map_mul, map_inv] using congrArg φ (SeifertGroup.crosscapInv S₂' j))
          have hWcomm_pow := zpow_comm_of_comm hWcomm ((lam : ℤ) * S₁.b - S₂'.b)
          rw [mul_assoc, ← hWcomm_pow, ← mul_assoc]
          have hsr : (List.ofFn fun i => φ (SeifertGroup.a S₂' i)).prod *
              ((List.ofFn fun j => φ (SeifertGroup.surfU S₂' j) * φ (SeifertGroup.surfV S₂' j) *
                (φ (SeifertGroup.surfU S₂' j))⁻¹ * (φ (SeifertGroup.surfV S₂' j))⁻¹).prod *
               (List.ofFn fun j => (φ (SeifertGroup.crosscap S₂' j)) ^ 2).prod) = hQ ^ S₂'.b := by
            have := congrArg φ (SeifertGroup.surfRel S₂')
            simpa [hQ, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, map_pow,
              map_zpow] using this
          rw [hsr, ← zpow_add, ← zpow_mul]
          congr 1; ring)
    refine ⟨ψ, ?_⟩
    -- First show `hQ ∈ ψ.range` using Bézout on `Nat.Coprime lam N` and `hQ ^ N = 1`.
    have hhQ_mem : hQ ∈ ψ.range := by
      have hcard : hQ ^ (N : ℤ) = 1 := by
        rw [zpow_natCast]; exact pow_card_eq_one
      have hbez : (Nat.gcdA lam N : ℤ) * (lam : ℤ) + (Nat.gcdB lam N : ℤ) * (N : ℤ) = 1 := by
        have hg := Nat.gcd_eq_gcd_ab lam N
        rw [hcop_lam.gcd_eq_one] at hg
        push_cast at hg ⊢
        linarith
      have hpsi_h : ψ (SeifertGroup.h S₁) = hQ ^ (lam : ℤ) :=
        PresentedGroup.toGroup.of _
      refine ⟨(SeifertGroup.h S₁) ^ (Nat.gcdA lam N), ?_⟩
      rw [map_zpow, hpsi_h, ← zpow_mul]
      calc hQ ^ ((lam : ℤ) * Nat.gcdA lam N)
          = hQ ^ ((lam : ℤ) * Nat.gcdA lam N) * (hQ ^ (N : ℤ)) ^ (Nat.gcdB lam N) := by
            rw [hcard, one_zpow, mul_one]
        _ = hQ ^ ((Nat.gcdA lam N : ℤ) * (lam : ℤ) + (Nat.gcdB lam N : ℤ) * (N : ℤ)) := by
            rw [← zpow_mul, ← zpow_add]; congr 1; ring
        _ = hQ := by rw [hbez, zpow_one]
    have hcomap_top : ψ.range.comap φ = ⊤ := by
      rw [eq_top_iff, ← PresentedGroup.closure_range_of { r | SeifertRel S₂' r }, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      change φ (PresentedGroup.of x) ∈ ψ.range
      cases x with
      | h => exact hhQ_mem
      | a i =>
        have hpsi_a : ψ (SeifertGroup.a S₁ (i.cast lift.hlen)) =
            φ (SeifertGroup.a S₂' i) * hQ ^ δ (i.cast lift.hlen) := by
          have h1 : ψ (SeifertGroup.a S₁ (i.cast lift.hlen)) =
              φ (SeifertGroup.a S₂' ((i.cast lift.hlen).cast lift.hlen.symm)) * hQ ^ δ (i.cast lift.hlen) :=
            PresentedGroup.toGroup.of _
          have hcast : (i.cast lift.hlen).cast lift.hlen.symm = i := Fin.ext rfl
          rwa [hcast] at h1
        have hmem1 : φ (SeifertGroup.a S₂' i) * hQ ^ δ (i.cast lift.hlen) ∈ ψ.range :=
          ⟨SeifertGroup.a S₁ (i.cast lift.hlen), hpsi_a⟩
        have hmem2 : (hQ ^ δ (i.cast lift.hlen))⁻¹ ∈ ψ.range :=
          Subgroup.inv_mem _ (Subgroup.zpow_mem _ hhQ_mem _)
        have heq : φ (SeifertGroup.a S₂' i) =
            (φ (SeifertGroup.a S₂' i) * hQ ^ δ (i.cast lift.hlen)) * (hQ ^ δ (i.cast lift.hlen))⁻¹ := by
          group
        change φ (SeifertGroup.a S₂' i) ∈ ψ.range
        rw [heq]
        exact Subgroup.mul_mem _ hmem1 hmem2
      | surfU j => exact ⟨SeifertGroup.surfU S₁ j, PresentedGroup.toGroup.of _⟩
      | surfV j => exact ⟨SeifertGroup.surfV S₁ j, PresentedGroup.toGroup.of _⟩
      | crosscap j => exact ⟨SeifertGroup.crosscap S₁ j, PresentedGroup.toGroup.of _⟩
    intro q
    rcases hφ_surj q with ⟨g, rfl⟩
    have hg : g ∈ ψ.range.comap φ := by rw [hcomap_top]; trivial
    exact hg
  -- Symmetry of `CommonUnitRelated`: find inverse `u⁻¹ mod d`.
  have hcur_symm : S'.CommonUnitRelated S := by
    rcases hcur with ⟨hbase, he0, he'0, u, hu, hperm⟩
    have hlcm : S'.lcmOrders = S.lcmOrders := by
      have hord : List.Perm (S'.cones.map (·.p)) (S.cones.map (·.p)) := by
        have := hperm.map Prod.fst
        simpa [SeifertSymbol.conePairs, List.map_map, Function.comp_def] using this
      have hfold : ∀ (L : List ConeData),
          L.foldr (fun c acc => Nat.lcm c.p acc) 1 = (L.map (·.p)).foldr Nat.lcm 1 := by
        intro L; induction L with | nil => rfl | cons a t ih => simp [ih]
      have hperm_fold : ∀ {A B : List ℕ}, List.Perm A B → A.foldr Nat.lcm 1 = B.foldr Nat.lcm 1 := by
        intro A B hp
        induction hp with
        | nil => rfl
        | cons x _ ih => simp [ih]
        | swap x y l => simp only [List.foldr_cons]; rw [← Nat.lcm_assoc, Nat.lcm_comm y x, Nat.lcm_assoc]
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      unfold SeifertSymbol.lcmOrders
      rw [hfold S'.cones, hfold S.cones]
      exact hperm_fold hord
    set d := S.lcmOrders
    have hd_pos : 0 < d := lcmOrders_pos S
    have : NeZero d := ⟨by omega⟩
    let v : ℕ := (ZMod.unitOfCoprime u hu)⁻¹.val.val
    have hv_cop : Nat.Coprime v d := by
      have h1 : (v : ZMod d) = (ZMod.unitOfCoprime u hu)⁻¹.val := by
        simp [v]
      have hunit : IsUnit (v : ZMod d) := by rw [h1]; exact ((ZMod.unitOfCoprime u hu)⁻¹).isUnit
      exact (ZMod.isUnit_iff_coprime v d).mp hunit
    have hvu : (v * u) % d = 1 % d := by
      have hmul : ((v * u : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
        rw [Nat.cast_mul, Nat.cast_one]
        change ((ZMod.unitOfCoprime u hu)⁻¹.val.val : ZMod d) * (u : ZMod d) = 1
        rw [ZMod.natCast_zmod_val]
        exact Units.inv_mul (ZMod.unitOfCoprime u hu)
      have hv := congrArg ZMod.val hmul
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      exact hv
    refine ⟨hbase.symm, he'0, he0, v, hlcm ▸ hv_cop, ?_⟩
    have hmap := hperm.symm.map (fun pq : ℕ × ℕ => (pq.1, (v * pq.2) % pq.1))
    have hsimp : (S.cones.map (fun c => (c.p, (u * c.q) % c.p))).map
        (fun pq : ℕ × ℕ => (pq.1, (v * pq.2) % pq.1)) = S.conePairs := by
      simp only [SeifertSymbol.conePairs, List.map_map, Function.comp_def]
      refine List.map_congr_left fun c hc => ?_
      congr 1
      have hdvd : c.p ∣ d := dvd_lcmOrders_of_mem hc
      have : NeZero c.p := ⟨by have := c.hp; omega⟩
      have hz : ((v * ((u * c.q) % c.p) : ℕ) : ZMod c.p) = (c.q : ZMod c.p) := by
        rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul]
        have hvu_p : ((v * u : ℕ) : ZMod c.p) = 1 := by
          have hmod_d : v * u ≡ 1 [MOD d] := hvu
          have hmod_p : v * u ≡ 1 [MOD c.p] := hmod_d.of_dvd hdvd
          simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_p
        rw [hvu_p, one_mul]
      have hv2 := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt c.hq_lt] at hv2
      exact hv2
    rw [hsimp] at hmap
    simpa [SeifertSymbol.conePairs, List.map_map, Function.comp_def] using hmap
  intro Q _ _
  exact ⟨hone_dir S S' hcur Q, hone_dir S' S hcur_symm Q⟩

/-! ### 4. Concrete Boundary Seifert Group `BoundarySeifertGroup` & Nielsen Equivalence → `MulEquiv` -/

private lemma boundarySeifertGroup_iso_step {a ℓ : ℕ} (p : Fin a → ℕ) {ε₁ ε₂ : SignVector ℓ}
    (hstep : SignNielsenStep ε₁ ε₂) :
    Nonempty (BoundarySeifertGroup p ε₁ ≃* BoundarySeifertGroup p ε₂) := by
  let bh : ∀ (ε : SignVector ℓ), BoundarySeifertGroup p ε := fun ε =>
    PresentedGroup.of (rels := { r | BoundarySeifertRel p ε r }) BoundarySeifertGen.h
  let bz : ∀ (ε : SignVector ℓ), Fin a → BoundarySeifertGroup p ε := fun ε t =>
    PresentedGroup.of (rels := { r | BoundarySeifertRel p ε r }) (BoundarySeifertGen.z t)
  let bx : ∀ (ε : SignVector ℓ), Fin ℓ → BoundarySeifertGroup p ε := fun ε k =>
    PresentedGroup.of (rels := { r | BoundarySeifertRel p ε r }) (BoundarySeifertGen.x k)
  have hrel_cone : ∀ (ε : SignVector ℓ) (i : Fin a), (bz ε i) ^ (p i) = bh ε := by
    intro ε i
    have h1 := PresentedGroup.one_of_mem (rels := { r | BoundarySeifertRel p ε r })
      (BoundarySeifertRel.coneRoot (p := p) (ε := ε) i)
    simp only [map_mul, map_pow, map_inv] at h1
    exact mul_inv_eq_one.mp h1
  have hrel_sign : ∀ (ε : SignVector ℓ) (j : Fin ℓ),
      bx ε j * bh ε * (bx ε j)⁻¹ = (bh ε) ^ (if ε j then (1 : ℤ) else -1) := by
    intro ε j
    have h1 := PresentedGroup.one_of_mem (rels := { r | BoundarySeifertRel p ε r })
      (BoundarySeifertRel.freeSign (p := p) (ε := ε) j)
    simp only [map_mul, map_inv, map_zpow] at h1
    cases hb : ε j <;> simp only [hb, ↓reduceIte, zpow_one, zpow_neg_one] at h1 ⊢
    · exact mul_eq_one_iff_eq_inv.mp h1
    · exact mul_inv_eq_one.mp h1
  cases hstep with
  | swap i j =>
    let mkSwap : ∀ (εA εB : SignVector ℓ), (∀ k, εA k = εB (Equiv.swap i j k)) →
        BoundarySeifertGroup p εA →* BoundarySeifertGroup p εB := fun εA εB heq =>
      PresentedGroup.toGroup (f := fun
        | .h => bh εB
        | .z t => bz εB t
        | .x k => bx εB (Equiv.swap i j k)) <| by
        intro r hr
        cases hr with
        | coneRoot t =>
          simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
          rw [hrel_cone εB t, mul_inv_cancel]
        | freeSign k =>
          simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
          rw [hrel_sign εB (Equiv.swap i j k), ← heq k, ← zpow_add]
          cases εA k <;> simp
    have hswap_inv : ∀ k : Fin ℓ, Equiv.swap i j (Equiv.swap i j k) = k := fun k => by
      by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [Equiv.swap_apply_def, h1, h2]
    let fwd := mkSwap ε₁ (fun k => ε₁ (Equiv.swap i j k)) (fun k => by rw [hswap_inv])
    let bwd := mkSwap (fun k => ε₁ (Equiv.swap i j k)) ε₁ (fun _ => rfl)
    refine ⟨mulEquivOfInv fwd bwd ?_ ?_⟩
    · apply PresentedGroup.ext; intro g
      cases g with
      | h => simp [fwd, bwd, mkSwap, bh]
      | z t => simp [fwd, bwd, mkSwap, bz]
      | x k =>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, mkSwap,
          PresentedGroup.toGroup.of, bx, hswap_inv]
    · apply PresentedGroup.ext; intro g
      cases g with
      | h => simp [fwd, bwd, mkSwap, bh]
      | z t => simp [fwd, bwd, mkSwap, bz]
      | x k =>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, mkSwap,
          PresentedGroup.toGroup.of, bx, hswap_inv]
  | mul i j hij =>
    set ε' : SignVector ℓ := fun k => if k = j then (ε₁ i == ε₁ j) else ε₁ k
    let fwd : BoundarySeifertGroup p ε₁ →* BoundarySeifertGroup p ε' :=
      PresentedGroup.toGroup (f := fun
        | .h => bh ε'
        | .z t => bz ε' t
        | .x k => if k = j then (bx ε' i)⁻¹ * bx ε' j else bx ε' k) <| by
        intro r hr
        cases hr with
        | coneRoot t =>
          simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
          rw [hrel_cone ε' t, mul_inv_cancel]
        | freeSign k =>
          simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
          by_cases hkj : k = j
          · subst hkj
            simp only [↓reduceIte]
            have hxi := hrel_sign ε' i
            have hxj := hrel_sign ε' k
            have hεi : ε' i = ε₁ i := by simp [ε', hij]
            have hεj : ε' k = (ε₁ i == ε₁ k) := by simp [ε']
            rw [hεi] at hxi; rw [hεj] at hxj
            have hxi_inv : (bx ε' i)⁻¹ * bh ε' * bx ε' i =
                (bh ε') ^ (if ε₁ i then (1 : ℤ) else -1) := by
              cases h1 : ε₁ i <;> simp only [h1, Bool.false_eq_true, ↓reduceIte, zpow_one, zpow_neg_one] at hxi ⊢
              · calc (bx ε' i)⁻¹ * bh ε' * bx ε' i
                    = (bx ε' i)⁻¹ * ((bx ε' i * bh ε' * (bx ε' i)⁻¹)⁻¹) * bx ε' i := by
                      rw [hxi, inv_inv]
                  _ = (bh ε')⁻¹ := by group
              · calc (bx ε' i)⁻¹ * bh ε' * bx ε' i
                    = (bx ε' i)⁻¹ * (bx ε' i * bh ε' * (bx ε' i)⁻¹) * bx ε' i := by rw [hxi]
                  _ = bh ε' := by group
            calc ((bx ε' i)⁻¹ * bx ε' k) * bh ε' * ((bx ε' i)⁻¹ * bx ε' k)⁻¹ *
                  (bh ε') ^ (if ε₁ k then (-1 : ℤ) else 1)
                = (bx ε' i)⁻¹ * (bx ε' k * bh ε' * (bx ε' k)⁻¹) * bx ε' i *
                    (bh ε') ^ (if ε₁ k then (-1 : ℤ) else 1) := by group
              _ = ((bx ε' i)⁻¹ * bh ε' * bx ε' i) ^ (if (ε₁ i == ε₁ k) then (1 : ℤ) else -1) *
                    (bh ε') ^ (if ε₁ k then (-1 : ℤ) else 1) := by
                  rw [hxj]; cases ε₁ i <;> cases ε₁ k <;> simp [mul_assoc]
              _ = (bh ε') ^ ((if ε₁ i then (1 : ℤ) else -1) *
                    (if (ε₁ i == ε₁ k) then (1 : ℤ) else -1) +
                    (if ε₁ k then (-1 : ℤ) else 1)) := by
                  rw [hxi_inv, ← zpow_mul, ← zpow_add]
              _ = 1 := by
                  cases ε₁ i <;> cases ε₁ k <;> simp
          · simp only [hkj, ↓reduceIte]
            have hxk := hrel_sign ε' k
            have hεk : ε' k = ε₁ k := by simp [ε', hkj]
            rw [hεk] at hxk
            rw [hxk, ← zpow_add]
            cases ε₁ k <;> simp
    let bwd : BoundarySeifertGroup p ε' →* BoundarySeifertGroup p ε₁ :=
      PresentedGroup.toGroup (f := fun
        | .h => bh ε₁
        | .z t => bz ε₁ t
        | .x k => if k = j then bx ε₁ i * bx ε₁ j else bx ε₁ k) <| by
        intro r hr
        cases hr with
        | coneRoot t =>
          simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
          rw [hrel_cone ε₁ t, mul_inv_cancel]
        | freeSign k =>
          simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
          by_cases hkj : k = j
          · subst hkj
            simp only [↓reduceIte, ε']
            have hxi := hrel_sign ε₁ i
            have hxj := hrel_sign ε₁ k
            calc (bx ε₁ i * bx ε₁ k) * bh ε₁ * (bx ε₁ i * bx ε₁ k)⁻¹ *
                  (bh ε₁) ^ (if (ε₁ i == ε₁ k) then (-1 : ℤ) else 1)
                = bx ε₁ i * (bx ε₁ k * bh ε₁ * (bx ε₁ k)⁻¹) * (bx ε₁ i)⁻¹ *
                    (bh ε₁) ^ (if (ε₁ i == ε₁ k) then (-1 : ℤ) else 1) := by group
              _ = (bx ε₁ i * bh ε₁ * (bx ε₁ i)⁻¹) ^ (if ε₁ k then (1 : ℤ) else -1) *
                    (bh ε₁) ^ (if (ε₁ i == ε₁ k) then (-1 : ℤ) else 1) := by
                  rw [hxj]; cases ε₁ i <;> cases ε₁ k <;> simp [mul_assoc]
              _ = (bh ε₁) ^ ((if ε₁ i then (1 : ℤ) else -1) *
                    (if ε₁ k then (1 : ℤ) else -1) +
                    (if (ε₁ i == ε₁ k) then (-1 : ℤ) else 1)) := by
                  rw [hxi, ← zpow_mul, ← zpow_add]
              _ = 1 := by
                  cases ε₁ i <;> cases ε₁ k <;> simp
          · simp only [hkj, ↓reduceIte]
            have hxk := hrel_sign ε₁ k
            have hεk : ε' k = ε₁ k := by simp [ε', hkj]
            rw [hεk, hxk, ← zpow_add]
            cases ε₁ k <;> simp
    refine ⟨mulEquivOfInv fwd bwd ?_ ?_⟩
    · apply PresentedGroup.ext; intro g
      cases g with
      | h => simp [fwd, bwd, bh]
      | z t => simp [fwd, bwd, bz]
      | x k =>
        by_cases hkj : k = j
        · subst hkj; simp [fwd, bwd, bx, hij]
        · simp [fwd, bwd, bx, hkj]
    · apply PresentedGroup.ext; intro g
      cases g with
      | h => simp [fwd, bwd, bh]
      | z t => simp [fwd, bwd, bz]
      | x k =>
        by_cases hkj : k = j
        · subst hkj; simp [fwd, bwd, bx, hij]
        · simp [fwd, bwd, bx, hkj]

/-- **Unconditional Section 5 Boundary Presentation Isomorphism Theorem:**
Any two Nielsen-equivalent sign vectors yield isomorphic concrete boundary Seifert groups
`BoundarySeifertGroup p ε₁ ≃* BoundarySeifertGroup p ε₂`. -/
theorem boundarySeifertGroup_iso_of_signNielsenEquiv {a ℓ : ℕ} (p : Fin a → ℕ)
    {ε₁ ε₂ : SignVector ℓ} (h : SignNielsenEquiv ε₁ ε₂) :
    Nonempty (BoundarySeifertGroup p ε₁ ≃* BoundarySeifertGroup p ε₂) := by
  induction h with
  | refl => exact ⟨MulEquiv.refl _⟩
  | tail _ hstep ih =>
    rcases ih with ⟨e₁⟩
    rcases boundarySeifertGroup_iso_step p hstep with ⟨e₂⟩
    exact ⟨e₁.trans e₂⟩

end BridsonSeifertProfinite.Proofs
