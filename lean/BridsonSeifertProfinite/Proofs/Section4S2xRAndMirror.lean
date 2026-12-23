-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper4_Theorem51Boundary
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import BridsonSeifertProfinite.Proofs.Section4Presentations
public import BridsonSeifertProfinite.Proofs.Section5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical

/-! ### Section 4 (`S² × ℝ` Presentations & Rigidity + Concrete Reflection Exclusion)

Proves Parts 1 & 2 of `Section4FinalBridge` (100% unconditional, zero outside inputs):
1. **`S² × ℝ` concrete presentations & classification (Subsection 4.2, S² × ℝ):** Every `S : SeifertSymbol`
   with `S.isSphericalBase ∧ S.eulerNumber = 0` is `DiscreteEquiv` to `(0, S²; ∅)`,
   `(-1, S²; (p, q), (p, p - q))`, or `(0, ℝP²; ∅)`, whose concrete `SeifertGroup S` is
   isomorphic to `Multiplicative ℤ` or satisfies `IsInfiniteDihedral`; hence every such
   `SeifertGroup S` is profinitely rigid among finitely generated residually finite groups.
2. **Concrete reflection exclusion (Subsection 4.2, Realizing the extension):** No orientation-reversing involution exists
   in the base quotient of a torsion-free extension with sign action on the fibre kernel
   (discharging the reflection-free hypothesis of `NECRecognitionInput`). -/

/-! ### Part 1: `S² × ℝ` Concrete Presentations & Profinite Rigidity (Subsection 4.2, S² × ℝ) -/

/-- Canonical `S² × ℝ` symbol `(0, S²; ∅)`. -/
def seifertS2Zero : SeifertSymbol where
  b := 0
  base := .orientable 0
  cones := []

/-- Canonical `S² × ℝ` symbol `(-1, S²; (p, q), (p, p - q))` for a normalized cone `c = (p, q)`. -/
def seifertS2Pair (c : ConeData) : SeifertSymbol where
  b := -1
  base := .orientable 0
  cones := [c, c.negate]

/-- Canonical `S² × ℝ` symbol `(0, ℝP²; ∅)`. -/
def seifertRP2Zero : SeifertSymbol where
  b := 0
  base := .nonorientable 1 (Nat.le_refl 1)
  cones := []

/-- Concrete presentation computation: `SeifertGroup (0, S²; ∅) ≃* Multiplicative ℤ`. -/
theorem seifertGroup_s2_zero_iso_int :
    Nonempty (SeifertGroup seifertS2Zero ≃* Multiplicative ℤ) := by
  let φ : SeifertGroup seifertS2Zero →* Multiplicative ℤ :=
    SeifertGroup.lift (S := seifertS2Zero)
      (Multiplicative.ofAdd (1 : ℤ)) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (by simp [seifertS2Zero, BaseSurface.orientGenus, BaseSurface.crosscapCount])
  let ψ : Multiplicative ℤ →* SeifertGroup seifertS2Zero :=
    { toFun := fun x => (PresentedGroup.of (.h : SeifertGen seifertS2Zero)) ^ x.toAdd
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }
  have hφψ : ∀ x : Multiplicative ℤ, φ (ψ x) = x := by
    intro x
    change φ ((PresentedGroup.of (.h : SeifertGen seifertS2Zero)) ^ x.toAdd) = x
    rw [map_zpow]
    have hh : φ (PresentedGroup.of (.h : SeifertGen seifertS2Zero)) =
        Multiplicative.ofAdd (1 : ℤ) := PresentedGroup.toGroup.of _
    rw [hh, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd]
  have hψφ : ∀ y : SeifertGroup seifertS2Zero, ψ (φ y) = y := by
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      refine PresentedGroup.ext fun g => ?_
      cases g with
      | h =>
        change ψ (φ (PresentedGroup.of .h)) = PresentedGroup.of .h
        have hh : φ (PresentedGroup.of (.h : SeifertGen seifertS2Zero)) =
            Multiplicative.ofAdd (1 : ℤ) := PresentedGroup.toGroup.of _
        rw [hh]
        change (PresentedGroup.of (.h : SeifertGen seifertS2Zero)) ^ (1 : ℤ) = _
        exact zpow_one _
      | a i => exact Fin.elim0 i
      | surfU j => exact Fin.elim0 j
      | surfV j => exact Fin.elim0 j
      | crosscap j => exact Fin.elim0 j
    intro y
    exact congrArg (fun f : SeifertGroup seifertS2Zero →* _ => f y) hcomp
  exact ⟨MulEquiv.mk ⟨φ, ψ, hψφ, hφψ⟩ φ.map_mul'⟩

/-- Concrete presentation computation:
`SeifertGroup (-1, S²; (p, q), (p, p - q)) ≃* Multiplicative ℤ`. -/
theorem seifertGroup_s2_pair_iso_int (c : ConeData) :
    Nonempty (SeifertGroup (seifertS2Pair c) ≃* Multiplicative ℤ) := by
  let S := seifertS2Pair c
  let p : ℤ := c.p
  let q : ℤ := c.q
  have hpq_sub : ((c.negate.q : ℕ) : ℤ) = p - q := by
    change ((c.p - c.q : ℕ) : ℤ) = (c.p : ℤ) - (c.q : ℤ)
    exact Nat.cast_sub c.hq_lt.le
  let φ : SeifertGroup S →* Multiplicative ℤ :=
    SeifertGroup.lift (S := S)
      (Multiplicative.ofAdd p)
      (fun i => if i.1 = 0 then Multiplicative.ofAdd (-q) else Multiplicative.ofAdd (q - p))
      Fin.elim0 Fin.elim0 Fin.elim0
      (fun _ => mul_comm _ _)
      (fun i => by
        fin_cases i
        · change (Multiplicative.ofAdd (-q)) ^ c.p = (Multiplicative.ofAdd p) ^ (-q)
          apply Multiplicative.toAdd.injective
          simp only [toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul, zsmul_eq_mul, Int.cast_id,
            p, q]
          ring
        · change (Multiplicative.ofAdd (q - p)) ^ c.negate.p =
              (Multiplicative.ofAdd p) ^ (-((c.negate.q : ℕ) : ℤ))
          apply Multiplicative.toAdd.injective
          simp only [toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul, zsmul_eq_mul, Int.cast_id,
            hpq_sub]
          change (c.p : ℤ) * (q - p) = -(p - q) * p
          ring)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (by
        have hlist : (List.ofFn fun i : Fin S.cones.length =>
            if i.1 = 0 then Multiplicative.ofAdd (-q) else Multiplicative.ofAdd (q - p)).prod =
            Multiplicative.ofAdd (-q) * Multiplicative.ofAdd (q - p) := by
          change (List.ofFn fun i : Fin 2 =>
            if i.1 = 0 then Multiplicative.ofAdd (-q) else Multiplicative.ofAdd (q - p)).prod = _
          simp [List.ofFn_succ]
        have hu : (List.ofFn fun j : Fin S.base.orientGenus =>
            Fin.elim0 j * Fin.elim0 j * (Fin.elim0 j)⁻¹ * (Fin.elim0 j)⁻¹).prod =
            (1 : Multiplicative ℤ) := rfl
        have hc : (List.ofFn fun j : Fin S.base.crosscapCount => (Fin.elim0 j) ^ 2).prod =
            (1 : Multiplicative ℤ) := rfl
        rw [hlist, hu, hc, mul_one, mul_one]
        change Multiplicative.ofAdd (-q) * Multiplicative.ofAdd (q - p) =
            (Multiplicative.ofAdd p) ^ (-1 : ℤ)
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
        ring)
  -- Bézout coefficients: `1 = p * u + q * v`
  have hbez : (1 : ℤ) = p * Nat.gcdA c.p c.q + q * Nat.gcdB c.p c.q := by
    have h := Nat.gcd_eq_gcd_ab c.p c.q
    rw [c.hcoprime.gcd_eq_one, Nat.cast_one] at h
    exact h
  let u : ℤ := Nat.gcdA c.p c.q
  let v : ℤ := Nat.gcdB c.p c.q
  let i0 : Fin S.cones.length := ⟨0, by simp [S, seifertS2Pair]⟩
  let i1 : Fin S.cones.length := ⟨1, by simp [S, seifertS2Pair]⟩
  let hG : SeifertGroup S := PresentedGroup.of .h
  let a0 : SeifertGroup S := PresentedGroup.of (.a i0)
  let a1 : SeifertGroup S := PresentedGroup.of (.a i1)
  have hcomm0 : Commute a0 hG := by
    have hr : a0 * hG * a0⁻¹ * hG⁻¹ = 1 := by
      have h0 := PresentedGroup.one_of_mem (rels := { r | SeifertRel S r }) (SeifertRel.coneComm i0)
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h0
      exact h0
    show a0 * hG = hG * a0
    have h1 : a0 * hG * a0⁻¹ = hG := eq_of_mul_inv_eq_one hr
    calc a0 * hG = (a0 * hG * a0⁻¹) * a0 := by group
      _ = hG * a0 := by rw [h1]
  have hpow0 : a0 ^ c.p * hG ^ q = 1 := by
    have h0 := PresentedGroup.one_of_mem (rels := { r | SeifertRel S r }) (SeifertRel.conePow i0)
    rw [map_mul, map_pow, map_zpow] at h0
    exact h0
  have hpow0' : a0 ^ p = hG ^ (-q) := by
    rw [show a0 ^ p = a0 ^ c.p from zpow_natCast a0 c.p, zpow_neg]
    exact eq_inv_of_mul_eq_one_left hpow0
  have hsurf : a0 * a1 * hG = 1 := by
    have h0 := SeifertGroup.surfRel S
    have hlist : (List.ofFn (SeifertGroup.a S)).prod = a0 * a1 := by
      change (List.ofFn fun i : Fin 2 => SeifertGroup.a S i).prod = a0 * a1
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rfl
    have hu : (List.ofFn fun j : Fin S.base.orientGenus =>
        SeifertGroup.surfU S j * SeifertGroup.surfV S j *
          (SeifertGroup.surfU S j)⁻¹ * (SeifertGroup.surfV S j)⁻¹).prod = 1 := rfl
    have hc : (List.ofFn fun j : Fin S.base.crosscapCount =>
        (SeifertGroup.crosscap S j) ^ 2).prod = 1 := rfl
    rw [hlist, hu, hc, mul_one, mul_one] at h0
    change a0 * a1 = hG ^ (-1 : ℤ) at h0
    rw [zpow_neg_one] at h0
    rw [h0, inv_mul_cancel]
  let t : SeifertGroup S := a0 ^ (-v) * hG ^ u
  let ψ : Multiplicative ℤ →* SeifertGroup S :=
    { toFun := fun x => t ^ x.toAdd
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }
  have hφ_h : φ hG = Multiplicative.ofAdd p := PresentedGroup.toGroup.of _
  have hφ_a0 : φ a0 = Multiplicative.ofAdd (-q) := PresentedGroup.toGroup.of _
  have hφ_a1 : φ a1 = Multiplicative.ofAdd (q - p) := PresentedGroup.toGroup.of _
  have hφ_t : φ t = Multiplicative.ofAdd (1 : ℤ) := by
    simp only [t, map_mul, map_zpow, hφ_a0, hφ_h]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
    linarith [hbez]
  have hφψ : ∀ x : Multiplicative ℤ, φ (ψ x) = x := by
    intro x
    change φ (t ^ x.toAdd) = x
    rw [map_zpow, hφ_t, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd]
  have ht_pow : ∀ k : ℤ, t ^ k = a0 ^ (-v * k) * hG ^ (u * k) := by
    intro k
    have hc : Commute (a0 ^ (-v)) (hG ^ u) := (hcomm0.zpow_left (-v)).zpow_right u
    rw [hc.mul_zpow, ← zpow_mul, ← zpow_mul]
  have ht_p : t ^ p = hG := by
    rw [ht_pow p, show -v * p = p * (-v) by ring, zpow_mul, hpow0', ← zpow_mul, ← zpow_add]
    have hexp : -q * -v + u * p = 1 := by linarith [hbez]
    rw [hexp, zpow_one]
  have ht_nq : t ^ (-q) = a0 := by
    rw [ht_pow (-q)]
    have hexp : -v * -q = 1 + p * (-u) := by linarith [hbez]
    rw [hexp, zpow_add, zpow_one, zpow_mul, hpow0', ← zpow_mul, mul_assoc, ← zpow_add]
    have hzero : -q * -u + u * -q = 0 := by ring
    rw [hzero, zpow_zero, mul_one]
  have ht_qp : t ^ (q - p) = a1 := by
    have ht_q : t ^ q = a0⁻¹ := by
      calc t ^ q = (t ^ (-q))⁻¹ := by rw [zpow_neg, inv_inv]
        _ = a0⁻¹ := by rw [ht_nq]
    rw [sub_eq_add_neg, zpow_add, ht_q, zpow_neg, ht_p]
    have ha1_eq : a1 = a0⁻¹ * hG⁻¹ := by
      have h1 : a0 * a1 = hG⁻¹ := eq_inv_of_mul_eq_one_left hsurf
      calc a1 = a0⁻¹ * (a0 * a1) := by group
        _ = a0⁻¹ * hG⁻¹ := by rw [h1]
    exact ha1_eq.symm
  have hψφ : ∀ y : SeifertGroup S, ψ (φ y) = y := by
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      refine PresentedGroup.ext fun g => ?_
      cases g with
      | h =>
        change ψ (φ hG) = hG
        rw [hφ_h]
        exact ht_p
      | a i =>
        fin_cases i
        · change ψ (φ a0) = a0
          rw [hφ_a0]
          exact ht_nq
        · change ψ (φ a1) = a1
          rw [hφ_a1]
          exact ht_qp
      | surfU j => exact Fin.elim0 j
      | surfV j => exact Fin.elim0 j
      | crosscap j => exact Fin.elim0 j
    intro y
    exact congrArg (fun f : SeifertGroup S →* _ => f y) hcomp
  exact ⟨MulEquiv.mk ⟨φ, ψ, hψφ, hφψ⟩ φ.map_mul'⟩

/-- Lightweight private `ℤ ⋊ ℤˣ` target to prove injectivity of the normal form in
`SeifertGroup (0, ℝP²; ∅)`. -/
@[ext]
private structure IntSignDih where
  val : ℤ
  sign : ℤˣ

private instance : Group IntSignDih where
  mul a b := ⟨a.val + (a.sign : ℤ) * b.val, a.sign * b.sign⟩
  one := ⟨0, 1⟩
  inv a := ⟨-((a.sign : ℤ) * a.val), a.sign⁻¹⟩
  mul_assoc a b c := by
    apply IntSignDih.ext
    · change a.val + (a.sign : ℤ) * b.val + ((a.sign * b.sign : ℤˣ) : ℤ) * c.val =
        a.val + (a.sign : ℤ) * (b.val + (b.sign : ℤ) * c.val)
      rw [Units.val_mul]; ring
    · exact mul_assoc _ _ _
  one_mul a := by
    apply IntSignDih.ext
    · change 0 + (1 : ℤ) * a.val = a.val; ring
    · exact one_mul _
  mul_one a := by
    apply IntSignDih.ext
    · change a.val + (a.sign : ℤ) * 0 = a.val; ring
    · exact mul_one _
  inv_mul_cancel a := by
    apply IntSignDih.ext
    · change -((a.sign : ℤ) * a.val) + ((a.sign⁻¹ : ℤˣ) : ℤ) * a.val = 0
      have hs : (a.sign⁻¹ : ℤˣ) = a.sign := by
        rcases Int.units_eq_one_or a.sign with h | h <;> rw [h] <;> decide
      rw [hs]; ring
    · exact inv_mul_cancel _

/-- Concrete presentation computation: `SeifertGroup (0, ℝP²; ∅)` is infinite dihedral. -/
theorem seifertGroup_rp2_zero_isInfiniteDihedral :
    Nonempty (IsInfiniteDihedral (SeifertGroup seifertRP2Zero)) := by
  let S := seifertRP2Zero
  let j0 : Fin S.base.crosscapCount := ⟨0, Nat.zero_lt_one⟩
  let t : SeifertGroup S := PresentedGroup.of .h
  let s : SeifertGroup S := PresentedGroup.of (.crosscap j0)
  have hs_sq : s ^ 2 = 1 := by
    have h0 := SeifertGroup.surfRel S
    have ha : (List.ofFn (SeifertGroup.a S)).prod = 1 := rfl
    have hu : (List.ofFn fun j : Fin S.base.orientGenus =>
        SeifertGroup.surfU S j * SeifertGroup.surfV S j *
          (SeifertGroup.surfU S j)⁻¹ * (SeifertGroup.surfV S j)⁻¹).prod = 1 := rfl
    have hc : (List.ofFn fun j : Fin S.base.crosscapCount =>
        (SeifertGroup.crosscap S j) ^ 2).prod = s ^ 2 := by
      change (List.ofFn fun j : Fin 1 => (SeifertGroup.crosscap S j) ^ 2).prod = s ^ 2
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rfl
    rw [ha, hu, hc, one_mul, one_mul] at h0
    change s ^ 2 = t ^ (0 : ℤ) at h0
    simpa using h0
  have hs_inv : s⁻¹ = s := by
    calc s⁻¹ = s⁻¹ * (s * s) := by rw [← sq, hs_sq, mul_one]
      _ = s := by group
  have hconj : s * t * s⁻¹ = t⁻¹ := by
    have h0 := PresentedGroup.one_of_mem (rels := { r | SeifertRel S r }) (SeifertRel.crosscapInv j0)
    rw [map_mul, map_mul, map_mul, map_inv] at h0
    exact eq_inv_of_mul_eq_one_left h0
  have hs_zpow : ∀ n : ℤ, s * t ^ n = t ^ (-n) * s := by
    intro n
    have h1 : s * t ^ n * s⁻¹ = t ^ (-n) := by
      calc s * t ^ n * s⁻¹ = (s * t * s⁻¹) ^ n := by rw [conj_zpow]
        _ = (t⁻¹) ^ n := by rw [hconj]
        _ = t ^ (-n) := by rw [inv_zpow, zpow_neg]
    calc s * t ^ n = (s * t ^ n * s⁻¹) * s := by group
      _ = t ^ (-n) * s := by rw [h1]
  -- Injectivity via `SeifertGroup S →* IntSignDih`
  let φ : SeifertGroup S →* IntSignDih :=
    SeifertGroup.lift (S := S)
      (⟨1, 1⟩ : IntSignDih) Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => ⟨0, -1⟩)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun _ => by apply IntSignDih.ext <;> decide)
      (by
        have ha : (List.ofFn (fun i : Fin S.cones.length => (Fin.elim0 i : IntSignDih))).prod = 1 := rfl
        have hu : (List.ofFn fun j : Fin S.base.orientGenus =>
            (Fin.elim0 j : IntSignDih) * Fin.elim0 j * (Fin.elim0 j)⁻¹ * (Fin.elim0 j)⁻¹).prod = 1 := rfl
        have hc : (List.ofFn fun _ : Fin S.base.crosscapCount => (⟨0, -1⟩ : IntSignDih) ^ 2).prod =
            (⟨0, -1⟩ : IntSignDih) ^ 2 := by
          change (List.ofFn fun _ : Fin 1 => (⟨0, -1⟩ : IntSignDih) ^ 2).prod = _
          simp [List.ofFn_succ]
        rw [ha, hu, hc, one_mul, one_mul]
        change (⟨0, -1⟩ : IntSignDih) ^ 2 = (⟨1, 1⟩ : IntSignDih) ^ (0 : ℤ)
        rw [zpow_zero, sq]
        apply IntSignDih.ext <;> decide)
  have hφ_t : φ t = ⟨1, 1⟩ := PresentedGroup.toGroup.of _
  have hφ_s : φ s = ⟨0, -1⟩ := PresentedGroup.toGroup.of _
  have hφ_t_zpow : ∀ n : ℤ, φ (t ^ n) = ⟨n, 1⟩ := by
    intro n
    rw [map_zpow, hφ_t]
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [zpow_add, zpow_one, ih]
      apply IntSignDih.ext
      · change (k : ℤ) + (1 : ℤ) * 1 = (k : ℤ) + 1; ring
      · exact mul_one 1
    | pred k ih =>
      rw [zpow_sub, zpow_one, ih]
      apply IntSignDih.ext
      · change (-k : ℤ) + (1 : ℤ) * -((1 : ℤ) * 1) = (-k : ℤ) - 1; ring
      · exact mul_inv_cancel (1 : ℤˣ)
  have hinj : Function.Injective (fun p : ℤ × Bool => t ^ p.1 * if p.2 then s else 1) := by
    rintro ⟨n₁, b₁⟩ ⟨n₂, b₂⟩ h
    have hφ := congrArg φ h
    simp only [map_mul, hφ_t_zpow] at hφ
    have eval : ∀ (n : ℤ) (b : Bool),
        (⟨n, 1⟩ : IntSignDih) * φ (if b then s else 1) = ⟨n, if b then -1 else 1⟩ := by
      intro n b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, map_one, mul_one]
      · simp only [↓reduceIte, hφ_s]
        apply IntSignDih.ext
        · change n + (1 : ℤ) * 0 = n; ring
        · exact one_mul (-1)
    rw [eval, eval] at hφ
    have hn : n₁ = n₂ := congrArg IntSignDih.val hφ
    have hb : b₁ = b₂ := by
      have hsgn := congrArg IntSignDih.sign hφ
      cases b₁ <;> cases b₂ <;> simp_all
    exact Prod.ext hn hb
  -- Surjectivity: normal forms constitute a subgroup containing all generators
  let R : Subgroup (SeifertGroup S) :=
    { carrier := Set.range (fun p : ℤ × Bool => t ^ p.1 * if p.2 then s else 1)
      one_mem' := ⟨⟨0, false⟩, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨⟨m, b₁⟩, rfl⟩ ⟨⟨n, b₂⟩, rfl⟩
        cases b₁ <;> cases b₂
        · refine ⟨⟨m + n, false⟩, ?_⟩
          simp [zpow_add]
        · refine ⟨⟨m + n, true⟩, ?_⟩
          simp [zpow_add, mul_assoc]
        · refine ⟨⟨m - n, true⟩, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          exact (calc t ^ m * s * t ^ n = t ^ m * (s * t ^ n) := by group
            _ = t ^ m * (t ^ (-n) * s) := by rw [hs_zpow]
            _ = t ^ (m - n) * s := by rw [← mul_assoc, ← zpow_add, sub_eq_add_neg]).symm
        · refine ⟨⟨m - n, false⟩, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          exact (calc t ^ m * s * (t ^ n * s) = t ^ m * (s * t ^ n) * s := by group
            _ = t ^ m * (t ^ (-n) * s) * s := by rw [hs_zpow]
            _ = t ^ (m - n) * (s ^ 2) := by rw [sq, sub_eq_add_neg, zpow_add]; group
            _ = t ^ (m - n) := by rw [hs_sq, mul_one]).symm
      inv_mem' := by
        rintro _ ⟨⟨m, b⟩, rfl⟩
        cases b
        · refine ⟨⟨-m, false⟩, ?_⟩
          simp [zpow_neg]
        · refine ⟨⟨m, true⟩, ?_⟩
          simp only [↓reduceIte]
          exact (calc (t ^ m * s)⁻¹ = s⁻¹ * (t ^ m)⁻¹ := mul_inv_rev _ _
            _ = s * t ^ (-m) := by rw [hs_inv, zpow_neg]
            _ = t ^ (- -m) * s := hs_zpow (-m)
            _ = t ^ m * s := by rw [neg_neg]).symm }
  have hsurj : Function.Surjective (fun p : ℤ × Bool => t ^ p.1 * if p.2 then s else 1) := by
    intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    change PresentedGroup.mk _ w ∈ R
    refine FreeGroup.induction_on w (R.one_mem) ?_ ?_ ?_
    · intro g
      cases g with
      | h => exact ⟨⟨1, false⟩, by simp [t, PresentedGroup.of]⟩
      | crosscap j =>
        have hj : j = j0 := Fin.ext (by change j.1 = 0; have := j.2; change j.1 < 1 at this; omega)
        subst hj
        exact ⟨⟨0, true⟩, by simp [s, PresentedGroup.of]⟩
      | a i => exact Fin.elim0 i
      | surfU j => exact Fin.elim0 j
      | surfV j => exact Fin.elim0 j
    · intro g hg
      change (PresentedGroup.of g)⁻¹ ∈ R
      exact R.inv_mem hg
    · intro a b ha hb
      rw [map_mul]
      exact R.mul_mem ha hb
  exact ⟨⟨t, s, hs_sq, hconj, ⟨hinj, hsurj⟩⟩⟩

/-- Every normalized cone contributes at least `1/2` to `∑ (1 - 1 / p_i)`. -/
private lemma cone_orb_sum_ge_half_length (L : List ConeData) :
    ((L.length : ℚ) / 2) ≤ (L.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ))).sum := by
  induction L with
  | nil => simp
  | cons c t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have hp2 : (2 : ℚ) ≤ (c.p : ℚ) := by exact_mod_cast c.hp
    have hdiv : (1 : ℚ) / (c.p : ℚ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

/-- A single normalized cone cannot have an integer ratio `q / p`. -/
private lemma single_cone_rat_ne_int (c : ConeData) (k : ℤ) :
    (c.q : ℚ) / (c.p : ℚ) ≠ (k : ℚ) := by
  intro h
  have hp0 : (0 : ℚ) < (c.p : ℚ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one c.hp
  have h1 : (0 : ℚ) < (c.q : ℚ) / (c.p : ℚ) := div_pos (by exact_mod_cast c.hq_pos) hp0
  have h2 : (c.q : ℚ) / (c.p : ℚ) < 1 := (div_lt_one hp0).mpr (by exact_mod_cast c.hq_lt)
  rw [h] at h1 h2
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h1
  have hk1 : k < 1 := by exact_mod_cast h2
  omega

/-- No spherical triple of cones (`1/p₁ + 1/p₂ + 1/p₃ > 1`, sorted `p₁ ≤ p₂ ≤ p₃`) has integer
sum `q₁/p₁ + q₂/p₂ + q₃/p₃`. -/
private lemma triple_spherical_euler_ne_zero_sorted (a b c : ConeData)
    (hab : a.p ≤ b.p) (hbc : b.p ≤ c.p)
    (hsph : (1 : ℚ) < 1 / (a.p : ℚ) + 1 / (b.p : ℚ) + 1 / (c.p : ℚ))
    (k : ℤ) (he : (a.q : ℚ) / (a.p : ℚ) + (b.q : ℚ) / (b.p : ℚ) + (c.q : ℚ) / (c.p : ℚ) = k) :
    False := by
  have hap : (0 : ℚ) < a.p := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one a.hp
  have hbp : (0 : ℚ) < b.p := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one b.hp
  have hcp : (0 : ℚ) < c.p := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one c.hp
  have ha2 : a.p = 2 := by
    by_contra hne
    have ha3 : (3 : ℚ) ≤ a.p := by exact_mod_cast (show 3 ≤ a.p by have := a.hp; omega)
    have hb3 : (3 : ℚ) ≤ b.p := by exact_mod_cast (show 3 ≤ b.p by have := a.hp; omega)
    have hc3 : (3 : ℚ) ≤ c.p := by exact_mod_cast (show 3 ≤ c.p by have := a.hp; omega)
    have h1 : 1 / (a.p : ℚ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hap (by norm_num)]; linarith
    have h2 : 1 / (b.p : ℚ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hbp (by norm_num)]; linarith
    have h3 : 1 / (c.p : ℚ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hcp (by norm_num)]; linarith
    linarith
  have haq : a.q = 1 := by have := a.hq_pos; have := a.hq_lt; omega
  have hb_lt4 : b.p < 4 := by
    by_contra hge
    have hb4 : (4 : ℚ) ≤ b.p := by exact_mod_cast (show 4 ≤ b.p by omega)
    have hc4 : (4 : ℚ) ≤ c.p := by exact_mod_cast (show 4 ≤ c.p by omega)
    have h2 : 1 / (b.p : ℚ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hbp (by norm_num)]; linarith
    have h3 : 1 / (c.p : ℚ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hcp (by norm_num)]; linarith
    rw [ha2] at hsph
    have hsph' : (1 : ℚ) < 1 / 2 + 1 / (b.p : ℚ) + 1 / (c.p : ℚ) := by simpa using hsph
    linarith
  have hb23 : b.p = 2 ∨ b.p = 3 := by have := b.hp; omega
  rcases hb23 with hb2 | hb3
  · have hbq : b.q = 1 := by have := b.hq_pos; have := b.hq_lt; omega
    have hc_int : (c.q : ℚ) / (c.p : ℚ) = ((k - 1 : ℤ) : ℚ) := by
      rw [ha2, haq, hb2, hbq] at he
      push_cast at he ⊢
      linarith
    exact single_cone_rat_ne_int c (k - 1) hc_int
  · have hc_lt6 : c.p < 6 := by
      by_contra hge
      have hc6 : (6 : ℚ) ≤ c.p := by exact_mod_cast (show 6 ≤ c.p by omega)
      have h3 : 1 / (c.p : ℚ) ≤ 1 / 6 := by rw [div_le_div_iff₀ hcp (by norm_num)]; linarith
      rw [ha2, hb3] at hsph
      have hsph' : (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / (c.p : ℚ) := by simpa using hsph
      linarith
    have hc345 : c.p = 3 ∨ c.p = 4 ∨ c.p = 5 := by omega
    rcases hc345 with hc3 | hc4 | hc5
    · rw [ha2, haq, hb3, hc3] at he
      have h6 : (3 : ℤ) + 2 * (b.q : ℤ) + 2 * (c.q : ℤ) = 6 * k := by
        exact_mod_cast (show ((3 : ℚ) + 2 * (b.q : ℚ) + 2 * (c.q : ℚ)) = 6 * (k : ℚ) by
          norm_num at he; linarith)
      omega
    · have hcq_odd : c.q % 2 = 1 := by
        have hcop := c.hcoprime
        rw [hc4] at hcop
        have hq1 : c.q = 1 ∨ c.q = 2 ∨ c.q = 3 := by have := c.hq_pos; have := c.hq_lt; omega
        rcases hq1 with h1 | h2 | h3
        · omega
        · rw [h2] at hcop; norm_num at hcop
        · omega
      rw [ha2, haq, hb3, hc4] at he
      have h12 : (6 : ℤ) + 4 * (b.q : ℤ) + 3 * (c.q : ℤ) = 12 * k := by
        exact_mod_cast (show ((6 : ℚ) + 4 * (b.q : ℚ) + 3 * (c.q : ℚ)) = 12 * (k : ℚ) by
          norm_num at he; linarith)
      omega
    · rw [ha2, haq, hb3, hc5] at he
      have h30 : (15 : ℤ) + 10 * (b.q : ℤ) + 6 * (c.q : ℤ) = 30 * k := by
        exact_mod_cast (show ((15 : ℚ) + 10 * (b.q : ℚ) + 6 * (c.q : ℚ)) = 30 * (k : ℚ) by
          norm_num at he; linarith)
      omega

/-- Unsorted version of `triple_spherical_euler_ne_zero_sorted`. -/
private lemma triple_spherical_euler_ne_zero (c₁ c₂ c₃ : ConeData)
    (hsph : (1 : ℚ) < 1 / (c₁.p : ℚ) + 1 / (c₂.p : ℚ) + 1 / (c₃.p : ℚ))
    (k : ℤ) (he : (c₁.q : ℚ) / (c₁.p : ℚ) + (c₂.q : ℚ) / (c₂.p : ℚ) + (c₃.q : ℚ) / (c₃.p : ℚ) = k) :
    False := by
  rcases le_total c₁.p c₂.p with h12 | h21
  · rcases le_total c₂.p c₃.p with h23 | h32
    · exact triple_spherical_euler_ne_zero_sorted c₁ c₂ c₃ h12 h23 hsph k he
    · rcases le_total c₁.p c₃.p with h13 | h31
      · exact triple_spherical_euler_ne_zero_sorted c₁ c₃ c₂ h13 h32 (by linarith) k (by linarith)
      · exact triple_spherical_euler_ne_zero_sorted c₃ c₁ c₂ h31 h12 (by linarith) k (by linarith)
  · rcases le_total c₁.p c₃.p with h13 | h31
    · exact triple_spherical_euler_ne_zero_sorted c₂ c₁ c₃ h21 h13 (by linarith) k (by linarith)
    · rcases le_total c₂.p c₃.p with h23 | h32
      · exact triple_spherical_euler_ne_zero_sorted c₂ c₃ c₁ h23 h31 (by linarith) k (by linarith)
      · exact triple_spherical_euler_ne_zero_sorted c₃ c₂ c₁ h32 h21 (by linarith) k (by linarith)

/-- Exact classification of `S² × ℝ` Seifert symbols (`χ_orb > 0` and `e = 0`):
every such symbol is `DiscreteEquiv` to `(0, S²; ∅)`, `(-1, S²; (p, q), (p, p - q))`, or
`(0, ℝP²; ∅)`. -/
theorem s2xR_symbol_classification (S : SeifertSymbol)
    (hsph : S.isSphericalBase) (he0 : S.eulerNumber = 0) :
    S.DiscreteEquiv seifertS2Zero ∨
      (∃ c : ConeData, S.DiscreteEquiv (seifertS2Pair c)) ∨
      S.DiscreteEquiv seifertRP2Zero := by
  have hge := cone_orb_sum_ge_half_length S.cones
  unfold SeifertSymbol.isSphericalBase SeifertSymbol.orbifoldEulerChar at hsph
  unfold SeifertSymbol.eulerNumber at he0
  rcases S with ⟨b, base, cones⟩
  dsimp only at hge hsph he0
  cases base with
  | nonorientable g hpos =>
    simp only [BaseSurface.eulerChar] at hsph
    push_cast at hsph
    have hlen : cones.length ≤ 1 := by
      have hg1 : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hpos
      have hlenQ : (cones.length : ℚ) < 2 := by linarith
      have hlen_lt : cones.length < 2 := by exact_mod_cast hlenQ
      omega
    have hg1 : g = 1 := by
      have hsum0 : (0 : ℚ) ≤ (cones.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ))).sum :=
        le_trans (by positivity) hge
      have hgQ : (g : ℚ) < 2 := by linarith
      have hg_lt : g < 2 := by exact_mod_cast hgQ
      omega
    subst hg1
    rcases cones with _ | ⟨c, _ | ⟨c', rest⟩⟩
    · simp only [List.map_nil, List.sum_nil, add_zero, neg_eq_zero, Int.cast_eq_zero] at he0
      subst he0
      exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, List.Perm.refl _⟩⟩)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        neg_eq_zero] at he0
      have h1 : (c.q : ℚ) / (c.p : ℚ) = ((-b : ℤ) : ℚ) := by push_cast; linarith
      exact False.elim (single_cone_rat_ne_int c (-b) h1)
    · simp only [List.length_cons] at hlen; omega
  | orientable g =>
    simp only [BaseSurface.eulerChar] at hsph
    push_cast at hsph
    have hsum0 : (0 : ℚ) ≤ (cones.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ))).sum :=
      le_trans (by positivity) hge
    have hg0 : g = 0 := by
      have hgQ : (g : ℚ) < 1 := by linarith
      have hg_lt : g < 1 := by exact_mod_cast hgQ
      omega
    subst hg0
    have hlen : cones.length ≤ 3 := by
      have hlenQ : (cones.length : ℚ) < 4 := by linarith
      have hlen_lt : cones.length < 4 := by exact_mod_cast hlenQ
      omega
    rcases cones with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _ | ⟨c₄, rest⟩⟩⟩⟩
    · simp only [List.map_nil, List.sum_nil, add_zero, neg_eq_zero, Int.cast_eq_zero] at he0
      subst he0
      exact Or.inl ⟨rfl, Or.inl ⟨rfl, List.Perm.refl _⟩⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        neg_eq_zero] at he0
      have h1 : (c₁.q : ℚ) / (c₁.p : ℚ) = ((-b : ℤ) : ℚ) := by push_cast; linarith
      exact False.elim (single_cone_rat_ne_int c₁ (-b) h1)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        neg_eq_zero] at he0
      have hp1 : (0 : ℚ) < c₁.p := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one c₁.hp
      have hp2 : (0 : ℚ) < c₂.p := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one c₂.hp
      have h1_pos : (0 : ℚ) < (c₁.q : ℚ) / c₁.p := div_pos (by exact_mod_cast c₁.hq_pos) hp1
      have h2_pos : (0 : ℚ) < (c₂.q : ℚ) / c₂.p := div_pos (by exact_mod_cast c₂.hq_pos) hp2
      have h1_lt : (c₁.q : ℚ) / c₁.p < 1 := (div_lt_one hp1).mpr (by exact_mod_cast c₁.hq_lt)
      have h2_lt : (c₂.q : ℚ) / c₂.p < 1 := (div_lt_one hp2).mpr (by exact_mod_cast c₂.hq_lt)
      have hb_neg1 : b = -1 := by
        have hgt : (-2 : ℚ) < (b : ℚ) := by linarith
        have hlt : (b : ℚ) < 0 := by linarith
        have hgtZ : (-2 : ℤ) < b := by exact_mod_cast hgt
        have hltZ : b < 0 := by exact_mod_cast hlt
        omega
      subst hb_neg1
      have hsum1 : (c₁.q : ℚ) / c₁.p + (c₂.q : ℚ) / c₂.p = 1 := by push_cast at he0; linarith
      have hnat : c₁.q * c₂.p + c₂.q * c₁.p = c₁.p * c₂.p := by
        have hQ : (c₁.q : ℚ) * c₂.p + (c₂.q : ℚ) * c₁.p = (c₁.p : ℚ) * c₂.p := by
          field_simp [hp1.ne', hp2.ne'] at hsum1
          linarith
        exact_mod_cast hQ
      have hdvd1 : c₁.p ∣ c₂.p := by
        have hmul : c₁.p ∣ c₁.q * c₂.p := ⟨c₂.p - c₂.q, by
          have := c₂.hq_lt.le
          zify [this] at hnat ⊢; linarith⟩
        exact c₁.hcoprime.dvd_of_dvd_mul_left hmul
      have hdvd2 : c₂.p ∣ c₁.p := by
        have hmul : c₂.p ∣ c₂.q * c₁.p := ⟨c₁.p - c₁.q, by
          have := c₁.hq_lt.le
          zify [this] at hnat ⊢; linarith⟩
        exact c₂.hcoprime.dvd_of_dvd_mul_left hmul
      have hp_eq : c₁.p = c₂.p := Nat.dvd_antisymm hdvd1 hdvd2
      have hq_eq : c₂.q = c₁.p - c₁.q := by
        have hp_pos : 0 < c₁.p := Nat.lt_trans Nat.zero_lt_one c₁.hp
        have hq_add : c₁.q + c₂.q = c₁.p := by
          rw [← hp_eq] at hnat
          have : (c₁.q + c₂.q) * c₁.p = c₁.p * c₁.p := by linarith
          exact Nat.eq_of_mul_eq_mul_right hp_pos this
        omega
      have hc2 : c₂ = c₁.negate := coneData_ext hp_eq.symm hq_eq
      subst hc2
      exact Or.inr (Or.inl ⟨c₁, rfl, Or.inl ⟨rfl, List.Perm.refl _⟩⟩)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        neg_eq_zero] at hsph he0
      have hsph' : (1 : ℚ) < 1 / (c₁.p : ℚ) + 1 / (c₂.p : ℚ) + 1 / (c₃.p : ℚ) := by linarith
      have he' : (c₁.q : ℚ) / (c₁.p : ℚ) + (c₂.q : ℚ) / (c₂.p : ℚ) + (c₃.q : ℚ) / (c₃.p : ℚ) =
          ((-b : ℤ) : ℚ) := by
        push_cast; linarith
      exact False.elim (triple_spherical_euler_ne_zero c₁ c₂ c₃ hsph' (-b) he')
    · simp only [List.length_cons] at hlen; omega

/-- Transfer `HasSameFiniteQuotientSet` along a group isomorphism on the right. -/
private lemma sameFiniteQuotientSet_of_mulEquiv_right {G H₁ H₂ : Type}
    [Group G] [Group H₁] [Group H₂]
    (h : HasSameFiniteQuotientSet G H₁) (e : H₁ ≃* H₂) :
    HasSameFiniteQuotientSet G H₂ := by
  intro Q _ _
  rw [h Q]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

/-- **Unconditional `S² × ℝ` Profinite Rigidity (Subsection 4.2, S² × ℝ):**
For every normalized Seifert symbol `S` with `S.isSphericalBase` and `S.eulerNumber = 0`,
`SeifertGroup S` is determined by its finite quotients among finitely generated residually
finite groups. -/
theorem s2xR_seifert_profinite_rigid (S : SeifertSymbol)
    (hsph : S.isSphericalBase) (he0 : S.eulerNumber = 0)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G (SeifertGroup S)) :
    Nonempty (G ≃* SeifertGroup S) := by
  have hZ_case : Nonempty (SeifertGroup S ≃* Multiplicative ℤ) → Nonempty (G ≃* SeifertGroup S) := by
    rintro ⟨eS⟩
    let e1 : Multiplicative ℤ ≃* (Fin 1 → Multiplicative ℤ) :=
      { toFun := fun x _ => x
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
        map_mul' := fun _ _ => rfl }
    have hsame1 : HasSameFiniteQuotientSet G (Fin 1 → Multiplicative ℤ) :=
      sameFiniteQuotientSet_of_mulEquiv_right hsame (eS.trans e1)
    obtain ⟨eG⟩ := iso_zpow_of_sameFiniteQuotientSet_zpow G hG_RF 1 hsame1
    exact ⟨eG.trans (eS.trans e1).symm⟩
  rcases s2xR_symbol_classification S hsph he0 with hS2 | ⟨c, hPair⟩ | hRP2
  · obtain ⟨e1⟩ := seifertGroup_iso_of_discreteEquiv S seifertS2Zero hS2
    obtain ⟨e2⟩ := seifertGroup_s2_zero_iso_int
    exact hZ_case ⟨e1.symm.trans e2⟩
  · obtain ⟨e1⟩ := seifertGroup_iso_of_discreteEquiv S (seifertS2Pair c) hPair
    obtain ⟨e2⟩ := seifertGroup_s2_pair_iso_int c
    exact hZ_case ⟨e1.symm.trans e2⟩
  · obtain ⟨e1⟩ := seifertGroup_iso_of_discreteEquiv S seifertRP2Zero hRP2
    obtain ⟨hD⟩ := seifertGroup_rp2_zero_isInfiniteDihedral
    have hsameD : HasSameFiniteQuotientSet G (SeifertGroup seifertRP2Zero) :=
      sameFiniteQuotientSet_of_mulEquiv_right hsame e1.symm
    obtain ⟨eG⟩ := infiniteDihedral_profinite_rigid G (SeifertGroup seifertRP2Zero) hG_RF hD hsameD
    exact ⟨eG.trans e1⟩

/-! ### Part 2: Concrete Reflection Exclusion (Subsection 4.2, Realizing the extension) -/

/-- **Reflection Exclusion (Subsection 4.2, Realizing the extension):**
In any torsion-free group `G` surjecting onto `B'` via `π` with sign action `ε : B' →* ℤˣ` on
`ker π`, no element `r ∈ B'` with `r ^ 2 = 1` and `ε r = -1` can exist. -/
theorem no_orientation_reversing_involution_of_torsion_free
    {G B' : Type*} [Group G] [Group B']
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (π : G →* B') (hπ_surj : Function.Surjective π)
    (ε : B' →* ℤˣ)
    (hsign : ∀ (g : G), ∀ k ∈ π.ker, g * k * g⁻¹ = k ^ (ε (π g) : ℤ))
    (r : B') (hr2 : r ^ 2 = 1) (hεr : ε r = -1) :
    False := by
  obtain ⟨g, rfl⟩ := hπ_surj r
  have hg2_ker : g ^ 2 ∈ π.ker := by
    change π (g ^ 2) = 1
    rw [map_pow, hr2]
  have hinv : g * g ^ 2 * g⁻¹ = (g ^ 2) ^ (-1 : ℤ) := by
    simpa [hεr] using hsign g (g ^ 2) hg2_ker
  have hcomm : g * g ^ 2 * g⁻¹ = g ^ 2 := by group
  have hg4 : g ^ 4 = 1 := by
    have h1 : g ^ 2 = (g ^ 2)⁻¹ := by simpa [zpow_neg_one] using hcomm.symm.trans hinv
    calc g ^ 4 = g ^ 2 * g ^ 2 := by group
      _ = g ^ 2 * (g ^ 2)⁻¹ := by nth_rw 2 [h1]
      _ = 1 := mul_inv_cancel _
  have hg1 : g = 1 := htf g 4 (by omega) hg4
  rw [hg1, map_one, map_one] at hεr
  exact absurd hεr (by decide)

end BridsonSeifertProfinite.Proofs
