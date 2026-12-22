-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### 1. Corollary 3.2 (Paper Lines 539–546): `FP₁(ℚ) ⇒ Group.FG` -/

theorem augmentationMap_single (G : Type*) [Group G] (g : G) (c : ℚ) :
    augmentationMap G (MonoidAlgebra.single g c) = c := by
  simp [augmentationMap]

/-- One step in the proof of Corollary 3.2(a), with no outside input:
if the augmentation ideal `ker (augmentationMap G)` is finitely generated as a left `ℚ[G]`-module,
then the finitely many group elements appearing in the supports of the generators generate `G`. -/
theorem group_fg_of_augmentation_ideal_fg (G : Type*) [Group G]
    (S : Finset (MonoidAlgebra ℚ G))
    (hS_aug : ∀ a ∈ S, augmentationMap G a = 0)
    (hS_gen : ∀ x : MonoidAlgebra ℚ G, augmentationMap G x = 0 →
      ∃ c : S → MonoidAlgebra ℚ G, x = ∑ a : S, c a * a.1) :
    Group.FG G := by
  classical
  let suppSet : Finset G := S.biUnion (fun a => (MonoidAlgebra.coeffAddEquiv a).support)
  let H : Subgroup G := Subgroup.closure (suppSet : Set G)
  let V := (G ⧸ H) →₀ ℚ
  let v0 : V := Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ H) (1 : ℚ)
  let act (g : G) : Module.End ℚ V :=
    Finsupp.linearCombination ℚ (fun q : G ⧸ H => Finsupp.single (g • q) (1 : ℚ))
  let ρ : G →* Module.End ℚ V :=
    { toFun := act
      map_one' := by
        ext q
        simp [act]
      map_mul' := fun g₁ g₂ => by
        ext q
        simp [act, mul_smul] }
  let ρAlg : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End ℚ V :=
    MonoidAlgebra.lift ℚ (Module.End ℚ V) G ρ
  let Φ : MonoidAlgebra ℚ G →ₗ[ℚ] V :=
    { toFun := fun a => ρAlg a v0
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r a => by simp [map_smul] }
  have hΦ_single : ∀ (g : G) (r : ℚ),
      Φ (MonoidAlgebra.single g r) = Finsupp.single (QuotientGroup.mk g : G ⧸ H) r := by
    intro g r
    have hρ : ρAlg (MonoidAlgebra.single g r) = r • ρ g := by simp [ρAlg]
    change ρAlg (MonoidAlgebra.single g r) v0 = _
    rw [hρ]
    change r • act g v0 = _
    have hact : act g v0 = Finsupp.single (g • (QuotientGroup.mk (1 : G) : G ⧸ H)) (1 : ℚ) := by
      change Finsupp.linearCombination ℚ (fun q : G ⧸ H => Finsupp.single (g • q) (1 : ℚ))
        (Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ H) (1 : ℚ)) = _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [hact, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsmul : g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk g := by
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    rw [hsmul]
  have hΦ_mul_zero : ∀ (b a : MonoidAlgebra ℚ G), Φ a = 0 → Φ (b * a) = 0 := by
    intro b a ha
    change ρAlg (b * a) v0 = 0
    rw [map_mul, Module.End.mul_apply]
    change ρAlg b (Φ a) = 0
    rw [ha, map_zero]
  have hΦ_S : ∀ a ∈ S, Φ a = 0 := by
    intro a ha
    have hdecomp : a = ∑ g ∈ (MonoidAlgebra.coeffAddEquiv a).support,
        MonoidAlgebra.single g ((MonoidAlgebra.coeffAddEquiv a) g) := by
      apply MonoidAlgebra.coeffAddEquiv.injective
      rw [map_sum]
      have hsingle : ∀ (g : G) (c : ℚ), MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single g c) =
          Finsupp.single g c := fun _ _ => rfl
      simp_rw [hsingle]
      exact (Finsupp.sum_single (MonoidAlgebra.coeffAddEquiv a)).symm
    have hsum : Φ a = (augmentationMap G a) • v0 := by
      conv_lhs => rw [hdecomp]
      conv_rhs => rw [hdecomp]
      rw [map_sum, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [hΦ_single, augmentationMap_single]
      have hgH : g ∈ H := Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨a, ha, hg⟩)
      have hq : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (1 : G) := by
        rw [QuotientGroup.eq]; simpa using hgH
      rw [hq]
      change Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ H) (a.coeff g) =
        (a.coeff g) • Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ H) (1 : ℚ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum, hS_aug a ha, zero_smul]
  have hΦ_ker : ∀ x : MonoidAlgebra ℚ G, augmentationMap G x = 0 → Φ x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := hS_gen x hx
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => hΦ_mul_zero (c a) a.1 (hΦ_S a.1 a.2)
  have hH_top : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let x : MonoidAlgebra ℚ G := MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1
    have hx_aug : augmentationMap G x = 0 := by
      simp [x, augmentationMap_single]
    have hΦx : Φ x = 0 := hΦ_ker x hx_aug
    have hval : Φ x = Finsupp.single (QuotientGroup.mk g : G ⧸ H) (1 : ℚ) -
        Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ H) (1 : ℚ) := by
      dsimp only [x]
      rw [map_sub, hΦ_single, hΦ_single]
    rw [hval, sub_eq_zero] at hΦx
    have hq_eval := congrArg (fun f : V => f (QuotientGroup.mk g)) hΦx
    rw [Finsupp.single_eq_same] at hq_eval
    by_contra hgH
    have hne : (QuotientGroup.mk (1 : G) : G ⧸ H) ≠ QuotientGroup.mk g := by
      intro heq
      apply hgH
      have h1 := QuotientGroup.eq.mp heq
      simpa using h1
    rw [Finsupp.single_eq_of_ne hne.symm] at hq_eval
    exact one_ne_zero hq_eval
  exact Group.fg_iff.mpr ⟨(suppSet : Set G), hH_top, Finset.finite_toSet suppSet⟩

/-- Wrapper `TrivialRat G` for `ℚ` carrying the trivial `MonoidAlgebra ℚ G`-module structure
`a • q = ⟨(augmentationMap G a) * q.val⟩` without polluting global `Module _ ℚ` typeclass search. -/
structure TrivialRat (_G : Type*) where
  val : ℚ

@[ext] theorem TrivialRat.ext {G : Type*} {x y : TrivialRat G} (h : x.val = y.val) : x = y :=
  congrArg TrivialRat.mk h

instance instAddCommGroupTrivialRat (G : Type*) : AddCommGroup (TrivialRat G) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := TrivialRat.ext (add_assoc a.val b.val c.val)
  zero_add a := TrivialRat.ext (zero_add a.val)
  add_zero a := TrivialRat.ext (add_zero a.val)
  nsmul_zero a := TrivialRat.ext (zero_nsmul a.val)
  nsmul_succ n a := TrivialRat.ext (succ_nsmul a.val n)
  zsmul_zero' a := TrivialRat.ext (zero_zsmul a.val)
  zsmul_succ' n a := TrivialRat.ext (by
    change ((n.succ : ℤ) • a.val) = (n : ℤ) • a.val + a.val
    rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  zsmul_neg' n a := TrivialRat.ext (by
    change (Int.negSucc n • a.val) = -((n.succ : ℤ) • a.val)
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.negSucc_eq]; push_cast; ring)
  sub_eq_add_neg a b := TrivialRat.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := TrivialRat.ext (neg_add_cancel a.val)
  add_comm a b := TrivialRat.ext (add_comm a.val b.val)

noncomputable instance instModuleTrivialRat (G : Type*) [Group G] :
    Module (MonoidAlgebra ℚ G) (TrivialRat G) where
  smul a q := ⟨augmentationMap G a * q.val⟩
  one_smul q := TrivialRat.ext (by change augmentationMap G 1 * q.val = q.val; rw [map_one, one_mul])
  mul_smul a b q := TrivialRat.ext (by
    change augmentationMap G (a * b) * q.val = augmentationMap G a * (augmentationMap G b * q.val)
    rw [map_mul, mul_assoc])
  smul_zero a := TrivialRat.ext (mul_zero (augmentationMap G a))
  smul_add a q₁ q₂ := TrivialRat.ext (mul_add (augmentationMap G a) q₁.val q₂.val)
  add_smul a b q := TrivialRat.ext (by
    change augmentationMap G (a + b) * q.val =
      augmentationMap G a * q.val + augmentationMap G b * q.val
    rw [map_add, add_mul])
  zero_smul q := TrivialRat.ext (by change augmentationMap G 0 * q.val = 0; rw [map_zero, zero_mul])

/-- **Full Unconditional Corollary 3.2 `FP₁(ℚ) ⇒ Group.FG` Theorem (Section 3, Corollary 3.2):**
Given ANY exact sequence `P₁ →ₗ[ℚ[G]] P₀ →ₗ[ℚ[G]] TrivialRat G → 0` of `ℚ[G]`-modules with
`P₁, P₀` finitely generated and `P₀` projective, `G` is finitely generated (`Group.FG G`)! -/
theorem group_fg_of_fp1_resolution (G : Type*) [Group G]
    (P₁ P₀ : Type*) [AddCommGroup P₁] [AddCommGroup P₀]
    [Module (MonoidAlgebra ℚ G) P₁] [Module (MonoidAlgebra ℚ G) P₀]
    [Module.Finite (MonoidAlgebra ℚ G) P₁] [Module.Finite (MonoidAlgebra ℚ G) P₀]
    [Module.Projective (MonoidAlgebra ℚ G) P₀]
    (f₁ : P₁ →ₗ[MonoidAlgebra ℚ G] P₀)
    (f₀ : P₀ →ₗ[MonoidAlgebra ℚ G] TrivialRat G)
    (hf₀_surj : Function.Surjective f₀)
    (hexact : LinearMap.range f₁ = LinearMap.ker f₀) :
    Group.FG G := by
  have hFP_P0 : Module.FinitePresentation (MonoidAlgebra ℚ G) P₀ :=
    Module.finitePresentation_of_projective (MonoidAlgebra ℚ G) P₀
  have hker_fg : (LinearMap.ker f₀).FG := by
    rw [← hexact, LinearMap.range_eq_map]
    exact Submodule.FG.map f₁ (Module.Finite.fg_top (R := MonoidAlgebra ℚ G) (M := P₁))
  have hFP_Q : Module.FinitePresentation (MonoidAlgebra ℚ G) (TrivialRat G) :=
    Module.finitePresentation_of_surjective f₀ hf₀_surj hker_fg
  let augLin : MonoidAlgebra ℚ G →ₗ[MonoidAlgebra ℚ G] TrivialRat G :=
    { toFun := fun a => ⟨augmentationMap G a⟩
      map_add' := fun a b => TrivialRat.ext (map_add (augmentationMap G) a b)
      map_smul' := fun a b => TrivialRat.ext (map_mul (augmentationMap G) a b) }
  have haug_surj : Function.Surjective augLin := fun ⟨q⟩ =>
    ⟨MonoidAlgebra.single 1 q, TrivialRat.ext (augmentationMap_single G 1 q)⟩
  have haug_ker_fg : (LinearMap.ker augLin).FG :=
    Module.FinitePresentation.fg_ker augLin haug_surj
  obtain ⟨S, hS⟩ := haug_ker_fg
  refine group_fg_of_augmentation_ideal_fg G S ?_ ?_
  · intro a ha
    have hmem : a ∈ LinearMap.ker augLin := by
      rw [← hS]; exact Submodule.subset_span ha
    exact congrArg TrivialRat.val hmem
  · intro x hx
    have hmem : x ∈ Submodule.span (MonoidAlgebra ℚ G) (S : Set (MonoidAlgebra ℚ G)) := by
      rw [hS]
      exact TrivialRat.ext hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_finset' (R := MonoidAlgebra ℚ G)).mp hmem
    refine ⟨c, hc.symm⟩

/-! ### 2. Section 4.3: Two-Way Modulo-`n` One-Way Unit Scaling Implies `|E| = |E'|` -/

/-- Unconditional Section 4.3 absolute Euler-number equality from two one-way modulo-`n`
equations (matching Subsection 4.3 with zero circularity: only `lam` and `lam'` are
units in `ZMod n`, while `kap` and `kap'` are arbitrary in `ZMod n`):
then `E = E' ∨ E = -E'`. -/
theorem int_eq_or_neg_of_unit_mod_eq (E E' : ℤ)
    (hmod : ∀ n : ℕ, 0 < n →
      (∃ (lam : (ZMod n)ˣ) (kap : ZMod n),
        (lam : ZMod n) * (E : ZMod n) = kap * (E' : ZMod n)) ∧
      (∃ (lam' : (ZMod n)ˣ) (kap' : ZMod n),
        (lam' : ZMod n) * (E' : ZMod n) = kap' * (E : ZMod n))) :
    E = E' ∨ E = -E' := by
  have hdvd_iff : ∀ n : ℕ, 0 < n → ((n : ℤ) ∣ E ↔ (n : ℤ) ∣ E') := by
    intro n hn
    obtain ⟨⟨lam, kap, heq1⟩, ⟨lam', kap', heq2⟩⟩ := hmod n hn
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hE0
      rw [hE0, mul_zero] at heq2
      have h1 := congrArg (fun x : ZMod n => ((lam'⁻¹ : (ZMod n)ˣ) : ZMod n) * x) heq2
      simpa [← mul_assoc] using h1
    · intro hE'0
      rw [hE'0, mul_zero] at heq1
      have h1 := congrArg (fun x : ZMod n => ((lam⁻¹ : (ZMod n)ˣ) : ZMod n) * x) heq1
      simpa [← mul_assoc] using h1
  by_cases hE0 : E = 0
  · subst hE0
    left
    by_contra hE'0
    have hE'_ne : E' ≠ 0 := Ne.symm hE'0
    have hpos : 0 < E'.natAbs + 1 := Nat.succ_pos _
    have hd := (hdvd_iff (E'.natAbs + 1) hpos).mp (dvd_zero _)
    have hd_nat : E'.natAbs + 1 ∣ E'.natAbs := Int.natCast_dvd.mp hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hE'_ne) hd_nat
    omega
  · by_cases hE'0 : E' = 0
    · subst hE'0
      exfalso
      have hpos : 0 < E.natAbs + 1 := Nat.succ_pos _
      have hd := (hdvd_iff (E.natAbs + 1) hpos).mpr (dvd_zero _)
      have hd_nat : E.natAbs + 1 ∣ E.natAbs := Int.natCast_dvd.mp hd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hE0) hd_nat
      omega
    · have h1 : E.natAbs ∣ E'.natAbs :=
        Int.natCast_dvd.mp ((hdvd_iff E.natAbs (Int.natAbs_pos.mpr hE0)).mp (Int.natAbs_dvd.mpr (dvd_refl E)))
      have h2 : E'.natAbs ∣ E.natAbs :=
        Int.natCast_dvd.mp ((hdvd_iff E'.natAbs (Int.natAbs_pos.mpr hE'0)).mpr (Int.natAbs_dvd.mpr (dvd_refl E')))
      have habs : E.natAbs = E'.natAbs := Nat.dvd_antisymm h1 h2
      exact Int.natAbs_eq_natAbs_iff.mp habs

/-! ### 3. Lemma 4.2: Elementary Finite Heisenberg Group for Surface Central Extensions -/

/-- Elementary finite Heisenberg group `HeisMod A m` on `A × ZMod m × A` for an `m`-torsion
abelian group `A` (`m ≥ 1`):
`(z, i, j) * (w, k, l) = (z + w + i.val • l, i + k, j + l)`.
Realizes ANY element `a ∈ A` as the central commutator `[(0, 1, 0), (0, 0, a)] = (a, 0, 0)`. -/
@[ext]
structure HeisMod (A : Type*) (m : ℕ) where
  z : A
  i : ZMod m
  j : A

theorem heisMod_finite (A : Type*) (m : ℕ) [NeZero m] [Finite A] : Finite (HeisMod A m) :=
  Finite.of_equiv (A × ZMod m × A)
    { toFun := fun ⟨z, i, j⟩ => ⟨z, i, j⟩
      invFun := fun ⟨z, i, j⟩ => (z, i, j)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

section HeisModGroup

variable {A : Type*} [AddCommGroup A] {m : ℕ} [NeZero m]

private lemma zmod_val_add_nsmul (hm : ∀ x : A, m • x = 0) (i k : ZMod m) (l : A) :
    (i + k).val • l = i.val • l + k.val • l := by
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv : m * ((i.val + k.val) / m) + (i.val + k.val) % m = i.val + k.val :=
    Nat.div_add_mod (i.val + k.val) m
  have hmul : (m * ((i.val + k.val) / m)) • l = 0 := by
    rw [mul_comm, mul_nsmul]
    exact hm _
  conv_rhs => rw [← hdiv, add_nsmul, hmul, zero_add]

private lemma zmod_val_neg_nsmul (hm : ∀ x : A, m • x = 0) (i : ZMod m) (l : A) :
    (-i).val • l + i.val • l = 0 := by
  rw [← zmod_val_add_nsmul hm (-i) i l, neg_add_cancel, ZMod.val_zero, zero_nsmul]

/-- Explicit `Group` structure on `HeisMod A m` whenever `∀ x : A, m • x = 0`. -/
@[instance_reducible]
def heisModGroup (hm : ∀ x : A, m • x = 0) : Group (HeisMod A m) where
  mul x y := ⟨x.z + y.z + x.i.val • y.j, x.i + y.i, x.j + y.j⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.z + x.i.val • x.j, -x.i, -x.j⟩
  mul_assoc x y w := by
    apply HeisMod.ext
    · change (x.z + y.z + x.i.val • y.j) + w.z + (x.i + y.i).val • w.j =
        x.z + (y.z + w.z + y.i.val • w.j) + x.i.val • (y.j + w.j)
      rw [nsmul_add, zmod_val_add_nsmul hm x.i y.i w.j]
      abel
    · exact add_assoc x.i y.i w.i
    · exact add_assoc x.j y.j w.j
  one_mul x := by
    apply HeisMod.ext
    · change 0 + x.z + (0 : ZMod m).val • x.j = x.z; simp
    · change (0 : ZMod m) + x.i = x.i; simp
    · change 0 + x.j = x.j; simp
  mul_one x := by
    apply HeisMod.ext
    · change x.z + 0 + x.i.val • (0 : A) = x.z; simp
    · change x.i + 0 = x.i; simp
    · change x.j + 0 = x.j; simp
  inv_mul_cancel x := by
    apply HeisMod.ext
    · change (-x.z + x.i.val • x.j) + x.z + (-x.i).val • x.j = 0
      have hneg := zmod_val_neg_nsmul hm x.i x.j
      have h1 : (-x.i).val • x.j = -(x.i.val • x.j) := eq_neg_of_add_eq_zero_left hneg
      rw [h1]
      abel
    · exact neg_add_cancel x.i
    · exact neg_add_cancel x.j

/-- Central embedding `a ↦ (a, 0, 0)` of `A` into `HeisMod A m`, and exact commutator identity
`[(0, 1, 0), (0, 0, a)] = (a, 0, 0)` (works for every `m ≥ 1`). -/
theorem heisMod_central_commutator (hm : ∀ x : A, m • x = 0) (a : A) :
    let _ : Group (HeisMod A m) := heisModGroup hm
    (∀ x : HeisMod A m, (⟨a, 0, 0⟩ : HeisMod A m) * x = x * ⟨a, 0, 0⟩) ∧
    ((⟨0, (1 : ZMod m), 0⟩ : HeisMod A m) * ⟨0, 0, a⟩ *
      (⟨0, (1 : ZMod m), 0⟩ : HeisMod A m)⁻¹ * (⟨0, 0, a⟩ : HeisMod A m)⁻¹ =
        ⟨a, 0, 0⟩) := by
  let _ : Group (HeisMod A m) := heisModGroup hm
  refine ⟨fun x => ?_, ?_⟩
  · apply HeisMod.ext
    · change a + x.z + (0 : ZMod m).val • x.j = x.z + a + x.i.val • (0 : A)
      simp [add_comm]
    · change (0 : ZMod m) + x.i = x.i + 0; simp
    · change (0 : A) + x.j = x.j + 0; simp
  · by_cases hm1 : m = 1
    · subst hm1
      have ha0 : a = 0 := by simpa using hm a
      subst ha0
      have hz0 : ∀ x : A, x = 0 := fun x => by simpa using hm x
      apply HeisMod.ext
      · exact hz0 _
      · exact Subsingleton.elim _ _
      · exact hz0 _
    · have hm_gt1 : 1 < m := by
        have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
        omega
      have : Fact (1 < m) := ⟨hm_gt1⟩
      have h1val : (1 : ZMod m).val = 1 := ZMod.val_one m
      -- Compute step by step:
      -- x1 = (0,1,0) * (0,0,a) = (a, 1, a)
      -- x2 = x1 * (0,-1,0) = (a, 0, a)
      -- x3 = x2 * (0,0,-a) = (a, 0, 0)
      have hx1 : (⟨0, (1 : ZMod m), 0⟩ : HeisMod A m) * ⟨0, 0, a⟩ = ⟨a, 1, a⟩ := by
        apply HeisMod.ext
        · change 0 + 0 + (1 : ZMod m).val • a = a; simp [h1val]
        · change (1 : ZMod m) + 0 = 1; simp
        · change (0 : A) + a = a; simp
      have hinv1 : (⟨0, (1 : ZMod m), 0⟩ : HeisMod A m)⁻¹ = ⟨0, -1, 0⟩ := by
        apply HeisMod.ext
        · change -(0 : A) + (1 : ZMod m).val • (0 : A) = 0; simp
        · rfl
        · change -(0 : A) = 0; simp
      have hinv2 : (⟨0, 0, a⟩ : HeisMod A m)⁻¹ = ⟨0, 0, -a⟩ := by
        apply HeisMod.ext
        · change -(0 : A) + (0 : ZMod m).val • a = 0; simp
        · change -(0 : ZMod m) = 0; simp
        · rfl
      rw [hx1, hinv1, hinv2]
      have hx2 : (⟨a, (1 : ZMod m), a⟩ : HeisMod A m) * ⟨0, -1, 0⟩ = ⟨a, 0, a⟩ := by
        apply HeisMod.ext
        · change a + 0 + (1 : ZMod m).val • (0 : A) = a; simp
        · change (1 : ZMod m) + (-1) = 0; simp
        · change a + 0 = a; simp
      rw [hx2]
      apply HeisMod.ext
      · change a + 0 + (0 : ZMod m).val • (-a) = a; simp
      · change (0 : ZMod m) + 0 = 0; simp
      · change a + (-a) = 0; simp

end HeisModGroup

end BridsonSeifertProfinite.Proofs
