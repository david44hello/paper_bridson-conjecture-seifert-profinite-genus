-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.AbelianRetractionCore
public import BridsonSeifertProfinite.Proofs.ProfiniteGrothendieckCore
public import BridsonSeifertProfinite.Proofs.Section4Presentations
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Group

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

/-! ### Section 5 Unconditional Cores -/

/-- Part 1: A residually finite group whose finite quotients are all abelian is abelian. -/
theorem comm_of_rf_and_finite_quotients_comm
    (G : Type*) [Group G] (hRF : IsResiduallyFinite G)
    (hcomm : ∀ (Q : Type) [Group Q] [Finite Q] (φ : G →* Q) (x y : G), φ x * φ y = φ y * φ x) :
    ∀ x y : G, x * y = y * x := by
  intro x y
  by_contra hne
  have hc_ne : x * y * (y * x)⁻¹ ≠ 1 := by
    intro h1
    exact hne (mul_inv_eq_one.mp h1)
  rcases hRF _ hc_ne with ⟨Q, hGQ, hFinQ, φ, hφ⟩
  apply hφ
  have h1 := hcomm Q φ x y
  simp only [map_mul, map_inv]
  rw [h1, mul_inv_cancel]

/-- Concrete `Group` structure on `KleinBottleGroup` (`ℤ ⋊_{-1} ℤ`). -/
private lemma intSignAct_zero (k : ℤ) : intSignAct 0 k = k := by
  simp [intSignAct]

private lemma intSignAct_add_right (n k₁ k₂ : ℤ) :
    intSignAct n (k₁ + k₂) = intSignAct n k₁ + intSignAct n k₂ := by
  unfold intSignAct
  split_ifs <;> ring

private lemma intSignAct_neg_right (n k : ℤ) :
    intSignAct n (-k) = -intSignAct n k := by
  unfold intSignAct
  split_ifs <;> ring

private lemma intSignAct_add_left (n₁ n₂ k : ℤ) :
    intSignAct (n₁ + n₂) k = intSignAct n₁ (intSignAct n₂ k) := by
  unfold intSignAct
  have hmod : (n₁ + n₂) % 2 = (n₁ % 2 + n₂ % 2) % 2 := Int.add_emod n₁ n₂ 2
  have h1 : n₁ % 2 = 0 ∨ n₁ % 2 = 1 := Int.emod_two_eq_zero_or_one n₁
  have h2 : n₂ % 2 = 0 ∨ n₂ % 2 = 1 := Int.emod_two_eq_zero_or_one n₂
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [hmod, h1, h2]

private lemma intSignAct_neg_left (n k : ℤ) :
    intSignAct (-n) k = intSignAct n k := by
  unfold intSignAct
  have h1 : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq_zero_or_one n
  rcases h1 with h1 | h1
  · have hneg : (-n) % 2 = 0 := by omega
    simp [h1, hneg]
  · have hneg : (-n) % 2 = 1 := by omega
    simp [h1, hneg]

private lemma intSignAct_invol (n k : ℤ) : intSignAct n (intSignAct n k) = k := by
  rw [← intSignAct_add_left]
  unfold intSignAct
  have : (n + n) % 2 = 0 := by omega
  simp [this]

private lemma split_conj_zpow {G : Type*} [Group G] (a b : G) (hconj : b * a * b⁻¹ = a⁻¹) :
    ∀ (n m : ℤ), b ^ n * a ^ m = a ^ (intSignAct n m) * b ^ n := by
  have hb_a : ∀ m : ℤ, b * a ^ m = a ^ (-m) * b := by
    intro m
    have h1 : b * a ^ m * b⁻¹ = (b * a * b⁻¹) ^ m := by simp
    rw [hconj, inv_zpow, ← zpow_neg] at h1
    calc b * a ^ m = b * a ^ m * b⁻¹ * b := by group
      _ = a ^ (-m) * b := by rw [h1]
  have hbi_a : ∀ m : ℤ, b⁻¹ * a ^ m = a ^ (-m) * b⁻¹ := by
    intro m
    have h1 := hb_a (-m)
    rw [neg_neg] at h1
    calc b⁻¹ * a ^ m = b⁻¹ * (a ^ m * b) * b⁻¹ := by group
      _ = b⁻¹ * (b * a ^ (-m)) * b⁻¹ := by rw [← h1]
      _ = a ^ (-m) * b⁻¹ := by group
  have hnat : ∀ (k : ℕ) (m : ℤ), b ^ k * a ^ m = a ^ (intSignAct (k : ℤ) m) * b ^ k := by
    intro k
    induction k with
    | zero => intro m; simp [intSignAct_zero]
    | succ k ih =>
      intro m
      rw [pow_succ', mul_assoc, ih m, ← mul_assoc, hb_a, mul_assoc]
      congr 1
      have hstep : -intSignAct (k : ℤ) m = intSignAct ((k + 1 : ℕ) : ℤ) m := by
        have h1 : intSignAct (1 : ℤ) (intSignAct (k : ℤ) m) = -intSignAct (k : ℤ) m := by
          simp [intSignAct]
        rw [← h1, ← intSignAct_add_left]
        push_cast
        rw [add_comm]
      rw [hstep]
  intro n m
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat k m
  | negSucc k =>
    have h1 := hnat (k + 1) (intSignAct ((k + 1 : ℕ) : ℤ) m)
    rw [intSignAct_invol] at h1
    have hinv : b ^ Int.negSucc k = (b ^ (k + 1))⁻¹ := by simp [zpow_negSucc]
    rw [hinv]
    have hneg_eq : intSignAct (Int.negSucc k) m = intSignAct ((k + 1 : ℕ) : ℤ) m := by
      have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [this, intSignAct_neg_left]
    rw [hneg_eq]
    calc (b ^ (k + 1))⁻¹ * a ^ m
        = (b ^ (k + 1))⁻¹ * (a ^ m * b ^ (k + 1)) * (b ^ (k + 1))⁻¹ := by group
      _ = (b ^ (k + 1))⁻¹ * (b ^ (k + 1) * a ^ (intSignAct ((k + 1 : ℕ) : ℤ) m)) *
            (b ^ (k + 1))⁻¹ := by rw [← h1]
      _ = a ^ (intSignAct ((k + 1 : ℕ) : ℤ) m) * (b ^ (k + 1))⁻¹ := by group

/-- Part 2: Any two groups admitting `IsSplitInversionZByZ` are isomorphic. -/
theorem iso_of_split_inversion_z_by_z
    (G₁ G₂ : Type*) [Group G₁] [Group G₂]
    (S₁ : IsSplitInversionZByZ G₁) (S₂ : IsSplitInversionZByZ G₂) :
    Nonempty (G₁ ≃* G₂) := by
  let e₁ : ℤ × ℤ ≃ G₁ := Equiv.ofBijective (fun p : ℤ × ℤ => S₁.a ^ p.1 * S₁.b ^ p.2) S₁.hbij
  let e₂ : ℤ × ℤ ≃ G₂ := Equiv.ofBijective (fun p : ℤ × ℤ => S₂.a ^ p.1 * S₂.b ^ p.2) S₂.hbij
  have hmul₁ : ∀ p q : ℤ × ℤ,
      e₁ p * e₁ q = e₁ (p.1 + intSignAct p.2 q.1, p.2 + q.2) := by
    intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
    simp only [e₁, Equiv.ofBijective_apply]
    calc S₁.a ^ m₁ * S₁.b ^ n₁ * (S₁.a ^ m₂ * S₁.b ^ n₂)
        = S₁.a ^ m₁ * (S₁.b ^ n₁ * S₁.a ^ m₂) * S₁.b ^ n₂ := by group
      _ = S₁.a ^ m₁ * (S₁.a ^ intSignAct n₁ m₂ * S₁.b ^ n₁) * S₁.b ^ n₂ := by
          rw [split_conj_zpow S₁.a S₁.b S₁.hconj]
      _ = (S₁.a ^ m₁ * S₁.a ^ intSignAct n₁ m₂) * (S₁.b ^ n₁ * S₁.b ^ n₂) := by group
      _ = S₁.a ^ (m₁ + intSignAct n₁ m₂) * S₁.b ^ (n₁ + n₂) := by rw [← zpow_add, ← zpow_add]
  have hmul₂ : ∀ p q : ℤ × ℤ,
      e₂ p * e₂ q = e₂ (p.1 + intSignAct p.2 q.1, p.2 + q.2) := by
    intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
    simp only [e₂, Equiv.ofBijective_apply]
    calc S₂.a ^ m₁ * S₂.b ^ n₁ * (S₂.a ^ m₂ * S₂.b ^ n₂)
        = S₂.a ^ m₁ * (S₂.b ^ n₁ * S₂.a ^ m₂) * S₂.b ^ n₂ := by group
      _ = S₂.a ^ m₁ * (S₂.a ^ intSignAct n₁ m₂ * S₂.b ^ n₁) * S₂.b ^ n₂ := by
          rw [split_conj_zpow S₂.a S₂.b S₂.hconj]
      _ = (S₂.a ^ m₁ * S₂.a ^ intSignAct n₁ m₂) * (S₂.b ^ n₁ * S₂.b ^ n₂) := by group
      _ = S₂.a ^ (m₁ + intSignAct n₁ m₂) * S₂.b ^ (n₁ + n₂) := by rw [← zpow_add, ← zpow_add]
  refine ⟨MulEquiv.mk (e₁.symm.trans e₂) ?_⟩
  intro x y
  rcases e₁.surjective x with ⟨p, rfl⟩
  rcases e₁.surjective y with ⟨q, rfl⟩
  change e₂ (e₁.symm (e₁ p * e₁ q)) = e₂ (e₁.symm (e₁ p)) * e₂ (e₁.symm (e₁ q))
  rw [hmul₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hmul₂]

/-- Part 3: Torsion-free boundary cone lift cannot invert `h` when `y^p = h^d` and `h^d ≠ 1`. -/
theorem torsion_free_cone_no_inversion
    (G : Type*) [Group G]
    (htf : ∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (h y : G) (p : ℕ) (d : ℤ) (_hp : 2 ≤ p) (hrel : y ^ p = h ^ d)
    (_hact : y * h * y⁻¹ = h ∨ y * h * y⁻¹ = h⁻¹) (hinv : y * h * y⁻¹ = h⁻¹) :
    h ^ d = 1 := by
  have hconj_hd : y * h ^ d * y⁻¹ = (h ^ d)⁻¹ := by
    have h1 : y * h ^ d * y⁻¹ = (y * h * y⁻¹) ^ d := by simp
    rw [h1, hinv, inv_zpow]
  have hcomm : y * y ^ p * y⁻¹ = y ^ p := by group
  rw [hrel] at hcomm
  have hsq : (h ^ d) ^ 2 = 1 := by
    calc (h ^ d) ^ 2 = h ^ d * h ^ d := sq _
      _ = h ^ d * (y * h ^ d * y⁻¹) := by rw [hcomm]
      _ = h ^ d * (h ^ d)⁻¹ := by rw [hconj_hd]
      _ = 1 := mul_inv_cancel _
  exact htf (h ^ d) 2 (by decide) hsq

/-- Part 4: Elementary Nielsen moves reduce any sign vector `ε : SignVector ℓ` to all `true`
or a single `false` at index `0`. -/
private lemma signNielsen_symm {ℓ : ℕ} {ε₁ ε₂ : SignVector ℓ}
    (h : SignNielsenEquiv ε₁ ε₂) : SignNielsenEquiv ε₂ ε₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hstep_symm : ∀ {a b : SignVector ℓ}, SignNielsenStep a b → SignNielsenStep b a := by
      intro a b hs
      cases hs with
      | swap i j =>
        have hback : (fun k => a (Equiv.swap i j (Equiv.swap i j k))) = a := by
          funext k; simp
        simpa [hback] using SignNielsenStep.swap (fun k => a (Equiv.swap i j k)) i j
      | mul i j hij =>
        have hback : (fun k => if k = j then
            ((if i = j then (a i == a j) else a i) == (if j = j then (a i == a j) else a j))
            else (if k = j then (a i == a j) else a k)) = a := by
          funext k
          by_cases hkj : k = j
          · subst hkj
            simp only [ite_true, hij, ite_false]
            cases a i <;> cases a k <;> rfl
          · simp [hkj]
        have hstep := SignNielsenStep.mul
          (fun k => if k = j then (a i == a j) else a k) i j hij
        rw [hback] at hstep
        exact hstep
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hstep_symm hstep)) ih

private lemma signNielsen_clear_above {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∀ (m : ℕ), m ≤ ℓ → ∀ (ε : SignVector ℓ),
      ε ⟨0, hℓ⟩ = false →
      (∀ k : Fin ℓ, m ≤ k.1 → k.1 ≠ 0 → ε k = true) →
      SignNielsenEquiv ε (canonicalSignVector ℓ true) := by
  intro m
  induction m with
  | zero =>
    intro _ ε h0 hrest
    have heq : ε = canonicalSignVector ℓ true := by
      funext k
      by_cases hk0 : k.1 = 0
      · have hk : k = ⟨0, hℓ⟩ := Fin.ext hk0
        rw [hk, h0]
        simp [canonicalSignVector]
      · rw [hrest k (Nat.zero_le _) hk0]
        simp [canonicalSignVector, hk0]
    rw [heq]; exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro hm ε h0 hrest
    by_cases hm0 : m = 0
    · subst hm0
      have heq : ε = canonicalSignVector ℓ true := by
        funext k
        by_cases hk0 : k.1 = 0
        · have hk : k = ⟨0, hℓ⟩ := Fin.ext hk0
          rw [hk, h0]
          simp [canonicalSignVector]
        · rw [hrest k (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)) hk0]
          simp [canonicalSignVector, hk0]
      rw [heq]; exact Relation.ReflTransGen.refl
    · let jm : Fin ℓ := ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩
      by_cases hval : ε jm = true
      · apply ih (Nat.le_of_succ_le hm) ε h0
        intro k hk hk0
        by_cases hkm : k.1 = m
        · have : k = jm := Fin.ext hkm
          rw [this, hval]
        · exact hrest k (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk (Ne.symm hkm))) hk0
      · have hfalse : ε jm = false := Bool.eq_false_iff.mpr hval
        have hne : (⟨0, hℓ⟩ : Fin ℓ) ≠ jm := by
          intro h
          have := congrArg Fin.val h
          exact hm0 this.symm
        let ε' : SignVector ℓ := fun k => if k = jm then (ε ⟨0, hℓ⟩ == ε jm) else ε k
        have hstep : SignNielsenStep ε ε' := SignNielsenStep.mul ε ⟨0, hℓ⟩ jm hne
        have h0' : ε' ⟨0, hℓ⟩ = false := by
          simp [ε', hne, h0]
        have hrest' : ∀ k : Fin ℓ, m ≤ k.1 → k.1 ≠ 0 → ε' k = true := by
          intro k hk hk0
          by_cases hkm : k = jm
          · subst hkm
            simp [ε', h0, hfalse]
          · have hkn : k.1 ≠ m := fun h => hkm (Fin.ext h)
            simp only [ε', hkm, ite_false]
            exact hrest k (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk (Ne.symm hkn))) hk0
        exact Relation.ReflTransGen.head hstep (ih (Nat.le_of_succ_le hm) ε' h0' hrest')

theorem sign_nielsen_equiv_of_iff_all_true (ℓ : ℕ) (ε₁ ε₂ : SignVector ℓ)
    (hiff : (∀ j, ε₁ j = true) ↔ (∀ j, ε₂ j = true)) :
    SignNielsenEquiv ε₁ ε₂ := by
  by_cases hall : ∀ j, ε₁ j = true
  · have hall2 := hiff.mp hall
    have heq : ε₁ = ε₂ := funext (fun j => by rw [hall j, hall2 j])
    rw [heq]; exact Relation.ReflTransGen.refl
  · have hall2 : ¬ ∀ j, ε₂ j = true := fun h => hall (hiff.mpr h)
    have hto_canon : ∀ ε : SignVector ℓ, (¬ ∀ j, ε j = true) →
        SignNielsenEquiv ε (canonicalSignVector ℓ true) := by
      intro ε hnot
      have hex : ∃ j : Fin ℓ, ε j = false := by
        by_contra hnone
        apply hnot
        intro j
        cases h : ε j
        · exact (hnone ⟨j, h⟩).elim
        · rfl
      rcases hex with ⟨j, hj⟩
      have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      let ε' : SignVector ℓ := fun k => ε (Equiv.swap ⟨0, hℓ⟩ j k)
      have hstep : SignNielsenStep ε ε' := SignNielsenStep.swap ε ⟨0, hℓ⟩ j
      have h0' : ε' ⟨0, hℓ⟩ = false := by simp [ε', hj]
      exact Relation.ReflTransGen.head hstep
        (signNielsen_clear_above hℓ ℓ (le_refl ℓ) ε' h0' (fun k hk _ => (Nat.not_lt.mpr hk k.isLt).elim))
    exact Relation.ReflTransGen.trans (hto_canon ε₁ hall)
      (signNielsen_symm (hto_canon ε₂ hall2))

theorem boundary_cone_cyclicity_and_sign_norm_proof :
    (∀ (G : Type*) [Group G], IsResiduallyFinite G →
      (∀ (Q : Type) [Group Q] [Finite Q] (φ : G →* Q) (x y : G), φ x * φ y = φ y * φ x) →
      ∀ x y : G, x * y = y * x) ∧
    (∀ (G₁ G₂ : Type*) [Group G₁] [Group G₂],
      IsSplitInversionZByZ G₁ → IsSplitInversionZByZ G₂ → Nonempty (G₁ ≃* G₂)) ∧
    (∀ (G : Type*) [Group G],
      (∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) →
      ∀ (h y : G) (p : ℕ) (d : ℤ), 2 ≤ p → y ^ p = h ^ d →
        (y * h * y⁻¹ = h ∨ y * h * y⁻¹ = h⁻¹) →
        y * h * y⁻¹ = h⁻¹ → h ^ d = 1) ∧
    (∀ (ℓ : ℕ) (ε₁ ε₂ : SignVector ℓ),
      ((∀ j, ε₁ j = true) ↔ (∀ j, ε₂ j = true)) →
      SignNielsenEquiv ε₁ ε₂) :=
  ⟨comm_of_rf_and_finite_quotients_comm,
   iso_of_split_inversion_z_by_z,
   torsion_free_cone_no_inversion,
   sign_nielsen_equiv_of_iff_all_true⟩

/-! ### Unconditional Free-Abelian Profinite Recognition (`HasSameFiniteQuotientSet G ℤ^r`) -/

private lemma fg_zpow (r : ℕ) : Group.FG (Fin r → Multiplicative ℤ) := by
  classical
  let gen : Finset (Fin r → Multiplicative ℤ) :=
    Finset.univ.image (fun i : Fin r => Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)))
  refine Group.fg_iff.mpr ⟨(gen : Set _), ?_, gen.finite_toSet⟩
  rw [eq_top_iff]
  intro f _
  have hf : f = ∏ i : Fin r, (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))) ^ (Multiplicative.toAdd (f i)) := by
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · change f j = ((Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin r → Multiplicative ℤ) j) ^
        (Multiplicative.toAdd (f j))
      rw [Pi.mulSingle_eq_same]
      apply Multiplicative.toAdd.injective
      simp
    · intro b _ hbj; simp [Pi.mulSingle_eq_of_ne (Ne.symm hbj)]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hf]
  refine Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ ?_ _
  exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem iso_zpow_of_sameFiniteQuotientSet_zpow
    (G : Type) [Group G] [Group.FG G] (hRF : IsResiduallyFinite G) (r : ℕ)
    (hsame : HasSameFiniteQuotientSet G (Fin r → Multiplicative ℤ)) :
    Nonempty (G ≃* (Fin r → Multiplicative ℤ)) := by
  have : Group.FG (Fin r → Multiplicative ℤ) := fg_zpow r
  have hcomm : ∀ x y : G, x * y = y * x := by
    apply comm_of_rf_and_finite_quotients_comm G hRF
    intro Q _ _ φ x y
    have : Finite φ.range := inferInstance
    obtain ⟨ψ, hψ⟩ := (hsame φ.range).mp ⟨φ.rangeRestrict, φ.rangeRestrict_surjective⟩
    obtain ⟨a, ha⟩ := hψ (φ.rangeRestrict x)
    obtain ⟨b, hb⟩ := hψ (φ.rangeRestrict y)
    have h1 : (ψ a).1 * (ψ b).1 = (ψ b).1 * (ψ a).1 := by
      have : ψ (a * b) = ψ (b * a) := by rw [mul_comm]
      simpa only [map_mul, Subgroup.coe_mul] using congrArg Subtype.val this
    have hax : (ψ a).1 = φ x := congrArg Subtype.val ha
    have hby : (ψ b).1 = φ y := congrArg Subtype.val hb
    rwa [hax, hby] at h1
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  have hcard : ∀ (p : ℕ) [Fact p.Prime], Nat.card (G →* Multiplicative (ZMod p)) = p ^ r := by
    intro p hp
    have h1 := hom_card_eq_of_same_finite_quotient_set hsame (Multiplicative (ZMod p))
    rw [h1]
    let e : ((Fin r → Multiplicative ℤ) →* Multiplicative (ZMod p)) ≃ (Fin r → ZMod p) :=
      { toFun := fun φ i => Multiplicative.toAdd (φ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))))
        invFun := fun v =>
          { toFun := fun f =>
              Multiplicative.ofAdd (∑ i : Fin r, ((Multiplicative.toAdd (f i) : ℤ) : ZMod p) * v i)
            map_one' := by simp
            map_mul' := fun f g => by
              simp only [Pi.mul_apply, toAdd_mul, Int.cast_add, add_mul, Finset.sum_add_distrib, ofAdd_add] }
        left_inv := fun φ => by
          apply MonoidHom.ext
          intro f
          have hf : f = ∏ i : Fin r,
              (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))) ^ (Multiplicative.toAdd (f i)) := by
            funext j
            rw [Finset.prod_apply, Finset.prod_eq_single j]
            · change f j = ((Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin r → Multiplicative ℤ) j) ^
                (Multiplicative.toAdd (f j))
              rw [Pi.mulSingle_eq_same]
              apply Multiplicative.toAdd.injective; simp
            · intro b _ hbj; simp [Pi.mulSingle_eq_of_ne (Ne.symm hbj)]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          conv_rhs => rw [hf]
          simp only [map_prod, map_zpow, MonoidHom.coe_mk, OneHom.coe_mk]
          apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, toAdd_prod, toAdd_zpow]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [zsmul_eq_mul]
        right_inv := fun v => by
          funext j
          simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj
            have hne : (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin r → Multiplicative ℤ) b = 1 :=
              Pi.mulSingle_eq_of_ne hbj _
            simp [hne]
          · intro hj; exact (hj (Finset.mem_univ j)).elim }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact fg_commGroup_iso_zpow_of_prime_hom_card r hcard

/-! ### Theorem 5.1 Proof -/

theorem thm_boundary_proof (B : BoundarySeifertSystem) :
    Nonempty (B.G ≃* B.Pi) := by
  cases hcase : B.case with
  | solidOrThickenedTorus =>
    rcases B.hcase_torus hcase with ⟨r, _, ⟨ePi⟩⟩
    have hsame_zpow : HasSameFiniteQuotientSet B.G (Fin r → Multiplicative ℤ) := by
      intro Q _ _
      rw [B.hsame_quot Q]
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f.comp ePi.symm.toMonoidHom, hf.comp ePi.symm.surjective⟩
      · rintro ⟨g, hg⟩
        exact ⟨g.comp ePi.toMonoidHom, hg.comp ePi.surjective⟩
    rcases iso_zpow_of_sameFiniteQuotientSet_zpow B.G B.hG_RF r hsame_zpow with ⟨eG⟩
    exact ⟨eG.trans ePi.symm⟩
  | kleinBottleBundle =>
    rcases B.hcase_klein hcase with ⟨⟨sPi⟩, ⟨sG⟩⟩
    exact iso_of_split_inversion_z_by_z B.G B.Pi sG sPi
  | hyperbolicVirtuallyFree =>
    rcases B.hcase_virtually_free hcase with ⟨a, ℓ, p, εG, εPi, ⟨eG⟩, ⟨ePi⟩, hiff⟩
    have hne : SignNielsenEquiv εG εPi := sign_nielsen_equiv_of_iff_all_true ℓ εG εPi hiff
    rcases boundarySeifertGroup_iso_of_signNielsenEquiv p hne with ⟨eMid⟩
    exact ⟨eG.trans (eMid.trans ePi.symm)⟩

end BridsonSeifertProfinite.Proofs
