-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Proofs.BoundaryPresentedCore
public import BridsonSeifertProfinite.Proofs.ProfiniteGrothendieckCore
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### 1. Complete Lemma 4.2: Free-Base Splitting & Finite-Index Normal-Core Lifting to Ambient `G` -/

/-- Unconditional Lemma 4.2 finite separation over a free base `FreeGroup ι`:
any central extension `1 → K → E → FreeGroup ι → 1` splits, so every homomorphism
`qK : K →* Multiplicative A` into a finite abelian group extends to `Φ : E →* Multiplicative A`
with `∀ k : K, Φ k.1 = 1 ↔ qK k = 1`. -/
theorem free_central_ext_finite_sep {E ι : Type} [Group E]
    (K : Subgroup E) (hK_cent : ∀ k ∈ K, ∀ e : E, e * k = k * e)
    (π : E →* FreeGroup ι) (hπ_surj : Function.Surjective π) (hπ_ker : π.ker = K)
    (A : Type) [AddCommGroup A] [Finite A]
    (qK : K →* Multiplicative A) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (Φ : E →* Q),
      ∀ k : K, Φ k.1 = 1 ↔ qK k = 1 := by
  have hlift_ex : ∀ i : ι, ∃ e : E, π e = FreeGroup.of i := fun i => hπ_surj (FreeGroup.of i)
  let s : FreeGroup ι →* E := FreeGroup.lift fun i => Classical.choose (hlift_ex i)
  have hπs : π.comp s = MonoidHom.id (FreeGroup ι) := by
    apply FreeGroup.ext_hom; intro i
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, s, FreeGroup.lift_apply_of]
    exact Classical.choose_spec (hlift_ex i)
  have hπs_apply : ∀ w : FreeGroup ι, π (s w) = w := fun w =>
    congrArg (fun f : FreeGroup ι →* FreeGroup ι => f w) hπs
  have hmemK : ∀ e : E, (s (π e))⁻¹ * e ∈ K := by
    intro e
    rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, hπs_apply, inv_mul_cancel]
  let Φ : E →* Multiplicative A :=
    { toFun := fun e => qK ⟨(s (π e))⁻¹ * e, hmemK e⟩
      map_one' := by
        have h1 : (⟨(s (π 1))⁻¹ * 1, hmemK 1⟩ : K) = 1 := Subtype.ext (by simp)
        rw [h1, map_one]
      map_mul' := fun e₁ e₂ => by
        have hmul : (⟨(s (π (e₁ * e₂)))⁻¹ * (e₁ * e₂), hmemK (e₁ * e₂)⟩ : K) =
            ⟨(s (π e₁))⁻¹ * e₁, hmemK e₁⟩ * ⟨(s (π e₂))⁻¹ * e₂, hmemK e₂⟩ := by
          apply Subtype.ext
          change (s (π (e₁ * e₂)))⁻¹ * (e₁ * e₂) = ((s (π e₁))⁻¹ * e₁) * ((s (π e₂))⁻¹ * e₂)
          rw [map_mul, map_mul, mul_inv_rev]
          have hc := hK_cent ((s (π e₁))⁻¹ * e₁) (hmemK e₁) (s (π e₂))⁻¹
          calc (s (π e₂))⁻¹ * (s (π e₁))⁻¹ * (e₁ * e₂)
              = (s (π e₂))⁻¹ * ((s (π e₁))⁻¹ * e₁) * e₂ := by group
            _ = ((s (π e₁))⁻¹ * e₁) * (s (π e₂))⁻¹ * e₂ := by rw [hc]
            _ = ((s (π e₁))⁻¹ * e₁) * ((s (π e₂))⁻¹ * e₂) := by group
        rw [hmul, map_mul] }
  have : Finite (Multiplicative A) := Finite.of_equiv A Multiplicative.ofAdd
  refine ⟨Multiplicative A, inferInstance, inferInstance, Φ, fun k => ?_⟩
  have hΦk : Φ k.1 = qK k := by
    have hπk : π k.1 = 1 := MonoidHom.mem_ker.mp (by rw [hπ_ker]; exact k.2)
    have heq : (⟨(s (π k.1))⁻¹ * k.1, hmemK k.1⟩ : K) = k := by
      apply Subtype.ext; simp [hπk]
    change qK ⟨(s (π k.1))⁻¹ * k.1, hmemK k.1⟩ = qK k
    rw [heq]
  rw [hΦk]

/-- Finite-index normal-core lifting step of Lemma 4.2:
if `E ≤ G` has finite index and `Φ : E →* Q` maps into a finite group `Q`, then taking the
normal core of `Φ.ker` in `G` produces a finite-index normal subgroup `N ◁ G` such that
`N ∩ E ≤ Φ.ker`. -/
theorem finite_index_normal_core_of_subgroup_sep {G : Type} [Group G]
    (E : Subgroup G) [E.FiniteIndex]
    (Q : Type) [Group Q] [Finite Q] (Φ : E →* Q) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ∀ k : E, k.1 ∈ (N : Subgroup G) → Φ k = 1 := by
  let L : Subgroup G := Φ.ker.map E.subtype
  have hLE : L ≤ E := by rintro _ ⟨a, _, rfl⟩; exact a.2
  have : Finite (E ⧸ Φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective Φ)
  have : Φ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : L.FiniteIndex := by
    have hrel := Subgroup.relIndex_mul_index hLE
    have hsub : L.subgroupOf E = Φ.ker := by
      ext ⟨y, hy⟩
      simp only [L, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
        MonoidHom.mem_ker, Subtype.exists]
      exact ⟨fun ⟨_, _, h1, h2⟩ => by subst h2; exact h1, fun h => ⟨y, hy, h, rfl⟩⟩
    rw [Subgroup.relIndex, hsub] at hrel
    have h1 : Φ.ker.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have h2 : E.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    exact ⟨by rw [← hrel]; exact mul_ne_zero h1 h2⟩
  let N_sub : Subgroup G := L.normalCore
  have : N_sub.Normal := Subgroup.normalCore_normal L
  have : N_sub.FiniteIndex := Subgroup.finiteIndex_normalCore L
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup N_sub, fun k hk => ?_⟩
  have hkL : k.1 ∈ L := Subgroup.normalCore_le L hk
  obtain ⟨a, ha_ker, ha_eq⟩ := hkL
  have hak : a = k := Subtype.ext ha_eq
  rw [← hak]
  exact MonoidHom.mem_ker.mp ha_ker

/-! ### 2. Theorem 2.1: Elementary Finite-2-Group Burnside–Schreier Bound -/

private lemma rank_le_of_sup_frattini_eq_top {P : Type*} [Group P] [Finite P]
    (S : Finset P) (hS : Subgroup.closure (S : Set P) ⊔ frattini P = ⊤) :
    Group.rank P ≤ S.card := by
  have htop : Subgroup.closure (S : Set P) = ⊤ := frattini_nongenerating hS
  exact Group.rank_le htop

private lemma iInf_ker_zmod2_le_frattini {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P) :
    (⨅ φ : P →* Multiplicative (ZMod 2), φ.ker) ≤ frattini P := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  rw [frattini, Order.radical]
  refine le_iInf₂ fun M hM => ?_
  have hidx2 : M.index = 2 := (IsPGroup.isCoatom_iff_index_eq_prime hP).mp hM
  have : M.Normal := Subgroup.normal_of_index_eq_two hidx2
  have hcard : Nat.card (P ⧸ M) = 2 := by rw [← Subgroup.index_eq_card, hidx2]
  have : Finite (P ⧸ M) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (P ⧸ M) := Fintype.ofFinite (P ⧸ M)
  have hfcard : Fintype.card (P ⧸ M) = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
  let ψ : (P ⧸ M) →* Multiplicative (ZMod 2) :=
    { toFun := fun q => if q = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp
      map_mul' := fun x y => by
        by_cases hx : x = 1
        · subst hx; simp
        · by_cases hy : y = 1
          · subst hy; simp
          · have hxy : x = y := by
              have hcard_pair : ({1, x} : Finset (P ⧸ M)).card = 2 :=
                Finset.card_pair (Ne.symm hx)
              have huniv : ({1, x} : Finset (P ⧸ M)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by rw [hcard_pair, hfcard])
              have hymem : y ∈ ({1, x} : Finset (P ⧸ M)) := by rw [huniv]; exact Finset.mem_univ y
              simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
              exact (hymem.resolve_left hy).symm
            subst hxy
            have hx2 : x * x = 1 := by
              have hpow := pow_card_eq_one (x := x)
              rw [hfcard, sq] at hpow
              exact hpow
            simp only [hx2, hx, ↓reduceIte]
            decide }
  let φ : P →* Multiplicative (ZMod 2) := ψ.comp (QuotientGroup.mk' M)
  have hker_le : φ.ker ≤ M := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    change ψ (QuotientGroup.mk' M x) = 1 at hx
    by_contra hxM
    have hq_ne : QuotientGroup.mk' M x ≠ 1 := fun h => hxM ((QuotientGroup.eq_one_iff x).mp h)
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, hq_ne, ↓reduceIte] at hx
    have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hx
    exact one_ne_zero h10
  exact le_trans (iInf_le (fun f : P →* Multiplicative (ZMod 2) => f.ker) φ) hker_le

/-- Finite Burnside basis upper bound for any finite `2`-group `P`:
if `Nat.card (P →* Multiplicative (ZMod 2)) = 2 ^ b`, then `Group.rank P ≤ b`. -/
theorem rank_le_b1F2_of_isPGroup_two {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (b : ℕ)
    (hb : Nat.card (P →* Multiplicative (ZMod 2)) = 2 ^ b) :
    Group.rank P ≤ b := by
  classical
  let N₂ : Subgroup P := ⨅ φ : P →* Multiplicative (ZMod 2), φ.ker
  have : N₂.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  let Q := P ⧸ N₂
  have : Finite Q := Quotient.finite _
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQ_sq : ∀ x : Q, x * x = 1 := by
    intro x
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective N₂ x
    change QuotientGroup.mk (p * p) = (1 : P ⧸ N₂)
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_iInf]
    intro φ
    rw [MonoidHom.mem_ker, map_mul]
    have h2 : ∀ y : Multiplicative (ZMod 2), y * y = 1 := by
      intro y
      change Multiplicative.ofAdd (Multiplicative.toAdd y + Multiplicative.toAdd y) =
        Multiplicative.ofAdd (0 : ZMod 2)
      congr 1
      exact (by decide : ∀ z : ZMod 2, z + z = 0) (Multiplicative.toAdd y)
    exact h2 (φ p)
  have hQ_comm : ∀ x y : Q, x * y = y * x := by
    intro x y
    have hx := hQ_sq x; have hy := hQ_sq y
    calc x * y = x * y * 1 := (mul_one _).symm
      _ = x * y * (y * x * (y * x)) := by rw [hQ_sq (y * x)]
      _ = (x * (y * y) * x) * (y * x) := by group
      _ = (x * 1 * x) * (y * x) := by rw [hy]
      _ = (x * x) * (y * x) := by rw [mul_one]
      _ = 1 * (y * x) := by rw [hx]
      _ = y * x := one_mul _
  -- Step A: Any independent finset S ⊆ Q extends any function S → Multiplicative (ZMod 2) to a hom on closure S!
  have hindep_hom : ∀ (S : Finset Q), (∀ x ∈ S, x ∉ Subgroup.closure ((S.erase x : Finset Q) : Set Q)) →
      ∀ (f : S → Multiplicative (ZMod 2)),
        ∃ ψ : Subgroup.closure (S : Set Q) →* Multiplicative (ZMod 2),
          ∀ x : S, ψ ⟨x.1, Subgroup.subset_closure x.2⟩ = f x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ f
      refine ⟨1, fun x => (Finset.notMem_empty x.1 x.2).elim⟩
    | @insert a T ha ih =>
      intro hindep f
      have hT_indep : ∀ x ∈ T, x ∉ Subgroup.closure ((T.erase x : Finset Q) : Set Q) := by
        intro x hx hmem
        apply hindep x (Finset.mem_insert_of_mem hx)
        refine Subgroup.closure_mono ?_ hmem
        intro y hy
        simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hy
        simp only [Finset.coe_erase, Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff,
          Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨Or.inr hy.1, hy.2⟩
      have ha_not : a ∉ Subgroup.closure (T : Set Q) := by
        have h1 := hindep a (Finset.mem_insert_self a T)
        simpa [Finset.erase_insert ha] using h1
      obtain ⟨ψT, hψT⟩ := ih hT_indep (fun x => f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
      have hmul_step : ∀ (e₁ e₂ : Bool) (t₁ t₂ : Subgroup.closure (T : Set Q)),
          ((if e₁ then a else 1) * t₁.1) * ((if e₂ then a else 1) * t₂.1) =
            (if xor e₁ e₂ then a else 1) * (t₁ * t₂).1 := by
        intro e₁ e₂ t₁ t₂
        cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
          Bool.xor_true, Bool.not_false, Bool.not_true, one_mul, Subgroup.coe_mul]
        · rw [← mul_assoc, hQ_comm t₁.1 a, mul_assoc]
        · rw [mul_assoc]
        · calc a * t₁.1 * (a * t₂.1) = a * (t₁.1 * a) * t₂.1 := by group
            _ = a * (a * t₁.1) * t₂.1 := by rw [hQ_comm t₁.1 a]
            _ = (a * a) * (t₁.1 * t₂.1) := by group
            _ = t₁.1 * t₂.1 := by rw [hQ_sq a, one_mul]
      have hsplit : ∀ y ∈ Subgroup.closure ((insert a T : Finset Q) : Set Q),
          ∃ (e : Bool) (t : Subgroup.closure (T : Set Q)),
            y = (if e then a else 1) * t.1 := by
        intro y hy
        refine Subgroup.closure_induction (p := fun y _ =>
            ∃ (e : Bool) (t : Subgroup.closure (T : Set Q)), y = (if e then a else 1) * t.1)
          ?_ ?_ ?_ ?_ hy
        · intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
          rcases hx with rfl | hxT
          · exact ⟨true, 1, by simp⟩
          · exact ⟨false, ⟨x, Subgroup.subset_closure hxT⟩, by simp⟩
        · exact ⟨false, 1, by simp⟩
        · rintro x₁ x₂ _ _ ⟨e₁, t₁, rfl⟩ ⟨e₂, t₂, rfl⟩
          exact ⟨xor e₁ e₂, t₁ * t₂, hmul_step e₁ e₂ t₁ t₂⟩
        · rintro x _ ⟨e, t, rfl⟩
          refine ⟨e, t⁻¹, ?_⟩
          have ha_inv : a⁻¹ = a := (eq_inv_of_mul_eq_one_left (hQ_sq a)).symm
          cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Subgroup.coe_inv]
          · rw [mul_inv_rev, ha_inv, hQ_comm t.1⁻¹ a]
      have huniq : ∀ (e₁ e₂ : Bool) (t₁ t₂ : Subgroup.closure (T : Set Q)),
          (if e₁ then a else 1) * t₁.1 = (if e₂ then a else 1) * t₂.1 → e₁ = e₂ ∧ t₁ = t₂ := by
        intro e₁ e₂ t₁ t₂ heq
        cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at heq
        · exact ⟨rfl, Subtype.ext heq⟩
        · exfalso; apply ha_not
          have haeq : a = t₁.1 * t₂.1⁻¹ := by rw [heq]; group
          rw [haeq]; exact Subgroup.mul_mem _ t₁.2 (Subgroup.inv_mem _ t₂.2)
        · exfalso; apply ha_not
          have haeq : a = t₂.1 * t₁.1⁻¹ := by rw [← heq]; group
          rw [haeq]; exact Subgroup.mul_mem _ t₂.2 (Subgroup.inv_mem _ t₁.2)
        · exact ⟨rfl, Subtype.ext (mul_left_cancel heq)⟩
      let fa : Multiplicative (ZMod 2) := f ⟨a, Finset.mem_insert_self a T⟩
      have hfa_sq : fa * fa = 1 := by
        change Multiplicative.ofAdd (Multiplicative.toAdd fa + Multiplicative.toAdd fa) =
          Multiplicative.ofAdd (0 : ZMod 2)
        congr 1
        exact (by decide : ∀ z : ZMod 2, z + z = 0) (Multiplicative.toAdd fa)
      let ψFun : Subgroup.closure ((insert a T : Finset Q) : Set Q) → Multiplicative (ZMod 2) :=
        fun y =>
          let e := Classical.choose (hsplit y.1 y.2)
          let t := Classical.choose (Classical.choose_spec (hsplit y.1 y.2))
          (if e then fa else 1) * ψT t
      have hψ_eq : ∀ (y : Subgroup.closure ((insert a T : Finset Q) : Set Q)) (e : Bool)
          (t : Subgroup.closure (T : Set Q)), y.1 = (if e then a else 1) * t.1 →
          ψFun y = (if e then fa else 1) * ψT t := by
        intro y e t heq
        let e0 := Classical.choose (hsplit y.1 y.2)
        let t0 := Classical.choose (Classical.choose_spec (hsplit y.1 y.2))
        have h0 : y.1 = (if e0 then a else 1) * t0.1 :=
          Classical.choose_spec (Classical.choose_spec (hsplit y.1 y.2))
        obtain ⟨rfl, rfl⟩ := huniq e0 e t0 t (h0.symm.trans heq)
        rfl
      let ψ : Subgroup.closure ((insert a T : Finset Q) : Set Q) →* Multiplicative (ZMod 2) :=
        { toFun := ψFun
          map_one' := by rw [hψ_eq 1 false 1 (by simp)]; simp
          map_mul' := fun y₁ y₂ => by
            obtain ⟨e₁, t₁, hy₁⟩ := hsplit y₁.1 y₁.2
            obtain ⟨e₂, t₂, hy₂⟩ := hsplit y₂.1 y₂.2
            have hmul : (y₁ * y₂).1 = (if xor e₁ e₂ then a else 1) * (t₁ * t₂).1 := by
              change y₁.1 * y₂.1 = _
              rw [hy₁, hy₂]
              exact hmul_step e₁ e₂ t₁ t₂
            rw [hψ_eq y₁ e₁ t₁ hy₁, hψ_eq y₂ e₂ t₂ hy₂, hψ_eq (y₁ * y₂) (xor e₁ e₂) (t₁ * t₂) hmul,
              map_mul]
            cases e₁ <;> cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
              Bool.xor_true, Bool.not_false, Bool.not_true, one_mul]
            · ac_rfl
            · ac_rfl
            · calc ψT t₁ * ψT t₂ = (fa * fa) * (ψT t₁ * ψT t₂) := by rw [hfa_sq, one_mul]
                _ = fa * ψT t₁ * (fa * ψT t₂) := by ac_rfl }
      refine ⟨ψ, fun x => ?_⟩
      have hx : x.1 = a ∨ x.1 ∈ T := Finset.mem_insert.mp x.2
      rcases hx with hxa | hxT
      · have heq : x = ⟨a, Finset.mem_insert_self a T⟩ := Subtype.ext hxa
        subst heq
        change ψFun ⟨a, _⟩ = fa
        rw [hψ_eq _ true 1 (by simp)]
        simp
      · change ψFun ⟨x.1, _⟩ = f x
        rw [hψ_eq _ false ⟨x.1, Subgroup.subset_closure hxT⟩ (by simp)]
        simp [hψT ⟨x.1, hxT⟩]
  -- Step B: Choose a generating finset S of Q of minimum cardinality (hence independent!)
  have hex_gen : ∃ k : ℕ, ∃ S : Finset Q, S.card = k ∧ Subgroup.closure (S : Set Q) = ⊤ :=
    ⟨Fintype.card Q, Finset.univ, rfl, by simp⟩
  let kmin := Nat.find hex_gen
  obtain ⟨S, hScard, hSgen⟩ := Nat.find_spec hex_gen
  have hSindep : ∀ x ∈ S, x ∉ Subgroup.closure ((S.erase x : Finset Q) : Set Q) := by
    intro x hx hmem
    have hgen' : Subgroup.closure ((S.erase x : Finset Q) : Set Q) = ⊤ := by
      rw [eq_top_iff, ← hSgen, Subgroup.closure_le]
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact hmem
      · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    have hpos : 0 < kmin := by
      have : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hlt : (S.erase x).card < kmin := by
      rw [Finset.card_erase_of_mem hx, hScard]
      exact Nat.sub_lt hpos Nat.zero_lt_one
    exact Nat.find_min hex_gen hlt ⟨S.erase x, rfl, hgen'⟩
  -- Step C: Inject (S → Multiplicative (ZMod 2)) into (P →* Multiplicative (ZMod 2)), giving kmin ≤ b!
  have hkmin_le : kmin ≤ b := by
    have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
    have : Finite (P →* Multiplicative (ZMod 2)) :=
      Finite.of_injective (fun φ : P →* Multiplicative (ZMod 2) => (φ : P → Multiplicative (ZMod 2)))
        (fun _ _ h => MonoidHom.ext fun x => congrFun h x)
    let extend : (S → Multiplicative (ZMod 2)) → (P →* Multiplicative (ZMod 2)) := fun f =>
      let ψ := Classical.choose (hindep_hom S hSindep f)
      let topEq : Q →* Subgroup.closure (S : Set Q) :=
        { toFun := fun q => ⟨q, by rw [hSgen]; trivial⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      (ψ.comp topEq).comp (QuotientGroup.mk' N₂)
    have hext_inj : Function.Injective extend := by
      intro f₁ f₂ heq
      funext x
      obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective N₂ x.1
      have h1 := congrArg (fun m : P →* Multiplicative (ZMod 2) => m p) heq
      have hspec1 := Classical.choose_spec (hindep_hom S hSindep f₁) x
      have hspec2 := Classical.choose_spec (hindep_hom S hSindep f₂) x
      have hL : extend f₁ p = f₁ x := by
        dsimp only [extend, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
        simp_rw [hp]
        exact hspec1
      have hR : extend f₂ p = f₂ x := by
        dsimp only [extend, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
        simp_rw [hp]
        exact hspec2
      rw [← hL, ← hR, h1]
    have hcard_le_hom : Nat.card (S → Multiplicative (ZMod 2)) ≤
        Nat.card (P →* Multiplicative (ZMod 2)) :=
      Nat.card_le_card_of_injective extend hext_inj
    have hcard_S : Nat.card (S → Multiplicative (ZMod 2)) = 2 ^ kmin := by
      let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hScard]
      have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      rw [h2]
    rw [hcard_S, hb] at hcard_le_hom
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard_le_hom
  -- Step D: Lift S to T ⊆ P of size ≤ kmin generating P mod N₂ (hence mod frattini P)!
  let liftFn : Q → P := fun q => Classical.choose (QuotientGroup.mk'_surjective N₂ q)
  have hliftFn : ∀ q : Q, QuotientGroup.mk' N₂ (liftFn q) = q :=
    fun q => Classical.choose_spec (QuotientGroup.mk'_surjective N₂ q)
  let T : Finset P := S.image liftFn
  have hT_sup : Subgroup.closure (T : Set P) ⊔ frattini P = ⊤ := by
    have hsupN : Subgroup.closure (T : Set P) ⊔ N₂ = ⊤ := by
      rw [eq_top_iff]
      intro p _
      have hq : QuotientGroup.mk' N₂ p ∈ Subgroup.closure (S : Set Q) := by rw [hSgen]; trivial
      have hmap : (Subgroup.closure (T : Set P)).map (QuotientGroup.mk' N₂) =
          Subgroup.closure (S : Set Q) := by
        rw [MonoidHom.map_closure]
        congr 1
        ext q
        simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; rw [hliftFn]; exact hs
        · intro hqS; exact ⟨liftFn q, ⟨q, hqS, rfl⟩, hliftFn q⟩
      rw [← hmap] at hq
      obtain ⟨t, ht, htp⟩ := hq
      have hdiff : t⁻¹ * p ∈ N₂ := by
        have h1 : (QuotientGroup.mk (t⁻¹ * p) : P ⧸ N₂) = 1 := by
          change QuotientGroup.mk' N₂ (t⁻¹ * p) = 1
          rw [map_mul, map_inv, htp, inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hp_eq : p = t * (t⁻¹ * p) := by group
      rw [hp_eq]
      have hleL : Subgroup.closure (T : Set P) ≤ Subgroup.closure (T : Set P) ⊔ N₂ := le_sup_left
      have hleR : N₂ ≤ Subgroup.closure (T : Set P) ⊔ N₂ := le_sup_right
      exact Subgroup.mul_mem _ (hleL ht) (hleR hdiff)
    rw [eq_top_iff, ← hsupN]
    exact sup_le_sup_left (iInf_ker_zmod2_le_frattini hP) _
  have hrank : Group.rank P ≤ T.card := rank_le_of_sup_frattini_eq_top T hT_sup
  have hTcard : T.card ≤ kmin := le_trans Finset.card_image_le (le_of_eq hScard)
  exact le_trans hrank (le_trans hTcard hkmin_le)

/-- **Unconditional Theorem 2.1 Finite-2-Group Burnside–Schreier Bound:**
For ANY finitely generated group `B'` and normal subgroup `H ◁ B'` of `2`-power index
`H.index = 2 ^ m`, if `Nat.card (B' →* Multiplicative (ZMod 2)) = 2 ^ bB` and
`Nat.card (H →* Multiplicative (ZMod 2)) = 2 ^ bH`, then **`bH ≤ H.index * bB`**! -/
theorem two_power_index_b1F2_le_mul {B' : Type} [Group B'] [Group.FG B']
    (H : Subgroup B') [H.Normal] (m : ℕ) (hidx : H.index = 2 ^ m)
    (bB bH : ℕ)
    (hbB : Nat.card (B' →* Multiplicative (ZMod 2)) = 2 ^ bB)
    (hbH : Nat.card (H →* Multiplicative (ZMod 2)) = 2 ^ bH) :
    bH ≤ H.index * bB := by
  classical
  have : H.FiniteIndex := ⟨by rw [hidx]; exact pow_ne_zero m (by decide)⟩
  have : Group.FG H := Subgroup.fg_of_index_ne_zero H
  let NH : Subgroup H := ⨅ φ : H →* Multiplicative (ZMod 2), φ.ker
  have : NH.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  let N : Subgroup B' := NH.map H.subtype
  have hNH_char : ∀ (e : H ≃* H), NH.map e.toMonoidHom = NH := by
    intro e
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe] at hx
      rw [Subgroup.mem_iInf] at hx ⊢
      intro φ
      exact MonoidHom.mem_ker.mp (hx (φ.comp e.toMonoidHom))
    · intro x hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      rw [Subgroup.mem_iInf] at hx
      rw [SetLike.mem_coe, Subgroup.mem_iInf]
      intro φ
      exact MonoidHom.mem_ker.mp (hx (φ.comp e.symm.toMonoidHom))
  have hN_normal : N.Normal := by
    constructor
    intro n hn g
    obtain ⟨x, hx, rfl⟩ := hn
    let conjH : H ≃* H :=
      { toFun := fun y => ⟨g * y.1 * g⁻¹, Subgroup.Normal.conj_mem ‹H.Normal› y.1 y.2 g⟩
        invFun := fun y => ⟨g⁻¹ * y.1 * g, by
          simpa using Subgroup.Normal.conj_mem ‹H.Normal› y.1 y.2 g⁻¹⟩
        left_inv := fun y => Subtype.ext (by group)
        right_inv := fun y => Subtype.ext (by group)
        map_mul' := fun y₁ y₂ => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hx' : conjH x ∈ NH := by
      rw [← hNH_char conjH]
      exact ⟨x, hx, rfl⟩
    exact ⟨conjH x, hx', rfl⟩
  have hN_le_H : N ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hfin_HomH : Finite (H →* Multiplicative (ZMod 2)) :=
    finite_hom_of_fg_finite H (Multiplicative (ZMod 2))
  let evH : (H ⧸ NH) →* ((H →* Multiplicative (ZMod 2)) → Multiplicative (ZMod 2)) :=
    QuotientGroup.lift NH
      { toFun := fun x φ => φ x
        map_one' := by funext φ; simp
        map_mul' := fun x y => by funext φ; simp }
      (fun x hx => by
        funext φ
        have := Subgroup.mem_iInf.mp hx φ
        exact MonoidHom.mem_ker.mp this)
  have hevH_inj : Function.Injective evH := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective NH q
    change (QuotientGroup.mk x : H ⧸ NH) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_iInf]
    intro φ
    exact MonoidHom.mem_ker.mpr (congrFun hq φ)
  have : Finite (H ⧸ NH) := Finite.of_injective evH hevH_inj
  have hP_HNH : IsPGroup 2 (H ⧸ NH) := by
    intro q
    refine ⟨1, ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective NH q
    rw [pow_one]
    change (QuotientGroup.mk (x ^ 2) : H ⧸ NH) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_iInf]
    intro φ
    rw [MonoidHom.mem_ker, map_pow, sq]
    change Multiplicative.ofAdd (Multiplicative.toAdd (φ x) + Multiplicative.toAdd (φ x)) =
      Multiplicative.ofAdd (0 : ZMod 2)
    congr 1
    exact (by decide : ∀ z : ZMod 2, z + z = 0) (Multiplicative.toAdd (φ x))
  let P := B' ⧸ N
  let H' : Subgroup P := H.map (QuotientGroup.mk' N)
  have hH'_iso : Nonempty ((H ⧸ NH) ≃* H') := by
    let f : H →* H' :=
      { toFun := fun x => ⟨QuotientGroup.mk' N x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hf_ker : f.ker = NH := by
      ext x
      simp only [MonoidHom.mem_ker, f, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
        OneMemClass.coe_one, N]
      have hq1 : QuotientGroup.mk' N x.1 = 1 ↔ x.1 ∈ N := QuotientGroup.eq_one_iff x.1
      rw [hq1]
      exact ⟨fun ⟨y, hy, hyx⟩ => by have : y = x := Subtype.ext hyx; rwa [← this],
        fun hx => ⟨x, hx, rfl⟩⟩
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hf_ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)⟩
  rcases hH'_iso with ⟨eH'⟩
  have : Finite H' := Finite.of_equiv (H ⧸ NH) eH'.toEquiv
  have hP_H' : IsPGroup 2 H' := hP_HNH.of_equiv eH'
  have hH'_idx : H'.index = H.index := by
    have hcomap : H'.comap (QuotientGroup.mk' N) = H := by
      ext x
      simp only [Subgroup.mem_comap, H', Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hdiff : y⁻¹ * x ∈ N := by
          have h1 : (QuotientGroup.mk (y⁻¹ * x) : B' ⧸ N) = 1 := by
            change QuotientGroup.mk' N (y⁻¹ * x) = 1
            rw [map_mul, map_inv, hxy, inv_mul_cancel]
          exact (QuotientGroup.eq_one_iff _).mp h1
        have hx : x = y * (y⁻¹ * x) := by group
        rw [hx]
        exact H.mul_mem hy (hN_le_H hdiff)
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [← hcomap, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
  have : H'.FiniteIndex := ⟨by rw [hH'_idx, hidx]; exact pow_ne_zero m (by decide)⟩
  have hcard_P : Nat.card P = Nat.card H' * H'.index :=
    (Subgroup.card_mul_index H').symm
  have : Finite P := by
    have h1 : 0 < Nat.card H' := Nat.card_pos
    have h2 : 0 < H'.index := by rw [hH'_idx, hidx]; positivity
    exact Nat.finite_of_card_ne_zero (by rw [hcard_P]; exact Nat.ne_of_gt (Nat.mul_pos h1 h2))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨kH, hkH⟩ := hP_H'.exists_card_eq
  have hP_2 : IsPGroup 2 P := by
    rw [IsPGroup.iff_card]
    refine ⟨kH + m, ?_⟩
    rw [hcard_P, hkH, hH'_idx, hidx, pow_add]
  have hhom_P : Nat.card (P →* Multiplicative (ZMod 2)) = 2 ^ bB := by
    rw [← hbB]
    refine Nat.card_congr
      { toFun := fun ψ => ψ.comp (QuotientGroup.mk' N)
        invFun := fun φ => QuotientGroup.lift N φ (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := hx
          have := Subgroup.mem_iInf.mp hy (φ.comp H.subtype)
          exact MonoidHom.mem_ker.mp this)
        left_inv := fun ψ => by
          apply MonoidHom.ext; intro q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
          rfl
        right_inv := fun φ => by ext x; rfl }
  have hbH_le_rankH' : bH ≤ Group.rank H' := by
    have hhom_H' : Nat.card (H' →* Multiplicative (ZMod 2)) = 2 ^ bH := by
      rw [← hbH]
      have eq1 : (H' →* Multiplicative (ZMod 2)) ≃ ((H ⧸ NH) →* Multiplicative (ZMod 2)) :=
        { toFun := fun ψ => ψ.comp eH'.toMonoidHom
          invFun := fun φ => φ.comp eH'.symm.toMonoidHom
          left_inv := fun ψ => by ext x; simp
          right_inv := fun φ => by ext x; simp }
      have eq2 : ((H ⧸ NH) →* Multiplicative (ZMod 2)) ≃ (H →* Multiplicative (ZMod 2)) :=
        { toFun := fun ψ => ψ.comp (QuotientGroup.mk' NH)
          invFun := fun φ => QuotientGroup.lift NH φ (fun x hx =>
            MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hx φ))
          left_inv := fun ψ => by
            apply MonoidHom.ext; intro q
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective NH q; rfl
          right_inv := fun φ => by ext x; rfl }
      exact Nat.card_congr (eq1.trans eq2)
    obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec H'
    have hinj : Function.Injective (fun (ψ : H' →* Multiplicative (ZMod 2)) (s : S) => ψ s.1) := by
      intro ψ₁ ψ₂ heq
      apply MonoidHom.ext; intro x
      have hx : x ∈ Subgroup.closure (S : Set H') := by rw [hSgen]; trivial
      refine Subgroup.closure_induction (p := fun y _ => ψ₁ y = ψ₂ y) ?_ ?_ ?_ ?_ hx
      · intro y hy; exact congrFun heq ⟨y, hy⟩
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro a _ ha; simp [ha]
    have hle := Nat.card_le_card_of_injective _ hinj
    let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
    rw [hhom_H', Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hScard] at hle
    have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [h2] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hrankP : Group.rank P ≤ bB := rank_le_b1F2_of_isPGroup_two hP_2 bB hhom_P
  have hschreier : Group.rank H' ≤ H'.index * Group.rank P := Subgroup.rank_le_index_mul_rank H'
  rw [hH'_idx] at hschreier
  exact le_trans hbH_le_rankH' (le_trans hschreier (Nat.mul_le_mul_left H.index hrankP))

/-! ### 3. Theorem 2.1: Concrete Finite Presentation `J ↠ A₀` Preserving `b₁(B'; 𝔽₂) = b₁(B; 𝔽₂)` -/

/-- **Unconditional Theorem 2.1 Finite Presentation Preserving `b₁(B; 𝔽₂)` (Section 2, Theorem 2.1):**
For ANY finitely generated group `A₀` and ANY finite-index subgroup `B ≤ A₀`, there exist a
finite generating rank `n : ℕ`, a finite relator set `R_fin : Finset (FreeGroup (Fin n))`,
and a surjection `p : PresentedGroup (R_fin : Set (FreeGroup (Fin n))) →* A₀` such that the
preimage `B' = B.comap p` has an EXPLICIT bijection
`(B →* Multiplicative (ZMod 2)) ≃ (B' →* Multiplicative (ZMod 2))` (so `b₁(B'; 𝔽₂) = b₁(B; 𝔽₂)`
and `J = PresentedGroup (R_fin : Set (FreeGroup (Fin n)))` is finitely presented)! -/
theorem exists_fp_surj_preserving_b1F2 {A₀ : Type} [Group A₀] [hFG : Group.FG A₀]
    (B : Subgroup A₀) [B.FiniteIndex] :
    ∃ (n : ℕ) (R_fin : Finset (FreeGroup (Fin n)))
      (p : PresentedGroup (R_fin : Set (FreeGroup (Fin n))) →* A₀),
      Function.Surjective p ∧
      Nonempty ((B →* Multiplicative (ZMod 2)) ≃
        ((B.comap p) →* Multiplicative (ZMod 2))) := by
  classical
  -- 1. Pick a finite generating set S of A₀ and form FreeGroup (Fin n) ↠ A₀
  obtain ⟨n, S, hScard, hS_gen⟩ := Group.fg_iff'.mp hFG
  let eS : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let π₀ : FreeGroup (Fin n) →* A₀ := FreeGroup.lift fun i => (eS i).1
  have hπ₀_surj : Function.Surjective π₀ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hS_gen, Subgroup.closure_le]
    intro a ha
    refine ⟨FreeGroup.of (eS.symm ⟨a, ha⟩), ?_⟩
    simp [π₀]
  -- 2. Pull back B to B̃ = B.comap π₀ ≤ FreeGroup (Fin n): finite index ⇒ finitely generated ⇒ finite Hom(B̃, C₂)!
  let Btilde : Subgroup (FreeGroup (Fin n)) := B.comap π₀
  have : Group.FG (FreeGroup (Fin n)) :=
    Group.fg_iff.mpr ⟨Set.range FreeGroup.of, by
      rw [eq_top_iff]; intro x _
      exact FreeGroup.induction_on x (Subgroup.one_mem _)
        (fun i => Subgroup.subset_closure ⟨i, rfl⟩)
        (fun i _ => Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩))
        (fun _ _ ha hb => Subgroup.mul_mem _ ha hb),
      Set.finite_range _⟩
  have : Btilde.FiniteIndex := by
    have hidx : Btilde.index = B.index := Subgroup.index_comap_of_surjective B hπ₀_surj
    exact ⟨by rw [hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have : Group.FG Btilde := Subgroup.fg_of_index_ne_zero Btilde
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have : Finite (Btilde →* Multiplicative (ZMod 2)) :=
    finite_hom_of_fg_finite Btilde (Multiplicative (ZMod 2))
  let _ : Fintype (Btilde →* Multiplicative (ZMod 2)) := Fintype.ofFinite _
  -- 3. For every φ : B̃ →* C₂ that does NOT kill π₀.ker, pick ONE witness r_φ ∈ π₀.ker with φ r_φ ≠ 1!
  have hker_le : π₀.ker ≤ Btilde := fun w hw => by
    change π₀ w ∈ B
    rw [MonoidHom.mem_ker.mp hw]
    exact B.one_mem
  let badHoms : Finset (Btilde →* Multiplicative (ZMod 2)) :=
    Finset.univ.filter fun φ => ∃ w : FreeGroup (Fin n), ∃ hw : w ∈ π₀.ker, φ ⟨w, hker_le hw⟩ ≠ 1
  let witness : (Btilde →* Multiplicative (ZMod 2)) → FreeGroup (Fin n) := fun φ =>
    if h : ∃ w : FreeGroup (Fin n), ∃ hw : w ∈ π₀.ker, φ ⟨w, hker_le hw⟩ ≠ 1
    then Classical.choose h
    else 1
  let R_fin : Finset (FreeGroup (Fin n)) := badHoms.image witness
  have hR_sub : ∀ r ∈ (R_fin : Set (FreeGroup (Fin n))), π₀ r = 1 := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_image] at hr
    rcases hr with ⟨φ, hφ, rfl⟩
    have hcond : ∃ w : FreeGroup (Fin n), ∃ hw : w ∈ π₀.ker, φ ⟨w, hker_le hw⟩ ≠ 1 :=
      (Finset.mem_filter.mp hφ).2
    dsimp only [witness]
    simp only [hcond, ↓reduceDIte]
    exact MonoidHom.mem_ker.mp (Classical.choose (Classical.choose_spec hcond))
  -- 4. Define J = PresentedGroup R_fin and p : J →* A₀ factoring π₀
  let J := PresentedGroup (R_fin : Set (FreeGroup (Fin n)))
  let p : J →* A₀ := PresentedGroup.toGroup (f := fun i => (eS i).1) hR_sub
  have hp_comp : p.comp (PresentedGroup.mk (R_fin : Set (FreeGroup (Fin n)))) = π₀ := by
    apply FreeGroup.ext_hom; intro i
    simp only [MonoidHom.comp_apply, π₀, FreeGroup.lift_apply_of]
    exact PresentedGroup.toGroup.of hR_sub
  have hp_surj : Function.Surjective p := by
    intro a
    obtain ⟨w, rfl⟩ := hπ₀_surj a
    refine ⟨PresentedGroup.mk _ w, ?_⟩
    exact congrArg (fun f : FreeGroup (Fin n) →* A₀ => f w) hp_comp
  -- 5. Construct the explicit bijection (B →* C₂) ≃ (B.comap p →* C₂)!
  let pB : B.comap p →* B :=
    { toFun := fun x => ⟨p x.1, x.2⟩
      map_one' := Subtype.ext (map_one p)
      map_mul' := fun x y => Subtype.ext (map_mul p x.1 y.1) }
  have hpB_surj : Function.Surjective pB := by
    rintro ⟨b, hb⟩
    obtain ⟨j, hj⟩ := hp_surj b
    refine ⟨⟨j, by change p j ∈ B; rw [hj]; exact hb⟩, Subtype.ext hj⟩
  -- Every ψ : B.comap p →* C₂ kills pB.ker!
  have hkill_ker : ∀ (ψ : B.comap p →* Multiplicative (ZMod 2)) (x : B.comap p),
      pB x = 1 → ψ x = 1 := by
    intro ψ x hx
    -- Pull ψ back along qB : Btilde →* B.comap p
    let qB : Btilde →* B.comap p :=
      { toFun := fun w => ⟨PresentedGroup.mk _ w.1, by
          change p (PresentedGroup.mk _ w.1) ∈ B
          have h1 := congrArg (fun f : FreeGroup (Fin n) →* A₀ => f w.1) hp_comp
          change p (PresentedGroup.mk _ w.1) = π₀ w.1 at h1
          rw [h1]; exact w.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun u v => Subtype.ext (map_mul _ _ _) }
    let φ : Btilde →* Multiplicative (ZMod 2) := ψ.comp qB
    -- φ kills every element of R_fin!
    have hφ_kills_R : ∀ (r : FreeGroup (Fin n)) (hr : r ∈ R_fin),
        φ ⟨r, hker_le (MonoidHom.mem_ker.mpr (hR_sub r hr))⟩ = 1 := by
      intro r hr
      have hmk1 : PresentedGroup.mk (R_fin : Set (FreeGroup (Fin n))) r = 1 :=
        PresentedGroup.one_of_mem hr
      have hq1 : qB ⟨r, hker_le (MonoidHom.mem_ker.mpr (hR_sub r hr))⟩ = 1 :=
        Subtype.ext hmk1
      change ψ (qB _) = 1
      rw [hq1, map_one]
    -- Hence φ cannot lie in badHoms, so φ kills ALL of π₀.ker!
    have hφ_kills_K : ∀ (w : FreeGroup (Fin n)) (hw : w ∈ π₀.ker), φ ⟨w, hker_le hw⟩ = 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨w, hw, hne⟩ := hnot
      have hbad : φ ∈ badHoms := Finset.mem_filter.mpr ⟨Finset.mem_univ φ, ⟨w, hw, hne⟩⟩
      have hmemR : witness φ ∈ R_fin := Finset.mem_image.mpr ⟨φ, hbad, rfl⟩
      have h0 := hφ_kills_R (witness φ) hmemR
      have hcond : ∃ w : FreeGroup (Fin n), ∃ hw : w ∈ π₀.ker, φ ⟨w, hker_le hw⟩ ≠ 1 :=
        ⟨w, hw, hne⟩
      have hne_w : φ ⟨witness φ, hker_le (MonoidHom.mem_ker.mpr (hR_sub (witness φ) hmemR))⟩ ≠ 1 := by
        have hspec := Classical.choose_spec (Classical.choose_spec hcond)
        have hw_eq : witness φ = Classical.choose hcond := by
          dsimp only [witness]; simp only [hcond, ↓reduceDIte]
        have hsub : (⟨witness φ, hker_le (MonoidHom.mem_ker.mpr (hR_sub (witness φ) hmemR))⟩ : Btilde) =
            ⟨Classical.choose hcond, hker_le (Classical.choose (Classical.choose_spec hcond))⟩ :=
          Subtype.ext hw_eq
        rw [hsub]
        exact hspec
      exact hne_w h0
    -- Lift x.1 ∈ J to w ∈ FreeGroup (Fin n); since p x.1 = 1, w ∈ π₀.ker!
    obtain ⟨w, hw_mk⟩ := PresentedGroup.mk_surjective (R_fin : Set (FreeGroup (Fin n))) x.1
    have hw_ker : w ∈ π₀.ker := by
      rw [MonoidHom.mem_ker]
      have h1 := congrArg (fun f : FreeGroup (Fin n) →* A₀ => f w) hp_comp
      change p (PresentedGroup.mk _ w) = π₀ w at h1
      rw [← h1, hw_mk]
      exact congrArg Subtype.val hx
    have hqx : qB ⟨w, hker_le hw_ker⟩ = x := Subtype.ext hw_mk
    rw [← hqx]
    exact hφ_kills_K w hw_ker
  -- Now descend every ψ : B.comap p →* C₂ uniquely along surjective pB!
  let fwd : (B →* Multiplicative (ZMod 2)) → (B.comap p →* Multiplicative (ZMod 2)) :=
    fun η => η.comp pB
  let bwd : (B.comap p →* Multiplicative (ZMod 2)) → (B →* Multiplicative (ZMod 2)) := fun ψ =>
    { toFun := fun b => ψ (Classical.choose (hpB_surj b))
      map_one' := hkill_ker ψ _ (Classical.choose_spec (hpB_surj 1))
      map_mul' := fun b₁ b₂ => by
        let x₁ := Classical.choose (hpB_surj b₁)
        let x₂ := Classical.choose (hpB_surj b₂)
        let x₁₂ := Classical.choose (hpB_surj (b₁ * b₂))
        have hdiff : pB ((x₁ * x₂)⁻¹ * x₁₂) = 1 := by
          rw [map_mul, map_inv, map_mul, Classical.choose_spec (hpB_surj b₁),
            Classical.choose_spec (hpB_surj b₂), Classical.choose_spec (hpB_surj (b₁ * b₂)),
            inv_mul_cancel]
        have hψ0 := hkill_ker ψ _ hdiff
        rw [map_mul, map_inv, map_mul] at hψ0
        exact (eq_of_inv_mul_eq_one hψ0).symm }
  refine ⟨n, R_fin, p, hp_surj, ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun η => by
      apply MonoidHom.ext; intro b
      change η (pB (Classical.choose (hpB_surj b))) = η b
      rw [Classical.choose_spec (hpB_surj b)]
    right_inv := fun ψ => by
      apply MonoidHom.ext; intro x
      change ψ (Classical.choose (hpB_surj (pB x))) = ψ x
      have hdiff : pB (x⁻¹ * Classical.choose (hpB_surj (pB x))) = 1 := by
        rw [map_mul, map_inv, Classical.choose_spec (hpB_surj (pB x)), inv_mul_cancel]
      have hψ0 := hkill_ker ψ _ hdiff
      rw [map_mul, map_inv] at hψ0
      exact (eq_of_inv_mul_eq_one hψ0).symm }⟩⟩

end BridsonSeifertProfinite.Proofs
