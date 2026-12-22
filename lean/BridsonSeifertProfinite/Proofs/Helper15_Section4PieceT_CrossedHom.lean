-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
public import BridsonSeifertProfinite.Proofs.Section4Main
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 15: Section 4 Piece A (Arithmetic) + Piece T (Crossed-Hom Comparison, No Double Cover)

Proves both Piece A and Piece T, comparing any two closed orientable Seifert symbols `S₁, S₂`
(orientable or nonorientable base) directly without an index-2 Reidemeister–Schreier double-cover
isomorphism:
1. `SeifertSymbol.clearedEuler` and `seifert_match_of_finite_levels` (Piece A, proved without
   inputs).
2. Orientation character `seifertOriChar : SeifertGroup S →* ℤˣ` and the finite crossed-hom
   target `SignedSemidirect M = M ⋊ ℤˣ`.
3. `seifert_compare_via_crossed_hom` (Piece T + Piece A, proved without inputs). -/

/-- Cleared integer Euler numerator `d * b + ∑ (d / p_i) * q_i` where `d = S.lcmOrders`. -/
def _root_.BridsonSeifertProfinite.SeifertSymbol.clearedEuler (S : SeifertSymbol) : ℤ :=
  (S.lcmOrders : ℤ) * S.b + ∑ i : Fin S.cones.length,
    ((S.lcmOrders / (S.cones.get i).p : ℕ) : ℤ) * ((S.cones.get i).q : ℤ)

/-! ### Arithmetic lemmas for Piece A -/

private lemma lcmOrders_dvd_of_forall (S : SeifertSymbol) (m : ℕ)
    (h : ∀ i, (S.cones.get i).p ∣ m) : S.lcmOrders ∣ m := by
  have h' : ∀ c ∈ S.cones, c.p ∣ m := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact h i
  unfold SeifertSymbol.lcmOrders
  generalize S.cones = L at h'
  induction L with
  | nil => exact one_dvd _
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact Nat.lcm_dvd (h' a (by simp)) (ih fun c hc => h' c (by simp [hc]))

private lemma coprime_lcmOrders_of_forall (S : SeifertSymbol) (m : ℕ)
    (h : ∀ i, Nat.Coprime m (S.cones.get i).p) : Nat.Coprime m S.lcmOrders := by
  have h' : ∀ c ∈ S.cones, Nat.Coprime m c.p := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact h i
  unfold SeifertSymbol.lcmOrders
  generalize S.cones = L at h'
  induction L with
  | nil => exact Nat.coprime_one_right _
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      ((h' a (by simp)).mul_right (ih fun c hc => h' c (by simp [hc])))

private lemma cone_order_dvd (S : SeifertSymbol) (i : Fin S.cones.length) :
    (S.cones.get i).p ∣ S.lcmOrders := dvd_lcmOrders_of_mem (List.get_mem _ _)

private lemma lcmOrders_eq_of_match {S₁ S₂ : SeifertSymbol}
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (horders : ∀ i, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p) :
    S₂.lcmOrders = S₁.lcmOrders := by
  apply Nat.dvd_antisymm
  · refine lcmOrders_dvd_of_forall _ _ fun j => ?_
    have h := horders (σ.symm j)
    rw [σ.apply_symm_apply] at h
    rw [h]
    exact cone_order_dvd S₁ _
  · refine lcmOrders_dvd_of_forall _ _ fun i => ?_
    rw [← horders i]
    exact cone_order_dvd S₂ _

private lemma clearedEuler_cast (S : SeifertSymbol) :
    (S.clearedEuler : ℚ) = (S.lcmOrders : ℚ) * (-S.eulerNumber) :=
  (cleared_euler_eq_int S).symm

private lemma clearedEuler_eq_zero_iff (S : SeifertSymbol) :
    S.clearedEuler = 0 ↔ S.eulerNumber = 0 := by
  have hd : (S.lcmOrders : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmOrders_pos S).ne'
  rw [← Int.cast_eq_zero (α := ℚ), clearedEuler_cast]
  simp [hd]

private lemma cones_map_perm {α : Type*} {S₁ S₂ : SeifertSymbol}
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length) (f g : ConeData → α)
    (h : ∀ i, g (S₂.cones.get (σ i)) = f (S₁.cones.get i)) :
    List.Perm (S₁.cones.map f) (S₂.cones.map g) := by
  have hof : ∀ (L : List ConeData) (w : ConeData → α),
      L.map w = List.ofFn fun i => w (L.get i) := by
    intro L w
    exact List.ext_getElem (by simp) (fun i _ _ => by simp)
  have hperm : ∀ {m n : ℕ} (τ : Fin m ≃ Fin n) (u : Fin m → α) (v : Fin n → α),
      (∀ i, v (τ i) = u i) → List.Perm (List.ofFn u) (List.ofFn v) := by
    intro m n τ u v huv
    obtain rfl : m = n := by simpa using Fintype.card_congr τ
    obtain rfl : u = v ∘ τ := funext fun i => (huv i).symm
    exact Equiv.Perm.ofFn_comp_perm τ v
  rw [hof, hof]
  exact hperm σ _ _ h

private lemma dvd_sub_of_scaled_eq {d : ℕ} {E : ℤ} (hE : E ≠ 0) {x y : ℤ}
    (h : (x : ZMod (d * E.natAbs)) * (E : ZMod (d * E.natAbs)) =
      (y : ZMod (d * E.natAbs)) * (E : ZMod (d * E.natAbs))) : (d : ℤ) ∣ x - y := by
  have h0 : (((x - y) * E : ℤ) : ZMod (d * E.natAbs)) = 0 := by
    push_cast
    linear_combination h
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have h2 : (d : ℤ) * E ∣ (x - y) * E := by
    refine dvd_trans ?_ h1
    rw [Nat.cast_mul]
    exact mul_dvd_mul_left _ (Int.dvd_natAbs.mpr dvd_rfl)
  exact Int.dvd_of_mul_dvd_mul_right hE h2

/-- Reduce a cone congruence modulo `n` to a congruence modulo a divisor `p` of `n`. -/
private lemma cone_congr_mod {n p q q' : ℕ} (hpn : p ∣ n) {lam kap s : ZMod n}
    (h : lam * (q : ZMod n) = kap * (q' : ZMod n) + (p : ZMod n) * s) :
    ZMod.castHom hpn (ZMod p) lam * (q : ZMod p) =
      ZMod.castHom hpn (ZMod p) kap * (q' : ZMod p) := by
  have h1 := congrArg (ZMod.castHom hpn (ZMod p)) h
  simpa only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero] using h1

/-- From an equality of cleared Euler numbers up to a sign `e`, the scaling unit agrees with
`e * κ` modulo every cone order, so the cone residues agree up to the same sign. -/
private lemma residue_eq_of_scaled {d p q q' : ℕ} (hpd : p ∣ d) {E e : ℤ} (hE : E ≠ 0)
    (lam : (ZMod (d * E.natAbs))ˣ) (kap s : ZMod (d * E.natAbs))
    (hcone : (lam : ZMod (d * E.natAbs)) * (q : ZMod (d * E.natAbs)) =
      kap * (q' : ZMod (d * E.natAbs)) + (p : ZMod (d * E.natAbs)) * s)
    (he : e * e = 1)
    (hE' : (lam : ZMod (d * E.natAbs)) * (E : ZMod (d * E.natAbs)) =
      kap * ((e * E : ℤ) : ZMod (d * E.natAbs))) :
    (q : ZMod p) = (e : ZMod p) * (q' : ZMod p) := by
  have hpn : p ∣ d * E.natAbs := hpd.mul_right _
  have hcong := cone_congr_mod hpn hcone
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (lam : ZMod (d * E.natAbs))
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective kap
  have hdvd : (d : ℤ) ∣ x - y * e := by
    apply dvd_sub_of_scaled_eq hE
    rw [hx]
    push_cast at hE' ⊢
    rw [hy, hE']
    ring
  have hxy : (x : ZMod p) = (y : ZMod p) * (e : ZMod p) := by
    have h1 : ((x - y * e : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr hpd) hdvd)
    push_cast at h1
    exact sub_eq_zero.mp h1
  have hee : (e : ZMod p) * (e : ZMod p) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) he
  have hunit : IsUnit (ZMod.castHom hpn (ZMod p) (lam : ZMod (d * E.natAbs))) :=
    lam.isUnit.map _
  apply hunit.mul_left_cancel
  rw [hcong, ← hx, ← hy, map_intCast, map_intCast, hxy]
  linear_combination (-(y : ZMod p) * (q' : ZMod p)) * hee

private lemma nat_eq_of_cast_eq {p q q' : ℕ} (hq : q < p) (hq' : q' < p)
    (h : (q : ZMod p) = (q' : ZMod p)) : q = q' := by
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rwa [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h1

/-- **Step 1 (Piece A — Pure Arithmetic, 100% Unconditional, Orientable & Nonorientable):** -/
theorem seifert_match_of_finite_levels
    (S₁ S₂ : SeifertSymbol) (hbase : S₁.base = S₂.base)
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (horders : ∀ i, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p)
    (hfwd : ∀ n : ℕ, 0 < n → ∃ (lam : (ZMod n)ˣ) (κ : ZMod n),
      (∀ i, ∃ s : ZMod n,
        (lam : ZMod n) * ((S₁.cones.get i).q : ZMod n) =
          κ * ((S₂.cones.get (σ i)).q : ZMod n) + ((S₁.cones.get i).p : ZMod n) * s) ∧
      (lam : ZMod n) * (S₁.clearedEuler : ZMod n) = κ * (S₂.clearedEuler : ZMod n))
    (hbwd : ∀ n : ℕ, 0 < n → ∃ (lam : (ZMod n)ˣ) (κ : ZMod n),
      (lam : ZMod n) * (S₂.clearedEuler : ZMod n) = κ * (S₁.clearedEuler : ZMod n)) :
    (S₁.eulerNumber ≠ 0 → S₁.DiscreteEquiv S₂) ∧
    (S₁.eulerNumber = 0 → S₁.CommonUnitRelated S₂) := by
  have hd_pos : 0 < S₁.lcmOrders := lcmOrders_pos S₁
  have hdQ : (S₁.lcmOrders : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd₂ : S₂.lcmOrders = S₁.lcmOrders := lcmOrders_eq_of_match σ horders
  have hE₁ := clearedEuler_cast S₁
  have hE₂ := clearedEuler_cast S₂
  rw [hd₂] at hE₂
  have habs : S₁.clearedEuler = S₂.clearedEuler ∨ S₁.clearedEuler = -S₂.clearedEuler := by
    refine int_eq_or_neg_of_unit_mod_eq _ _ fun n hn => ⟨?_, hbwd n hn⟩
    obtain ⟨lam, κ, -, h⟩ := hfwd n hn
    exact ⟨lam, κ, h⟩
  constructor
  · intro hne
    have hE_ne : S₁.clearedEuler ≠ 0 := fun h => hne ((clearedEuler_eq_zero_iff S₁).mp h)
    obtain ⟨lam, κ, hcone, hscale⟩ := hfwd (S₁.lcmOrders * S₁.clearedEuler.natAbs)
      (Nat.mul_pos hd_pos (Int.natAbs_pos.mpr hE_ne))
    rcases habs with heq | hneg
    · have hperm : List.Perm S₁.conePairs S₂.conePairs := by
        refine cones_map_perm σ _ _ fun i => ?_
        obtain ⟨s, hs⟩ := hcone i
        have h1 := residue_eq_of_scaled (e := 1) (cone_order_dvd S₁ i) hE_ne lam κ s hs
          (by norm_num) (by rw [one_mul]; rw [← heq] at hscale; exact hscale)
        rw [Int.cast_one, one_mul] at h1
        have hlt := (S₂.cones.get (σ i)).hq_lt
        rw [horders i] at hlt
        exact Prod.ext (horders i) (nat_eq_of_cast_eq (S₁.cones.get i).hq_lt hlt h1).symm
      refine ⟨hbase, Or.inl ⟨(eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm).mp ?_, hperm⟩⟩
      have h1 : (S₁.lcmOrders : ℚ) * (-S₁.eulerNumber) = (S₁.lcmOrders : ℚ) * (-S₂.eulerNumber) := by
        rw [← hE₁, ← hE₂, heq]
      exact neg_injective (mul_left_cancel₀ hdQ h1)
    · have hperm : List.Perm S₁.negate.conePairs S₂.conePairs := by
        rw [conePairs_negate_eq]
        refine cones_map_perm σ _ _ fun i => ?_
        obtain ⟨s, hs⟩ := hcone i
        have h1 := residue_eq_of_scaled (e := -1) (cone_order_dvd S₁ i) hE_ne lam κ s hs
          (by norm_num) (by
            rw [hscale, show (-1 : ℤ) * S₁.clearedEuler = S₂.clearedEuler by omega])
        have hlt := (S₂.cones.get (σ i)).hq_lt
        rw [horders i] at hlt
        have hlt₁ := (S₁.cones.get i).hq_lt
        have hpos₁ := (S₁.cones.get i).hq_pos
        refine Prod.ext (horders i) (nat_eq_of_cast_eq hlt (Nat.sub_lt (by omega) hpos₁) ?_)
        rw [Nat.cast_sub hlt₁.le, ZMod.natCast_self, h1]
        push_cast
        ring
      refine ⟨hbase, Or.inr ⟨(eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm).mp ?_, hperm⟩⟩
      rw [eulerNumber_negate]
      have h1 : (S₁.lcmOrders : ℚ) * (-S₁.eulerNumber) = (S₁.lcmOrders : ℚ) * S₂.eulerNumber := by
        rw [← hE₁, hneg, Int.cast_neg, hE₂]
        ring
      exact mul_left_cancel₀ hdQ h1
  · intro h0
    have hE₁0 : S₁.clearedEuler = 0 := (clearedEuler_eq_zero_iff S₁).mpr h0
    have h0' : S₂.eulerNumber = 0 := by
      apply (clearedEuler_eq_zero_iff S₂).mp
      rcases habs with h | h <;> omega
    obtain ⟨lam, κ, hcone, -⟩ := hfwd S₁.lcmOrders hd_pos
    have : NeZero S₁.lcmOrders := ⟨hd_pos.ne'⟩
    have hcong : ∀ i, _ := fun i => cone_congr_mod (cone_order_dvd S₁ i) (hcone i).choose_spec
    have hqunit : ∀ i, IsUnit (((S₁.cones.get i).q : ℕ) : ZMod (S₁.cones.get i).p) := fun i =>
      (ZMod.isUnit_iff_coprime _ _).mpr (S₁.cones.get i).hcoprime.symm
    have hκunit : ∀ i, IsUnit (ZMod.castHom (cone_order_dvd S₁ i) (ZMod (S₁.cones.get i).p) κ) := by
      intro i
      refine isUnit_of_mul_isUnit_left (y := ((S₂.cones.get (σ i)).q : ZMod (S₁.cones.get i).p)) ?_
      rw [← hcong i]
      exact (lam.isUnit.map _).mul (hqunit i)
    have hκ_cop : Nat.Coprime κ.val S₁.lcmOrders := by
      refine coprime_lcmOrders_of_forall S₁ _ fun i => ?_
      rw [← ZMod.isUnit_iff_coprime]
      have h1 := hκunit i
      rwa [← ZMod.natCast_zmod_val κ, map_natCast] at h1
    set κu : (ZMod S₁.lcmOrders)ˣ := ZMod.unitOfCoprime _ hκ_cop with hκu
    have hκu_val : (κu : ZMod S₁.lcmOrders) = κ := by
      rw [hκu, ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    refine ⟨hbase, h0, h0', ((lam * κu⁻¹ : (ZMod S₁.lcmOrders)ˣ) : ZMod S₁.lcmOrders).val,
      ZMod.val_coe_unit_coprime _, ?_⟩
    refine (cones_map_perm σ _ _ fun i => ?_).symm
    have hlt := (S₂.cones.get (σ i)).hq_lt
    rw [horders i] at hlt
    have hp_pos : 0 < (S₁.cones.get i).p := lt_trans Nat.zero_lt_one (S₁.cones.get i).hp
    refine Prod.ext (horders i) (nat_eq_of_cast_eq hlt (Nat.mod_lt _ hp_pos) ?_)
    rw [ZMod.natCast_mod, Nat.cast_mul]
    apply (hκunit i).mul_left_cancel
    rw [← hcong i, ← mul_assoc]
    congr 1
    rw [← map_natCast (ZMod.castHom (cone_order_dvd S₁ i) (ZMod (S₁.cones.get i).p)),
      ZMod.natCast_zmod_val, ← map_mul]
    congr 1
    rw [← hκu_val, ← Units.val_mul]
    congr 1
    rw [mul_comm lam, mul_inv_cancel_left]

/-- Orientation character `ε : SeifertGroup S →* ℤˣ` sending `.crosscap j ↦ -1` and all other
generators (`h`, `a i`, `surfU j`, `surfV j`) to `+1`. -/
def seifertOriChar (S : SeifertSymbol) : SeifertGroup S →* ℤˣ :=
  PresentedGroup.toGroup (f := fun g : SeifertGen S =>
    match g with
    | .crosscap _ => -1
    | _ => 1) (by
    rintro r hr
    cases hr with
    | coneComm i => simp
    | conePow i => simp
    | surfUComm j => simp
    | surfVComm j => simp
    | crosscapInv j => simp
    | surfRel =>
      simp only [map_mul, seifertSurfaceWord, map_list_prod, List.map_ofFn, Function.comp_def,
        map_inv, map_pow, map_zpow, FreeGroup.lift_apply_of]
      have h1 : ∀ l : List ℤˣ, (∀ x ∈ l, x = 1) → l.prod = 1 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.prod_cons, hl a (by simp), one_mul]
          exact ih fun x hx => hl x (by simp [hx])
      rw [h1 _ (by intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; simp),
          h1 _ (by intro x hx; rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; simp),
          h1 _ (by intro x hx; rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; simp)]
      simp)

/-- Continuous extension of `seifertOriChar S` to `completion (SeifertGroup S) →* ℤˣ`. -/
noncomputable def seifertProfOriChar (S : SeifertSymbol) :
    completion (GrpCat.of (SeifertGroup S)) →* ℤˣ :=
  letI : TopologicalSpace ℤˣ := ⊥
  haveI : DiscreteTopology ℤˣ := ⟨rfl⟩
  haveI : IsTopologicalGroup ℤˣ := {}
  haveI : CompactSpace ℤˣ := Finite.compactSpace
  haveI : TotallyDisconnectedSpace ℤˣ := inferInstance
  profHom (lift (P := ProfiniteGrp.of ℤˣ) (GrpCat.ofHom (seifertOriChar S)))

/-- Finite semidirect product `M ⋊ ℤˣ` (where `-1` acts by negation on the additive abelian
group `M`), used to encode crossed homomorphisms `D(xy) = D(x) + ε(x) D(y)` as ordinary
group homomorphisms into a finite group. -/
@[ext]
structure SignedSemidirect (M : Type*) where
  val : M
  sign : ℤˣ

instance instGroupSignedSemidirect {M : Type*} [AddCommGroup M] :
    Group (SignedSemidirect M) where
  mul x y := ⟨x.val + (x.sign : ℤ) • y.val, x.sign * y.sign⟩
  one := ⟨0, 1⟩
  inv x := ⟨-((x.sign : ℤ) • x.val), x.sign⁻¹⟩
  mul_assoc a b c := by
    apply SignedSemidirect.ext
    · change a.val + (a.sign : ℤ) • b.val + ((a.sign * b.sign : ℤˣ) : ℤ) • c.val =
        a.val + (a.sign : ℤ) • (b.val + (b.sign : ℤ) • c.val)
      rw [smul_add, smul_smul, Units.val_mul, add_assoc]
    · exact mul_assoc a.sign b.sign c.sign
  one_mul a := by
    apply SignedSemidirect.ext
    · change 0 + (1 : ℤ) • a.val = a.val; simp
    · exact one_mul a.sign
  mul_one a := by
    apply SignedSemidirect.ext
    · change a.val + (a.sign : ℤ) • 0 = a.val; simp
    · exact mul_one a.sign
  inv_mul_cancel a := by
    apply SignedSemidirect.ext
    · change -((a.sign : ℤ) • a.val) + ((a.sign⁻¹ : ℤˣ) : ℤ) • a.val = 0
      have hs : (a.sign⁻¹ : ℤˣ) = a.sign := by
        rcases Int.units_eq_one_or a.sign with h | h <;> rw [h] <;> decide
      rw [hs, neg_add_cancel]
    · exact inv_mul_cancel a.sign

/-- Completed fibre + cone-conjugacy datum between two Seifert symbols `S₁, S₂` (orientable OR
nonorientable!) for a profinite completion isomorphism `Φ` respecting `seifertProfOriChar`. -/
def HasCrossedCompletionConeMatch (S₁ S₂ : SeifertSymbol)
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (Φ : completion (GrpCat.of (SeifertGroup S₁)) ≅ completion (GrpCat.of (SeifertGroup S₂))) : Prop :=
  (∀ x : completion (GrpCat.of (SeifertGroup S₁)),
    seifertProfOriChar S₂ ((profHom Φ.hom) x) = seifertProfOriChar S₁ x) ∧
  (∀ (n : ℕ), 0 < n →
    ∃ (lam : (ZMod n)ˣ) (k m : Fin S₁.cones.length → ℤ)
      (g : Fin S₁.cones.length → completion (GrpCat.of (SeifertGroup S₂))),
      let H₂ := Subgroup.topologicalClosure
        ((Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S₂))).map
          (eta (GrpCat.of (SeifertGroup S₂))).hom)
      (∃ w ∈ H₂, (profHom Φ.hom) ((eta (GrpCat.of (SeifertGroup S₁))).hom (PresentedGroup.of .h)) =
        ((eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of .h)) ^ (lam.val.val) * w ^ n) ∧
      (∀ i : Fin S₁.cones.length, ∃ w ∈ H₂,
        (profHom Φ.hom) ((eta (GrpCat.of (SeifertGroup S₁))).hom (PresentedGroup.of (.a i))) =
          g i *
            (((eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of (.a (σ i)))) ^ (k i) *
             ((eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of .h)) ^ (m i)) *
            (g i)⁻¹ * w ^ n) ∧
      (∀ i : Fin S₁.cones.length,
        let eps_g : ℤ := (seifertProfOriChar S₂ (g i) : ℤ)
        (((S₁.cones.get i).p : ℤ) * (eps_g * m i) : ZMod n) =
          ((eps_g * k i : ℤ) : ZMod n) * ((S₂.cones.get (σ i)).q : ZMod n) -
            (lam : ZMod n) * ((S₁.cones.get i).q : ZMod n)))

/-! ### The finite level quotient and the crossed homomorphism into it -/

private lemma signed_mul_def {M : Type*} [AddCommGroup M] (x y : SignedSemidirect M) :
    x * y = ⟨x.val + (x.sign : ℤ) • y.val, x.sign * y.sign⟩ := rfl

private lemma signed_one_def {M : Type*} [AddCommGroup M] :
    (1 : SignedSemidirect M) = ⟨0, 1⟩ := rfl

/-- Sign projection `M ⋊ ℤˣ → ℤˣ`. -/
private def signedSign (M : Type*) [AddCommGroup M] : SignedSemidirect M →* ℤˣ where
  toFun x := x.sign
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Translation subgroup inclusion `M → M ⋊ ℤˣ`. -/
private def signedTrans (M : Type*) [AddCommGroup M] :
    Multiplicative M →* SignedSemidirect M where
  toFun v := ⟨v.toAdd, 1⟩
  map_one' := rfl
  map_mul' v w := by
    rw [signed_mul_def]
    simp

private lemma signedTrans_injective (M : Type*) [AddCommGroup M] :
    Function.Injective (signedTrans M) := fun v w h => by
  have h1 := congrArg SignedSemidirect.val h
  exact Multiplicative.toAdd.injective h1

private lemma eq_signedTrans_of_sign {M : Type*} [AddCommGroup M] {x : SignedSemidirect M}
    (h : x.sign = 1) : x = signedTrans M (Multiplicative.ofAdd x.val) :=
  SignedSemidirect.ext rfl h

private lemma signed_sq_of_sign {M : Type*} [AddCommGroup M] {x : SignedSemidirect M}
    (h : x.sign = -1) : x ^ 2 = 1 := by
  rw [pow_two, signed_mul_def, signed_one_def, h]
  simp

private lemma signed_commutator_of_sign {M : Type*} [AddCommGroup M] {x y : SignedSemidirect M}
    (hx : x.sign = 1) (hy : y.sign = 1) : x * y * x⁻¹ * y⁻¹ = 1 := by
  rw [eq_signedTrans_of_sign hx, eq_signedTrans_of_sign hy, ← map_mul, mul_comm, map_mul]
  group

private lemma signed_conj_trans {M : Type*} [AddCommGroup M] (x : SignedSemidirect M) (v : M) :
    x * signedTrans M (Multiplicative.ofAdd v) * x⁻¹ =
      signedTrans M (Multiplicative.ofAdd ((x.sign : ℤ) • v)) := by
  rw [mul_inv_eq_iff_eq_mul, signed_mul_def, signed_mul_def]
  apply SignedSemidirect.ext
  · simp [signedTrans, add_comm]
  · simp [signedTrans]

private instance signed_finite (M : Type*) [Finite M] : Finite (SignedSemidirect M) :=
  Finite.of_injective (fun x : SignedSemidirect M => (x.val, x.sign)) fun _ _ h =>
    SignedSemidirect.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Relation map of the level-`n` quotient: `(t, κ)` goes to `∑ t_i r_i + κ r_surf`. -/
private def levelRel (S : SeifertSymbol) (n : ℕ) :
    ((Fin S.cones.length → ZMod n) × ZMod n) →ₗ[ZMod n]
      ((Fin S.cones.length → ZMod n) × ZMod n) where
  toFun x := (fun i => x.2 + ((S.cones.get i).p : ZMod n) * x.1 i,
    -x.2 * (S.b : ZMod n) + ∑ i, x.1 i * ((S.cones.get i).q : ZMod n))
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring

/-- Finite level-`n` module of a Seifert symbol. -/
private abbrev LevelModule (S : SeifertSymbol) (n : ℕ) : Type :=
  ((Fin S.cones.length → ZMod n) × ZMod n) ⧸ LinearMap.range (levelRel S n)

private def levelMk (S : SeifertSymbol) (n : ℕ) :
    ((Fin S.cones.length → ZMod n) × ZMod n) →ₗ[ZMod n] LevelModule S n :=
  Submodule.mkQ _

private lemma levelMk_eq_zero {S : SeifertSymbol} {n : ℕ}
    {x : (Fin S.cones.length → ZMod n) × ZMod n} :
    levelMk S n x = 0 ↔ ∃ y, levelRel S n y = x := by
  rw [levelMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

private def levelH (S : SeifertSymbol) (n : ℕ) : LevelModule S n := levelMk S n (0, 1)

private def levelA (S : SeifertSymbol) (n : ℕ) (i : Fin S.cones.length) : LevelModule S n :=
  levelMk S n (Pi.single i 1, 0)

private lemma levelModule_nsmul (S : SeifertSymbol) (n : ℕ) (v : LevelModule S n) :
    n • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

private lemma level_cone (S : SeifertSymbol) (n : ℕ) (i : Fin S.cones.length) :
    (S.cones.get i).p • levelA S n i = (-((S.cones.get i).q : ℤ)) • levelH S n := by
  rw [← sub_eq_zero, levelA, levelH, ← map_nsmul, ← map_zsmul, ← map_sub, levelMk_eq_zero]
  refine ⟨(Pi.single i 1, 0), Prod.ext (funext fun j => ?_) ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp [levelRel]
    · simp [levelRel, Pi.single_eq_of_ne hj]
  · simp [levelRel, Pi.single_apply]

private lemma level_surf (S : SeifertSymbol) (n : ℕ) :
    ∑ i, levelA S n i = S.b • levelH S n := by
  simp only [levelA, levelH]
  rw [← sub_eq_zero, ← map_sum, ← map_zsmul, ← map_sub, levelMk_eq_zero]
  refine ⟨(0, 1), Prod.ext (funext fun j => ?_) ?_⟩
  · simp [levelRel, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [levelRel, Prod.snd_sum]

/-- The crossed homomorphism `D_n`, as a homomorphism into the finite group `Mₙ(S) ⋊ ℤˣ`. -/
private def levelHom (S : SeifertSymbol) (n : ℕ) :
    SeifertGroup S →* SignedSemidirect (LevelModule S n) :=
  SeifertGroup.lift
    (signedTrans _ (Multiplicative.ofAdd (levelH S n)))
    (fun i => signedTrans _ (Multiplicative.ofAdd (levelA S n i)))
    (fun _ => 1) (fun _ => 1) (fun _ => ⟨0, -1⟩)
    (fun _ => ((Commute.all _ _).map (signedTrans _)).eq)
    (fun i => by
      rw [← map_pow, ← map_zpow, ← ofAdd_nsmul, ← ofAdd_zsmul, level_cone])
    (fun _ => by rw [one_mul, mul_one]) (fun _ => by rw [one_mul, mul_one])
    (fun _ => by
      rw [signed_conj_trans, ← map_inv, ← ofAdd_neg]
      simp)
    (by
      have h1 : (List.ofFn fun i => signedTrans (LevelModule S n)
          (Multiplicative.ofAdd (levelA S n i))).prod =
          signedTrans _ (Multiplicative.ofAdd (∑ i, levelA S n i)) := by
        rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
        rfl
      rw [h1, List.prod_eq_one, List.prod_eq_one, mul_one, mul_one, level_surf, ofAdd_zsmul,
        map_zpow]
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact signed_sq_of_sign rfl
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        group)

private lemma levelHom_h (S : SeifertSymbol) (n : ℕ) :
    levelHom S n (PresentedGroup.of .h) =
      signedTrans _ (Multiplicative.ofAdd (levelH S n)) := by
  simp [levelHom, SeifertGroup.lift]

private lemma levelHom_a (S : SeifertSymbol) (n : ℕ) (i : Fin S.cones.length) :
    levelHom S n (PresentedGroup.of (.a i)) =
      signedTrans _ (Multiplicative.ofAdd (levelA S n i)) := by
  simp [levelHom, SeifertGroup.lift]

private lemma levelHom_sign (S : SeifertSymbol) (n : ℕ) :
    (signedSign _).comp (levelHom S n) = seifertOriChar S := by
  refine PresentedGroup.ext fun g => ?_
  cases g <;> simp [levelHom, SeifertGroup.lift, seifertOriChar, signedSign, signedTrans,
    signed_one_def]

/-! ### Extension to the profinite completion -/

/-- A homomorphism to a finite group extends to the completion with open fibres. -/
private lemma exists_completion_extension {G Q : Type} [Group G] [Group Q] [Finite Q]
    (φ : G →* Q) : ∃ ψ : completion (GrpCat.of G) →* Q,
      (∀ x, ψ ((eta (GrpCat.of G)).hom x) = φ x) ∧ ∀ s : Set Q, IsOpen (ψ ⁻¹' s) := by
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have : IsTopologicalGroup Q := {}
  have : CompactSpace Q := Finite.compactSpace
  refine ⟨profHom (lift (P := ProfiniteGrp.of Q) (GrpCat.ofHom φ)), fun x => ?_, fun s => ?_⟩
  · exact ConcreteCategory.congr_hom
      (lift_eta (G := GrpCat.of G) (P := ProfiniteGrp.of Q) (GrpCat.ofHom φ)) x
  · exact (isOpen_discrete s).preimage
      (lift (P := ProfiniteGrp.of Q) (GrpCat.ofHom φ)).hom.continuous_toFun

private lemma seifertProfOriChar_spec (S : SeifertSymbol) :
    (∀ x, seifertProfOriChar S ((eta (GrpCat.of (SeifertGroup S))).hom x) = seifertOriChar S x) ∧
      ∀ s : Set ℤˣ, IsOpen (seifertProfOriChar S ⁻¹' s) := by
  let _ : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  have : IsTopologicalGroup ℤˣ := {}
  have : CompactSpace ℤˣ := Finite.compactSpace
  refine ⟨fun x => ?_, fun s => ?_⟩
  · exact ConcreteCategory.congr_hom
      (lift_eta (G := GrpCat.of (SeifertGroup S)) (P := ProfiniteGrp.of ℤˣ)
        (GrpCat.ofHom (seifertOriChar S))) x
  · exact (isOpen_discrete s).preimage
      (lift (P := ProfiniteGrp.of ℤˣ) (GrpCat.ofHom (seifertOriChar S))).hom.continuous_toFun

/-- The sign of the extended crossed homomorphism is the profinite orientation character. -/
private lemma extension_sign (S : SeifertSymbol) (n : ℕ)
    (ψ : completion (GrpCat.of (SeifertGroup S)) →* SignedSemidirect (LevelModule S n))
    (hψ : ∀ x, ψ ((eta (GrpCat.of (SeifertGroup S))).hom x) = levelHom S n x)
    (hopen : ∀ s, IsOpen (ψ ⁻¹' s)) (x : completion (GrpCat.of (SeifertGroup S))) :
    (ψ x).sign = seifertProfOriChar S x := by
  obtain ⟨hχ, hχopen⟩ := seifertProfOriChar_spec S
  obtain ⟨g, hg1, hg2⟩ := (denseRange (GrpCat.of (SeifertGroup S))).exists_mem_open
    ((hopen {ψ x}).inter (hχopen {seifertProfOriChar S x})) ⟨x, rfl, rfl⟩
  have h1 : levelHom S n g = ψ x := (hψ g).symm.trans hg1
  have h2 : seifertOriChar S g = seifertProfOriChar S x := (hχ g).symm.trans hg2
  rw [← h1, ← h2]
  exact DFunLike.congr_fun (levelHom_sign S n) g

/-- The extended crossed homomorphism kills `n`-th powers of the closed fibre subgroup. -/
private lemma extension_fibre_pow (S : SeifertSymbol) (n : ℕ)
    (ψ : completion (GrpCat.of (SeifertGroup S)) →* SignedSemidirect (LevelModule S n))
    (hψ : ∀ x, ψ ((eta (GrpCat.of (SeifertGroup S))).hom x) = levelHom S n x)
    (hopen : ∀ s, IsOpen (ψ ⁻¹' s)) {w : completion (GrpCat.of (SeifertGroup S))}
    (hw : w ∈ Subgroup.topologicalClosure
      ((Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S))).map
        (eta (GrpCat.of (SeifertGroup S))).hom)) : ψ (w ^ n) = 1 := by
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hw _ (hopen {ψ w}) rfl
  obtain ⟨z, hz, rfl⟩ := hy2
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have h1 : levelHom S n (PresentedGroup.of .h ^ k) = ψ w := (hψ _).symm.trans hy1
  rw [map_pow, ← h1, map_zpow, levelHom_h, ← map_zpow, ← map_pow, ← ofAdd_zsmul, ← ofAdd_nsmul,
    levelModule_nsmul, ofAdd_zero, map_one]

/-! ### The surface relation at level `n` -/

/-- Image of the surface relation under a homomorphism to `M ⋊ ℤˣ` covering the orientation
character. -/
private lemma surface_relation_image (S : SeifertSymbol) {M : Type*} [AddCommGroup M]
    (φ : SeifertGroup S →* SignedSemidirect M)
    (hsign : ∀ x, (φ x).sign = seifertOriChar S x) (H : M) (A : Fin S.cones.length → M)
    (hH : φ (PresentedGroup.of .h) = signedTrans M (Multiplicative.ofAdd H))
    (hA : ∀ i, φ (PresentedGroup.of (.a i)) = signedTrans M (Multiplicative.ofAdd (A i))) :
    ∑ i, A i = S.b • H := by
  have h0 := congrArg φ (SeifertGroup.surfRel S)
  have hcone : φ (List.ofFn (SeifertGroup.a S)).prod =
      signedTrans M (Multiplicative.ofAdd (∑ i, A i)) := by
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    exact funext hA
  have hcomm : φ (List.ofFn fun j : Fin S.base.orientGenus => SeifertGroup.surfU S j *
      SeifertGroup.surfV S j * (SeifertGroup.surfU S j)⁻¹ * (SeifertGroup.surfV S j)⁻¹).prod =
      1 := by
    rw [map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    rw [List.map_ofFn] at hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Function.comp_apply, map_mul, map_inv]
    refine signed_commutator_of_sign ?_ ?_ <;> rw [hsign] <;>
      simp [SeifertGroup.surfU, SeifertGroup.surfV, seifertOriChar]
  have hcross : φ (List.ofFn fun j : Fin S.base.crosscapCount =>
      (SeifertGroup.crosscap S j) ^ 2).prod = 1 := by
    rw [map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    rw [List.map_ofFn] at hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Function.comp_apply, map_pow]
    refine signed_sq_of_sign ?_
    rw [hsign]
    simp [SeifertGroup.crosscap, seifertOriChar]
  have hh : φ (SeifertGroup.h S) = signedTrans M (Multiplicative.ofAdd H) := hH
  rw [map_mul, map_mul, hcone, hcomm, hcross, mul_one, mul_one, map_zpow, hh, ← map_zpow,
    ← ofAdd_zsmul] at h0
  exact Multiplicative.ofAdd.injective (signedTrans_injective M h0)

/-- Coefficient form of a relation in the level-`n` module. -/
private lemma level_coefficients {S₁ S₂ : SeifertSymbol}
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length) (n : ℕ)
    (e k m : Fin S₁.cones.length → ℤ) (c : ℤ)
    (h : ∑ i, e i • (k i • levelA S₂ n (σ i) + m i • levelH S₂ n) = c • levelH S₂ n) :
    ∃ (κ : ZMod n) (t : Fin S₂.cones.length → ZMod n),
      (∀ i, ((e i * k i : ℤ) : ZMod n) = κ + ((S₂.cones.get (σ i)).p : ZMod n) * t (σ i)) ∧
      (∑ i, ((e i * m i : ℤ) : ZMod n)) - (c : ZMod n) =
        -κ * (S₂.b : ZMod n) + ∑ i, t (σ i) * ((S₂.cones.get (σ i)).q : ZMod n) := by
  have h1 : levelMk S₂ n (∑ i, e i • (k i • ((Pi.single (σ i) 1, 0) :
      (Fin S₂.cones.length → ZMod n) × ZMod n) + m i • (0, 1)) - c • (0, 1)) = 0 := by
    simp only [map_sub, map_sum, map_zsmul, map_add]
    exact sub_eq_zero.mpr h
  obtain ⟨⟨t, κ⟩, hy⟩ := levelMk_eq_zero.mp h1
  refine ⟨κ, t, fun i => ?_, ?_⟩
  · have h2 := congrFun (congrArg Prod.fst hy) (σ i)
    simp [levelRel, Prod.fst_sum, Finset.sum_apply, Pi.single_apply] at h2
    push_cast
    exact h2.symm
  · have h2 := congrArg Prod.snd hy
    simp [levelRel, Prod.snd_sum] at h2
    rw [← Equiv.sum_comp σ] at h2
    push_cast
    simpa using h2.symm

private lemma clearedEuler_of_match {S₁ S₂ : SeifertSymbol}
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (horders : ∀ i, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p) :
    S₂.clearedEuler = (S₁.lcmOrders : ℤ) * S₂.b + ∑ i : Fin S₁.cones.length,
      ((S₁.lcmOrders / (S₁.cones.get i).p : ℕ) : ℤ) * ((S₂.cones.get (σ i)).q : ℤ) := by
  unfold SeifertSymbol.clearedEuler
  rw [lcmOrders_eq_of_match σ horders, ← Equiv.sum_comp σ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [horders i]

/-- Level-`n` residue and Euler-number scaling from a crossed completion cone match. -/
private lemma scaling_of_crossed_match {S₁ S₂ : SeifertSymbol}
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (horders : ∀ i, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p)
    (Φ : completion (GrpCat.of (SeifertGroup S₁)) ≅ completion (GrpCat.of (SeifertGroup S₂)))
    (hmatch : HasCrossedCompletionConeMatch S₁ S₂ σ Φ) (n : ℕ) (hn : 0 < n) :
    ∃ (lam : (ZMod n)ˣ) (κ : ZMod n),
      (∀ i, ∃ s : ZMod n,
        (lam : ZMod n) * ((S₁.cones.get i).q : ZMod n) =
          κ * ((S₂.cones.get (σ i)).q : ZMod n) + ((S₁.cones.get i).p : ZMod n) * s) ∧
      (lam : ZMod n) * (S₁.clearedEuler : ZMod n) = κ * (S₂.clearedEuler : ZMod n) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨horient, hlevels⟩ := hmatch
  obtain ⟨lam, k, m, g, ⟨w₀, hw₀, hh⟩, ha, hcone⟩ := hlevels n hn
  obtain ⟨ψ, hψ, hopen⟩ := exists_completion_extension (levelHom S₂ n)
  let φ : SeifertGroup S₁ →* SignedSemidirect (LevelModule S₂ n) :=
    ψ.comp ((profHom Φ.hom).comp (eta (GrpCat.of (SeifertGroup S₁))).hom)
  let e : Fin S₁.cones.length → ℤ := fun i => (seifertProfOriChar S₂ (g i) : ℤ)
  have hsign : ∀ x, (φ x).sign = seifertOriChar S₁ x := fun x => by
    rw [← (seifertProfOriChar_spec S₁).1 x, ← horient]
    exact extension_sign S₂ n ψ hψ hopen _
  have hφh : φ (PresentedGroup.of .h) = signedTrans _
      (Multiplicative.ofAdd ((lam : ZMod n).val • levelH S₂ n)) := by
    change ψ ((profHom Φ.hom) _) = _
    rw [hh, map_mul, extension_fibre_pow S₂ n ψ hψ hopen hw₀, mul_one, map_pow, hψ, levelHom_h,
      ← map_pow, ← ofAdd_nsmul]
  have hφa : ∀ i, φ (PresentedGroup.of (.a i)) = signedTrans _ (Multiplicative.ofAdd
      (e i • (k i • levelA S₂ n (σ i) + m i • levelH S₂ n))) := by
    intro i
    obtain ⟨w, hw, hai⟩ := ha i
    change ψ ((profHom Φ.hom) _) = _
    rw [hai, map_mul, extension_fibre_pow S₂ n ψ hψ hopen hw, mul_one, map_mul, map_mul, map_mul,
      map_inv, map_zpow, map_zpow, hψ, hψ, levelHom_h, levelHom_a,
      ← map_zpow (signedTrans (LevelModule S₂ n)), ← map_zpow (signedTrans (LevelModule S₂ n)),
      ← map_mul (signedTrans (LevelModule S₂ n)), ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, signed_conj_trans,
      extension_sign S₂ n ψ hψ hopen]
  have hsurf := surface_relation_image S₁ φ hsign _ _ hφh hφa
  rw [← natCast_zsmul, smul_smul] at hsurf
  obtain ⟨κ, t, hk, hb⟩ := level_coefficients σ n e k m _ hsurf
  have hscale := seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.1
    (fun i => (S₁.cones.get i).p) (fun i => (S₁.cones.get i).q)
    (fun i => (S₂.cones.get (σ i)).q) (fun i => ((e i * m i : ℤ) : ZMod n))
    (fun i => ((e i * k i : ℤ) : ZMod n)) (fun i => t (σ i)) (S₁.b : ZMod n) (S₂.b : ZMod n)
    (lam : ZMod n) κ S₁.lcmOrders (cone_order_dvd S₁)
    (fun i => by simpa using hcone i)
    (fun i => by rw [hk i, horders i])
    (by
      rw [← hb]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring)
  refine ⟨lam, κ, fun i => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hscale.1 i
    exact ⟨s, by linear_combination hs⟩
  · rw [clearedEuler_of_match σ horders]
    unfold SeifertSymbol.clearedEuler
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    exact hscale.2

/-- **Step 2 (Piece T + Piece A — Unified Orientable & Nonorientable Seifert Comparison!):** -/
theorem seifert_compare_via_crossed_hom
    (S₁ S₂ : SeifertSymbol) (hbase : S₁.base = S₂.base)
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (horders : ∀ i : Fin S₁.cones.length, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p)
    (Φ : completion (GrpCat.of (SeifertGroup S₁)) ≅ completion (GrpCat.of (SeifertGroup S₂)))
    (hfwd : HasCrossedCompletionConeMatch S₁ S₂ σ Φ)
    (hbwd : HasCrossedCompletionConeMatch S₂ S₁ σ.symm Φ.symm) :
    (S₁.eulerNumber ≠ 0 → S₁.DiscreteEquiv S₂) ∧
    (S₁.eulerNumber = 0 → S₁.CommonUnitRelated S₂) := by
  refine seifert_match_of_finite_levels S₁ S₂ hbase σ horders
    (scaling_of_crossed_match σ horders Φ hfwd) fun n hn => ?_
  have horders' : ∀ j, (S₁.cones.get (σ.symm j)).p = (S₂.cones.get j).p := fun j => by
    rw [← horders (σ.symm j), σ.apply_symm_apply]
  obtain ⟨lam, κ, -, h⟩ := scaling_of_crossed_match σ.symm horders' Φ.symm hbwd n hn
  exact ⟨lam, κ, h⟩

end BridsonSeifertProfinite.Proofs
