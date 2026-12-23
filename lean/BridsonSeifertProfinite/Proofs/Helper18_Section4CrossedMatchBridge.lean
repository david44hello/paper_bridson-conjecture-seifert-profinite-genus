-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper15_Section4PieceT_CrossedHom
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import BridsonSeifertProfinite.Proofs.Lemma42Main
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Completed Fibre & `Φ ↦ HasCrossedCompletionConeMatch` Bridge (Subsection 4.3)

Proves the three cleared bridge theorems connecting completed base cone-conjugacy to
`Helper15_Section4PieceT_CrossedHom`'s `HasCrossedCompletionConeMatch`:
1. `seifertCompletedFibre_normal_and_conj`: normality, commutativity, and `x * z * x⁻¹ = z ^ ε(x)`.
2. `seifertCompletedFibre_iso_completion_int`: `H(S) ≃ₜ* completion (Multiplicative ℤ)`.
3. `crossed_completion_cone_match_of_base_conj`: derives `lam : (ZMod n)ˣ`, `k, m, g`, mod-`H₂^n`
   lifts, and the exact crossed cone equation `p_i * (ε₂(g_i) * m_i) ≡ (ε₂(g_i) * k_i) * q₂(σ i) - lam * q₁(i) (mod n)`. -/

/-- Completed fibre subgroup `H(S) = cl(⟨η(h)⟩) ≤ completion (SeifertGroup S)`. -/
def seifertCompletedFibre (S : SeifertSymbol) :
    Subgroup (completion (GrpCat.of (SeifertGroup S))) :=
  Subgroup.topologicalClosure
    ((Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S))).map
      (eta (GrpCat.of (SeifertGroup S))).hom)

/-! ### Conjugation on the completed fibre -/

/-- The elements `x` conjugating `t` to `t ^ ε(x)` form a subgroup. -/
private def signedConjugators {K : Type*} [Group K] (t : K) (ε : K →* ℤˣ) : Subgroup K where
  carrier := {x | x * t * x⁻¹ = t ^ (ε x : ℤ)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    calc x * y * t * (x * y)⁻¹ = x * (y * t * y⁻¹) * x⁻¹ := by simp only [mul_inv_rev, mul_assoc]
      _ = (x * t * x⁻¹) ^ (ε y : ℤ) := by rw [hy, conj_zpow]
      _ = t ^ (ε (x * y) : ℤ) := by rw [hx, ← zpow_mul, map_mul, Units.val_mul]
  inv_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hinv : (ε x⁻¹ : ℤ) = ε x := by rw [map_inv, Int.units_inv_eq_self]
    have hsq : (ε x : ℤ) * ε x = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    calc x⁻¹ * t * x⁻¹⁻¹ = (x⁻¹ * t * x⁻¹⁻¹) ^ ((ε x : ℤ) * ε x) := by rw [hsq, zpow_one]
      _ = (x⁻¹ * t ^ (ε x : ℤ) * x⁻¹⁻¹) ^ (ε x : ℤ) := by rw [zpow_mul, conj_zpow]
      _ = t ^ (ε x⁻¹ : ℤ) := by
        rw [← hx, hinv]
        congr 1
        simp only [mul_assoc, inv_inv, inv_mul_cancel, mul_one, inv_mul_cancel_left]

/-- Signed conjugation of `η(t)` by a dense subgroup extends to the closed subgroup `cl⟨η(t)⟩`
and to all conjugating elements. -/
private lemma conj_eq_zpow_of_dense {X K : Type*} [Group X] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] (η : X →* K) (hη : DenseRange η) (t : X)
    (ε : K →* ℤˣ) (hε : IsLocallyConstant ε)
    (hconj : ∀ x, η x * η t * (η x)⁻¹ = η t ^ (ε (η x) : ℤ)) (x z : K)
    (hz : z ∈ Subgroup.topologicalClosure ((Subgroup.zpowers t).map η)) :
    x * z * x⁻¹ = z ^ (ε x : ℤ) := by
  have hall : ∀ y : K, y * η t * y⁻¹ = η t ^ (ε y : ℤ) := by
    have hcont : Continuous fun y : K => η t ^ (ε y : ℤ) :=
      (hε.comp fun u : ℤˣ => η t ^ (u : ℤ)).continuous
    have hcont' : Continuous fun y : K => y * η t * y⁻¹ :=
      (continuous_id.mul continuous_const).mul continuous_inv
    exact fun y => congrFun (hη.equalizer hcont' hcont (funext hconj)) y
  have hclosed : IsClosed {y : K | x * y * x⁻¹ = y ^ (ε x : ℤ)} :=
    isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) (continuous_zpow _)
  refine closure_minimal ?_ hclosed hz
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  change x * η (t ^ k) * x⁻¹ = η (t ^ k) ^ (ε x : ℤ)
  rw [map_zpow, ← conj_zpow, hall x, ← zpow_mul, ← zpow_mul, mul_comm]

/-- Conjugation of the regular fibre by the standard generators. -/
private lemma seifert_conj_gen (S : SeifertSymbol) (g : SeifertGen S) :
    (PresentedGroup.of g : SeifertGroup S) * PresentedGroup.of .h * (PresentedGroup.of g)⁻¹ =
      PresentedGroup.of .h ^
        ((match g with | .crosscap _ => -1 | _ => 1 : ℤˣ) : ℤ) := by
  cases g with
  | h => simp
  | a i =>
    have hrel : (PresentedGroup.of (.a i) * PresentedGroup.of .h * (PresentedGroup.of (.a i))⁻¹ *
        (PresentedGroup.of .h)⁻¹ : SeifertGroup S) = 1 :=
      PresentedGroup.one_of_mem (SeifertRel.coneComm i)
    simpa using mul_inv_eq_one.mp hrel
  | surfU j =>
    have hrel : (PresentedGroup.of (.surfU j) * PresentedGroup.of .h *
        (PresentedGroup.of (.surfU j))⁻¹ * (PresentedGroup.of .h)⁻¹ : SeifertGroup S) = 1 :=
      PresentedGroup.one_of_mem (SeifertRel.surfUComm j)
    simpa using mul_inv_eq_one.mp hrel
  | surfV j =>
    have hrel : (PresentedGroup.of (.surfV j) * PresentedGroup.of .h *
        (PresentedGroup.of (.surfV j))⁻¹ * (PresentedGroup.of .h)⁻¹ : SeifertGroup S) = 1 :=
      PresentedGroup.one_of_mem (SeifertRel.surfVComm j)
    simpa using mul_inv_eq_one.mp hrel
  | crosscap j =>
    have hrel : (PresentedGroup.of (.crosscap j) * PresentedGroup.of .h *
        (PresentedGroup.of (.crosscap j))⁻¹ * PresentedGroup.of .h : SeifertGroup S) = 1 :=
      PresentedGroup.one_of_mem (SeifertRel.crosscapInv j)
    simpa using mul_eq_one_iff_eq_inv.mp hrel

/-- For any locally constant orientation character `ε : completion (SeifertGroup S) →* ℤˣ`
sending `.crosscap _ ↦ -1` and all other generators to `1` (in particular `seifertProfOriChar S`),
conjugation on `seifertCompletedFibre S` acts by `x * z * x⁻¹ = z ^ (ε x : ℤ)`.
In particular, `seifertCompletedFibre S` is normal and abelian. -/
theorem seifertCompletedFibre_normal_and_conj (S : SeifertSymbol)
    (ε : completion (GrpCat.of (SeifertGroup S)) →* ℤˣ)
    (hε_lc : IsLocallyConstant ε)
    (hε_gen : ∀ g : SeifertGen S,
      ε ((eta (GrpCat.of (SeifertGroup S))).hom (PresentedGroup.of g)) =
        match g with | .crosscap _ => -1 | _ => 1) :
    (∀ (x z : completion (GrpCat.of (SeifertGroup S))),
      z ∈ seifertCompletedFibre S → x * z * x⁻¹ = z ^ (ε x : ℤ)) ∧
    (seifertCompletedFibre S).Normal ∧
    (∀ z₁ ∈ seifertCompletedFibre S, ∀ z₂ ∈ seifertCompletedFibre S, z₁ * z₂ = z₂ * z₁) := by
  let η : SeifertGroup S →* completion (GrpCat.of (SeifertGroup S)) := etaHom (SeifertGroup S)
  let t : SeifertGroup S := PresentedGroup.of .h
  have hle : (⊤ : Subgroup (SeifertGroup S)) ≤ (signedConjugators (η t) ε).comap η := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    change η (PresentedGroup.of g) * η t * (η (PresentedGroup.of g))⁻¹ =
      η t ^ (ε (η (PresentedGroup.of g)) : ℤ)
    have hgen := congrArg η (seifert_conj_gen S g)
    rw [map_mul, map_mul, map_inv, map_zpow] at hgen
    rw [show ε (η (PresentedGroup.of g)) = _ from hε_gen g]
    exact hgen
  have hconj : ∀ x z : completion (GrpCat.of (SeifertGroup S)),
      z ∈ seifertCompletedFibre S → x * z * x⁻¹ = z ^ (ε x : ℤ) :=
    conj_eq_zpow_of_dense η (denseRange_etaHom _) t ε hε_lc fun x => hle (Subgroup.mem_top x)
  have hker : seifertCompletedFibre S ≤ ε.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (hε_lc.isClosed_fiber 1)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change ε (η (t ^ k)) = 1
    rw [map_zpow, map_zpow, show ε (η t) = 1 from hε_gen .h, one_zpow]
  refine ⟨hconj, ⟨fun z hz x => ?_⟩, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  · rw [hconj x z hz]
    exact Subgroup.zpow_mem _ hz _
  · have h1 := hconj z₁ z₂ hz₂
    rw [show ε z₁ = 1 from hker hz₁, Units.val_one, zpow_one] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1

/-- From infinite order of `h` and `ProfiniteSubgroupInjective ⟨h⟩` (Lemma 4.2), the completed
fibre `seifertCompletedFibre S` is topologically isomorphic to `completion (Multiplicative ℤ)`,
sending `η(h)` to `η(1)`. -/
theorem seifertCompletedFibre_iso_completion_int (S : SeifertSymbol)
    (hh_inf : ∀ k : ℤ, (PresentedGroup.of (.h : SeifertGen S) : SeifertGroup S) ^ k = 1 → k = 0)
    (hh_profInj :
      ProfiniteSubgroupInjective
        (Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S) : SeifertGroup S))) :
    ∃ (eH : seifertCompletedFibre S ≃* completion (GrpCat.of (Multiplicative ℤ))),
      Continuous eH ∧
      Continuous eH.symm ∧
      eH ⟨(eta (GrpCat.of (SeifertGroup S))).hom (PresentedGroup.of .h),
          Subgroup.le_topologicalClosure _
            ⟨PresentedGroup.of .h, Subgroup.mem_zpowers _, rfl⟩⟩ =
        (eta (GrpCat.of (Multiplicative ℤ))).hom (Multiplicative.ofAdd (1 : ℤ)) := by
  let T : SeifertGroup S := PresentedGroup.of .h
  let f : Multiplicative ℤ →* Subgroup.zpowers T :=
    zpowersHom _ ⟨T, Subgroup.mem_zpowers T⟩
  have hf : ∀ k : ℤ, ((f (Multiplicative.ofAdd k) : Subgroup.zpowers T) : SeifertGroup S) =
      T ^ k := fun k => rfl
  have hfbij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro k hk
      have hk' : T ^ (Multiplicative.toAdd k) = 1 := congrArg Subtype.val hk
      exact Multiplicative.toAdd.injective (hh_inf _ hk')
    · rintro ⟨_, k, rfl⟩
      exact ⟨Multiplicative.ofAdd k, rfl⟩
  let e : Multiplicative ℤ ≃* Subgroup.zpowers T := MulEquiv.ofBijective f hfbij
  have hsub : Function.Injective (subHat (Subgroup.zpowers T)) :=
    completion_map_injective_of_profiniteSubgroupInjective _ hh_profInj
  let κ : completion (GrpCat.of (Multiplicative ℤ)) →* completion (GrpCat.of (SeifertGroup S)) :=
    (subHat (Subgroup.zpowers T)).comp (isoHat e)
  have hκcont : Continuous κ := (continuous_subHat _).comp (continuous_isoHat e)
  have hκrange : κ.range = seifertCompletedFibre S := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (isoHat_bijective e).2,
      ← MonoidHom.range_eq_map]
    exact subHat_range _
  have hκmem : ∀ x, κ x ∈ seifertCompletedFibre S := fun x => hκrange ▸ ⟨x, rfl⟩
  let κ' : completion (GrpCat.of (Multiplicative ℤ)) →* seifertCompletedFibre S :=
    κ.codRestrict _ hκmem
  have hκ'cont : Continuous κ' := hκcont.subtype_mk hκmem
  have hκ'bij : Function.Bijective κ' := by
    constructor
    · intro x y hxy
      exact (isoHat_bijective e).1 (hsub (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      rw [← hκrange] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
  let eMul : completion (GrpCat.of (Multiplicative ℤ)) ≃* seifertCompletedFibre S :=
    MulEquiv.ofBijective κ' hκ'bij
  have hcont : Continuous eMul.toEquiv := hκ'cont
  refine ⟨eMul.symm, (hcont.homeoOfEquivCompactToT2 (f := eMul.toEquiv)).continuous_invFun,
    hκ'cont, ?_⟩
  rw [MulEquiv.symm_apply_eq]
  apply Subtype.ext
  change etaHom (SeifertGroup S) T =
    subHat (Subgroup.zpowers T) (isoHat e (etaHom _ (Multiplicative.ofAdd 1)))
  rw [isoHat_eta, subHat_eta]
  exact congrArg _ (zpow_one T).symm

/-! ### Reduction of the completed fibre modulo `n` -/

/-- An element commuting with `η(t)` commutes with the closed subgroup `cl⟨η(t)⟩`. -/
private lemma commute_of_mem_closure {X K : Type*} [Group X] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] (η : X →* K) (t : X) {b z : K} (hb : Commute b (η t))
    (hz : z ∈ Subgroup.topologicalClosure ((Subgroup.zpowers t).map η)) : Commute b z := by
  have hclosed : IsClosed {y : K | b * y = y * b} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  refine closure_minimal ?_ hclosed hz
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  change b * η (t ^ k) = η (t ^ k) * b
  rw [map_zpow]
  exact hb.zpow_right k

/-- Reduction modulo `n` on a topological copy of `ℤ̂`: the kernel consists of `n`-th powers. -/
private lemma exists_level_char {L : Type*} [Group L] [TopologicalSpace L]
    (e : L ≃* completion (GrpCat.of (Multiplicative ℤ))) (he : Continuous e) (t : L)
    (ht : e t = etaHom (Multiplicative ℤ) (Multiplicative.ofAdd 1)) (n : ℕ) [NeZero n] :
    ∃ red : L →* Multiplicative (ZMod n),
      (∀ s : Set (Multiplicative (ZMod n)), IsClosed (red ⁻¹' s)) ∧
      red t = Multiplicative.ofAdd 1 ∧
      ∀ (z : L) (m : ℤ), red z = Multiplicative.ofAdd (m : ZMod n) →
        ∃ w : L, z = t ^ m * w ^ n := by
  let PZ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod n)))
  have hdisc : DiscreteTopology PZ := ⟨rfl⟩
  let ρ : Multiplicative ℤ →* Multiplicative (ZMod n) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))
  let r : completion (GrpCat.of (Multiplicative ℤ)) →* Multiplicative (ZMod n) :=
    liftHom (P := PZ) ρ
  have hr : ∀ x, r (etaHom (Multiplicative ℤ) x) = ρ x := liftHom_eta (P := PZ) ρ
  have hrcont : Continuous (liftHom (P := PZ) ρ) := continuous_liftHom _
  have hker : ∀ y, r y = 1 → ∃ w, y = w ^ n := by
    intro y hy
    have hopen : IsOpen (r ⁻¹' {1}) := (isOpen_discrete ({1} : Set PZ)).preimage hrcont
    have hclosed : IsClosed (Set.range fun w : completion (GrpCat.of (Multiplicative ℤ)) =>
        w ^ n) := (isCompact_range (continuous_pow n)).isClosed
    have hsub : etaHom (Multiplicative ℤ) '' (etaHom (Multiplicative ℤ) ⁻¹' (r ⁻¹' {1})) ⊆
        Set.range fun w : completion (GrpCat.of (Multiplicative ℤ)) => w ^ n := by
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : ρ x = 1 := (hr x).symm.trans hx
      have hx2 : ((Multiplicative.toAdd x : ℤ) : ZMod n) = 0 := congrArg Multiplicative.toAdd hx1
      obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hx2
      refine ⟨etaHom (Multiplicative ℤ) (Multiplicative.ofAdd j), ?_⟩
      change etaHom (Multiplicative ℤ) (Multiplicative.ofAdd j) ^ n = _
      rw [← map_pow]
      refine congrArg _ (Multiplicative.toAdd.injective ?_)
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, hj]
    obtain ⟨w, hw⟩ := closure_minimal hsub hclosed (open_subset_closure_eta hopen hy)
    exact ⟨w, hw.symm⟩
  have hrt : r (e t) = Multiplicative.ofAdd 1 := by
    rw [ht, hr]
    exact congrArg Multiplicative.ofAdd (Int.cast_one (R := ZMod n))
  refine ⟨r.comp e.toMonoidHom, fun s => ?_, hrt, fun z m hz => ?_⟩
  · exact ((isClosed_discrete (α := PZ) s).preimage hrcont).preimage he
  · have hz' : r (e z) = Multiplicative.ofAdd (m : ZMod n) := hz
    obtain ⟨w, hw⟩ := hker (e (t ^ (-m) * z)) (by
      rw [map_mul, map_mul, map_zpow, map_zpow, hrt, hz', ← ofAdd_zsmul, ← ofAdd_add,
        zsmul_eq_mul, mul_one, Int.cast_neg, neg_add_cancel, ofAdd_zero])
    refine ⟨e.symm w, ?_⟩
    rw [← map_pow, ← hw, MulEquiv.symm_apply_apply, zpow_neg, mul_inv_cancel_left]

/-- A continuous surjection `cl⟨η(t₁)⟩ → H₂` sends `η(t₁)` to a unit modulo `n`. -/
private lemma exists_unit_level {X K₁ K₂ : Type*} [Group X] [Group K₁] [TopologicalSpace K₁]
    [IsTopologicalGroup K₁] [Group K₂] [TopologicalSpace K₂] (η : X →* K₁) (t₁ : X)
    (Φ : K₁ →* K₂) (hΦ : Continuous Φ) (H₂ : Subgroup K₂) (hH₂ : IsClosed (H₂ : Set K₂))
    (hsurj : ∀ y ∈ H₂, ∃ x ∈ Subgroup.topologicalClosure ((Subgroup.zpowers t₁).map η), Φ x = y)
    {n : ℕ} (red : H₂ →* Multiplicative (ZMod n))
    (hred : ∀ s : Set (Multiplicative (ZMod n)), IsClosed (red ⁻¹' s)) (t u : H₂)
    (ht : red t = Multiplicative.ofAdd 1) (hu : (u : K₂) = Φ (η t₁)) :
    ∃ lam : (ZMod n)ˣ, red u = Multiplicative.ofAdd (lam : ZMod n) := by
  let D : Subgroup K₂ := ((Subgroup.zpowers (red u)).comap red).map H₂.subtype
  have hD : IsClosed (D : Set K₂) :=
    hH₂.isClosedEmbedding_subtypeVal.isClosedMap _ (hred (Subgroup.zpowers (red u)))
  have hle : Subgroup.topologicalClosure ((Subgroup.zpowers t₁).map η) ≤ D.comap Φ := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (hD.preimage hΦ)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨u ^ k, ⟨k, (map_zpow red u k).symm⟩, ?_⟩
    change (u : K₂) ^ k = Φ (η (t₁ ^ k))
    rw [hu, map_zpow, map_zpow]
  obtain ⟨x, hx, hxt⟩ := hsurj t t.2
  obtain ⟨z, ⟨b, hb⟩, hz⟩ := hle hx
  have hzt : z = t := Subtype.ext (hz.trans hxt)
  have hb' : red u ^ b = Multiplicative.ofAdd 1 := by rw [← ht, ← hzt]; exact hb
  have hunit : (b : ZMod n) * Multiplicative.toAdd (red u) = 1 := by
    rw [← zsmul_eq_mul, ← toAdd_zpow, hb', toAdd_ofAdd]
  exact ⟨⟨Multiplicative.toAdd (red u), b, by rw [mul_comm, hunit], hunit⟩, rfl⟩

/-! ### Cone generators: conjugation and powers -/

private lemma seifert_cone_comm (S : SeifertSymbol) (i : Fin S.cones.length) :
    Commute (PresentedGroup.of (.a i) : SeifertGroup S) (PresentedGroup.of .h) := by
  have hrel : (PresentedGroup.of (.a i) * PresentedGroup.of .h * (PresentedGroup.of (.a i))⁻¹ *
      (PresentedGroup.of .h)⁻¹ : SeifertGroup S) = 1 :=
    PresentedGroup.one_of_mem (SeifertRel.coneComm i)
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hrel)

private lemma seifert_cone_pow (S : SeifertSymbol) (i : Fin S.cones.length) :
    (PresentedGroup.of (.a i) : SeifertGroup S) ^ (S.cones.get i).p =
      PresentedGroup.of .h ^ (-((S.cones.get i).q : ℤ)) := by
  have hrel : (PresentedGroup.of (.a i) ^ (S.cones.get i).p *
      PresentedGroup.of .h ^ ((S.cones.get i).q : ℤ) : SeifertGroup S) = 1 :=
    PresentedGroup.one_of_mem (SeifertRel.conePow i)
  rw [zpow_neg]
  exact mul_eq_one_iff_eq_inv.mp hrel

/-- Move an `n`-th power in the fibre out of a conjugate of a cone element. -/
private lemma cone_conj_lift {K : Type*} [Group K] {A b g t w : K} {k m e : ℤ} {n : ℕ}
    (hz : g⁻¹ * A * g * b ^ (-k) = t ^ m * w ^ n) (hb : Commute b (t ^ m * w ^ n))
    (hg : g * w * g⁻¹ = w ^ e) :
    A = g * (b ^ k * t ^ m) * g⁻¹ * (w ^ e) ^ n := by
  have hA : A = g * (t ^ m * w ^ n * b ^ k) * g⁻¹ := by
    rw [← hz]
    simp [mul_assoc]
  rw [hA, ← (hb.zpow_left k).eq, ← hg, conj_pow]
  simp [mul_assoc]

/-- The `p`-th power of a lifted cone element, expressed through the fibre. -/
private lemma cone_power_identity {K : Type*} [Group K] {A T b g t w : K} {k m e q₁ q₂ : ℤ}
    {n p : ℕ} (hA : A = g * (b ^ k * t ^ m) * g⁻¹ * w ^ n) (hAw : Commute A w)
    (hbt : Commute b t) (hb : b ^ p = t ^ (-q₂)) (hAp : A ^ p = T ^ (-q₁))
    (hg : g * t * g⁻¹ = t ^ e) :
    T ^ (-q₁) = t ^ (e * (p * m - k * q₂)) * (w ^ p) ^ n := by
  have hB : g * (b ^ k * t ^ m) * g⁻¹ = A * (w ^ n)⁻¹ := by rw [hA, mul_inv_cancel_right]
  have hBw : Commute (g * (b ^ k * t ^ m) * g⁻¹) (w ^ n) := by
    rw [hB]
    exact (hAw.pow_right n).mul_left (Commute.refl _).inv_left
  have hbk : (b ^ k) ^ p = t ^ (-(k * q₂)) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb, ← zpow_mul, neg_mul,
      mul_comm]
  have htm : (t ^ m) ^ p = t ^ (p * m) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have hbase : (b ^ k * t ^ m) ^ p = t ^ (p * m - k * q₂) := by
    rw [((hbt.zpow_left k).zpow_right m).mul_pow, hbk, htm, ← zpow_add, neg_add_eq_sub]
  rw [← hAp, hA, hBw.mul_pow, conj_pow, hbase, ← conj_zpow, hg, ← zpow_mul, ← pow_mul, ← pow_mul,
    mul_comm n p]

/-- **Bridge `Φ ↦ HasCrossedCompletionConeMatch` (Subsection 4.3):**
Derives the exact mod-`H₂^n` fibre/cone lifts and crossed cone equation matching `Helper15_Section4PieceT_CrossedHom`'s
`HasCrossedCompletionConeMatch` directly from fibre preservation and base cone-conjugacy modulo `H₂`. -/
theorem crossed_completion_cone_match_of_base_conj
    (S₁ S₂ : SeifertSymbol)
    (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length)
    (horders : ∀ i : Fin S₁.cones.length, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p)
    (Φ : completion (GrpCat.of (SeifertGroup S₁)) ≅ completion (GrpCat.of (SeifertGroup S₂)))
    (ε₂ : completion (GrpCat.of (SeifertGroup S₂)) →* ℤˣ)
    (hε₂_conj : ∀ (x z : completion (GrpCat.of (SeifertGroup S₂))),
      z ∈ seifertCompletedFibre S₂ → x * z * x⁻¹ = z ^ (ε₂ x : ℤ))
    (eH₂ : seifertCompletedFibre S₂ ≃* completion (GrpCat.of (Multiplicative ℤ)))
    (heH₂_cont : Continuous eH₂) (heH₂_symm_cont : Continuous eH₂.symm)
    (heH₂_h :
      eH₂ ⟨(eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of .h),
          Subgroup.le_topologicalClosure _
            ⟨PresentedGroup.of .h, Subgroup.mem_zpowers _, rfl⟩⟩ =
        (eta (GrpCat.of (Multiplicative ℤ))).hom (Multiplicative.ofAdd (1 : ℤ)))
    (hΦ_H_maps : ∀ x ∈ seifertCompletedFibre S₁, (profHom Φ.hom) x ∈ seifertCompletedFibre S₂)
    (hΦ_H_surj : ∀ y ∈ seifertCompletedFibre S₂,
      ∃ x ∈ seifertCompletedFibre S₁, (profHom Φ.hom) x = y)
    (hcone_mod_H : ∀ i : Fin S₁.cones.length,
      ∃ (g : completion (GrpCat.of (SeifertGroup S₂))) (k : ℤ),
        (g⁻¹ * (profHom Φ.hom) ((eta (GrpCat.of (SeifertGroup S₁))).hom (PresentedGroup.of (.a i))) * g) *
          ((eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of (.a (σ i)))) ^ (-k) ∈
            seifertCompletedFibre S₂) :
    ∀ (n : ℕ), 0 < n →
      ∃ (lam : (ZMod n)ˣ) (k m : Fin S₁.cones.length → ℤ)
        (g : Fin S₁.cones.length → completion (GrpCat.of (SeifertGroup S₂))),
        (∃ w ∈ seifertCompletedFibre S₂,
          (profHom Φ.hom) ((eta (GrpCat.of (SeifertGroup S₁))).hom (PresentedGroup.of .h)) =
            ((eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of .h)) ^ (lam.val.val) * w ^ n) ∧
        (∀ i : Fin S₁.cones.length, ∃ w ∈ seifertCompletedFibre S₂,
          (profHom Φ.hom) ((eta (GrpCat.of (SeifertGroup S₁))).hom (PresentedGroup.of (.a i))) =
            g i *
              (((eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of (.a (σ i)))) ^ (k i) *
               ((eta (GrpCat.of (SeifertGroup S₂))).hom (PresentedGroup.of .h)) ^ (m i)) *
              (g i)⁻¹ * w ^ n) ∧
        (∀ i : Fin S₁.cones.length,
          let eps_g : ℤ := (ε₂ (g i) : ℤ)
          (((S₁.cones.get i).p : ℤ) * (eps_g * m i) : ZMod n) =
            ((eps_g * k i : ℤ) : ZMod n) * ((S₂.cones.get (σ i)).q : ZMod n) -
              (lam : ZMod n) * ((S₁.cones.get i).q : ZMod n)) := by
  have _ := heH₂_symm_cont
  intro n hn
  have : NeZero n := ⟨hn.ne'⟩
  let η₁ : SeifertGroup S₁ →* completion (GrpCat.of (SeifertGroup S₁)) := etaHom (SeifertGroup S₁)
  let η₂ : SeifertGroup S₂ →* completion (GrpCat.of (SeifertGroup S₂)) := etaHom (SeifertGroup S₂)
  let φ : completion (GrpCat.of (SeifertGroup S₁)) →* completion (GrpCat.of (SeifertGroup S₂)) :=
    profHom Φ.hom
  let H₂ := seifertCompletedFibre S₂
  have hh₁ : η₁ (PresentedGroup.of .h) ∈ seifertCompletedFibre S₁ :=
    Subgroup.le_topologicalClosure _ ⟨PresentedGroup.of .h, Subgroup.mem_zpowers _, rfl⟩
  have hh₂ : η₂ (PresentedGroup.of .h) ∈ H₂ :=
    Subgroup.le_topologicalClosure _ ⟨PresentedGroup.of .h, Subgroup.mem_zpowers _, rfl⟩
  let t : H₂ := ⟨η₂ (PresentedGroup.of .h), hh₂⟩
  let u : H₂ := ⟨φ (η₁ (PresentedGroup.of .h)), hΦ_H_maps _ hh₁⟩
  obtain ⟨red, hclosed, hred_t, hlift⟩ := exists_level_char eH₂ heH₂_cont t heH₂_h n
  obtain ⟨lam, hlam⟩ := exists_unit_level η₁ (PresentedGroup.of .h) φ (continuous_profHom _) H₂
    (Subgroup.isClosed_topologicalClosure _) hΦ_H_surj red hclosed t u hred_t rfl
  -- The cone elements commute with the completed fibres.
  have hcomm₂ : ∀ (j : Fin S₂.cones.length), ∀ z ∈ H₂,
      Commute (η₂ (PresentedGroup.of (.a j))) z := fun j z hz =>
    commute_of_mem_closure η₂ (PresentedGroup.of .h) ((seifert_cone_comm S₂ j).map η₂) hz
  have hcomm₁ : ∀ (i : Fin S₁.cones.length), ∀ z ∈ H₂,
      Commute (φ (η₁ (PresentedGroup.of (.a i)))) z := by
    intro i z hz
    obtain ⟨x, hx, rfl⟩ := hΦ_H_surj z hz
    exact (commute_of_mem_closure η₁ (PresentedGroup.of .h)
      ((seifert_cone_comm S₁ i).map η₁) hx).map φ
  choose g k hz using hcone_mod_H
  have hm : ∀ i : Fin S₁.cones.length, ∃ (m : ℤ), ∃ w ∈ H₂,
      φ (η₁ (PresentedGroup.of (.a i))) =
        g i * (η₂ (PresentedGroup.of (.a (σ i))) ^ (k i) * η₂ (PresentedGroup.of .h) ^ m) *
          (g i)⁻¹ * w ^ n := by
    intro i
    let z : H₂ := ⟨_, hz i⟩
    let m : ℤ := ((Multiplicative.toAdd (red z)).val : ℤ)
    obtain ⟨w, hw⟩ := hlift z m (by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd])
    have hw' : (g i)⁻¹ * φ (η₁ (PresentedGroup.of (.a i))) * g i *
        η₂ (PresentedGroup.of (.a (σ i))) ^ (-(k i)) =
          η₂ (PresentedGroup.of .h) ^ m * (w : completion (GrpCat.of (SeifertGroup S₂))) ^ n :=
      congrArg Subtype.val hw
    refine ⟨m, _, H₂.zpow_mem w.2 (ε₂ (g i) : ℤ), cone_conj_lift hw' ?_ (hε₂_conj _ _ w.2)⟩
    exact hcomm₂ (σ i) _ (H₂.mul_mem (H₂.zpow_mem hh₂ _) (H₂.pow_mem w.2 _))
  choose m w hw hcone using hm
  refine ⟨lam, k, m, g, ?_, fun i => ⟨w i, hw i, hcone i⟩, fun i => ?_⟩
  · obtain ⟨w, hw⟩ := hlift u ((lam : ZMod n).val : ℤ) (by
      rw [hlam, Int.cast_natCast, ZMod.natCast_zmod_val])
    rw [zpow_natCast] at hw
    exact ⟨w, w.2, congrArg Subtype.val hw⟩
  · have hpow₂ : η₂ (PresentedGroup.of (.a (σ i))) ^ (S₁.cones.get i).p =
        η₂ (PresentedGroup.of .h) ^ (-((S₂.cones.get (σ i)).q : ℤ)) := by
      rw [← horders i, ← map_pow, ← map_zpow, seifert_cone_pow]
    have hpow₁ : φ (η₁ (PresentedGroup.of (.a i))) ^ (S₁.cones.get i).p =
        φ (η₁ (PresentedGroup.of .h)) ^ (-((S₁.cones.get i).q : ℤ)) := by
      rw [← map_pow, ← map_pow, seifert_cone_pow, map_zpow, map_zpow]
    have hid := cone_power_identity (hcone i) (hcomm₁ i _ (hw i)) (hcomm₂ (σ i) _ hh₂)
      hpow₂ hpow₁ (hε₂_conj (g i) _ hh₂)
    have hidH : u ^ (-((S₁.cones.get i).q : ℤ)) =
        t ^ ((ε₂ (g i) : ℤ) *
          (((S₁.cones.get i).p : ℤ) * m i - k i * ((S₂.cones.get (σ i)).q : ℤ))) *
          ((⟨w i, hw i⟩ : H₂) ^ (S₁.cones.get i).p) ^ n := Subtype.ext hid
    have heq := congrArg (fun y => Multiplicative.toAdd (red y)) hidH
    simp only [map_mul, map_zpow, map_pow, hlam, hred_t, toAdd_mul, toAdd_zpow, toAdd_pow,
      toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, add_zero,
      mul_one] at heq
    intro eps_g
    change _ = (((ε₂ (g i) : ℤ) * k i : ℤ) : ZMod n) * _ - _
    push_cast at heq ⊢
    linear_combination -heq

end BridsonSeifertProfinite.Proofs
