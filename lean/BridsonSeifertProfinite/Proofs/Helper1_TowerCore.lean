-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
import BridsonSeifertProfinite.Proofs.Helper1_BettiCore
import BridsonSeifertProfinite.Proofs.Pro2SchreierAndLemma42Core
import BridsonSeifertProfinite.Proofs.Theorem21TowerCore
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### The two-tower contradiction inside a completion `D̂` -/

theorem index_inf_two_pow {T : Type*} [Group T] (V W : Subgroup T) [W.Normal] {a b : ℕ}
    (hV : V.index = 2 ^ a) (hW : W.index = 2 ^ b) : ∃ c, (V ⊓ W).index = 2 ^ c := by
  have h1 : (V ⊓ W).index = W.relIndex V * V.index := by
    rw [← Subgroup.relIndex_mul_index (inf_le_left : V ⊓ W ≤ V), Subgroup.inf_relIndex_left]
  have h2 : (V ⊓ W).index ∣ 2 ^ (b + a) := by
    rw [h1, pow_add, ← hV, ← hW]
    exact Nat.mul_dvd_mul_right (Subgroup.relIndex_dvd_index_of_normal W V) _
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  exact ⟨c, hc⟩

theorem countable_of_group_fg (X : Type) [Group X] [hX : Group.FG X] : Countable X := by
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hX
  have : Finite S := hSfin
  have hsurj : Function.Surjective (FreeGroup.lift (fun s : S => (s : X))) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, Subtype.range_coe]
    exact hS
  have : Countable (FreeGroup S) := 
    Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
  exact hsurj.countable

/-- A descending chain of open normal subgroups of 2-power index whose traces on a countable
group `A` intersect trivially, provided each nonidentity element of `A` is detected by one. -/
theorem exists_two_power_chain {A T : Type} [Group A] [Countable A] [Group T]
    [TopologicalSpace T] (j : A →* T)
    (hdet : ∀ a : A, a ≠ 1 → ∃ V : Subgroup T, V.Normal ∧ IsOpen (V : Set T) ∧
      (∃ t, V.index = 2 ^ t) ∧ j a ∉ V) :
    ∃ V : ℕ → Subgroup T, (∀ i, (V i).Normal) ∧ (∀ i, IsOpen (V i : Set T)) ∧
      (∀ i, ∃ t, (V i).index = 2 ^ t) ∧ (∀ i, V (i + 1) ≤ V i) ∧
      ∀ a : A, (∀ i, j a ∈ V i) → a = 1 := by
  have hdet' : ∀ a : A, ∃ V : Subgroup T, V.Normal ∧ IsOpen (V : Set T) ∧
      (∃ t, V.index = 2 ^ t) ∧ (a ≠ 1 → j a ∉ V) := fun a => by
    by_cases ha : a = 1
    · exact ⟨⊤, inferInstance, isOpen_univ, ⟨0, by simp⟩, fun h => absurd ha h⟩
    · obtain ⟨V, h1, h2, h3, h4⟩ := hdet a ha
      exact ⟨V, h1, h2, h3, fun _ => h4⟩
  choose W hWn hWo hWi hWa using hdet'
  obtain ⟨en, hen⟩ := exists_surjective_nat A
  let V : ℕ → Subgroup T := fun i => Nat.rec ⊤ (fun k U => U ⊓ W (en k)) i
  have hVs : ∀ i, V (i + 1) = V i ⊓ W (en i) := fun _ => rfl
  have hVn : ∀ i, (V i).Normal := fun i => by
    induction i with
    | zero => exact (inferInstance : (⊤ : Subgroup T).Normal)
    | succ i ih => rw [hVs]; have := hWn (en i); exact Subgroup.normal_inf_normal _ _
  refine ⟨V, hVn, fun i => ?_, fun i => ?_, fun i => ?_, fun a ha => ?_⟩
  · induction i with
    | zero => exact isOpen_univ
    | succ i ih => rw [hVs]; exact ih.inter (hWo (en i))
  · induction i with
    | zero => exact ⟨0, by change (⊤ : Subgroup T).index = _; simp⟩
    | succ i ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht⟩ := hWi (en i)
      have := hWn (en i)
      rw [hVs]
      exact index_inf_two_pow _ _ hs ht
  · rw [hVs]; exact inf_le_left
  · by_contra hne
    obtain ⟨i, hi⟩ := hen a
    have h1 := ha (i + 1)
    rw [hVs] at h1
    refine hWa a hne ?_
    rw [← hi] at h1 ⊢
    exact h1.2

theorem rationalB1_congr {X Y : Type} [Group X] [Group.FG X] [Group Y] (e : X ≃* Y) :
    rationalB1 X = rationalB1 Y := by
  have : Group.FG Y := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  exact le_antisymm (rationalB1_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (rationalB1_le_of_surjective e.toMonoidHom e.surjective)

/-- Betti comparison on the traces of one open normal subgroup `V` of `D̂`. -/
theorem rationalB1_trace_le {A D : Type} [Group A] [Group.FG A] [Group D] [Group.FG D]
    (j : A →* completion (GrpCat.of D)) (hj : DenseRange j)
    (V : Subgroup (completion (GrpCat.of D))) (hV : IsOpen (V : Set (completion (GrpCat.of D))))
    [(V.comap j).FiniteIndex] [(V.comap (etaHom D)).FiniteIndex] :
    rationalB1 (V.comap (etaHom D)) ≤ rationalB1 (V.comap j) := by
  set H := V.comap (etaHom D)
  have hrange : (subHat H).range = V := subHat_range_comap V hV
  obtain ⟨g', _, hg'⟩ := exists_dense_factor (subHat H) (continuous_subHat H) (subHat_injective H)
    (j.comp (V.comap j).subtype) (fun x => by rw [hrange]; exact x.2) (by
      rw [hrange]
      intro x hx
      refine closure_mono ?_ (hV.inter_closure ⟨hx, hj x⟩)
      rintro _ ⟨hy, ⟨y, rfl⟩⟩
      exact ⟨⟨y, hy⟩, rfl⟩)
  exact rationalB1_le_of_liftHom_surjective (liftHom g') (continuous_liftHom g')
    (liftHom_surjective g' hg')

/-- **Two-tower contradiction.** `A` maps densely to `D̂` with all nonidentity elements detected by
open normal subgroups of 2-power index; `B ◁ A` has index `e ≥ 2` and is still dense. If finite-index
normal subgroups of `D` have rational Betti numbers growing with slope `c₀`, then `b₁(B; 𝔽₂)`
cannot be smaller than `e * c₀`. -/
theorem tower_core_contradiction {A D : Type} [Group A] [Group.FG A] [Group D] [Group.FG D]
    (j : A →* completion (GrpCat.of D))
    (hdet : ∀ a : A, a ≠ 1 → ∃ V : Subgroup (completion (GrpCat.of D)), V.Normal ∧
      IsOpen (V : Set (completion (GrpCat.of D))) ∧ (∃ t, V.index = 2 ^ t) ∧ j a ∉ V)
    (B : Subgroup A) [B.Normal] [B.FiniteIndex] (he : 2 ≤ B.index)
    (hBdense : DenseRange (j.comp B.subtype))
    (bB : ℕ) (hbB : Nat.card (B →* Multiplicative (ZMod 2)) = 2 ^ bB)
    (δ c₀ : ℕ) (hstrict : bB < B.index * c₀)
    (hlow : ∀ (N : Subgroup D) [N.Normal] [N.FiniteIndex],
      1 + δ + c₀ * N.index ≤ rationalB1 N) : False := by
  have : Countable A := countable_of_group_fg A
  have hjdense : DenseRange j := by
    refine hBdense.mono ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨b.1, rfl⟩
  obtain ⟨V, hVn, hVo, hVi, hVdesc, hVinf⟩ := exists_two_power_chain j hdet
  have hAidx : ∀ i, ((V i).comap j).index = (V i).index := fun i =>
    index_comap_of_denseRange j hjdense (V i) (hVo i)
  have hDidx : ∀ i, ((V i).comap (etaHom D)).index = (V i).index := fun i =>
    index_comap_of_denseRange (etaHom D) (denseRange_etaHom D) (V i) (hVo i)
  have hBidx : ∀ i, ((V i).comap j).relIndex B = (V i).index := fun i => by
    have h1 := index_comap_of_denseRange (j.comp B.subtype) hBdense (V i) (hVo i)
    exact h1
  have hVne : ∀ i, (V i).index ≠ 0 := fun i => by
    obtain ⟨t, ht⟩ := hVi i
    rw [ht]; positivity
  have hAfin : ∀ i, ((V i).comap j).FiniteIndex := fun i => ⟨by rw [hAidx]; exact hVne i⟩
  have hDfin : ∀ i, ((V i).comap (etaHom D)).FiniteIndex := fun i => ⟨by rw [hDidx]; exact hVne i⟩
  have hBAidx : ∀ i, (B ⊓ (V i).comap j).index = B.index * (V i).index := fun i => by
    rw [← Subgroup.relIndex_mul_index (inf_le_left : B ⊓ (V i).comap j ≤ B),
      Subgroup.inf_relIndex_left, hBidx, mul_comm]
  obtain ⟨n, R_fin, p, hp, ⟨eqv⟩⟩ := exists_fp_surj_preserving_b1F2 B
  let J : Type := PresentedGroup (R_fin : Set (FreeGroup (Fin n)))
  have hJfg : Group.FG J := QuotientGroup.fg (Subgroup.normalClosure (R_fin : Set (FreeGroup (Fin n))))
  have hJfp : Group.IsFinitelyPresented J :=
    inferInstanceAs (Group.IsFinitelyPresented (PresentedGroup (R_fin : Set (FreeGroup (Fin n)))))
  let JA : ℕ → Subgroup J := fun i => ((V i).comap j).comap p
  let JB : ℕ → Subgroup J := fun i => (B ⊓ (V i).comap j).comap p
  have hJAidx : ∀ i, (JA i).index = (V i).index := fun i =>
    (Subgroup.index_comap_of_surjective _ hp).trans (hAidx i)
  have hJBidx : ∀ i, (JB i).index = B.index * (V i).index := fun i =>
    (Subgroup.index_comap_of_surjective _ hp).trans (hBAidx i)
  have hB'idx : (B.comap p).index = B.index := Subgroup.index_comap_of_surjective _ hp
  have hBne : B.index ≠ 0 := by omega
  have hJAn : ∀ i, (JA i).Normal := fun i => by
    have := hVn i
    exact inferInstanceAs (((V i).comap j).comap p).Normal
  have hJBn : ∀ i, (JB i).Normal := fun i => by
    have := hVn i
    exact inferInstanceAs ((B ⊓ (V i).comap j).comap p).Normal
  have hJAf : ∀ i, (JA i).FiniteIndex := fun i => ⟨by rw [hJAidx]; exact hVne i⟩
  have hJBf : ∀ i, (JB i).FiniteIndex := fun i => ⟨by rw [hJBidx]; exact mul_ne_zero hBne (hVne i)⟩
  have hB'f : (B.comap p).FiniteIndex := ⟨by rw [hB'idx]; exact hBne⟩
  have hinter : (⨅ i, JA i) = ⨅ i, JB i := by
    apply le_antisymm
    · refine le_iInf fun i => ?_
      intro x hx
      have hx' : ∀ i, j (p x) ∈ V i := fun i => (Subgroup.mem_iInf.mp hx) i
      have hx1 : p x = 1 := hVinf _ hx'
      change p x ∈ B ⊓ (V i).comap j
      rw [hx1]
      exact Subgroup.one_mem _
    · refine le_iInf fun i => (iInf_le _ i).trans ?_
      exact Subgroup.comap_mono inf_le_right
  refine thm_2_1_tower_contradiction_unconditional J JA JB
    (fun i => Subgroup.comap_mono (Subgroup.comap_mono (hVdesc i)))
    (fun i => Subgroup.comap_mono (inf_le_inf_left _ (Subgroup.comap_mono (hVdesc i))))
    hinter B.index c₀ bB δ he (fun i => by rw [hJBidx, hJAidx]) (fun i => ?_) (fun i => ?_) hstrict
  · -- lower bound
    have := hVn i
    have h1 := hlow ((V i).comap (etaHom D))
    have h2 := rationalB1_trace_le j hjdense (V i) (hVo i)
    have h3 : rationalB1 ((V i).comap j) ≤ rationalB1 (JA i) := by
      refine rationalB1_le_of_surjective (p.subgroupComap ((V i).comap j)) ?_
      exact MonoidHom.subgroupComap_surjective p _ hp
    rw [hDidx] at h1
    rw [hJAidx]
    exact_mod_cast h1.trans (h2.trans h3)
  · -- upper bound
    have hle : JB i ≤ B.comap p := Subgroup.comap_mono inf_le_left
    let H : Subgroup (B.comap p) := (JB i).subgroupOf (B.comap p)
    have hHn : H.Normal := Subgroup.Normal.subgroupOf (hJBn i) _
    have hHidx : H.index = (V i).index := by
      have h1 := Subgroup.relIndex_mul_index hle
      rw [hJBidx, hB'idx, mul_comm] at h1
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hBne) h1
    have hHf : H.FiniteIndex := ⟨by rw [hHidx]; exact hVne i⟩
    have e : H ≃* JB i := Subgroup.subgroupOfEquivOfLe hle
    obtain ⟨t, ht⟩ := hVi i
    obtain ⟨bH, hbH⟩ := exists_hom_zmod_two_card H
    have h2 := two_power_index_b1F2_le_mul H t (hHidx.trans ht) bB bH
      ((Nat.card_congr eqv).symm.trans hbB) hbH
    have h3 := rationalB1_le_of_hom_zmod_two_card H bH hbH
    rw [rationalB1_congr e] at h3
    rw [hHidx] at h2
    rw [hJAidx]
    exact_mod_cast h3.trans h2

end BridsonSeifertProfinite.Proofs
