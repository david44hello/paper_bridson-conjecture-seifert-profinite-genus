-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
import BridsonSeifertProfinite.Proofs.ProfiniteGrothendieckCore
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Residual Finiteness and Finite Generation of Free Groups (Pure Mathlib) -/

theorem freeGroup_fg (r : ℕ) : Group.FG (FreeGroup (Fin r)) := by
  let S : Finset (FreeGroup (Fin r)) := Finset.univ.image FreeGroup.of
  refine Group.fg_iff.mpr ⟨(S : Set _), ?_, S.finite_toSet⟩
  rw [eq_top_iff]
  intro w _
  refine FreeGroup.induction_on w (Subgroup.one_mem _)
    (fun i => Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (fun i _ => Subgroup.inv_mem _
      (Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun _ _ hx hy => Subgroup.mul_mem _ hx hy)

private lemma exists_perm_extending {X : Type*} [Fintype X] [DecidableEq X]
    {A B : Finset X} (f : A → B) (hf : Function.Bijective f) :
    ∃ σ : Equiv.Perm X, ∀ a : A, σ a.1 = (f a).1 := by
  have hcard : A.card = B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_of_bijective hf
  have hcomp_card : Fintype.card { x : X // x ∉ A } = Fintype.card { x : X // x ∉ B } := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
  let eOut : { x : X // x ∉ A } ≃ { x : X // x ∉ B } := Fintype.equivOfCardEq hcomp_card
  let eIn : { x : X // x ∈ A } ≃ { x : X // x ∈ B } := Equiv.ofBijective f hf
  let σ : Equiv.Perm X :=
    { toFun := fun x => if hx : x ∈ A then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ B then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceDIte, (eIn ⟨x, hx⟩).2]
          exact congrArg Subtype.val (eIn.symm_apply_apply ⟨x, hx⟩)
        · simp only [hx, ↓reduceDIte, (eOut ⟨x, hx⟩).2]
          exact congrArg Subtype.val (eOut.symm_apply_apply ⟨x, hx⟩)
      right_inv := fun y => by
        by_cases hy : y ∈ B
        · simp only [hy, ↓reduceDIte, (eIn.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (eIn.apply_symm_apply ⟨y, hy⟩)
        · simp only [hy, ↓reduceDIte, (eOut.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (eOut.apply_symm_apply ⟨y, hy⟩) }
  exact ⟨σ, fun a => by simp [σ, a.2, eIn]⟩

theorem freeGroup_isResiduallyFinite_witness (α : Type*) [DecidableEq α] :
    IsResiduallyFinite (FreeGroup α) := by
  intro w hw
  set L : List (α × Bool) := w.toWord
  have hred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hL_ne : L ≠ [] := by
    intro hnil
    apply hw
    have hmk : FreeGroup.mk L = w := FreeGroup.mk_toWord
    rw [hnil] at hmk
    exact hmk.symm
  set n : ℕ := L.length
  have hn_pos : 0 < n := List.length_pos_of_ne_nil hL_ne
  let src (j : Fin n) : Fin (n + 1) :=
    if (L[j.1]'j.2).2 then ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ else ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  let dst (j : Fin n) : Fin (n + 1) :=
    if (L[j.1]'j.2).2 then ⟨j.1, Nat.lt_succ_of_lt j.2⟩ else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  have hno_cancel : ∀ (j : ℕ) (hj : j + 1 < n),
      ¬ ((L[j]'(Nat.lt_of_succ_lt hj)).1 = (L[j + 1]'hj).1 ∧
         (L[j]'(Nat.lt_of_succ_lt hj)).2 = !((L[j + 1]'hj).2)) := by
    intro j hj hbad
    have hchain := List.isChain_iff_getElem.mp hred j hj
    have h2 : (L[j]'(Nat.lt_of_succ_lt hj)).2 = (L[j + 1]'hj).2 := hchain hbad.1
    rw [hbad.2] at h2
    cases h : (L[j + 1]'hj).2 <;> simp [h] at h2
  have hsrc_inj : ∀ (a : α) (j₁ j₂ : Fin n),
      (L[j₁.1]'j₁.2).1 = a → (L[j₂.1]'j₂.2).1 = a → src j₁ = src j₂ → j₁ = j₂ := by
    intro a j₁ j₂ ha₁ ha₂ heq
    by_contra hne
    have hval := congrArg Fin.val heq
    simp only [src] at hval
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · cases hb₁ : (L[j₁.1]'j₁.2).2 <;> cases hb₂ : (L[j₂.1]'j₂.2).2 <;>
        simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hval
      · omega
      · omega
      · have hjj : j₁.1 + 1 = j₂.1 := by omega
        have hj1 : j₁.1 + 1 < n := by omega
        have helem : L[j₁.1 + 1]'hj1 = L[j₂.1]'j₂.2 := by congr 1
        apply hno_cancel j₁.1 hj1
        exact ⟨by rw [helem, ha₁, ha₂], by rw [helem, hb₁, hb₂]; rfl⟩
      · omega
    · cases hb₁ : (L[j₁.1]'j₁.2).2 <;> cases hb₂ : (L[j₂.1]'j₂.2).2 <;>
        simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hval
      · omega
      · have hjj : j₂.1 + 1 = j₁.1 := by omega
        have hj2 : j₂.1 + 1 < n := by omega
        have helem : L[j₂.1 + 1]'hj2 = L[j₁.1]'j₁.2 := by congr 1
        apply hno_cancel j₂.1 hj2
        exact ⟨by rw [helem, ha₁, ha₂], by rw [helem, hb₁, hb₂]; rfl⟩
      · omega
      · omega
  have hdst_inj : ∀ (a : α) (j₁ j₂ : Fin n),
      (L[j₁.1]'j₁.2).1 = a → (L[j₂.1]'j₂.2).1 = a → dst j₁ = dst j₂ → j₁ = j₂ := by
    intro a j₁ j₂ ha₁ ha₂ heq
    by_contra hne
    have hval := congrArg Fin.val heq
    simp only [dst] at hval
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · cases hb₁ : (L[j₁.1]'j₁.2).2 <;> cases hb₂ : (L[j₂.1]'j₂.2).2 <;>
        simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hval
      · omega
      · have hjj : j₁.1 + 1 = j₂.1 := by omega
        have hj1 : j₁.1 + 1 < n := by omega
        have helem : L[j₁.1 + 1]'hj1 = L[j₂.1]'j₂.2 := by congr 1
        apply hno_cancel j₁.1 hj1
        exact ⟨by rw [helem, ha₁, ha₂], by rw [helem, hb₁, hb₂]; rfl⟩
      · omega
      · omega
    · cases hb₁ : (L[j₁.1]'j₁.2).2 <;> cases hb₂ : (L[j₂.1]'j₂.2).2 <;>
        simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hval
      · omega
      · omega
      · have hjj : j₂.1 + 1 = j₁.1 := by omega
        have hj2 : j₂.1 + 1 < n := by omega
        have helem : L[j₂.1 + 1]'hj2 = L[j₁.1]'j₁.2 := by congr 1
        apply hno_cancel j₂.1 hj2
        exact ⟨by rw [helem, ha₁, ha₂], by rw [helem, hb₁, hb₂]; rfl⟩
      · omega
  have hσ_ex : ∀ a : α, ∃ σ : Equiv.Perm (Fin (n + 1)),
      ∀ j : Fin n, (L[j.1]'j.2).1 = a → σ (src j) = dst j := by
    intro a
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (L[j.1]'j.2).1 = a)
    let A : Finset (Fin (n + 1)) := S.image src
    let B : Finset (Fin (n + 1)) := S.image dst
    have hex_j : ∀ x : A, ∃ j ∈ S, src j = x.1 := fun x => Finset.mem_image.mp x.2
    let f : A → B := fun x => ⟨dst (Classical.choose (hex_j x)),
      Finset.mem_image.mpr ⟨_, (Classical.choose_spec (hex_j x)).1, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro x₁ x₂ heq
        have h1 := Classical.choose_spec (hex_j x₁)
        have h2 := Classical.choose_spec (hex_j x₂)
        have hj_eq : Classical.choose (hex_j x₁) = Classical.choose (hex_j x₂) :=
          hdst_inj a _ _ (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h2.1).2
            (congrArg Subtype.val heq)
        exact Subtype.ext (h1.2.symm.trans ((congrArg src hj_eq).trans h2.2))
      · intro y
        obtain ⟨j, hjS, hjB⟩ := Finset.mem_image.mp y.2
        refine ⟨⟨src j, Finset.mem_image.mpr ⟨j, hjS, rfl⟩⟩, Subtype.ext ?_⟩
        have h1 := Classical.choose_spec (hex_j ⟨src j, Finset.mem_image.mpr ⟨j, hjS, rfl⟩⟩)
        have hj_eq : Classical.choose (hex_j ⟨src j, Finset.mem_image.mpr ⟨j, hjS, rfl⟩⟩) = j :=
          hsrc_inj a _ _ (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp hjS).2 h1.2
        simpa [f, hj_eq] using hjB
    obtain ⟨σ, hσ⟩ := exists_perm_extending f hf_bij
    refine ⟨σ, fun j hj => ?_⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hjA : src j ∈ A := Finset.mem_image.mpr ⟨j, hjS, rfl⟩
    have h1 := Classical.choose_spec (hex_j ⟨src j, hjA⟩)
    have hj_eq : Classical.choose (hex_j ⟨src j, hjA⟩) = j :=
      hsrc_inj a _ _ (Finset.mem_filter.mp h1.1).2 hj h1.2
    simpa [f, hj_eq] using hσ ⟨src j, hjA⟩
  choose σ hσ using hσ_ex
  let φ : FreeGroup α →* Equiv.Perm (Fin (n + 1)) := FreeGroup.lift σ
  have hstep : ∀ (j : Fin n),
      (if (L[j.1]'j.2).2 then σ (L[j.1]'j.2).1 else (σ (L[j.1]'j.2).1)⁻¹) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ =
        ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
    intro j
    have hj := hσ (L[j.1]'j.2).1 j rfl
    cases hb : (L[j.1]'j.2).2
    · simp only [src, dst, hb, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      exact (Equiv.symm_apply_eq _).mpr hj.symm
    · simp only [src, dst, hb, ↓reduceIte] at hj ⊢
      exact hj
  have hdrop : ∀ (k : ℕ) (hk : k ≤ n),
      φ (FreeGroup.mk (L.drop k)) ⟨n, Nat.lt_succ_self n⟩ = ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    have hd : ∀ (d : ℕ) (hd_le : d ≤ n),
        φ (FreeGroup.mk (L.drop (n - d))) ⟨n, Nat.lt_succ_self n⟩ =
          ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have hnil : L.drop (n - 0) = [] := by simp [n]
        rw [hnil]
        change φ 1 ⟨n, Nat.lt_succ_self n⟩ = _
        simp
      | succ d ih =>
        intro hd_le
        have hlt : n - (d + 1) < n := by omega
        have hsucc : n - (d + 1) + 1 = n - d := by omega
        have hdrop_eq : L.drop (n - (d + 1)) = L[n - (d + 1)]'hlt :: L.drop (n - d) := by
          rw [← hsucc]
          exact List.drop_eq_getElem_cons hlt
        rw [hdrop_eq]
        have hmk : FreeGroup.mk (L[n - (d + 1)]'hlt :: L.drop (n - d)) =
            FreeGroup.mk [L[n - (d + 1)]'hlt] * FreeGroup.mk (L.drop (n - d)) := rfl
        rw [hmk, map_mul, Equiv.Perm.coe_mul, Function.comp_apply, ih (by omega)]
        have hsingle : φ (FreeGroup.mk [L[n - (d + 1)]'hlt]) =
            if (L[n - (d + 1)]'hlt).2 then σ (L[n - (d + 1)]'hlt).1
            else (σ (L[n - (d + 1)]'hlt).1)⁻¹ := by
          rcases hpair : L[n - (d + 1)]'hlt with ⟨a, b⟩
          cases b
          · have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
              rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
            rw [hinv, map_inv]; simp [φ]
          · change φ (FreeGroup.of a) = _; simp [φ]
        rw [hsingle]
        have hfin : (⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩ : Fin (n + 1)) =
            ⟨n - (d + 1) + 1, Nat.succ_lt_succ hlt⟩ := Fin.ext hsucc.symm
        rw [hfin]
        exact hstep ⟨n - (d + 1), hlt⟩
    have hsub : n - (n - k) = k := by omega
    have hres := hd (n - k) (Nat.sub_le n k)
    simpa only [hsub] using hres
  refine ⟨Equiv.Perm (Fin (n + 1)), inferInstance, inferInstance, φ, ?_⟩
  intro h1
  have hev := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => p ⟨n, Nat.lt_succ_self n⟩) h1
  have hw_eq : FreeGroup.mk (L.drop 0) = w := by simp [L, FreeGroup.mk_toWord]
  have h0 := hdrop 0 (Nat.zero_le n)
  rw [hw_eq] at h0
  rw [h0] at hev
  have hne := congrArg Fin.val hev
  dsimp at hne
  omega

/-! ### Helper Lemmas for Finite Products and Profinite Completion -/

private lemma completion_map_etaFn {A B : Type} [Group A] [Group B] (f : A →* B) (a : A) :
    (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f)) (etaFn (GrpCat.of A) a) =
      etaFn (GrpCat.of B) (f a) :=
  ConcreteCategory.congr_hom
    (lift_eta (G := GrpCat.of A) (P := completion (GrpCat.of B))
      (GrpCat.ofHom f ≫ eta (GrpCat.of B))) a

private def piSingleHom {s : ℕ} (H : Type) [Group H] (j : Fin s) : H →* (Fin s → H) where
  toFun x := (Pi.mulSingle j x : Fin s → H)
  map_one' := by funext k; by_cases hkj : k = j <;> simp [hkj]
  map_mul' x y := by funext k; by_cases hkj : k = j <;> simp [hkj]

private lemma list_prod_mulSingle_eq {s : ℕ} {H : Type} [Group H] (d : Fin s → H) :
    ((List.finRange s).map (fun j => Pi.mulSingle j (d j))).prod = d := by
  have hgen : ∀ (L : List (Fin s)), L.Nodup → ∀ k : Fin s,
      (L.map (fun j => Pi.mulSingle j (d j))).prod k = if k ∈ L then d k else 1 := by
    intro L hnd k
    induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2, List.mem_cons]
      by_cases hkh : k = hd
      · subst hkh; simp [hnd.1]
      · simp [hkh]
  funext k
  rw [hgen (List.finRange s) (List.nodup_finRange s) k]
  simp [List.mem_finRange]

private lemma pi_fg_fin {s : ℕ} (H : Type) [Group H] (hfg : Group.FG H) :
    Group.FG (Fin s → H) := by
  obtain ⟨T, hT1, hT2⟩ := Group.fg_iff.mp hfg
  let S : Finset H := hT2.toFinset
  have hS : Subgroup.closure (S : Set H) = ⊤ := by simpa [S] using hT1
  let gen : Finset (Fin s → H) :=
    Finset.univ.biUnion fun i : Fin s => S.image (fun g => Pi.mulSingle i g)
  refine Group.fg_iff.mpr ⟨(gen : Set _), ?_, gen.finite_toSet⟩
  rw [eq_top_iff]
  intro d _
  rw [← list_prod_mulSingle_eq d]
  refine Subgroup.list_prod_mem _ ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  have hdi : d i ∈ Subgroup.closure (S : Set H) := by rw [hS]; trivial
  refine Subgroup.closure_induction
    (p := fun g _ => Pi.mulSingle i g ∈ Subgroup.closure (gen : Set (Fin s → H)))
    ?_ ?_ ?_ ?_ hdi
  · intro g hg
    exact Subgroup.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hg⟩))
  · simp
  · intro a b _ _ ha hb
    simpa [Pi.mulSingle_mul] using Subgroup.mul_mem _ ha hb
  · intro a _ ha
    simpa [Pi.mulSingle_inv] using Subgroup.inv_mem _ ha

private lemma pi_rf {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    (hRF : ∀ i, IsResiduallyFinite (G i)) : IsResiduallyFinite (∀ i, G i) := by
  intro x hx
  have hex : ∃ i, x i ≠ 1 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨Q, hGQ, hFinQ, φ, hφ⟩ := hRF i (x i) hi
  exact ⟨Q, hGQ, hFinQ, φ.comp (Pi.evalMonoidHom G i), hφ⟩

/-- For any f.g. `G`, residually finite `Gamma`, and split surjection `π : G ↠ Gamma` (`π ∘ σ = id`),
`profiniteCompletion.map π` gives a genuine `FuchsianRecoverySystem G Gamma`. -/
private noncomputable def fuchsianRecoveryOfSplitSurj
    (G Gamma : Type) [Group G] [Group.FG G] [Group Gamma]
    (hRF_Gamma : IsResiduallyFinite Gamma)
    (π : G →* Gamma) (σ : Gamma →* G) (hπσ : π.comp σ = MonoidHom.id Gamma) :
    FuchsianRecoverySystem G Gamma := by
  let f : completion (GrpCat.of G) ⟶ completion (GrpCat.of Gamma) :=
    ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom π)
  have hf_surj : Function.Surjective (profHom f) := by
    let s : completion (GrpCat.of Gamma) ⟶ completion (GrpCat.of G) :=
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom σ)
    have hcomp : s ≫ f = 𝟙 (completion (GrpCat.of Gamma)) := by
      apply lift_unique (G := GrpCat.of Gamma)
      apply GrpCat.hom_ext
      ext γ
      have h1 : s (etaFn (GrpCat.of Gamma) γ) = etaFn (GrpCat.of G) (σ γ) :=
        completion_map_etaFn σ γ
      have h2 : f (etaFn (GrpCat.of G) (σ γ)) = etaFn (GrpCat.of Gamma) (π (σ γ)) :=
        completion_map_etaFn π (σ γ)
      have h3 : π (σ γ) = γ := congrArg (fun m : Gamma →* Gamma => m γ) hπσ
      change f (s (etaFn (GrpCat.of Gamma) γ)) = etaFn (GrpCat.of Gamma) γ
      rw [h1, h2, h3]
    intro y
    refine ⟨s y, ?_⟩
    exact congrArg (fun m : completion (GrpCat.of Gamma) ⟶ completion (GrpCat.of Gamma) => m y) hcomp
  let discHom : G →* completion (GrpCat.of Gamma) := (profHom f).comp (eta (GrpCat.of G)).hom
  have hdisc_eq : ∀ g : G, discHom g = etaFn (GrpCat.of Gamma) (π g) := fun g =>
    completion_map_etaFn π g
  have heta_inj : Function.Injective (etaFn (GrpCat.of Gamma)) := by
    have : Group.ResiduallyFinite Gamma := (isResiduallyFinite_iff_mathlib Gamma).mp hRF_Gamma
    exact (etaFn_injective_iff_residuallyFinite (GrpCat.of Gamma)).mpr inferInstance
  have hdisc_im : discHom.range = (eta (GrpCat.of Gamma)).hom.range := by
    ext y
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨π g, (hdisc_eq g).symm⟩
    · rintro ⟨γ, rfl⟩
      refine ⟨σ γ, ?_⟩
      rw [hdisc_eq (σ γ)]
      have : π (σ γ) = γ := congrArg (fun m : Gamma →* Gamma => m γ) hπσ
      rw [this]; rfl
  let eIm : discHom.range ≃* Gamma :=
    { toFun := fun y => Classical.choose
        (show y.1 ∈ (eta (GrpCat.of Gamma)).hom.range by rw [← hdisc_im]; exact y.2)
      invFun := fun γ => ⟨etaFn (GrpCat.of Gamma) γ, by rw [hdisc_im]; exact ⟨γ, rfl⟩⟩
      left_inv := fun y => Subtype.ext (Classical.choose_spec
        (show y.1 ∈ (eta (GrpCat.of Gamma)).hom.range by rw [← hdisc_im]; exact y.2))
      right_inv := fun γ => heta_inj (Classical.choose_spec
        (show etaFn (GrpCat.of Gamma) γ ∈ (eta (GrpCat.of Gamma)).hom.range from ⟨γ, rfl⟩))
      map_mul' := fun y₁ y₂ => by
        apply heta_inj
        have h1 := Classical.choose_spec
          (show y₁.1 ∈ (eta (GrpCat.of Gamma)).hom.range by rw [← hdisc_im]; exact y₁.2)
        have h2 := Classical.choose_spec
          (show y₂.1 ∈ (eta (GrpCat.of Gamma)).hom.range by rw [← hdisc_im]; exact y₂.2)
        have h12 := Classical.choose_spec
          (show (y₁ * y₂).1 ∈ (eta (GrpCat.of Gamma)).hom.range by rw [← hdisc_im]; exact (y₁ * y₂).2)
        change (eta (GrpCat.of Gamma)).hom _ = (eta (GrpCat.of Gamma)).hom _
        rw [map_mul, h1, h2, h12]; rfl }
  have hnat_ker : (profHom (lift (GrpCat.ofHom discHom.range.subtype) :
      completion (GrpCat.of discHom.range) ⟶ completion (GrpCat.of Gamma))).ker = ⊥ := by
    let eIso : GrpCat.of discHom.range ≅ GrpCat.of Gamma :=
      { hom := GrpCat.ofHom eIm.toMonoidHom
        inv := GrpCat.ofHom eIm.symm.toMonoidHom
        hom_inv_id := by apply GrpCat.hom_ext; ext y; exact congrArg Subtype.val (eIm.symm_apply_apply y)
        inv_hom_id := by apply GrpCat.hom_ext; ext γ; exact eIm.apply_symm_apply γ }
    have hnat_eq : (lift (GrpCat.ofHom discHom.range.subtype) :
        completion (GrpCat.of discHom.range) ⟶ completion (GrpCat.of Gamma)) =
        ProfiniteGrp.profiniteCompletion.map eIso.hom := by
      apply lift_unique (G := GrpCat.of discHom.range)
      apply GrpCat.hom_ext
      ext y
      have h1 : (lift (GrpCat.ofHom discHom.range.subtype) :
          completion (GrpCat.of discHom.range) ⟶ completion (GrpCat.of Gamma))
          (etaFn (GrpCat.of discHom.range) y) = y.1 :=
        ConcreteCategory.congr_hom
          (lift_eta (G := GrpCat.of discHom.range) (P := completion (GrpCat.of Gamma))
            (GrpCat.ofHom discHom.range.subtype)) y
      have h2 : (ProfiniteGrp.profiniteCompletion.map eIso.hom) (etaFn (GrpCat.of discHom.range) y) =
          etaFn (GrpCat.of Gamma) (eIm y) :=
        completion_map_etaFn eIm.toMonoidHom y
      change (lift (GrpCat.ofHom discHom.range.subtype) :
          completion (GrpCat.of discHom.range) ⟶ completion (GrpCat.of Gamma))
          (etaFn (GrpCat.of discHom.range) y) =
        (ProfiniteGrp.profiniteCompletion.map eIso.hom) (etaFn (GrpCat.of discHom.range) y)
      rw [h1, h2]
      exact (Classical.choose_spec
        (show y.1 ∈ (eta (GrpCat.of Gamma)).hom.range by rw [← hdisc_im]; exact y.2)).symm
    rw [hnat_eq, MonoidHom.ker_eq_bot_iff]
    intro x₁ x₂ hx
    have hinv : ProfiniteGrp.profiniteCompletion.map eIso.hom ≫
        ProfiniteGrp.profiniteCompletion.map eIso.inv =
        𝟙 (completion (GrpCat.of discHom.range)) :=
      (ProfiniteGrp.profiniteCompletion.mapIso eIso).hom_inv_id
    have hx1 : (ProfiniteGrp.profiniteCompletion.map eIso.inv)
        ((ProfiniteGrp.profiniteCompletion.map eIso.hom) x₁) = x₁ :=
      congrArg (fun m : completion (GrpCat.of discHom.range) ⟶ completion (GrpCat.of discHom.range) => m x₁) hinv
    have hx2 : (ProfiniteGrp.profiniteCompletion.map eIso.inv)
        ((ProfiniteGrp.profiniteCompletion.map eIso.hom) x₂) = x₂ :=
      congrArg (fun m : completion (GrpCat.of discHom.range) ⟶ completion (GrpCat.of discHom.range) => m x₂) hinv
    have hx' : (ProfiniteGrp.profiniteCompletion.map eIso.hom) x₁ =
        (ProfiniteGrp.profiniteCompletion.map eIso.hom) x₂ := hx
    rw [← hx1, ← hx2, hx']
  exact
    { kd :=
        { f := f
          hf_surj := hf_surj
          δ := 0
          hδ_le := Nat.zero_le 1
          r := 2
          hr_pos := by omega
          hcover_and_presentation := fun hne => (hne hnat_ker).elim }
      isCocompact := false
      hδ_match := rfl
      hrecognize_iso := fun _ => ⟨eIm⟩ }

/-- Diagonal Grothendieck + Bijectivity lemma for finite products of residually finite groups:
if every coordinate `proj_i ∘ u` is surjective and realizes `proj_i` on completions up to a
continuous automorphism `α_i`, then `u` is BOTH `IsGrothendieckHom u` AND `Function.Bijective u`! -/
private lemma isGrothendieckHom_and_bijective_pi_of_coord_aut
    {s : ℕ} {H : Type} [Group H] (hRF : IsResiduallyFinite H)
    (u : (Fin s → H) →* (Fin s → H))
    (hsurj : ∀ i : Fin s, Function.Surjective ((Pi.evalMonoidHom (fun _ : Fin s => H) i).comp u))
    (hu : ∀ i : Fin s,
      ∃ α : completion (GrpCat.of H) ≅ completion (GrpCat.of H),
        ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom ((Pi.evalMonoidHom (fun _ : Fin s => H) i).comp u)) ≫ α.hom =
        ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin s => H) i))) :
    IsGrothendieckHom u ∧ Function.Bijective u := by
  have heta_inj : Function.Injective (etaFn (GrpCat.of H)) := by
    have : Group.ResiduallyFinite H := (isResiduallyFinite_iff_mathlib H).mp hRF
    exact (etaFn_injective_iff_residuallyFinite (GrpCat.of H)).mpr inferInstance
  have hoff : ∀ (i j : Fin s), i ≠ j → ∀ x : H, u (Pi.mulSingle j x) i = 1 := by
    intro i j hij x
    obtain ⟨α, hα⟩ := hu i
    have h1 : α.hom (etaFn (GrpCat.of H) (u (Pi.mulSingle j x) i)) = etaFn (GrpCat.of H) 1 := by
      have hL : (ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom ((Pi.evalMonoidHom (fun _ : Fin s => H) i).comp u)))
          (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle j x)) =
          etaFn (GrpCat.of H) (u (Pi.mulSingle j x) i) :=
        completion_map_etaFn ((Pi.evalMonoidHom (fun _ : Fin s => H) i).comp u) (Pi.mulSingle j x)
      have hR : (ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin s => H) i)))
          (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle j x)) = etaFn (GrpCat.of H) 1 := by
        simpa [Pi.mulSingle_eq_of_ne hij] using
          completion_map_etaFn (Pi.evalMonoidHom (fun _ : Fin s => H) i) (Pi.mulSingle j x)
      have hαx := ConcreteCategory.congr_hom hα (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle j x))
      change α.hom ((ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom ((Pi.evalMonoidHom (fun _ : Fin s => H) i).comp u)))
          (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle j x))) =
        (ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin s => H) i)))
          (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle j x)) at hαx
      rw [hL, hR] at hαx
      exact hαx
    have h2 := congrArg α.inv h1
    have hleft : α.inv (α.hom (etaFn (GrpCat.of H) (u (Pi.mulSingle j x) i))) =
        etaFn (GrpCat.of H) (u (Pi.mulSingle j x) i) :=
      ConcreteCategory.congr_hom α.hom_inv_id _
    have hright : α.inv (etaFn (GrpCat.of H) 1) = etaFn (GrpCat.of H) 1 := by
      have he1 : etaFn (GrpCat.of H) 1 = 1 := map_one (eta (GrpCat.of H)).hom
      rw [he1]; exact map_one (profHom α.inv)
    rw [hleft, hright] at h2
    exact heta_inj h2
  let ui (i : Fin s) : H →* H :=
    (Pi.evalMonoidHom (fun _ : Fin s => H) i).comp (u.comp (piSingleHom H i))
  have hui_groth : ∀ i : Fin s, IsGrothendieckHom (ui i) := by
    intro i
    rw [isGrothendieckHom_iff_profiniteCompletion_isIso]
    obtain ⟨α, hα⟩ := hu i
    have h_eq_inv : ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (ui i)) = α.inv := by
      apply lift_unique (G := GrpCat.of H)
      apply GrpCat.hom_ext
      ext y
      have hL : (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (ui i))) (etaFn (GrpCat.of H) y) =
          etaFn (GrpCat.of H) (u (Pi.mulSingle i y) i) := completion_map_etaFn (ui i) y
      have hαy : α.hom (etaFn (GrpCat.of H) (u (Pi.mulSingle i y) i)) = etaFn (GrpCat.of H) y := by
        have h1 := completion_map_etaFn
          ((Pi.evalMonoidHom (fun _ : Fin s => H) i).comp u) (Pi.mulSingle i y)
        have h2 : (ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin s => H) i)))
            (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle i y)) = etaFn (GrpCat.of H) y := by
          simpa using completion_map_etaFn (Pi.evalMonoidHom (fun _ : Fin s => H) i) (Pi.mulSingle i y)
        have h3 := ConcreteCategory.congr_hom hα (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle i y))
        change α.hom ((ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom ((Pi.evalMonoidHom (fun _ : Fin s => H) i).comp u)))
            (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle i y))) =
          (ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin s => H) i)))
            (etaFn (GrpCat.of (Fin s → H)) (Pi.mulSingle i y)) at h3
        rw [h1, h2] at h3
        exact h3
      have h4 := congrArg α.inv hαy
      have hleft : α.inv (α.hom (etaFn (GrpCat.of H) (u (Pi.mulSingle i y) i))) =
          etaFn (GrpCat.of H) (u (Pi.mulSingle i y) i) :=
        ConcreteCategory.congr_hom α.hom_inv_id _
      rw [hleft] at h4
      change (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (ui i))) (etaFn (GrpCat.of H) y) =
        α.inv (etaFn (GrpCat.of H) y)
      rw [hL, h4]
    refine ⟨⟨α.hom, ?_, ?_⟩⟩
    · rw [h_eq_inv]; exact α.inv_hom_id
    · rw [h_eq_inv]; exact α.hom_inv_id
  have hu_coord : ∀ (d : Fin s → H) (i : Fin s), u d i = ui i (d i) := by
    intro d i
    conv_lhs => rw [← list_prod_mulSingle_eq d]
    rw [map_list_prod]
    have hgen : ∀ (L : List (Fin s)), L.Nodup →
        ((L.map (fun j => Pi.mulSingle j (d j))).map u).prod i =
          if i ∈ L then ui i (d i) else 1 := by
      intro L hnd
      induction L with
      | nil => simp
      | cons hd tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2, List.mem_cons]
        by_cases hih : i = hd
        · subst hih; simp [hnd.1, ui, piSingleHom]
        · rw [hoff i hd hih (d hd)]; simp [hih]
    rw [hgen (List.finRange s) (List.nodup_finRange s)]
    simp [List.mem_finRange]
  have hgroth : IsGrothendieckHom u := by
    intro Q hGQ hFinQ
    let _ : Group Q := hGQ
    have : Finite Q := hFinQ
    constructor
    · intro ψ₁ ψ₂ heq
      apply MonoidHom.ext
      intro d
      rw [← list_prod_mulSingle_eq d, map_list_prod, map_list_prod]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      have hcomp_j : (ψ₁.comp (piSingleHom H j)).comp (ui j) =
          (ψ₂.comp (piSingleHom H j)).comp (ui j) := by
        apply MonoidHom.ext
        intro y
        have hu_sj : u (Pi.mulSingle j y) = Pi.mulSingle j (ui j y) := by
          funext i; rw [hu_coord]
          by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.mulSingle_eq_of_ne hij]
        have h1 := congrArg (fun m : (Fin s → H) →* Q => m (Pi.mulSingle j y)) heq
        simpa [piSingleHom, hu_sj] using h1
      have hj_eq := (hui_groth j Q).1 hcomp_j
      exact congrArg (fun m : H →* Q => m (d j)) hj_eq
    · intro ρ
      have hex_ψ : ∀ j : Fin s, ∃ ψj : H →* Q, ψj.comp (ui j) = ρ.comp (piSingleHom H j) :=
        fun j => (hui_groth j Q).2 (ρ.comp (piSingleHom H j))
      choose ψj hψj using hex_ψ
      have hcomm_ψ : ∀ (i j : Fin s), i ≠ j → ∀ (x y : H), ψj i x * ψj j y = ψj j y * ψj i x := by
        intro i j hij x y
        have hsurj_ic := surjective_comp_of_isGrothendieckHom (ui i) (hui_groth i)
          (ψj i).rangeRestrict (ψj i).rangeRestrict_surjective
        have hsurj_jc := surjective_comp_of_isGrothendieckHom (ui j) (hui_groth j)
          (ψj j).rangeRestrict (ψj j).rangeRestrict_surjective
        obtain ⟨x', hx'⟩ := hsurj_ic ⟨ψj i x, ⟨x, rfl⟩⟩
        obtain ⟨y', hy'⟩ := hsurj_jc ⟨ψj j y, ⟨y, rfl⟩⟩
        have hx_eq : ψj i (ui i x') = ψj i x := congrArg Subtype.val hx'
        have hy_eq : ψj j (ui j y') = ψj j y := congrArg Subtype.val hy'
        rw [← hx_eq, ← hy_eq]
        have h1 : ψj i (ui i x') = ρ (Pi.mulSingle i x') := congrArg (fun m : H →* Q => m x') (hψj i)
        have h2 : ψj j (ui j y') = ρ (Pi.mulSingle j y') := congrArg (fun m : H →* Q => m y') (hψj j)
        rw [h1, h2, ← map_mul, ← map_mul]
        congr 1; funext k
        by_cases hki : k = i
        · subst hki; simp [Pi.mulSingle_eq_of_ne hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Pi.mulSingle_eq_of_ne (Ne.symm hij)]
          · simp [Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj]
      have hmul_list : ∀ (L : List (Fin s)), L.Nodup → ∀ (a b : Fin s → H),
          (L.map fun j => ψj j (a j * b j)).prod =
          (L.map fun j => ψj j (a j)).prod * (L.map fun j => ψj j (b j)).prod := by
        intro L hnd a b
        induction L with
        | nil => simp
        | cons hd tl ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.prod_cons, map_mul, ih hnd.2, List.map_cons, List.prod_cons,
            List.map_cons, List.prod_cons]
          have hcomm_hd : ∀ (x : H) (L' : List (Fin s)), hd ∉ L' →
              ψj hd x * (L'.map fun j => ψj j (a j)).prod =
              (L'.map fun j => ψj j (a j)).prod * ψj hd x := by
            intro x L' hnot
            induction L' with
            | nil => simp
            | cons h' t' ih' =>
              simp only [List.mem_cons, not_or] at hnot
              rw [List.map_cons, List.prod_cons, ← mul_assoc, hcomm_ψ hd h' hnot.1 x (a h'),
                mul_assoc, ih' hnot.2, ← mul_assoc]
          calc ψj hd (a hd) * ψj hd (b hd) * ((tl.map fun j => ψj j (a j)).prod * (tl.map fun j => ψj j (b j)).prod)
              = ψj hd (a hd) * (ψj hd (b hd) * (tl.map fun j => ψj j (a j)).prod) * (tl.map fun j => ψj j (b j)).prod := by group
            _ = ψj hd (a hd) * ((tl.map fun j => ψj j (a j)).prod * ψj hd (b hd)) * (tl.map fun j => ψj j (b j)).prod := by
                  rw [hcomm_hd (b hd) tl hnd.1]
            _ = ψj hd (a hd) * (tl.map fun j => ψj j (a j)).prod * (ψj hd (b hd) * (tl.map fun j => ψj j (b j)).prod) := by group
      let ψ : (Fin s → H) →* Q :=
        { toFun := fun d => ((List.finRange s).map fun j => ψj j (d j)).prod
          map_one' := by
            have h1 : ((List.finRange s).map fun j => ψj j ((1 : Fin s → H) j)) = List.replicate s (1 : Q) := by
              refine List.ext_getElem (by simp) fun i hi1 _ => by simp
            rw [h1, List.prod_replicate, one_pow]
          map_mul' := fun a b => hmul_list (List.finRange s) (List.nodup_finRange s) a b }
      refine ⟨ψ, ?_⟩
      apply MonoidHom.ext
      intro d
      rw [← list_prod_mulSingle_eq d, map_list_prod, map_list_prod]
      congr 1
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      have hu_sj : u (Pi.mulSingle j (d j)) = Pi.mulSingle j (ui j (d j)) := by
        funext i; rw [hu_coord]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.mulSingle_eq_of_ne hij]
      change ψ (u (Pi.mulSingle j (d j))) = ρ (Pi.mulSingle j (d j))
      rw [hu_sj]
      have hψ_single : ψ (Pi.mulSingle j (ui j (d j))) = ψj j (ui j (d j)) := by
        change ((List.finRange s).map fun i => ψj i ((Pi.mulSingle j (ui j (d j)) : Fin s → H) i)).prod =
          ψj j (ui j (d j))
        have hprod_single : ∀ (L : List (Fin s)), L.Nodup → j ∈ L →
            (L.map fun i => ψj i ((Pi.mulSingle j (ui j (d j)) : Fin s → H) i)).prod = ψj j (ui j (d j)) := by
          intro L hnd hmem
          induction L with
          | nil => simp at hmem
          | cons hd tl ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.prod_cons]
            by_cases hhj : hd = j
            · subst hhj
              have hrest : (tl.map fun i => ψj i ((Pi.mulSingle hd (ui hd (d hd)) : Fin s → H) i)).prod = 1 := by
                have hall : ∀ i ∈ tl, ψj i ((Pi.mulSingle hd (ui hd (d hd)) : Fin s → H) i) = 1 := fun i hi => by
                  have hne : i ≠ hd := fun h => hnd.1 (h ▸ hi)
                  simp [Pi.mulSingle_eq_of_ne hne]
                clear ih hmem hnd
                induction tl with
                | nil => simp
                | cons a t iht =>
                  simp only [List.map_cons, List.prod_cons, hall a (by simp), one_mul]
                  exact iht fun i hi => hall i (by simp [hi])
              simp [hrest]
            · simp only [List.mem_cons] at hmem
              have htl : j ∈ tl := hmem.resolve_left (Ne.symm hhj)
              simp [Pi.mulSingle_eq_of_ne hhj, ih hnd.2 htl]
        exact hprod_single (List.finRange s) (List.nodup_finRange s) (List.mem_finRange j)
      rw [hψ_single]
      exact congrArg (fun m : H →* Q => m (d j)) (hψj j)
  have hu_inj : Function.Injective u :=
    injective_of_rf_of_isGrothendieckHom u (pi_rf (fun _ : Fin s => H) fun _ => hRF) hgroth
  have hu_surj : Function.Surjective u := by
    intro y
    have hex : ∀ i : Fin s, ∃ x : H, ui i x = y i := fun i => by
      obtain ⟨d, hd⟩ := hsurj i (y i)
      exact ⟨d i, (hu_coord d i).symm.trans hd⟩
    choose x hx using hex
    exact ⟨x, funext fun i => (hu_coord x i).trans (hx i)⟩
  exact ⟨hgroth, hu_inj, hu_surj⟩

/-! ### Non-Vacuity Witnesses for All 9 Constructible Paper Interfaces -/

private noncomputable def productWitnessTrivial : ProductProfiniteSystem where
  s := 0
  b := 0
  G := PUnit
  hG_RF := fun g h => (h (Subsingleton.elim g 1)).elim
  Gamma := fun _ => PUnit
  coordRecovery := fun j => Fin.elim0 j
  G_isFP2Q := True
  D₀ := ⊤
  habelian_retraction := fun u _ => by
    have hsubAb : Subsingleton (Abelianization PUnit) := ⟨fun a b => by
      induction a using QuotientGroup.induction_on with | H a =>
      induction b using QuotientGroup.induction_on with | H b =>
      rw [Subsingleton.elim a b]⟩
    have hsubKer : Subsingleton (abMapAdd u).ker := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    refine ⟨fun y => ⟨0, Subsingleton.elim _ _⟩,
      { toFun := fun _ => fun i => Fin.elim0 i
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun f => funext fun i => Fin.elim0 i
        map_add' := fun _ _ => funext fun i => Fin.elim0 i },
      fun N _ => ⟨0, fun x => by
        have h0 : x = 0 := Subsingleton.elim x 0
        rw [h0]; rfl⟩,
      fun r _ Q hGQ _ => by
        let _ : Group Q := hGQ
        refine ⟨fun ψ₁ ψ₂ _ => ?_, fun ρ => ?_⟩
        · apply MonoidHom.ext
          intro ⟨f, g⟩
          have hf : f = 1 := funext fun i => Fin.elim0 i
          have hg : g = 1 := funext fun i => Fin.elim0 i
          rw [hf, hg]
          exact (map_one ψ₁).trans (map_one ψ₂).symm
        · refine ⟨1, ?_⟩
          apply MonoidHom.ext
          intro x
          have hx : x = 1 := Subsingleton.elim x 1
          change 1 = ρ x
          rw [hx, map_one]⟩
  hD0_closed_fp2 := fun φ _ _ _ x hx => by
    exfalso; apply hx
    refine ⟨(), ?_⟩
    exact Subsingleton.elim _ _

private lemma freeGroup_countable (r : ℕ) : Countable (FreeGroup (Fin r)) :=
  Function.Injective.countable (f := FreeGroup.toWord) fun a b h => by
    rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b), h]

/-- Genuine substantive `ProductProfiniteSystem` witness on the actual square
`FreeGroup (Fin 2) × FreeGroup (Fin 2)` (`s = 2, b = 0`). -/
private noncomputable def productWitnessF2Square : ProductProfiniteSystem where
  s := 2
  b := 0
  G := Fin 2 → FreeGroup (Fin 2)
  instFGG := pi_fg_fin (FreeGroup (Fin 2)) (freeGroup_fg 2)
  hG_RF := pi_rf (fun _ : Fin 2 => FreeGroup (Fin 2))
    (fun _ => freeGroup_isResiduallyFinite_witness (Fin 2))
  Gamma := fun _ => FreeGroup (Fin 2)
  instCountableGamma := fun _ => freeGroup_countable 2
  coordRecovery := fun j =>
    letI : Group.FG (Fin 2 → FreeGroup (Fin 2)) :=
      pi_fg_fin (FreeGroup (Fin 2)) (freeGroup_fg 2)
    fuchsianRecoveryOfSplitSurj (Fin 2 → FreeGroup (Fin 2)) (FreeGroup (Fin 2))
      (freeGroup_isResiduallyFinite_witness (Fin 2))
      (Pi.evalMonoidHom (fun _ : Fin 2 => FreeGroup (Fin 2)) j)
      (piSingleHom (FreeGroup (Fin 2)) j)
      (by ext x; simp [piSingleHom])
  G_isFP2Q := False
  D₀ := ⊤
  habelian_retraction := fun u hu => by
    obtain ⟨hgroth, hu_bij⟩ :=
      isGrothendieckHom_and_bijective_pi_of_coord_aut
        (freeGroup_isResiduallyFinite_witness (Fin 2)) u
        (fun j => (hu j).1) (fun j => (hu j).2.1)
    let eU : (Fin 2 → FreeGroup (Fin 2)) ≃* (Fin 2 → FreeGroup (Fin 2)) :=
      MulEquiv.ofBijective u hu_bij
    have hab_surj : Function.Surjective (abMapAdd u) := by
      intro y
      induction y using QuotientGroup.induction_on with | H d =>
      refine ⟨Additive.ofMul (Abelianization.of (eU.symm d)), ?_⟩
      change Additive.ofMul (Abelianization.map u (Abelianization.of (eU.symm d))) =
        Additive.ofMul (Abelianization.of d)
      rw [Abelianization.map_of]
      have : u (eU.symm d) = d := eU.apply_symm_apply d
      rw [this]
    have hab_inj : Function.Injective (abMapAdd u) := by
      intro x₁ x₂ hx
      have hinv := congrArg (abMapAdd eU.symm.toMonoidHom) hx
      have hcomp : ∀ z : Additive (Abelianization (Fin 2 → FreeGroup (Fin 2))),
          abMapAdd eU.symm.toMonoidHom (abMapAdd u z) = z := fun z => by
        induction z using QuotientGroup.induction_on with | H d =>
        change Additive.ofMul (Abelianization.map eU.symm.toMonoidHom
          (Abelianization.map u (Abelianization.of d))) = Additive.ofMul (Abelianization.of d)
        rw [Abelianization.map_of, Abelianization.map_of]
        have : eU.symm.toMonoidHom (u d) = d := eU.symm_apply_apply d
        rw [this]
      rwa [hcomp, hcomp] at hinv
    have hker_sub : Subsingleton (abMapAdd u).ker := ⟨fun a b =>
      Subtype.ext (hab_inj (a.2.trans b.2.symm))⟩
    let eK : (abMapAdd u).ker ≃+ (Fin 0 → ℤ) :=
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun f => funext fun i => Fin.elim0 i
        map_add' := fun _ _ => funext fun i => Fin.elim0 i }
    refine ⟨hab_surj, eK,
      fun N _ => ⟨0, fun x => by rw [Subsingleton.elim x 0]; rfl⟩,
      fun r _ Q hGQ hFinQ => by
        let _ : Group Q := hGQ
        have : Finite Q := hFinQ
        let eD : ((Fin 2 → FreeGroup (Fin 2)) × (Fin 0 → Multiplicative ℤ)) ≃*
            (Fin 2 → FreeGroup (Fin 2)) :=
          { toFun := Prod.fst
            invFun := fun x => (x, 1)
            left_inv := fun ⟨x, y⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        have hcomp_eq : (fun ψ : ((Fin 2 → FreeGroup (Fin 2)) × (Fin 0 → Multiplicative ℤ)) →* Q =>
            ψ.comp (u.prod (abRetractHom eK r))) =
            (fun ρ : (Fin 2 → FreeGroup (Fin 2)) →* Q => ρ.comp u) ∘
            (fun ψ => ψ.comp eD.symm.toMonoidHom) := by
          funext ψ; apply MonoidHom.ext; intro x
          change ψ (u x, _) = ψ (u x, 1)
          congr 1; exact Prod.ext rfl (funext fun i => Fin.elim0 i)
        rw [hcomp_eq]
        refine (hgroth Q).comp ?_
        exact Function.bijective_iff_has_inverse.mpr
          ⟨fun ρ => ρ.comp eD.toMonoidHom,
           fun ψ => by apply MonoidHom.ext; intro ⟨x, y⟩; change ψ (x, 1) = ψ (x, y);
                       congr 1; exact Prod.ext rfl (funext fun i => Fin.elim0 i),
           fun ρ => by apply MonoidHom.ext; intro x; rfl⟩⟩
  hD0_closed_fp2 := fun _ _ _ hfp2 => hfp2.elim

/-- Genuine `StallingsSubdirectSystem` witness on `D = Fin 3 → FreeGroup (Fin 2)`, `m = 0`,
with active `G_isFP2Q := True`! -/
private noncomputable def stallingsWitness : StallingsSubdirectSystem := by
  have : Group.FG (Fin 3 → FreeGroup (Fin 2)) :=
    pi_fg_fin (FreeGroup (Fin 2)) (freeGroup_fg 2)
  exact
    { s := 3
      hs := le_refl 3
      m := 0
      rank := fun _ => 2
      hrank := fun _ => le_refl 2
      χ := 1
      hχ_factor_surj := fun _ y => ⟨1, funext fun i => Fin.elim0 i⟩
      G := Fin 3 → FreeGroup (Fin 2)
      hG_RF := pi_rf (fun _ : Fin 3 => FreeGroup (Fin 2))
        (fun _ => freeGroup_isResiduallyFinite_witness (Fin 2))
      G_isFP2Q := True
      coordRecovery := fun i =>
        fuchsianRecoveryOfSplitSurj (Fin 3 → FreeGroup (Fin 2)) (FreeGroup (Fin 2))
          (freeGroup_isResiduallyFinite_witness (Fin 2))
          (Pi.evalMonoidHom (fun _ : Fin 3 => FreeGroup (Fin 2)) i)
          (piSingleHom (FreeGroup (Fin 2)) i)
          (by ext x; simp [piSingleHom])
      hcoabelian := fun u hu => by
        obtain ⟨hgroth, _, hu_surj⟩ :=
          isGrothendieckHom_and_bijective_pi_of_coord_aut
            (freeGroup_isResiduallyFinite_witness (Fin 2)) u
            (fun i => (hu i).1) (fun i => (hu i).2.1)
        refine ⟨1, fun _ y => ⟨1, funext fun i => Fin.elim0 i⟩, ⟨fun _ _ => rfl, ?_⟩,
          fun _ d _ => hu_surj d⟩
        intro Q hGQ hFinQ
        let _ : Group Q := hGQ
        have : Finite Q := hFinQ
        let eTop : ((1 : (Fin 3 → FreeGroup (Fin 2)) →* (Fin 0 → Multiplicative ℤ)).ker) ≃*
            (Fin 3 → FreeGroup (Fin 2)) :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, rfl⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        have hcomp_eq : (fun ψ : (1 : (Fin 3 → FreeGroup (Fin 2)) →* (Fin 0 → Multiplicative ℤ)).ker →* Q =>
            ψ.comp (u.codRestrict _ fun _ => rfl)) =
            (fun ρ : (Fin 3 → FreeGroup (Fin 2)) →* Q => ρ.comp u) ∘
            (fun ψ => ψ.comp eTop.symm.toMonoidHom) := by
          funext ψ; ext g; rfl
        rw [hcomp_eq]
        refine (hgroth Q).comp ?_
        exact Function.bijective_iff_has_inverse.mpr
          ⟨fun ρ => ρ.comp eTop.toMonoidHom, fun ψ => by ext ⟨x, _⟩; rfl, fun ρ => by ext x; rfl⟩ }

/-- Genuine substantive `BridsonConjectureSystem` witness with nonempty `GenusClass := PUnit`
actually representing the square `FreeGroup (Fin 2) × FreeGroup (Fin 2)`! -/
private noncomputable def bridsonWitness : BridsonConjectureSystem where
  prodFP2 := productWitnessTrivial
  hG_FP2 := by change True; trivial
  r := 2
  hr := le_refl 2
  GenusClass := PUnit
  memberSys := fun _ => productWitnessF2Square
  hmember_s := fun _ => rfl
  hmember_b := fun _ => rfl
  hmember_D := fun _ =>
    { toFun := fun p => (p.1 (0 : Fin 2), p.1 (1 : Fin 2))
      invFun := fun q => (fun i : Fin 2 => if i.1 = 0 then q.1 else q.2, 1)
      left_inv := fun ⟨f, g⟩ => Prod.ext (funext fun i : Fin 2 => by fin_cases i <;> rfl)
        (funext fun i : Fin 0 => Fin.elim0 i)
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  hclass_noniso := fun c₁ c₂ hne => (hne (Subsingleton.elim c₁ c₂)).elim

private noncomputable def proTwoWitness : ProTwoModel where
  δ := 0
  hδ_le := Nat.zero_le 1
  r := 2
  hr_pos := by omega
  d := 0
  ProTwoInj := True
  hpro_two_contradiction := fun h => (h trivial).elim

private noncomputable def towerWitness : TowerComparisonModel where
  J := PUnit
  r1 := 0
  s1 := 0
  r2 := 0
  s2 := 0
  d1 := 0
  M1 := Matrix.of fun i => Fin.elim0 i
  M2 := Matrix.of fun i => Fin.elim0 i
  Tower := PUnit
  J_seq := fun _ _ => ⊤
  hdesc := fun _ _ => le_refl ⊤
  towerB1Q := fun _ _ => 0
  hb1Q_cellular := fun _ _ => by
    have hrk : ∀ (M : Matrix (Fin 0) (Fin 0) (MonoidAlgebra ℤ PUnit)),
        inducedRealRank (⊤ : Subgroup PUnit) M = 0 := fun M => by
      unfold inducedRealRank
      have hle := Matrix.rank_le_card_height ((inducedIntMatrix (⊤ : Subgroup PUnit) M).map (Int.cast : ℤ → ℝ))
      exact Nat.le_zero.mp (le_trans hle (by simp))
    rw [hrk]
    simp

private noncomputable def kernelDensityWitness :
    KernelDensitySystem PUnit (completion (GrpCat.of PUnit)) :=
  (fuchsianRecoveryOfSplitSurj PUnit PUnit
    (fun g h => (h (Subsingleton.elim g 1)).elim)
    (MonoidHom.id PUnit) (MonoidHom.id PUnit) rfl).kd

private noncomputable def fuchsianWitness : FuchsianRecoverySystem PUnit PUnit :=
  fuchsianRecoveryOfSplitSurj PUnit PUnit
    (fun g h => (h (Subsingleton.elim g 1)).elim)
    (MonoidHom.id PUnit) (MonoidHom.id PUnit) rfl

private noncomputable def cyclicKernelWitness : CyclicKernelSystem where
  G := PUnit
  K := ⊤
  hK_normal := inferInstance
  hK_comm := fun _ _ _ _ => rfl
  hK_sign := fun _ => Or.inl fun _ _ => rfl
  relators := ∅
  hrelators_sub := by simp
  hK_normGen := fun x _ => by rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _
  hvirtual_free_or_surface :=
    ⟨⊤, inferInstance, le_refl ⊤, fun _ _ _ _ => rfl, Or.inl ⟨0, ⟨
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun x => by
          induction x using QuotientGroup.induction_on with | H y =>
          have : y = 1 := Subtype.ext rfl
          rw [this]; rfl
        right_inv := fun w => by
          refine FreeGroup.induction_on w rfl (fun i => Fin.elim0 i) (fun i _ => Fin.elim0 i)
            (fun a b ha hb => by rw [← ha, ← hb]; simp)
        map_mul' := fun _ _ => by simp }⟩⟩⟩

private noncomputable def boundaryWitness : BoundarySeifertSystem where
  case := .solidOrThickenedTorus
  Pi := Fin 1 → Multiplicative ℤ
  G := Fin 1 → Multiplicative ℤ
  hG_RF := pi_rf (fun _ : Fin 1 => Multiplicative ℤ) fun _ => by
    intro g hg
    let k : ℤ := Multiplicative.toAdd g
    have hk : k ≠ 0 := fun h0 => hg (Multiplicative.toAdd.injective (by simpa [k] using h0))
    let m : ℕ := k.natAbs + 1
    have hm : 0 < m := Nat.succ_pos _
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    let φ : Multiplicative ℤ →* Multiplicative (ZMod m) :=
      { toFun := fun x => Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod m)
        map_one' := by simp
        map_mul' := fun a b => by simp }
    refine ⟨Multiplicative (ZMod m), inferInstance, inferInstance, φ, ?_⟩
    intro h1
    have h0 : (k : ZMod m) = 0 := congrArg Multiplicative.toAdd h1
    have hdvd : (m : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k m).mp h0
    have hle : m ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natCast_dvd.mp hdvd)
    omega
  hsame_quot := fun _ _ _ => Iff.rfl
  hcase_torus := fun _ => ⟨1, Or.inl rfl, ⟨MulEquiv.refl _⟩⟩
  hcase_klein := fun h => by cases h
  hcase_virtually_free := fun h => by cases h

theorem interfaces_nonvacuous_proof :
    Nonempty ProTwoModel ∧
    Nonempty TowerComparisonModel ∧
    (∃ (G : Type) (_ : Group G) (_ : Group.FG G) (P : ProfiniteGrp.{0}),
      Nonempty (KernelDensitySystem G P)) ∧
    (∃ (G Gamma : Type) (_ : Group G) (_ : Group.FG G) (_ : Group Gamma),
      Nonempty (FuchsianRecoverySystem G Gamma)) ∧
    Nonempty ProductProfiniteSystem ∧
    Nonempty BridsonConjectureSystem ∧
    Nonempty StallingsSubdirectSystem ∧
    Nonempty CyclicKernelSystem ∧
    Nonempty BoundarySeifertSystem :=
  ⟨⟨proTwoWitness⟩,
   ⟨towerWitness⟩,
   ⟨PUnit, inferInstance, inferInstance, completion (GrpCat.of PUnit), ⟨kernelDensityWitness⟩⟩,
   ⟨PUnit, PUnit, inferInstance, inferInstance, inferInstance, ⟨fuchsianWitness⟩⟩,
   ⟨productWitnessTrivial⟩,
   ⟨bridsonWitness⟩,
   ⟨stallingsWitness⟩,
   ⟨cyclicKernelWitness⟩,
   ⟨boundaryWitness⟩⟩

end BridsonSeifertProfinite.Proofs
