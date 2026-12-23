-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.ProfiniteGrothendieckCore
public import BridsonSeifertProfinite.Proofs.FreeGroupNielsenCore
public import BridsonSeifertProfinite.Proofs.AbelianRetractionCore
public import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.List

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Section 2 → Section 3 Interface Signature -/

/-- Exact statement of Corollary 2.4 (`cor_fuchsian_recovery`) consumed by Section 3 proofs. -/
abbrev FuchsianRecoveryProp : Prop :=
  ∀ {G Gamma : Type} [Group G] [Group.FG G] [Group Gamma]
    (F : FuchsianRecoverySystem G Gamma),
    ∃ (u : G →* Gamma)
      (α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma)),
      Function.Surjective u ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom = F.kd.f ∧
      closure (etaFn (GrpCat.of G) '' (u.ker : Set G)) =
        ((profHom F.kd.f).ker : Set _)

/-! ### Helper Lemmas -/

/-- Postcomposing a Grothendieck homomorphism with a `MulEquiv` preserves `IsGrothendieckHom`. -/
theorem isGrothendieckHom_comp_mulEquiv {G D₁ D₂ : Type} [Group G] [Group D₁] [Group D₂]
    {φ : G →* D₁} (hφ : IsGrothendieckHom φ) (e : D₁ ≃* D₂) :
    IsGrothendieckHom (e.toMonoidHom.comp φ) := by
  intro Q _ _
  have h1 : (fun ψ : D₂ →* Q => ψ.comp (e.toMonoidHom.comp φ)) =
      (fun ψ' : D₁ →* Q => ψ'.comp φ) ∘ (fun ψ : D₂ →* Q => ψ.comp e.toMonoidHom) := by
    funext ψ; ext g; rfl
  rw [h1]
  refine (hφ Q).comp ?_
  refine Function.bijective_iff_has_inverse.mpr ⟨fun ψ' => ψ'.comp e.symm.toMonoidHom, ?_, ?_⟩
  · intro ψ; ext x; simp
  · intro ψ'; ext x; simp

private lemma fg_range_of_fg {G H : Type*} [Group G] [Group H] [hG : Group.FG G]
    (ψ : G →* H) : ψ.range.FG := by
  classical
  obtain ⟨S, hS⟩ := hG.out
  refine ⟨⟨S.image ψ.rangeRestrict, ?_⟩⟩
  rw [eq_top_iff]
  intro ⟨y, hy⟩ _
  obtain ⟨g, rfl⟩ := hy
  have hg : g ∈ Subsemigroup.closure (S : Set G) := by rw [hS]; trivial
  have hmem : ψ.rangeRestrict g ∈ (Subsemigroup.closure (S : Set G)).map ψ.rangeRestrict.toMulHom :=
    ⟨g, hg, rfl⟩
  rw [MulHom.map_mclosure] at hmem
  rw [Finset.coe_image]
  exact hmem

private lemma group_fg_of_surjective {G H : Type*} [Group G] [Group H] [hG : Group.FG G]
    (ψ : G →* H) (hsurj : Function.Surjective ψ) : Group.FG H := by
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hG
  refine Group.fg_iff.mpr ⟨ψ '' S, ?_, hS_fin.image _⟩
  rw [← MonoidHom.map_closure, hS_gen, eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, trivial, rfl⟩

private lemma countable_fg_subgroups (D : Type) [Group D] [Countable D] :
    Countable { H : Subgroup D // H.FG } := by
  classical
  have hex : ∀ H : { H : Subgroup D // H.FG }, ∃ S : Finset D, Subgroup.closure (S : Set D) = H.1 := by
    intro H
    obtain ⟨S, hS⟩ := H.2
    refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      intro x hx
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    · intro x hx
      have hsub : Subsemigroup.closure (S : Set H.1) ≤ (Subgroup.closure (S : Set H.1)).toSubsemigroup :=
        Subsemigroup.closure_le.mpr Subgroup.subset_closure
      have hmem : (⟨x, hx⟩ : H.1) ∈ Subgroup.closure (S : Set H.1) :=
        hsub (by rw [hS]; trivial)
      have hmap : x ∈ (Subgroup.closure (S : Set H.1)).map H.1.subtype :=
        ⟨⟨x, hx⟩, hmem, rfl⟩
      rw [MonoidHom.map_closure] at hmap
      simpa [Finset.coe_map] using hmap
  let f : { H : Subgroup D // H.FG } → Finset D := fun H => Classical.choose (hex H)
  have hf_inj : Function.Injective f := by
    intro H₁ H₂ heq
    have h1 : Subgroup.closure (f H₁ : Set D) = H₁.1 := Classical.choose_spec (hex H₁)
    have h2 : Subgroup.closure (f H₂ : Set D) = H₂.1 := Classical.choose_spec (hex H₂)
    apply Subtype.ext
    rw [← h1, ← h2, heq]
  exact hf_inj.countable

private lemma countable_freeGroup_fin (r : ℕ) : Countable (FreeGroup (Fin r)) :=
  Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective

/-! ### Theorem 3.1(a), (b), (c): Products of Fuchsian and Free Abelian Groups -/

theorem thm_products_embedding_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (P : ProductProfiniteSystem) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) ∧
      (P.G_isFP2Q → Function.Surjective φ) := by
  have hrec : ∀ j : Fin P.s,
      ∃ (uj : P.G →* P.Gamma j)
        (αj : completion (GrpCat.of (P.Gamma j)) ≅ completion (GrpCat.of (P.Gamma j))),
        Function.Surjective uj ∧
        ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uj) ≫ αj.hom = (P.coordRecovery j).kd.f ∧
        closure (etaFn (GrpCat.of P.G) '' (uj.ker : Set P.G)) =
          ((profHom (P.coordRecovery j).kd.f).ker : Set _) :=
    fun j => hFuchs (P.coordRecovery j)
  let uj : ∀ j : Fin P.s, P.G →* P.Gamma j := fun j => Classical.choose (hrec j)
  let αj : ∀ j : Fin P.s,
      completion (GrpCat.of (P.Gamma j)) ≅ completion (GrpCat.of (P.Gamma j)) :=
    fun j => Classical.choose (Classical.choose_spec (hrec j))
  have huj_spec : ∀ j : Fin P.s,
      Function.Surjective (uj j) ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (uj j)) ≫ (αj j).hom =
        (P.coordRecovery j).kd.f ∧
      closure (etaFn (GrpCat.of P.G) '' ((uj j).ker : Set P.G)) =
        ((profHom (P.coordRecovery j).kd.f).ker : Set _) :=
    fun j => Classical.choose_spec (Classical.choose_spec (hrec j))
  let u : P.G →* (∀ j : Fin P.s, P.Gamma j) := MonoidHom.pi uj
  have hu_comp : ∀ j : Fin P.s, (Pi.evalMonoidHom P.Gamma j).comp u = uj j := fun j => by
    ext g; rfl
  have hu_spec : ∀ j : Fin P.s,
      let uj' := (Pi.evalMonoidHom P.Gamma j).comp u
      Function.Surjective uj' ∧
      (∃ α : completion (GrpCat.of (P.Gamma j)) ≅ completion (GrpCat.of (P.Gamma j)),
        ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uj') ≫ α.hom =
          (P.coordRecovery j).kd.f) ∧
      closure (etaFn (GrpCat.of P.G) '' (uj'.ker : Set P.G)) =
        ((profHom (P.coordRecovery j).kd.f).ker : Set _) := by
    intro j
    rw [hu_comp j]
    exact ⟨(huj_spec j).1, ⟨αj j, (huj_spec j).2.1⟩, (huj_spec j).2.2⟩
  obtain ⟨hab_surj, eK, hmod_split, hgroth_of_ret⟩ := P.habelian_retraction u hu_spec
  have hAbG_surj : Function.Surjective (Abelianization.of : P.G →* Abelianization P.G) :=
    QuotientGroup.mk'_surjective _
  have : Group.FG (Abelianization P.G) := group_fg_of_surjective Abelianization.of hAbG_surj
  have : Module.Finite ℤ (Additive (Abelianization P.G)) := module_finite_additive_of_fg
  have : Module.Finite ℤ (Additive (Abelianization (∀ j : Fin P.s, P.Gamma j))) :=
    Module.Finite.of_surjective (abMapAdd u).toIntLinearMap hab_surj
  have hK_tf : ∀ (x : Additive (Abelianization P.G)), abMapAdd u x = 0 →
      ∀ (n : ℕ), 0 < n → n • x = 0 → x = 0 := by
    intro x hx n hn hnx
    have hkx : n • (⟨x, hx⟩ : (abMapAdd u).ker) = 0 := Subtype.ext hnx
    have he : n • eK ⟨x, hx⟩ = 0 := by rw [← map_nsmul, hkx, map_zero]
    have he0 : eK ⟨x, hx⟩ = 0 := by
      funext i
      have hi : (n : ℤ) * (eK ⟨x, hx⟩ i) = 0 := by
        have h1 := congrFun he i
        simpa [nsmul_eq_mul] using h1
      exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))
    have hsub : (⟨x, hx⟩ : (abMapAdd u).ker) = 0 := eK.injective (by simpa using he0)
    exact congrArg Subtype.val hsub
  obtain ⟨r, hr⟩ := integral_abelian_retraction_of_mod_retraction (abMapAdd u) hab_surj hK_tf hmod_split
  let φ : P.G →* P.D := u.prod (abRetractHom eK r)
  have hgroth : IsGrothendieckHom φ := hgroth_of_ret r hr
  have hinj : Function.Injective φ := injective_of_rf_of_isGrothendieckHom φ P.hG_RF hgroth
  have hreal : P.b = 0 → P.RealizesUpToFactorAuts φ := by
    intro _ j
    refine ⟨αj j, ?_⟩
    have hproj : (Pi.evalMonoidHom P.Gamma j).comp ((MonoidHom.fst _ _).comp φ) = uj j := by
      ext g; rfl
    rw [hproj]
    exact (huj_spec j).2.1
  have hsurj : P.G_isFP2Q → Function.Surjective φ := by
    intro hfp2
    have hD₀_le : P.D₀ ≤ φ.range := by
      intro x hx
      by_contra hxnot
      obtain ⟨Q, hGrpQ, hFinQ, q, hsep⟩ := P.hD0_closed_fp2 φ hinj hgroth hfp2 ⟨x, hx⟩ hxnot
      obtain ⟨y, hy_range, hy_eq⟩ :=
        @dense_in_finiteIndex_of_isGrothendieckHom P.G P.D _ _ φ hgroth P.D₀ P.instD0FinIdx
          Q hGrpQ hFinQ q ⟨x, hx⟩
      exact hsep y hy_range hy_eq
    have htop : φ.range = ⊤ := by
      rw [eq_top_iff]
      intro d _
      obtain ⟨g, hg, h, hh, rfl⟩ := coset_meeting_of_isGrothendieckHom φ hgroth P.D₀ d
      exact φ.range.mul_mem hg (hD₀_le hh)
    exact MonoidHom.range_eq_top.mp htop
  exact ⟨φ, hinj, hgroth, hreal, hsurj⟩

theorem thm_products_prescribed_iso_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (P : ProductProfiniteSystem) (hb : P.b = 0) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      P.RealizesUpToFactorAuts φ ∧
      (P.G_isFP2Q → Function.Surjective φ) := by
  obtain ⟨φ, hinj, hgroth, hreal, hsurj⟩ := thm_products_embedding_of_fuchsianRecovery hFuchs P
  exact ⟨φ, hinj, hgroth, hreal hb, hsurj⟩

theorem thm_products_fp2_onto_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (P : ProductProfiniteSystem) (hfp2 : P.G_isFP2Q) :
    ∃ φ : P.G →* P.D,
      Function.Bijective φ ∧
      IsGrothendieckHom φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) := by
  obtain ⟨φ, hinj, hgroth, hreal, hsurj⟩ := thm_products_embedding_of_fuchsianRecovery hFuchs P
  exact ⟨φ, ⟨hinj, hsurj hfp2⟩, hgroth, hreal⟩

/-! ### Corollary 3.2(a), (b), (c): Bridson's Conjecture and `F_r × F_r` Genus -/

theorem cor_bridson_fp2_rigidity_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (B : BridsonConjectureSystem) :
    Nonempty (B.prodFP2.G ≃* B.prodFP2.D) := by
  obtain ⟨φ, hbij, _, _⟩ := thm_products_fp2_onto_of_fuchsianRecovery hFuchs B.prodFP2 B.hG_FP2
  exact ⟨MulEquiv.ofBijective φ hbij⟩

theorem cor_bridson_square_embedding_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (B : BridsonConjectureSystem) :
    ∀ c : B.GenusClass,
      ∃ φ : (B.memberSys c).G →* (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)),
        Function.Injective φ ∧ IsGrothendieckHom φ := by
  intro c
  obtain ⟨φ₀, hinj₀, hgroth₀, _, _⟩ :=
    thm_products_embedding_of_fuchsianRecovery hFuchs (B.memberSys c)
  let e := B.hmember_D c
  refine ⟨e.toMonoidHom.comp φ₀, e.injective.comp hinj₀,
    isGrothendieckHom_comp_mulEquiv hgroth₀ e⟩

theorem cor_bridson_square_genus_countable_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (B : BridsonConjectureSystem) :
    Countable B.GenusClass := by
  have : Countable (FreeGroup (Fin B.r)) := countable_freeGroup_fin B.r
  have : Countable (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) := inferInstance
  have : Countable { H : Subgroup (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) // H.FG } :=
    countable_fg_subgroups (FreeGroup (Fin B.r) × FreeGroup (Fin B.r))
  have hemb := cor_bridson_square_embedding_of_fuchsianRecovery hFuchs B
  let ψ : ∀ c : B.GenusClass, (B.memberSys c).G →* (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) :=
    fun c => Classical.choose (hemb c)
  have hψ_inj : ∀ c : B.GenusClass, Function.Injective (ψ c) :=
    fun c => (Classical.choose_spec (hemb c)).1
  let repSub : B.GenusClass → { H : Subgroup (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) // H.FG } :=
    fun c => ⟨(ψ c).range, fg_range_of_fg (ψ c)⟩
  have hrep_inj : Function.Injective repSub := by
    intro c₁ c₂ hEq
    by_contra hne
    have hrange_eq : (ψ c₁).range = (ψ c₂).range := congrArg Subtype.val hEq
    let e₁ : (B.memberSys c₁).G ≃* (ψ c₁).range :=
      MulEquiv.ofBijective (ψ c₁).rangeRestrict
        ⟨fun x y hxy => hψ_inj c₁ (congrArg Subtype.val hxy), (ψ c₁).rangeRestrict_surjective⟩
    let e₂ : (B.memberSys c₂).G ≃* (ψ c₂).range :=
      MulEquiv.ofBijective (ψ c₂).rangeRestrict
        ⟨fun x y hxy => hψ_inj c₂ (congrArg Subtype.val hxy), (ψ c₂).rangeRestrict_surjective⟩
    let e_mid : (ψ c₁).range ≃* (ψ c₂).range := MulEquiv.subgroupCongr hrange_eq
    exact B.hclass_noniso c₁ c₂ hne ⟨(e₁.trans e_mid).trans e₂.symm⟩
  exact hrep_inj.countable

theorem cor_bridson_square_genus_countable_infinite_of_fuchsianRecovery
    (hFuchs : FuchsianRecoveryProp)
    (B : BridsonConjectureSystem) (LB : BridsonLowerBound B) :
    Countable B.GenusClass ∧ Infinite B.GenusClass := by
  refine ⟨cor_bridson_square_genus_countable_of_fuchsianRecovery hFuchs B, ?_⟩
  let f : ℕ → B.GenusClass := fun n => Classical.choose (LB.hgenus_covers_bridson n)
  have hf_spec : ∀ n : ℕ, Nonempty ((B.memberSys (f n)).G ≃* LB.bridsonFamily n) :=
    fun n => Classical.choose_spec (LB.hgenus_covers_bridson n)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    by_contra hne
    have htrans : ∀ {c₁ c₂ : B.GenusClass}, c₁ = c₂ →
        Nonempty ((B.memberSys c₁).G ≃* LB.bridsonFamily m) →
        Nonempty ((B.memberSys c₂).G ≃* LB.bridsonFamily n) →
        Nonempty (LB.bridsonFamily m ≃* LB.bridsonFamily n) := by
      rintro c _ rfl ⟨em⟩ ⟨en⟩
      exact ⟨em.symm.trans en⟩
    exact LB.hbridson_noniso m n hne (htrans hmn (hf_spec m) (hf_spec n))
  exact Infinite.of_injective f hf_inj

/-! ### Public Abstract (3.3 Embedding) and Theorem 3.3: Stallings-Bieri Family -/

theorem public_abstract_stallings_embedding_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (St : StallingsSubdirectSystem) :
    ∃ φ : St.G →* St.χ.ker,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (St.G_isFP2Q → Function.Surjective φ) := by
  have hrec : ∀ i : Fin St.s,
      ∃ (ui : St.G →* FreeGroup (Fin (St.rank i)))
        (αi : completion (GrpCat.of (FreeGroup (Fin (St.rank i)))) ≅
          completion (GrpCat.of (FreeGroup (Fin (St.rank i))))),
        Function.Surjective ui ∧
        ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom ui) ≫ αi.hom =
          (St.coordRecovery i).kd.f ∧
        closure (etaFn (GrpCat.of St.G) '' (ui.ker : Set St.G)) =
          ((profHom (St.coordRecovery i).kd.f).ker : Set _) :=
    fun i => hFuchs (St.coordRecovery i)
  let ui : ∀ i : Fin St.s, St.G →* FreeGroup (Fin (St.rank i)) :=
    fun i => Classical.choose (hrec i)
  let αi : ∀ i : Fin St.s,
      completion (GrpCat.of (FreeGroup (Fin (St.rank i)))) ≅
        completion (GrpCat.of (FreeGroup (Fin (St.rank i)))) :=
    fun i => Classical.choose (Classical.choose_spec (hrec i))
  have hui_spec : ∀ i : Fin St.s,
      Function.Surjective (ui i) ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (ui i)) ≫ (αi i).hom =
        (St.coordRecovery i).kd.f ∧
      closure (etaFn (GrpCat.of St.G) '' ((ui i).ker : Set St.G)) =
        ((profHom (St.coordRecovery i).kd.f).ker : Set _) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hrec i))
  let u : St.G →* (∀ i : Fin St.s, FreeGroup (Fin (St.rank i))) := MonoidHom.pi ui
  have hu_comp : ∀ i : Fin St.s,
      (Pi.evalMonoidHom (fun i => FreeGroup (Fin (St.rank i))) i).comp u = ui i := fun i => by
    ext g; rfl
  have hu_spec : ∀ i : Fin St.s,
      let ui' := (Pi.evalMonoidHom (fun i => FreeGroup (Fin (St.rank i))) i).comp u
      Function.Surjective ui' ∧
      (∃ α : completion (GrpCat.of (FreeGroup (Fin (St.rank i)))) ≅
          completion (GrpCat.of (FreeGroup (Fin (St.rank i)))),
        ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom ui') ≫ α.hom =
          (St.coordRecovery i).kd.f) ∧
      closure (etaFn (GrpCat.of St.G) '' (ui'.ker : Set St.G)) =
        ((profHom (St.coordRecovery i).kd.f).ker : Set _) := by
    intro i
    rw [hu_comp i]
    exact ⟨(hui_spec i).1, ⟨αi i, (hui_spec i).2.1⟩, (hui_spec i).2.2⟩
  obtain ⟨lam, hlam_surj, ⟨hsub, hgroth_lam⟩, hfp2_le⟩ := St.hcoabelian u hu_spec
  obtain ⟨Ψ, _, _, ⟨eker⟩⟩ :=
    factorwise_freeGroup_kernel_iso St.rank St.χ lam St.hχ_factor_surj hlam_surj
  let uKer : St.G →* lam.ker := u.codRestrict lam.ker (fun g => hsub ⟨g, rfl⟩)
  let φ : St.G →* St.χ.ker := eker.toMonoidHom.comp uKer
  have hgroth : IsGrothendieckHom φ := isGrothendieckHom_comp_mulEquiv hgroth_lam eker
  have hinj : Function.Injective φ := injective_of_rf_of_isGrothendieckHom φ St.hG_RF hgroth
  have hsurj : St.G_isFP2Q → Function.Surjective φ := by
    intro hfp2 y
    let x : lam.ker := eker.symm y
    obtain ⟨g, hg⟩ := hfp2_le hfp2 x.2
    refine ⟨g, ?_⟩
    have huK : uKer g = x := Subtype.ext hg
    change eker (uKer g) = y
    rw [huK, MulEquiv.apply_symm_apply]
  exact ⟨φ, hinj, hgroth, hsurj⟩

theorem thm_stallings_of_fuchsianRecovery (hFuchs : FuchsianRecoveryProp)
    (St : StallingsSubdirectSystem) (hfp2 : St.G_isFP2Q) :
    Nonempty (St.G ≃* St.χ.ker) := by
  obtain ⟨φ, hinj, _, hsurj⟩ := public_abstract_stallings_embedding_of_fuchsianRecovery hFuchs St
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj hfp2⟩⟩

/-- The sum `stallingsBieriSum s` maps each factor `F_2` onto `ℤ`. Theorem 3.3 needs this as a hypothesis. -/
theorem stallings_bieri_factor_surj (s : ℕ) (i : Fin s) :
    Function.Surjective (fun x : FreeGroup (Fin 2) => stallingsBieriSum s (Pi.mulSingle i x)) := by
  intro v
  let k : ℤ := Multiplicative.toAdd (v 0)
  refine ⟨(FreeGroup.of (0 : Fin 2)) ^ k, ?_⟩
  funext t
  have ht : t = 0 := Fin.eq_zero t
  subst ht
  change (∏ j : Fin s, FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ))
    (Pi.mulSingle (M := fun _ => FreeGroup (Fin 2)) i ((FreeGroup.of (0 : Fin 2)) ^ k) j)) = v 0
  rw [Finset.prod_eq_single i]
  · simp only [Pi.mulSingle_eq_same, map_zpow, FreeGroup.lift_apply_of]
    change Multiplicative.ofAdd (1 : ℤ) ^ k = v 0
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
    exact ofAdd_toAdd (v 0)
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji, map_one]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-! ### Corollary 3.2(b) on the actual quotient of f.g. Grothendieck subgroups of `F_r × F_r`: countable without input, infinite from `bridsonFamily` -/

/-- Finitely generated Grothendieck subgroups of `FreeGroup (Fin r) × FreeGroup (Fin r)`. -/
abbrev GrothSquareSubgroup (r : ℕ) : Type :=
  { H : Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)) // H.FG ∧ IsGrothendieckHom H.subtype }

/-- Isomorphism equivalence relation on `GrothSquareSubgroup r`. -/
def grothSquareSetoid (r : ℕ) : Setoid (GrothSquareSubgroup r) where
  r H K := Nonempty (H.1 ≃* K.1)
  iseqv :=
    { refl := fun _ => ⟨MulEquiv.refl _⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Actual isomorphism classes of f.g. Grothendieck subgroups of `F_r × F_r`. -/
abbrev GrothSquareIsoClass (r : ℕ) : Type :=
  Quotient (grothSquareSetoid r)

/-- Every Grothendieck subgroup of `F_r × F_r` has the exact same set of finite quotients
as `F_r × F_r`. -/
theorem grothSquareSubgroup_sameFiniteQuotients (r : ℕ) (H : GrothSquareSubgroup r) :
    HasSameFiniteQuotientSet H.1 (FreeGroup (Fin r) × FreeGroup (Fin r)) := by
  intro Q _ _
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨ψ, hψ⟩ := (H.2.2 Q).2 f
    refine ⟨ψ, fun q => ?_⟩
    obtain ⟨x, hx⟩ := hf q
    exact ⟨x.1, by
      have h1 := congrArg (fun m : H.1 →* Q => m x) hψ
      exact h1.trans hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨g.comp H.1.subtype, surjective_comp_of_isGrothendieckHom H.1.subtype H.2.2 g hg⟩

/-- Unconditional upper bound: the actual set of isomorphism classes of f.g. Grothendieck
subgroups of `F_r × F_r` is countable (zero external assumptions). -/
theorem countable_grothSquareIsoClass (r : ℕ) : Countable (GrothSquareIsoClass r) := by
  have : Countable (FreeGroup (Fin r)) := countable_freeGroup_fin r
  have : Countable (FreeGroup (Fin r) × FreeGroup (Fin r)) := inferInstance
  have : Countable { H : Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)) // H.FG } :=
    countable_fg_subgroups (FreeGroup (Fin r) × FreeGroup (Fin r))
  have hsub : Countable (GrothSquareSubgroup r) :=
    Function.Injective.countable (f := fun H : GrothSquareSubgroup r => (⟨H.1, H.2.1⟩ :
      { H : Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)) // H.FG }))
      (fun H K h => Subtype.ext (congrArg (fun x : { H : Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)) // H.FG } => x.1) h))
  exact Function.Surjective.countable (f := Quotient.mk (grothSquareSetoid r)) Quotient.mk_surjective

/-- Direct lower bound on `GrothSquareIsoClass r` from `[Bridson Thm 4.3]` alone (no coverage
hypothesis needed): any infinite pairwise-nonisomorphic family of f.g. Grothendieck subgroups
of `F_r × F_r` injects `ℕ` directly into `GrothSquareIsoClass r`. -/
theorem infinite_grothSquareIsoClass_of_family (r : ℕ)
    (bridsonFamily : ℕ → Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)))
    (hfg : ∀ n, (bridsonFamily n).FG)
    (hgroth : ∀ n, IsGrothendieckHom (bridsonFamily n).subtype)
    (hnoniso : ∀ m n, m ≠ n → ¬ Nonempty (bridsonFamily m ≃* bridsonFamily n)) :
    Infinite (GrothSquareIsoClass r) := by
  let f : ℕ → GrothSquareIsoClass r := fun n =>
    Quotient.mk (grothSquareSetoid r) ⟨bridsonFamily n, hfg n, hgroth n⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    by_contra hne
    have hiso : Nonempty ((bridsonFamily m) ≃* (bridsonFamily n)) :=
      Quotient.exact hmn
    exact hnoniso m n hne hiso
  exact Infinite.of_injective f hf_inj

/-- Unconditional residual finiteness of `FreeGroup α` (Stallings partial-injection extension
on prefixes of the reduced word). -/
theorem freeGroup_isResiduallyFinite {α : Type} : IsResiduallyFinite (FreeGroup α) := by
  classical
  -- Extend any partial injection on a finite type to a permutation.
  have extend_perm : ∀ {β : Type} [Fintype β] (f : β → Option β),
      (∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂) →
      ∃ σ : Equiv.Perm β, ∀ x y, f x = some y → σ x = y := by
    intro β _ f hfinj
    let dom : Finset β := Finset.univ.filter fun x => (f x).isSome
    let img : Finset β := Finset.univ.filter fun y => ∃ x : β, f x = some y
    have hcard_eq : dom.card = img.card := by
      refine Finset.card_bij (fun x hx => Option.get (f x) (Finset.mem_filter.mp hx).2) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_⟩
        exact (Option.some_get (Finset.mem_filter.mp hx).2).symm
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : f x₁ = some (Option.get (f x₁) (Finset.mem_filter.mp hx₁).2) :=
          (Option.some_get _).symm
        have h2 : f x₂ = some (Option.get (f x₂) (Finset.mem_filter.mp hx₂).2) :=
          (Option.some_get _).symm
        rw [heq] at h1
        exact hfinj x₁ x₂ _ h1 h2
      · intro y hy
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hy).2
        have hxdom : x ∈ dom := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hx]⟩
        refine ⟨x, hxdom, ?_⟩
        exact Option.some.inj ((Option.some_get (Finset.mem_filter.mp hxdom).2).trans hx)
    have hcompl_card : Fintype.card { x : β // x ∉ dom } = Fintype.card { y : β // y ∉ img } := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      have hd : Fintype.card { x : β // x ∈ dom } = dom.card := Fintype.card_coe dom
      have hi : Fintype.card { y : β // y ∈ img } = img.card := Fintype.card_coe img
      rw [hd, hi, hcard_eq]
    let eCompl : { x : β // x ∉ dom } ≃ { y : β // y ∉ img } := Fintype.equivOfCardEq hcompl_card
    let g : β → β := fun x =>
      if hx : (f x).isSome then Option.get (f x) hx
      else (eCompl ⟨x, fun h => hx (Finset.mem_filter.mp h).2⟩).1
    have hg_inj : Function.Injective g := by
      intro x₁ x₂ heq
      by_cases h1 : (f x₁).isSome <;> by_cases h2 : (f x₂).isSome
      · simp only [g, h1, h2, ↓reduceDIte] at heq
        have hf1 : f x₁ = some (Option.get (f x₁) h1) := (Option.some_get h1).symm
        have hf2 : f x₂ = some (Option.get (f x₂) h2) := (Option.some_get h2).symm
        rw [heq] at hf1
        exact hfinj x₁ x₂ _ hf1 hf2
      · exfalso
        simp only [g, h1, h2, ↓reduceDIte] at heq
        have hin : Option.get (f x₁) h1 ∈ img :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₁, (Option.some_get h1).symm⟩
        rw [heq] at hin
        exact (eCompl ⟨x₂, fun h => h2 (Finset.mem_filter.mp h).2⟩).2 hin
      · exfalso
        simp only [g, h1, h2, ↓reduceDIte] at heq
        have hin : Option.get (f x₂) h2 ∈ img :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₂, (Option.some_get h2).symm⟩
        rw [← heq] at hin
        exact (eCompl ⟨x₁, fun h => h1 (Finset.mem_filter.mp h).2⟩).2 hin
      · simp only [g, h1, h2] at heq
        have hsub := eCompl.injective (Subtype.ext heq)
        exact congrArg Subtype.val hsub
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun x y hxy => ?_⟩
    change g x = y
    have hsome : (f x).isSome := by simp [hxy]
    simp only [g, hsome, ↓reduceDIte]
    exact Option.some.inj ((Option.some_get hsome).trans hxy)
  intro w hw
  let L : List (α × Bool) := FreeGroup.toWord w
  have hL_ne : L ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  have hred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hno_cancel : ∀ (i : ℕ) (hi : i + 1 < L.length) (a : α) (b : Bool),
      L[i]'(by omega) = (a, b) → L[i + 1]'hi ≠ (a, !b) := by
    intro i hi a b h1 h2
    have hchain := (List.isChain_iff_getElem.mp hred) i hi
    rw [h1, h2] at hchain
    simp at hchain
  let edge (a : α) (v : Fin (L.length + 1)) : Option (Fin (L.length + 1)) :=
    if h1 : 0 < v.1 ∧ ∃ hv : v.1 - 1 < L.length, L[v.1 - 1]'hv = (a, true) then
      some ⟨v.1 - 1, by omega⟩
    else if h2 : ∃ hv : v.1 < L.length, L[v.1]'hv = (a, false) then
      some ⟨v.1 + 1, by have := h2.1; omega⟩
    else none
  have hedge_inj : ∀ (a : α) (u v y : Fin (L.length + 1)),
      edge a u = some y → edge a v = some y → u = v := by
    intro a u v y hu hv
    dsimp only [edge] at hu hv
    by_cases hu1 : 0 < u.1 ∧ ∃ h : u.1 - 1 < L.length, L[u.1 - 1]'h = (a, true)
    · rw [dite_eq_left hu1] at hu
      by_cases hv1 : 0 < v.1 ∧ ∃ h : v.1 - 1 < L.length, L[v.1 - 1]'h = (a, true)
      · rw [dite_eq_left hv1] at hv
        have hval : u.1 - 1 = v.1 - 1 := congrArg Fin.val (Option.some.inj (hu.trans hv.symm))
        exact Fin.ext (by omega)
      · rw [dite_eq_right hv1] at hv
        by_cases hv2 : ∃ h : v.1 < L.length, L[v.1]'h = (a, false)
        · rw [dite_eq_left hv2] at hv
          exfalso
          have hval : u.1 - 1 = v.1 + 1 := congrArg Fin.val (Option.some.inj (hu.trans hv.symm))
          rcases hu1 with ⟨_, hult, huL⟩
          rcases hv2 with ⟨hvlt, hvL⟩
          have hi : v.1 + 1 < L.length := by omega
          have hL2 : L[v.1 + 1]'hi = (a, true) := by
            have heq : v.1 + 1 = u.1 - 1 := hval.symm
            simpa [heq] using huL
          exact hno_cancel v.1 hi a false hvL hL2
        · rw [dite_eq_right hv2] at hv; cases hv
    · rw [dite_eq_right hu1] at hu
      by_cases hu2 : ∃ h : u.1 < L.length, L[u.1]'h = (a, false)
      · rw [dite_eq_left hu2] at hu
        by_cases hv1 : 0 < v.1 ∧ ∃ h : v.1 - 1 < L.length, L[v.1 - 1]'h = (a, true)
        · rw [dite_eq_left hv1] at hv
          exfalso
          have hval : u.1 + 1 = v.1 - 1 := congrArg Fin.val (Option.some.inj (hu.trans hv.symm))
          rcases hv1 with ⟨_, hvlt, hvL⟩
          rcases hu2 with ⟨hult, huL⟩
          have hi : u.1 + 1 < L.length := by omega
          have hL2 : L[u.1 + 1]'hi = (a, true) := by
            have heq : u.1 + 1 = v.1 - 1 := hval
            simpa [heq] using hvL
          exact hno_cancel u.1 hi a false huL hL2
        · rw [dite_eq_right hv1] at hv
          by_cases hv2 : ∃ h : v.1 < L.length, L[v.1]'h = (a, false)
          · rw [dite_eq_left hv2] at hv
            have hval : u.1 + 1 = v.1 + 1 := congrArg Fin.val (Option.some.inj (hu.trans hv.symm))
            exact Fin.ext (by omega)
          · rw [dite_eq_right hv2] at hv; cases hv
      · rw [dite_eq_right hu2] at hu; cases hu
  let σ : α → Equiv.Perm (Fin (L.length + 1)) := fun a =>
    Classical.choose (extend_perm (edge a) (hedge_inj a))
  have hσ : ∀ (a : α) (v y : Fin (L.length + 1)), edge a v = some y → σ a v = y := fun a =>
    Classical.choose_spec (extend_perm (edge a) (hedge_inj a))
  let φ : FreeGroup α →* Equiv.Perm (Fin (L.length + 1)) := FreeGroup.lift σ
  have hdrop : ∀ (k : ℕ) (hk : k ≤ L.length),
      (φ (FreeGroup.mk (L.drop (L.length - k)))) ⟨L.length, Nat.lt_succ_self _⟩ =
        ⟨L.length - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hnil : L.drop (L.length - 0) = [] := by simp
      rw [hnil]
      change (φ 1) ⟨L.length, Nat.lt_succ_self _⟩ = ⟨L.length - 0, by omega⟩
      simp
    | succ k ih =>
      intro hk
      set i : ℕ := L.length - (k + 1)
      have hi_lt : i < L.length := by omega
      have hi_succ : i + 1 = L.length - k := by omega
      have hcons : L.drop i = L[i]'hi_lt :: L.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
      have hmk : FreeGroup.mk (L.drop i) =
          FreeGroup.mk [L[i]'hi_lt] * FreeGroup.mk (L.drop (i + 1)) := by
        rw [hcons]; rfl
      have hih : (φ (FreeGroup.mk (L.drop (i + 1)))) ⟨L.length, Nat.lt_succ_self _⟩ =
          ⟨i + 1, by omega⟩ := by
        have h1 := ih (by omega)
        have hdrop_eq : L.drop (i + 1) = L.drop (L.length - k) := congrArg (fun t => L.drop t) hi_succ
        have hfin : (⟨L.length - k, by omega⟩ : Fin (L.length + 1)) = ⟨i + 1, by omega⟩ :=
          Fin.ext hi_succ.symm
        rw [hdrop_eq]
        exact h1.trans hfin
      rw [hmk, map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hih]
      rcases hLi : L[i]'hi_lt with ⟨a, b⟩
      cases b
      · have hedge_i : edge a ⟨i, by omega⟩ = some ⟨i + 1, by omega⟩ := by
          dsimp only [edge]
          have hnot1 : ¬ (0 < i ∧ ∃ hv : i - 1 < L.length, L[i - 1]'hv = (a, true)) := by
            rintro ⟨hi0, hv, hprev⟩
            have hhi : (i - 1) + 1 < L.length := by omega
            have hL2 : L[(i - 1) + 1]'hhi = (a, false) := by
              have : (i - 1) + 1 = i := by omega
              simpa [this] using hLi
            exact hno_cancel (i - 1) hhi a true hprev hL2
          have h2 : ∃ hv : i < L.length, L[i]'hv = (a, false) := ⟨hi_lt, hLi⟩
          rw [dite_eq_right hnot1, dite_eq_left h2]
        have hstep : σ a ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := hσ a _ _ hedge_i
        have hmk_inv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
        rw [hmk_inv, map_inv]
        change (σ a)⁻¹ ⟨i + 1, by omega⟩ = ⟨i, by omega⟩
        rw [← hstep]
        exact (σ a).symm_apply_apply _
      · have hedge_i1 : edge a ⟨i + 1, by omega⟩ = some ⟨i, by omega⟩ := by
          dsimp only [edge]
          have h1 : 0 < i + 1 ∧ ∃ hv : (i + 1) - 1 < L.length, L[(i + 1) - 1]'hv = (a, true) :=
            ⟨Nat.succ_pos i, by simpa using hi_lt, by simpa using hLi⟩
          rw [dite_eq_left h1]
          congr 1
        have hmk_of : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
        rw [hmk_of]
        change σ a ⟨i + 1, by omega⟩ = ⟨i, by omega⟩
        exact hσ a _ _ hedge_i1
  refine ⟨Equiv.Perm (Fin (L.length + 1)), inferInstance, inferInstance, φ, ?_⟩
  intro hφ1
  have h0 := hdrop L.length (le_refl _)
  have hw0 : FreeGroup.mk (L.drop (L.length - L.length)) = w := by
    rw [Nat.sub_self, List.drop_zero]
    exact FreeGroup.mk_toWord
  rw [hw0, hφ1] at h0
  have hval : L.length = L.length - L.length := congrArg Fin.val h0
  omega

/-- Every `H : GrothSquareSubgroup r` is residually finite (as a subgroup of `F_r × F_r`). -/
theorem grothSquareSubgroup_isResiduallyFinite (r : ℕ) (H : GrothSquareSubgroup r) :
    IsResiduallyFinite H.1 := by
  have : Group.ResiduallyFinite (FreeGroup (Fin r)) :=
    (isResiduallyFinite_iff_mathlib (FreeGroup (Fin r))).mp freeGroup_isResiduallyFinite
  have : Group.ResiduallyFinite (FreeGroup (Fin r) × FreeGroup (Fin r)) := inferInstance
  have : Group.ResiduallyFinite H.1 := inferInstance
  exact (isResiduallyFinite_iff_mathlib H.1).mpr this

/-- Full-genus transport: any f.g. residually finite competitor `G` isomorphic to a member of
`B.GenusClass` embeds via a Grothendieck homomorphism into `F_r × F_r`, with explicit range
subgroup `H : GrothSquareSubgroup B.r` (`H.1 = φ.range`). -/
theorem cor_bridson_square_full_genus_embedding_of_coverage (hFuchs : FuchsianRecoveryProp)
    (B : BridsonConjectureSystem)
    (G : Type) [Group G] [Group.FG G]
    (hcov : ∃ c : B.GenusClass, Nonempty (G ≃* (B.memberSys c).G)) :
    ∃ (φ : G →* (FreeGroup (Fin B.r) × FreeGroup (Fin B.r))),
      Function.Injective φ ∧ IsGrothendieckHom φ ∧
      ∃ H : GrothSquareSubgroup B.r, H.1 = φ.range ∧ Nonempty (G ≃* H.1) := by
  obtain ⟨c, ⟨eG⟩⟩ := hcov
  obtain ⟨φ₀, hinj₀, hgroth₀⟩ := cor_bridson_square_embedding_of_fuchsianRecovery hFuchs B c
  let φ : G →* (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) := φ₀.comp eG.toMonoidHom
  have hinj : Function.Injective φ := hinj₀.comp eG.injective
  have hgroth : IsGrothendieckHom φ := by
    intro Q _ _
    have h1 : (fun ψ : (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) →* Q => ψ.comp φ) =
        (fun η : (B.memberSys c).G →* Q => η.comp eG.toMonoidHom) ∘
          (fun ψ : (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) →* Q => ψ.comp φ₀) := by
      funext ψ; ext g; rfl
    rw [h1]
    refine Function.Bijective.comp ?_ (hgroth₀ Q)
    refine Function.bijective_iff_has_inverse.mpr ⟨fun η => η.comp eG.symm.toMonoidHom, ?_, ?_⟩
    · intro η; ext x; simp
    · intro η; ext x; simp
  let eRange : G ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), φ.rangeRestrict_surjective⟩
  have hsub_groth : IsGrothendieckHom φ.range.subtype := by
    intro Q _ _
    have h1 : (fun ψ : (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) →* Q => ψ.comp φ.range.subtype) =
        (fun η : G →* Q => η.comp eRange.symm.toMonoidHom) ∘
          (fun ψ : (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)) →* Q => ψ.comp φ) := by
      funext ψ; ext ⟨y, g, rfl⟩
      change ψ (φ g) = ψ (φ (eRange.symm (eRange g)))
      rw [MulEquiv.symm_apply_apply]
    rw [h1]
    refine Function.Bijective.comp ?_ (hgroth Q)
    refine Function.bijective_iff_has_inverse.mpr ⟨fun η => η.comp eRange.toMonoidHom, ?_, ?_⟩
    · intro η; ext x; simp
    · intro η; ext x; simp
  exact ⟨φ, hinj, hgroth, ⟨φ.range, fg_range_of_fg φ, hsub_groth⟩, rfl, ⟨eRange⟩⟩

end BridsonSeifertProfinite.Proofs
