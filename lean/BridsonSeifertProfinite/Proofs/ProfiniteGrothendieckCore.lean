-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators
open CategoryTheory

/-! ### 1. Equivalence between `IsResiduallyFinite` and Mathlib's `Group.ResiduallyFinite` -/

theorem isResiduallyFinite_iff_mathlib (G : Type) [Group G] :
    IsResiduallyFinite G ↔ Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  constructor
  · intro hRF g hg
    by_contra hg1
    obtain ⟨Q, hGQ, hFinQ, φ, hφ⟩ := hRF g hg1
    let _ : Group Q := hGQ
    have : Finite Q := hFinQ
    have : Finite (G ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
    have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hmem : g ∈ FiniteIndexNormalSubgroup.ofSubgroup φ.ker := hg _
    exact hφ (MonoidHom.mem_ker.mp hmem)
  · intro hRF g hg
    have hex : ∃ H : FiniteIndexNormalSubgroup G, g ∉ H := by
      by_contra hall
      push Not at hall
      exact hg (hRF g hall)
    obtain ⟨H, hH⟩ := hex
    have : Finite (G ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    refine ⟨G ⧸ H.toSubgroup, inferInstance, inferInstance, QuotientGroup.mk' H.toSubgroup, ?_⟩
    intro heq
    exact hH ((QuotientGroup.eq_one_iff g).mp heq)

/-! ### 2. Concrete Grothendieck Homomorphisms and Equivalence with `profiniteCompletion` Isomorphism -/

/-- Helper: in any finite group `F`, a proper subgroup `K < ⊤` admits two distinct homomorphisms
`F →* Equiv.Perm (Option (F ⧸ K))` that agree on `K`. -/
private lemma exists_two_hom_agree_on_subgroup {F : Type} [Group F] [Finite F]
    (K : Subgroup F) (hK : K ≠ ⊤) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (ρ₁ ρ₂ : F →* Q),
      (∀ k ∈ K, ρ₁ k = ρ₂ k) ∧ ρ₁ ≠ ρ₂ := by
  classical
  let X := Option (F ⧸ K)
  let baseCoset : F ⧸ K := QuotientGroup.mk (1 : F)
  have : Finite (F ⧸ K) := Quotient.finite _
  have : Finite X := inferInstance
  -- Left translation action of F on Option (F ⧸ K), fixing `none`
  let ρ₁ : F →* Equiv.Perm X :=
    { toFun := fun g =>
        { toFun := fun o => o.map (fun q => g • q)
          invFun := fun o => o.map (fun q => g⁻¹ • q)
          left_inv := fun o => by cases o <;> simp
          right_inv := fun o => by cases o <;> simp }
      map_one' := by ext o; cases o <;> simp
      map_mul' := fun g₁ g₂ => by ext o; cases o <;> simp [mul_smul] }
  -- Swap `none` and `some baseCoset`
  let τ : Equiv.Perm X := Equiv.swap none (some baseCoset)
  let ρ₂ : F →* Equiv.Perm X :=
    { toFun := fun g => τ * ρ₁ g * τ⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by simp [mul_assoc] }
  have hsmul_base : ∀ g : F, g • baseCoset = baseCoset ↔ g ∈ K := by
    intro g
    change QuotientGroup.mk (g * (1 : F)) = QuotientGroup.mk (1 : F) ↔ g ∈ K
    rw [mul_one, QuotientGroup.eq]
    simp
  refine ⟨Equiv.Perm X, inferInstance, inferInstance, ρ₁, ρ₂, ?_, ?_⟩
  · intro k hk
    have hk_fix1 : k • baseCoset = baseCoset := (hsmul_base k).mpr hk
    have hcomm : τ * ρ₁ k = ρ₁ k * τ := by
      ext o
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases h1 : o = none
      · subst h1
        simp [τ, ρ₁, hk_fix1]
      · by_cases h2 : o = some baseCoset
        · subst h2
          simp [τ, ρ₁, hk_fix1]
        · have hne1 : ρ₁ k o ≠ none := by
            cases o with
            | none => exact (h1 rfl).elim
            | some q => simp [ρ₁]
          have hne2 : ρ₁ k o ≠ some baseCoset := by
            cases o with
            | none => exact (h1 rfl).elim
            | some q =>
              intro heq
              change some (k • q) = some baseCoset at heq
              have hq : k • q = baseCoset := Option.some.inj heq
              apply h2
              congr 1
              calc q = k⁻¹ • (k • q) := by simp
                _ = k⁻¹ • baseCoset := by rw [hq]
                _ = baseCoset := (hsmul_base k⁻¹).mpr (K.inv_mem hk)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    change ρ₁ k = τ * ρ₁ k * τ⁻¹
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  · intro heq
    have hnot : ∃ g : F, g ∉ K := by
      by_contra hall
      push Not at hall
      apply hK
      rw [eq_top_iff]
      intro g _
      exact hall g
    obtain ⟨g, hg⟩ := hnot
    have hg_ne1 : g • baseCoset ≠ baseCoset := fun h1 => hg ((hsmul_base g).mp h1)
    have hval := congrArg (fun f : F →* Equiv.Perm X => (f g) none) heq
    have hL : (ρ₁ g) none = none := rfl
    have hR : (ρ₂ g) none = some (g • baseCoset) := by
      have hτinv : τ⁻¹ none = some baseCoset := by
        change (Equiv.swap none (some baseCoset)).symm none = some baseCoset
        rw [Equiv.symm_swap, Equiv.swap_apply_left]
      have hne_none : some (g • baseCoset) ≠ none := Option.some_ne_none _
      have hne_one : some (g • baseCoset) ≠ some baseCoset := by
        intro h; exact hg_ne1 (Option.some.inj h)
      change τ (ρ₁ g (τ⁻¹ none)) = some (g • baseCoset)
      rw [hτinv]
      change τ (some (g • baseCoset)) = some (g • baseCoset)
      exact Equiv.swap_apply_of_ne_of_ne hne_none hne_one
    rw [hL, hR] at hval
    cases hval

/-- Unconditional discharge of `ProductProfiniteSystem.hinj_of_prof_iso`:
a residually finite group embeds injectively under any Grothendieck homomorphism. -/
theorem injective_of_rf_of_isGrothendieckHom {G D : Type} [Group G] [Group D]
    (φ : G →* D) (hRF : IsResiduallyFinite G) (hG : IsGrothendieckHom φ) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hg1
  obtain ⟨Q, hGQ, hFinQ, η, hη⟩ := hRF g hg1
  let _ : Group Q := hGQ
  have : Finite Q := hFinQ
  obtain ⟨ψ, hψ⟩ := (@hG Q hGQ hFinQ).2 η
  have h1 : η g = 1 := by
    have : (ψ.comp φ) g = ψ (φ g) := rfl
    rw [← hψ, this, hg, map_one]
  exact hη h1

/-- Surjectivity of a Grothendieck homomorphism onto every finite quotient `D →* F`. -/
theorem surjective_comp_of_isGrothendieckHom {G D F : Type} [Group G] [Group D]
    [Group F] [Finite F] (φ : G →* D) (hG : IsGrothendieckHom φ)
    (π : D →* F) (hπ : Function.Surjective π) :
    Function.Surjective (π.comp φ) := by
  rw [← MonoidHom.range_eq_top]
  by_contra hne
  obtain ⟨Q, hGQ, hFinQ, ρ₁, ρ₂, hagree, hρne⟩ :=
    exists_two_hom_agree_on_subgroup (π.comp φ).range hne
  let _ : Group Q := hGQ
  have : Finite Q := hFinQ
  have hcomp_eq : (ρ₁.comp π).comp φ = (ρ₂.comp π).comp φ := by
    ext g
    exact hagree (π (φ g)) ⟨g, rfl⟩
  have hpi_eq : ρ₁.comp π = ρ₂.comp π := (@hG Q hGQ hFinQ).1 hcomp_eq
  apply hρne
  ext y
  obtain ⟨d, rfl⟩ := hπ y
  exact congrArg (fun f : D →* Q => f d) hpi_eq

/-- Unconditional discharge of `ProductProfiniteSystem.hD0_coset_meeting`:
for ANY finite-index subgroup `D₀ ≤ D`, the image of a Grothendieck homomorphism `φ : G →* D`
meets every left coset of `D₀`. -/
theorem coset_meeting_of_isGrothendieckHom {G D : Type} [Group G] [Group D]
    (φ : G →* D) (hG : IsGrothendieckHom φ) (D₀ : Subgroup D) [D₀.FiniteIndex] :
    ∀ d : D, ∃ g ∈ φ.range, ∃ h ∈ D₀, d = g * h := by
  let N : Subgroup D := D₀.normalCore
  have : N.Normal := Subgroup.normalCore_normal D₀
  have : N.FiniteIndex := Subgroup.finiteIndex_normalCore D₀
  have : Finite (D ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hsurj := surjective_comp_of_isGrothendieckHom φ hG (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
  intro d
  obtain ⟨x, hx⟩ := hsurj (QuotientGroup.mk' N d)
  have hmemN : (φ x)⁻¹ * d ∈ N := by
    have : QuotientGroup.mk' N ((φ x)⁻¹ * d) = 1 := by
      simp only [map_mul, map_inv]
      change (QuotientGroup.mk' N (φ x))⁻¹ * QuotientGroup.mk' N d = 1
      rw [show QuotientGroup.mk' N (φ x) = QuotientGroup.mk' N d from hx, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp this
  refine ⟨φ x, ⟨x, rfl⟩, (φ x)⁻¹ * d, Subgroup.normalCore_le D₀ hmemN, ?_⟩
  group

/-- Unconditional discharge of `ProductProfiniteSystem.hD0_dense`:
for ANY finite-index subgroup `D₀ ≤ D`, `φ.range ∩ D₀` is profinitely dense in `D₀`. -/
theorem dense_in_finiteIndex_of_isGrothendieckHom {G D : Type} [Group G] [Group D]
    (φ : G →* D) (hG : IsGrothendieckHom φ) (D₀ : Subgroup D) [D₀.FiniteIndex]
    (Q : Type) [Group Q] [Finite Q] (q : D₀ →* Q) (x : D₀) :
    ∃ y : D₀, (y : D) ∈ φ.range ∧ q y = q x := by
  let K : Subgroup D := q.ker.map D₀.subtype
  have hK_le : K ≤ D₀ := by
    rintro _ ⟨a, _, rfl⟩; exact a.2
  have : Finite (D₀ ⧸ q.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective q)
  have : q.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : K.FiniteIndex := by
    have hrel := Subgroup.relIndex_mul_index hK_le
    have hrel_eq : K.relIndex D₀ = q.ker.index := by
      have hsub : K.subgroupOf D₀ = q.ker := by
        ext ⟨y, hy⟩
        simp only [K, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
          MonoidHom.mem_ker, Subtype.exists]
        exact ⟨fun ⟨_, _, h1, h2⟩ => by subst h2; exact h1, fun h => ⟨y, hy, h, rfl⟩⟩
      rw [Subgroup.relIndex, hsub]
    rw [hrel_eq] at hrel
    have h1 : q.ker.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have h2 : D₀.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    exact ⟨by rw [← hrel]; exact mul_ne_zero h1 h2⟩
  obtain ⟨g, hg_range, h, hhK, hxeq⟩ := coset_meeting_of_isGrothendieckHom φ hG K x.1
  obtain ⟨a, ha_ker, rfl⟩ := hhK
  have hg_mem : g ∈ D₀ := by
    have : g = x.1 * (a.1)⁻¹ := by
      have h1 : x.1 = g * a.1 := hxeq
      rw [h1]; group
    rw [this]
    exact D₀.mul_mem x.2 (D₀.inv_mem a.2)
  refine ⟨⟨g, hg_mem⟩, hg_range, ?_⟩
  have hmul : (x : D₀) = ⟨g, hg_mem⟩ * a := Subtype.ext hxeq
  rw [hmul, map_mul, MonoidHom.mem_ker.mp ha_ker, mul_one]

/-- Exact equivalence between `IsGrothendieckHom φ` and `profiniteCompletion.map φ` being an
isomorphism in Mathlib's `ProfiniteGrp` category. -/
theorem isGrothendieckHom_iff_profiniteCompletion_isIso {G D : Type} [Group G] [Group D]
    (φ : G →* D) :
    IsGrothendieckHom φ ↔
      IsIso (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ)) := by
  let f : ProfiniteGrp.profiniteCompletion.obj (GrpCat.of G) ⟶
      ProfiniteGrp.profiniteCompletion.obj (GrpCat.of D) :=
    ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ)
  constructor
  · intro hG
    let g_comp : ∀ H : FiniteIndexNormalSubgroup G,
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of D) ⟶
          (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).obj H := fun H => by
      have : Finite (G ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
      let ψ : D →* (G ⧸ H.toSubgroup) :=
        Classical.choose ((hG (G ⧸ H.toSubgroup)).2 (QuotientGroup.mk' H.toSubgroup))
      exact ProfiniteGrp.ProfiniteCompletion.lift (G := GrpCat.of D)
        (P := (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).obj H)
        (GrpCat.ofHom ψ)
    have hg_comp_spec : ∀ (H : FiniteIndexNormalSubgroup G) (x : G),
        (g_comp H) (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x)) =
          QuotientGroup.mk' H.toSubgroup x := by
      intro H x
      have : Finite (G ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
      let ψ := Classical.choose ((hG (G ⧸ H.toSubgroup)).2 (QuotientGroup.mk' H.toSubgroup))
      have hψ : ψ.comp φ = QuotientGroup.mk' H.toSubgroup :=
        Classical.choose_spec ((hG (G ⧸ H.toSubgroup)).2 (QuotientGroup.mk' H.toSubgroup))
      have h1 := ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of D)
          (P := (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).obj H)
          (GrpCat.ofHom ψ)) (φ x)
      have h2 : (g_comp H) (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x)) =
          ψ (φ x) := h1
      rw [h2]
      exact congrArg (fun m : G →* (G ⧸ H.toSubgroup) => m x) hψ
    let cone : Limits.Cone (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)) :=
      { pt := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of D)
        π :=
          { app := g_comp
            naturality := fun H₁ H₂ le => by
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
              apply ProfiniteGrp.ProfiniteCompletion.lift_unique (G := GrpCat.of D)
              have : Finite (G ⧸ H₂.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
              let m₁ : D →* (G ⧸ H₂.toSubgroup) :=
                (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of D) ≫
                  (forget₂ ProfiniteGrp GrpCat).map (g_comp H₁ ≫
                    (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).map le)).hom
              let m₂ : D →* (G ⧸ H₂.toSubgroup) :=
                (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of D) ≫
                  (forget₂ ProfiniteGrp GrpCat).map (g_comp H₂)).hom
              have hhom_eq : m₁ = m₂ := by
                apply (hG (G ⧸ H₂.toSubgroup)).1
                ext x
                have h1 := hg_comp_spec H₁ x
                have h2 := hg_comp_spec H₂ x
                change ((ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).map le)
                    ((g_comp H₁) (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x))) =
                  (g_comp H₂) (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x))
                rw [h1, h2]
                rfl
              exact GrpCat.hom_ext hhom_eq.symm } }
    let lim := ProfiniteGrp.limitConeIsLimit (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G))
    let inv : ProfiniteGrp.profiniteCompletion.obj (GrpCat.of D) ⟶
        ProfiniteGrp.profiniteCompletion.obj (GrpCat.of G) :=
      lim.lift cone
    have hf_eta : ∀ x : G, f (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) x) =
        ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x) := fun x =>
      ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of G)
          (P := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of D))
          (GrpCat.ofHom φ ≫ ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of D))) x
    have hinv_eta : ∀ x : G,
        inv (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x)) =
          ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) x := by
      intro x
      apply ProfiniteGrp.limit_ext
      intro H
      have hfac := ConcreteCategory.congr_hom (lim.fac cone H)
        (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x))
      change (inv (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x))).val H =
        QuotientGroup.mk' H.toSubgroup x
      rw [← hg_comp_spec H x]
      exact hfac
    refine ⟨⟨inv, ?_, ?_⟩⟩
    · -- f ≫ inv = 𝟙
      apply ProfiniteGrp.ProfiniteCompletion.lift_unique (G := GrpCat.of G)
      apply GrpCat.hom_ext
      ext x
      change inv (f (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) x)) =
        ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) x
      rw [hf_eta x, hinv_eta x]
    · -- inv ≫ f = 𝟙
      apply ProfiniteGrp.ProfiniteCompletion.lift_unique (G := GrpCat.of D)
      apply GrpCat.hom_ext
      ext d
      apply ProfiniteGrp.limit_ext
      intro K
      have : Finite (D ⧸ K.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
      let πK : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of D) ⟶
          (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of D)).obj K :=
        (ProfiniteGrp.limitCone (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of D))).π.app K
      let m₁ : D →* (D ⧸ K.toSubgroup) :=
        (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of D) ≫
          (forget₂ ProfiniteGrp GrpCat).map (inv ≫ f ≫ πK)).hom
      let m₂ : D →* (D ⧸ K.toSubgroup) :=
        (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of D) ≫
          (forget₂ ProfiniteGrp GrpCat).map πK).hom
      have hhom_eq : m₁ = m₂ := by
        apply (hG (D ⧸ K.toSubgroup)).1
        ext x
        change (f (inv (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x)))).val K =
          (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of D) (φ x)).val K
        rw [hinv_eta x, hf_eta x]
      exact congrArg (fun m : D →* (D ⧸ K.toSubgroup) => m d) hhom_eq
  · intro hiso Q hGQ hFinQ
    let _ : Group Q := hGQ
    have : Finite Q := hFinQ
    let P : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
    let eG := ProfiniteGrp.ProfiniteCompletion.adjunction.homEquiv (GrpCat.of G) P
    let eD := ProfiniteGrp.ProfiniteCompletion.adjunction.homEquiv (GrpCat.of D) P
    have hcomp_eq : ∀ ψ : D →* Q,
        (eG (f ≫ eD.symm (GrpCat.ofHom ψ : GrpCat.of D ⟶ (forget₂ ProfiniteGrp GrpCat).obj P))).hom =
          ψ.comp φ := by
      intro ψ
      have hnat := ProfiniteGrp.ProfiniteCompletion.adjunction.homEquiv_naturality_left_symm
        (GrpCat.ofHom φ) (GrpCat.ofHom ψ : GrpCat.of D ⟶ (forget₂ ProfiniteGrp GrpCat).obj P)
      change (eG (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ) ≫
        eD.symm (GrpCat.ofHom ψ : GrpCat.of D ⟶ (forget₂ ProfiniteGrp GrpCat).obj P))).hom = ψ.comp φ
      rw [← hnat, Equiv.apply_symm_apply]
      rfl
    constructor
    · intro ψ₁ ψ₂ heq
      have h1 : eG (f ≫ eD.symm (GrpCat.ofHom ψ₁ : GrpCat.of D ⟶ (forget₂ ProfiniteGrp GrpCat).obj P)) =
          eG (f ≫ eD.symm (GrpCat.ofHom ψ₂ : GrpCat.of D ⟶ (forget₂ ProfiniteGrp GrpCat).obj P)) := by
        apply GrpCat.hom_ext
        have hL := hcomp_eq ψ₁
        have hR := hcomp_eq ψ₂
        have hψ : ψ₁.comp φ = ψ₂.comp φ := heq
        exact hL.trans (hψ.trans hR.symm)
      have h2 := eG.injective h1
      have h3 := (cancel_epi f).mp h2
      have h4 := eD.symm.injective h3
      exact congrArg GrpCat.Hom.hom h4
    · intro η
      let m : ProfiniteGrp.profiniteCompletion.obj (GrpCat.of D) ⟶ P :=
        CategoryTheory.inv f ≫
          eG.symm (GrpCat.ofHom η : GrpCat.of G ⟶ (forget₂ ProfiniteGrp GrpCat).obj P)
      let ψ : D →* Q := (eD m).hom
      refine ⟨ψ, ?_⟩
      have hsymm : eD.symm (GrpCat.ofHom ψ : GrpCat.of D ⟶ (forget₂ ProfiniteGrp GrpCat).obj P) = m :=
        eD.symm_apply_apply m
      have h1 := hcomp_eq ψ
      rw [hsymm] at h1
      dsimp only [m] at h1
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Equiv.apply_symm_apply] at h1
      exact h1.symm

/-! ### 3. Bare Finite-Quotient Equality ⇒ Exact `Hom(-, Q)` Cardinality Equality (for f.g. Groups) -/

/-- For any finitely generated group `G` and finite group `Q`, the set of homomorphisms `G →* Q`
is finite (determined by restriction to a finite generating set). -/
theorem finite_hom_of_fg_finite (G Q : Type) [Group G] [hG : Group.FG G] [Group Q] [Finite Q] :
    Finite (G →* Q) := by
  classical
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hG
  have : Finite S := hS_fin.to_subtype
  refine Finite.of_injective (fun (φ : G →* Q) (s : S) => φ s.1) ?_
  intro φ₁ φ₂ heq
  apply MonoidHom.ext
  intro g
  have hg : g ∈ Subgroup.closure S := by rw [hS_gen]; trivial
  refine Subgroup.closure_induction (p := fun x _ => φ₁ x = φ₂ x) ?_ ?_ ?_ ?_ hg
  · intro x hx; exact congrFun heq ⟨x, hx⟩
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro a _ ha; simp [ha]

/-- Unconditional Section 1 / Section 4–5 bridge (suggested by independent reader):
for finitely generated groups `G, H` with the same set of finite quotients, for EVERY finite
group `Q`, `Nat.card (G →* Q) = Nat.card (H →* Q)` (constructed via the simultaneous evaluation
homomorphism into the finite product `(G →* Q) → Q`, without assuming a natural equivalence!). -/
theorem hom_card_eq_of_same_finite_quotient_set {G H : Type} [Group G] [Group H]
    [Group.FG G] [Group.FG H]
    (hsame : HasSameFiniteQuotientSet G H) (Q : Type) [Group Q] [Finite Q] :
    Nat.card (G →* Q) = Nat.card (H →* Q) := by
  have hle : ∀ (A B : Type) [Group A] [Group B] [Group.FG A] [Group.FG B],
      (∀ (F : Type) [Group F] [Finite F],
        (∃ f : A →* F, Function.Surjective f) → (∃ g : B →* F, Function.Surjective g)) →
      Nat.card (A →* Q) ≤ Nat.card (B →* Q) := by
    intro A B _ _ _ _ hsurj
    have : Finite (A →* Q) := finite_hom_of_fg_finite A Q
    have : Finite (B →* Q) := finite_hom_of_fg_finite B Q
    -- Simultaneous evaluation ev : A →* ((A →* Q) → Q)
    let ev : A →* ((A →* Q) → Q) :=
      { toFun := fun a φ => φ a
        map_one' := by funext φ; simp
        map_mul' := fun a₁ a₂ => by funext φ; simp }
    have : Finite ev.range := inferInstance
    obtain ⟨ψ, hψ⟩ := hsurj ev.range ⟨ev.rangeRestrict, ev.rangeRestrict_surjective⟩
    let Φ : (A →* Q) → (B →* Q) := fun φ =>
      { toFun := fun b => (ψ b).1 φ
        map_one' := by simp
        map_mul' := fun b₁ b₂ => by simp }
    have hΦ_inj : Function.Injective Φ := by
      intro φ₁ φ₂ heq
      apply MonoidHom.ext
      intro a
      obtain ⟨b, hb⟩ := hψ (ev.rangeRestrict a)
      have h1 : (ψ b).1 φ₁ = (ψ b).1 φ₂ := congrArg (fun m : B →* Q => m b) heq
      have h2 : (ψ b).1 = ev a := congrArg Subtype.val hb
      rw [h2] at h1
      exact h1
    exact Nat.card_le_card_of_injective Φ hΦ_inj
  exact le_antisymm
    (hle G H fun F _ _ h => (hsame F).mp h)
    (hle H G fun F _ _ h => (hsame F).mpr h)

end BridsonSeifertProfinite.Proofs
