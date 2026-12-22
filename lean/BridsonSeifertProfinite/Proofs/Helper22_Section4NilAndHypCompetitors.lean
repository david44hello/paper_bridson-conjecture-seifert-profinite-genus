-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper10_Section4GeometriesCore
public import BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Helper16_Section4NilAssembly
public import BridsonSeifertProfinite.Proofs.Helper18_Section4CrossedMatchBridge
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import BridsonSeifertProfinite.Proofs.Section4S2xRAndMirror
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import all BridsonSeifertProfinite.Proofs.Helper10_Section4GeometriesCore
import all BridsonSeifertProfinite.Proofs.Helper11_BridgeAndSection4Prep
import all BridsonSeifertProfinite.Proofs.Helper20_Section4P2AndP5

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 22: Pieces P3 (Nil Competitor) & P4 (Hyperbolic Competitor)

Produces, for any finitely generated residually finite competitor `G` with
`Φ : completion G ≅ completion (SeifertGroup S)` in either the Nil (`χ = 0, e ≠ 0`) or
hyperbolic (`χ < 0`) geometry, a Seifert symbol `S'` of the same base geometry, an isomorphism
`e : G ≃* SeifertGroup S'`, and a completion isomorphism
`Ψ : completion (SeifertGroup S') ≅ completion (SeifertGroup S)` preserving `seifertCompletedFibre`
(feeding directly into `Helper 21` P1). -/

/-! ### The completed base projection and the completed fibre -/

/-- The completed fibre is the kernel of the completed base projection. -/
private lemma mem_seifertCompletedFibre_iff (S : SeifertSymbol)
    (x : completion (GrpCat.of (SeifertGroup S))) :
    x ∈ seifertCompletedFibre S ↔ hatMap (seifertBaseProj S) x = 1 := by
  constructor
  · intro hx
    have hle : seifertCompletedFibre S ≤ (hatMap (seifertBaseProj S)).ker := by
      refine Subgroup.topologicalClosure_minimal _ ?_
        (isClosed_singleton.preimage (continuous_hatMap _))
      rintro _ ⟨y, hy, rfl⟩
      change hatMap (seifertBaseProj S) (etaHom _ y) = 1
      rw [hatMap_eta, show seifertBaseProj S y = 1 from (seifertBaseProj_ker S).ge hy, map_one]
    exact hle hx
  · intro hx
    have h1 := mem_closure_ker (seifertBaseProj S) (seifertBaseProj_surjective S) x hx
    rw [seifertBaseProj_ker] at h1
    exact h1

/-- The discrete competitor `G` mapped to the completion of the base group of `S`. -/
private noncomputable abbrev competitorHom (S : SeifertSymbol) {G : Type} [Group G]
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (SeifertGroup S))) :
    G →* completion (GrpCat.of (SeifertBaseGroup S)) :=
  (profHom (Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
    (GrpCat.ofHom (seifertBaseProj S)))).comp (eta (GrpCat.of G)).hom

private lemma residuallyFinite_etaHom_injective {X : Type} [Group X] (hX : IsResiduallyFinite X) :
    Function.Injective (etaHom X) :=
  (etaFn_injective_iff_residuallyFinite (GrpCat.of X)).mpr
    ((isResiduallyFinite_iff_mathlib X).mp hX)

/-- An isomorphism `e : G ≃* SeifertGroup S'` matching the discrete kernel with the fibre of `S'`
turns `Φ` into an isomorphism of completions matching the completed fibres. -/
private lemma exists_fibre_matching_iso (S S' : SeifertSymbol) {G : Type} [Group G]
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (SeifertGroup S)))
    (hcl : closure (etaFn (GrpCat.of G) '' ((competitorHom S Φ).ker : Set G)) =
      ((profHom (Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (seifertBaseProj S)))).ker : Set (completion (GrpCat.of G))))
    (e : G ≃* SeifertGroup S')
    (hmap : (competitorHom S Φ).ker.map e.toMonoidHom =
      Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S'))) :
    ∃ Ψ : completion (GrpCat.of (SeifertGroup S')) ≅ completion (GrpCat.of (SeifertGroup S)),
      ∀ x, x ∈ seifertCompletedFibre S' ↔ (profHom Ψ.hom) x ∈ seifertCompletedFibre S := by
  obtain ⟨eHat, heHat⟩ := exists_iso_of_bijective (isoHat e) (continuous_isoHat e)
    (isoHat_bijective e)
  refine ⟨eHat.symm ≪≫ Φ, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (isoHat_bijective e).2 x
  have hinv : profHom eHat.inv (isoHat e y) = y := by
    rw [← heHat]
    exact profHom_inv_apply eHat y
  have hright : profHom (eHat.symm ≪≫ Φ).hom (isoHat e y) = profHom Φ.hom y :=
    congrArg (profHom Φ.hom) hinv
  have hker : profHom Φ.hom y ∈ seifertCompletedFibre S ↔
      y ∈ closure (etaHom G '' ((competitorHom S Φ).ker : Set G)) :=
    (mem_seifertCompletedFibre_iff S _).trans (Set.ext_iff.mp hcl y).symm
  have himg : (seifertCompletedFibre S' : Set (completion (GrpCat.of (SeifertGroup S')))) =
      isoHat e '' closure (etaHom G '' ((competitorHom S Φ).ker : Set G)) := by
    have hc := continuous_isoHat e
    rw [← hc.isClosedMap.closure_image_eq_of_continuous hc, seifertCompletedFibre, ← hmap,
      Subgroup.topologicalClosure_coe, Subgroup.coe_map, Subgroup.coe_map, Set.image_image,
      Set.image_image]
    refine congrArg closure (Set.image_congr fun g _ => ?_)
    exact (isoHat_eta e g).symm
  rw [hright, hker, ← SetLike.mem_coe, himg, (isoHat_bijective e).1.mem_set_image]

/-- The competitor acts on its discrete kernel through the orientation character of the base. -/
private lemma competitor_conj_eq_zpow (S : SeifertSymbol) {G : Type} [Group G]
    (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (SeifertGroup S))) (g y : G)
    (hy : y ∈ (competitorHom S Φ).ker) :
    g * y * g⁻¹ = y ^ (baseProfOriChar S (competitorHom S Φ g) : ℤ) := by
  obtain ⟨hε_eta, hε_lc⟩ := orbifoldProfOriChar_spec S.base (S.cones.map (·.p))
  obtain ⟨hconj, -, -⟩ := seifertCompletedFibre_normal_and_conj S
    ((baseProfOriChar S).comp (hatMap (seifertBaseProj S)))
    (hε_lc.comp_continuous (continuous_hatMap _)) (fun s => by
      change baseProfOriChar S (hatMap (seifertBaseProj S) (etaHom _ (PresentedGroup.of s))) = _
      rw [hatMap_eta]
      refine (hε_eta _).trans ?_
      cases s with
      | h => exact map_one _
      | a i => rfl
      | surfU j => rfl
      | surfV j => rfl
      | crosscap j => rfl)
  let ψ : G →* completion (GrpCat.of (SeifertGroup S)) := (profHom Φ.hom).comp (etaHom G)
  have hψ : Function.Injective ψ :=
    (Function.LeftInverse.injective (profHom_inv_apply Φ)).comp
      (residuallyFinite_etaHom_injective hG_RF)
  apply hψ
  rw [map_mul, map_mul, map_inv, map_zpow]
  exact hconj (ψ g) (ψ y) ((mem_seifertCompletedFibre_iff S _).mpr hy)

/-- No element of the image of a torsion-free competitor is an orientation-reversing
involution. -/
private lemma competitor_range_no_reflection (S : SeifertSymbol) {G : Type} [Group G]
    (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (SeifertGroup S)))
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) (a : (competitorHom S Φ).range)
    (ha : baseProfOriChar S a.1 = -1) : a ^ 2 ≠ 1 := fun ha2 =>
  no_orientation_reversing_involution_of_torsion_free htf (competitorHom S Φ).rangeRestrict
    (competitorHom S Φ).rangeRestrict_surjective
    ((baseProfOriChar S).comp (competitorHom S Φ).range.subtype)
    (fun g k hk => competitor_conj_eq_zpow S hG_RF Φ g k (by
      rwa [MonoidHom.ker_rangeRestrict] at hk)) a ha2 ha

/-! ### From a recognized base to a Seifert symbol -/

/-- Common last step for the Nil and hyperbolic competitors: a recognized base orbifold with
matching orientation character yields a Seifert symbol with matching completed fibre. -/
private lemma seifert_with_fibre_iso_of_base (hOrb : OrbifoldBaseFactsInput)
    (S : SeifertSymbol) {G : Type} [Group G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (SeifertGroup S)))
    (hcl : closure (etaFn (GrpCat.of G) '' ((competitorHom S Φ).ker : Set G)) =
      ((profHom (Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (seifertBaseProj S)))).ker : Set (completion (GrpCat.of G))))
    (hreal : ∀ (base' : BaseSurface) (orders' : List ℕ), (∀ p ∈ orders', 1 < p) →
      (∀ i : Fin orders'.length,
        orderOf (PresentedGroup.of (.a i) : OrbifoldGroup base' orders') = orders'.get i) →
      ∀ (U' : Subgroup (OrbifoldGroup base' orders')) [U'.FiniteIndex]
        (g' : ℕ), 1 ≤ g' → Nonempty (U' ≃* OrientableSurfaceGroup g') →
      ∀ (eA : (competitorHom S Φ).range ≃* OrbifoldGroup base' orders'),
        let π' : G →* OrbifoldGroup base' orders' :=
          eA.toMonoidHom.comp (competitorHom S Φ).rangeRestrict
        (∀ (g : G) (y : G), y ∈ (competitorHom S Φ).ker →
          (∀ j : Fin orders'.length, π' g = PresentedGroup.of (.a j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.orientGenus, π' g = PresentedGroup.of (.surfU j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.orientGenus, π' g = PresentedGroup.of (.surfV j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.crosscapCount,
            π' g = PresentedGroup.of (.crosscap j) → g * y * g⁻¹ = y⁻¹)) →
        Nonempty ((competitorHom S Φ).ker ≃* Multiplicative ℤ) ∧
        ∃ S' : SeifertSymbol,
          S'.base = base' ∧
          S'.cones.map (·.p) = orders' ∧
          ∃ e : G ≃* SeifertGroup S',
            (competitorHom S Φ).ker.map e.toMonoidHom =
              Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S')))
    (base' : BaseSurface) (orders' : List ℕ) (horders' : ∀ p ∈ orders', 1 < p)
    (hχ' : orbChi base' orders' ≤ 0)
    (eA : (competitorHom S Φ).range ≃* OrbifoldGroup base' orders')
    (heA : ∀ a, orbifoldOrientationChar base' orders' (eA a) = baseProfOriChar S a.1) :
    ∃ S' : SeifertSymbol,
      S'.orbifoldEulerChar = orbChi base' orders' ∧
      Nonempty (G ≃* SeifertGroup S') ∧
      ∃ Ψ : completion (GrpCat.of (SeifertGroup S')) ≅ completion (GrpCat.of (SeifertGroup S)),
        ∀ x, x ∈ seifertCompletedFibre S' ↔ (profHom Ψ.hom) x ∈ seifertCompletedFibre S := by
  obtain ⟨-, hexact, ⟨U', hU'fi, g', hg', -, hU'⟩, -⟩ := hOrb base' orders' horders' hχ'
  have hact : ∀ (g y : G), y ∈ (competitorHom S Φ).ker → ∀ (b : OrbifoldGroup base' orders'),
      eA ((competitorHom S Φ).rangeRestrict g) = b →
      g * y * g⁻¹ = y ^ (orbifoldOrientationChar base' orders' b : ℤ) := by
    rintro g y hy _ rfl
    rw [heA]
    exact competitor_conj_eq_zpow S hG_RF Φ g y hy
  obtain ⟨-, S', hbase, hord, e, he⟩ := hreal base' orders' horders' hexact U' g' hg' hU' eA
    fun g y hy =>
      ⟨fun j hj => (hact g y hy _ hj).trans (zpow_one y),
        fun j hj => (hact g y hy _ hj).trans (zpow_one y),
        fun j hj => (hact g y hy _ hj).trans (zpow_one y),
        fun j hj => (hact g y hy _ hj).trans (zpow_neg_one y)⟩
  refine ⟨S', ?_, ⟨e⟩, exists_fibre_matching_iso S S' Φ hcl e he⟩
  rw [← orbChi_seifertSymbol, hbase, hord]

/-! ### Comparison of lattices in groups with isomorphic completions -/

/-- Lattice recognition for `Φ : Â ≅ B̂`, recording that corresponding cosets of `A ⧸ L'` and
`B ⧸ L` agree in `B̂` modulo the closure of `L`. -/
private lemma exists_lattice_comparison {A B : Type} [Group A] [Group.FG A] [Group B]
    (hA : IsResiduallyFinite A)
    (Φ : completion (GrpCat.of A) ≅ completion (GrpCat.of B))
    (L : Subgroup B) [L.Normal] [L.FiniteIndex] {d : ℕ} (eL : L ≃* (Fin d → Multiplicative ℤ)) :
    ∃ (L' : Subgroup A) (_ : L'.Normal) (_ : L'.FiniteIndex)
      (_ : L' ≃* (Fin d → Multiplicative ℤ)) (eF : (A ⧸ L') ≃* (B ⧸ L))
      (eLHat : completion (GrpCat.of L') ≅ completion (GrpCat.of L)),
      ∀ (a : A) (b : B), eF (QuotientGroup.mk a) = QuotientGroup.mk b →
        (profHom Φ.hom (etaHom A a))⁻¹ * etaHom B b ∈
          Subgroup.topologicalClosure (L.map (etaHom B)) ∧
        ∀ x : L', profHom eLHat.hom (etaHom L' (conjOnNormal L' a x)) =
          hatMap (conjOnNormal L b).toMonoidHom (profHom eLHat.hom (etaHom L' x)) := by
  let Φh : completion (GrpCat.of A) →* completion (GrpCat.of B) := profHom Φ.hom
  have hΦc : Continuous Φh := continuous_profHom _
  have hΦi : Function.Injective Φh := Function.LeftInverse.injective (profHom_inv_apply Φ)
  have hΦs : Function.Surjective Φh := fun x => ⟨_, profHom_hom_apply Φ x⟩
  obtain ⟨hVn, hVo, hVc⟩ := closure_normal_finiteIndex L
  let V : Subgroup (completion (GrpCat.of B)) := Subgroup.topologicalClosure (L.map (etaHom B))
  have hVr : (subHat L).range = V := subHat_range L
  let φ : A →* completion (GrpCat.of B) := Φh.comp (etaHom A)
  have hφ : DenseRange φ := hΦs.denseRange.comp (denseRange_etaHom A) hΦc
  let L' : Subgroup A := V.comap φ
  have hN : L'.Normal := hVn.comap φ
  have hFI : L'.FiniteIndex := by
    refine ⟨?_⟩
    rw [show L' = V.comap φ from rfl, index_comap_of_denseRange φ hφ V hVo,
      ← index_comap_of_denseRange (etaHom B) (denseRange_etaHom B) V hVo, hVc]
    exact Subgroup.FiniteIndex.index_ne_zero
  -- The restriction of `Φ` to the closures of the lattices.
  have hOr : (subHat L').range = V.comap Φh :=
    subHat_range_comap (V.comap Φh) (hVo.preimage hΦc)
  obtain ⟨κ, hκ⟩ := exists_factor (subHat L) (subHat_injective L) (Φh.comp (subHat L'))
    fun x => by
      rw [hVr]
      have h1 : subHat L' x ∈ V.comap Φh := by rw [← hOr]; exact ⟨x, rfl⟩
      exact h1
  have hκc : Continuous κ := by
    refine continuous_of_factor (subHat L) (continuous_subHat L) (subHat_injective L) κ ?_
    rw [show (fun x => subHat L (κ x)) = Φh.comp (subHat L') from funext hκ]
    exact hΦc.comp (continuous_subHat L')
  have hκb : Function.Bijective κ := by
    constructor
    · intro x y hxy
      apply subHat_injective L'
      apply hΦi
      have h1 := congrArg (subHat L) hxy
      rwa [hκ, hκ] at h1
    · intro y
      obtain ⟨z, hz⟩ := hΦs (subHat L y)
      have h1 : z ∈ (subHat L').range := by
        rw [hOr, Subgroup.mem_comap, hz, ← hVr]
        exact ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := h1
      refine ⟨x, subHat_injective L ?_⟩
      rw [hκ]
      exact hz
  obtain ⟨eLHat, heLHat⟩ := exists_iso_of_bijective κ hκc hκb
  have hFG : Group.FG L' := inferInstance
  have hRF : IsResiduallyFinite L' := by
    intro g hg
    obtain ⟨Q, iQ, fQ, θ, hθ⟩ := hA g.1 fun h => hg (Subtype.ext h)
    exact ⟨Q, iQ, fQ, θ.comp L'.subtype, hθ⟩
  obtain ⟨eL'⟩ := iso_zpow_of_sameFiniteQuotientSet_zpow L' hRF d fun Q _ _ =>
    (sameFiniteQuotientSet_of_iso eLHat Q).trans (sameFiniteQuotientSet_of_mulEquiv eL Q)
  obtain ⟨e₁, he₁⟩ := exists_quotient_equiv φ hφ V hVo L' rfl
  obtain ⟨e₂, he₂⟩ := exists_quotient_equiv (etaHom B) (denseRange_etaHom B) V hVo L hVc
  refine ⟨L', hN, hFI, eL', e₁.trans e₂.symm, eLHat, fun a b hab => ?_⟩
  have h1 : (QuotientGroup.mk (φ a) : completion (GrpCat.of B) ⧸ V) =
      QuotientGroup.mk (etaHom B b) := by
    rw [← he₁, ← he₂, ← hab, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have h2 : (φ a)⁻¹ * etaHom B b ∈ V := QuotientGroup.eq.mp h1
  refine ⟨h2, fun x => ?_⟩
  have hcomm : ∀ v ∈ V, ∀ w ∈ V, v * w = w * v := by
    rw [← hVr]
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [← map_mul, ← map_mul, compl_mul_comm (lattice_comm eL)]
  have hconj : ∀ y : completion (GrpCat.of L),
      subHat L (hatMap (conjOnNormal L b).toMonoidHom y) =
        etaHom B b * subHat L y * (etaHom B b)⁻¹ :=
    congrFun (completion_funext ((continuous_subHat L).comp (continuous_hatMap _))
      ((continuous_const.mul (continuous_subHat L)).mul continuous_const) fun y => by
        rw [hatMap_eta, subHat_eta, subHat_eta, ← map_inv, ← map_mul, ← map_mul]
        rfl)
  rw [heLHat, heLHat]
  apply subHat_injective L
  rw [hconj, hκ, hκ, MonoidHom.comp_apply, MonoidHom.comp_apply, subHat_eta, subHat_eta]
  have h3 : Φh (etaHom A x.1) ∈ V := x.2
  have h4 : Φh (etaHom A (conjOnNormal L' a x).1) = φ a * Φh (etaHom A x.1) * (φ a)⁻¹ := by
    change φ (a * x.1 * a⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl
  rw [h4]
  have h5 := hcomm _ h2 _ h3
  calc φ a * Φh (etaHom A x.1) * (φ a)⁻¹
      = φ a * (Φh (etaHom A x.1) * ((φ a)⁻¹ * etaHom B b)) * (etaHom B b)⁻¹ := by group
    _ = etaHom B b * Φh (etaHom A x.1) * (etaHom B b)⁻¹ := by rw [← h5]; group

/-- An isomorphism of completions intertwining two lattice actions transfers faithfulness. -/
private lemma injective_act_of_completion_intertwining {F F' L L' : Type} [Group F] [Group F']
    [Group L] [Group L'] (hL : IsResiduallyFinite L)
    (act : F →* MulAut L) (act' : F' →* MulAut L') (eF : F' ≃* F)
    (eLHat : completion (GrpCat.of L') ≅ completion (GrpCat.of L))
    (hinter : ∀ (f' : F') (x : L'), profHom eLHat.hom (etaHom L' (act' f' x)) =
      hatMap (act (eF f')).toMonoidHom (profHom eLHat.hom (etaHom L' x)))
    (hfaith : Function.Injective act) : Function.Injective act' := by
  rw [injective_iff_map_eq_one]
  intro f' hf'
  have hdense : DenseRange fun x : L' => profHom eLHat.hom (etaHom L' x) :=
    (Function.RightInverse.surjective (profHom_hom_apply eLHat)).denseRange.comp
      (denseRange_etaHom L') (continuous_profHom _)
  have hid : (hatMap (act (eF f')).toMonoidHom : completion (GrpCat.of L) → _) = id :=
    hdense.equalizer (continuous_hatMap _) continuous_id (funext fun x => by
      change hatMap _ (profHom eLHat.hom (etaHom L' x)) = profHom eLHat.hom (etaHom L' x)
      rw [← hinter, hf', MulAut.one_apply])
  apply eF.injective
  apply hfaith
  rw [map_one, map_one]
  ext y
  apply residuallyFinite_etaHom_injective hL
  have h1 := congrFun hid (etaHom L y)
  rw [hatMap_eta] at h1
  exact h1

/-- A faithful lattice of `B` transfers to a faithful lattice of `A` when `Â ≅ B̂`, and each
`a ∈ A` acts with the same determinant as some `b ∈ B` congruent to it modulo the closure of the
lattice. -/
private lemma exists_faithful_lattice {A B : Type} [Group A] [Group.FG A] [Group B]
    (hA : IsResiduallyFinite A) (hB : IsResiduallyFinite B)
    (Φ : completion (GrpCat.of A) ≅ completion (GrpCat.of B))
    (L : Subgroup B) [L.Normal] [L.FiniteIndex] {d : ℕ} (eL : L ≃* (Fin d → Multiplicative ℤ))
    (hfaith : Function.Injective (flatLatticeConjAct L eL)) :
    ∃ (L' : Subgroup A) (_ : L'.Normal) (_ : L'.FiniteIndex)
      (eL' : L' ≃* (Fin d → Multiplicative ℤ)),
      Function.Injective (flatLatticeConjAct L' eL') ∧
      ∀ a : A, ∃ b : B,
        (profHom Φ.hom (etaHom A a))⁻¹ * etaHom B b ∈
          Subgroup.topologicalClosure (L.map (etaHom B)) ∧
        (mulAutZPowMatrix ((eL'.symm.trans
          (flatLatticeConjAct L' eL' (QuotientGroup.mk a))).trans eL')).det =
        (mulAutZPowMatrix ((eL.symm.trans
          (flatLatticeConjAct L eL (QuotientGroup.mk b))).trans eL)).det := by
  obtain ⟨L', hL'n, hL'fi, eL', eF, eLHat, hcmp⟩ := exists_lattice_comparison hA Φ L eL
  have hinter : ∀ (f' : A ⧸ L') (x : L'),
      profHom eLHat.hom (etaHom L' (flatLatticeConjAct L' eL' f' x)) =
        hatMap (flatLatticeConjAct L eL (eF f')).toMonoidHom
          (profHom eLHat.hom (etaHom L' x)) := by
    intro f' x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective f'
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (eF (QuotientGroup.mk a))
    rw [← hb]
    exact (hcmp a b hb.symm).2 x
  have hL_RF : IsResiduallyFinite L := by
    intro g hg
    obtain ⟨Q, iQ, fQ, θ, hθ⟩ := hB g.1 fun h => hg (Subtype.ext h)
    exact ⟨Q, iQ, fQ, θ.comp L.subtype, hθ⟩
  refine ⟨L', hL'n, hL'fi, eL', injective_act_of_completion_intertwining hL_RF _ _ eF eLHat hinter
    hfaith, fun a => ?_⟩
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (eF (QuotientGroup.mk a))
  refine ⟨b, (hcmp a b hb.symm).1, ?_⟩
  rw [hb]
  exact det_eq_of_completion_intertwining d (B ⧸ L) (A ⧸ L') L L' eL eL'
    (flatLatticeConjAct L eL) (flatLatticeConjAct L' eL') eF eLHat hinter (QuotientGroup.mk a)

/-! ### Bookkeeping for the base of `S` -/

private lemma cone_orders_gt_one (S : SeifertSymbol) : ∀ p ∈ S.cones.map (·.p), 1 < p := by
  intro p hp
  obtain ⟨cone, -, rfl⟩ := List.mem_map.mp hp
  exact cone.hp

/-- Every element conjugates the regular fibre to itself or to its inverse. -/
lemma seifertFibreGen_conj_or (S : SeifertSymbol) (x : SeifertGroup S) :
    x * seifertFibreGen S * x⁻¹ = seifertFibreGen S ∨
      x * seifertFibreGen S * x⁻¹ = (seifertFibreGen S)⁻¹ := by
  rw [seifertFibreGen_conj]
  rcases Int.units_eq_one_or
    (orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S x)) with hx | hx
  · exact Or.inl (by rw [hx, Units.val_one, zpow_one])
  · exact Or.inr (by rw [hx, Units.val_neg, Units.val_one, zpow_neg_one])

lemma seifertFibreGen_mem_ker (S : SeifertSymbol) :
    seifertFibreGen S ∈ (seifertBaseProj S).ker :=
  (seifertBaseProj_ker S).ge (Subgroup.mem_zpowers _)

lemma seifertBaseProj_ker_eq_zpow (S : SeifertSymbol) :
    ∀ y ∈ (seifertBaseProj S).ker, ∃ k : ℤ, y = seifertFibreGen S ^ k := by
  intro y hy
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((seifertBaseProj_ker S).le hy)
  exact ⟨k, hk.symm⟩

/-- Elements of the completed base congruent modulo the closure of an orientation-preserving
lattice have the same orientation. -/
private lemma baseProfOriChar_eq_of_mem_closure (S : SeifertSymbol)
    (L : Subgroup (SeifertBaseGroup S))
    (hL : L ≤ (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker)
    (z : completion (GrpCat.of (SeifertBaseGroup S))) (b : SeifertBaseGroup S)
    (hzb : z⁻¹ * etaHom (SeifertBaseGroup S) b ∈
      Subgroup.topologicalClosure (L.map (etaHom (SeifertBaseGroup S)))) :
    baseProfOriChar S z = orbifoldOrientationChar S.base (S.cones.map (·.p)) b := by
  obtain ⟨hε_eta, hε_lc⟩ := orbifoldProfOriChar_spec S.base (S.cones.map (·.p))
  have hle : Subgroup.topologicalClosure (L.map (etaHom (SeifertBaseGroup S))) ≤
      (baseProfOriChar S).ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (hε_lc.isClosed_fiber 1)
    rintro _ ⟨x, hx, rfl⟩
    exact (hε_eta x).trans (hL hx)
  have h1 : baseProfOriChar S (z⁻¹ * etaHom (SeifertBaseGroup S) b) = 1 := hle hzb
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.trans (hε_eta b)

/-- Over an orientable base surface the orientation character is trivial. -/
lemma orbifoldOrientationChar_eq_one (base : BaseSurface) (orders : List ℕ)
    (hbase : base.isOrientable = true) (b : OrbifoldGroup base orders) :
    orbifoldOrientationChar base orders b = 1 := by
  have h1 : orbifoldOrientationChar base orders = 1 := by
    refine PresentedGroup.ext fun y => ?_
    cases y with
    | a i => rfl
    | surfU j => rfl
    | surfV j => rfl
    | crosscap j =>
      cases base with
      | orientable g => exact j.elim0
      | nonorientable g hg => exact absurd hbase (by simp [BaseSurface.isOrientable])
  rw [h1, MonoidHom.one_apply]

private lemma baseProfOriChar_eq_one (S : SeifertSymbol) (hbase : S.base.isOrientable = true)
    (z : completion (GrpCat.of (SeifertBaseGroup S))) : baseProfOriChar S z = 1 := by
  obtain ⟨hε_eta, hε_lc⟩ := orbifoldProfOriChar_spec S.base (S.cones.map (·.p))
  have hcl : closure (Set.range (etaHom (SeifertBaseGroup S))) ⊆
      {y | orbifoldProfOriChar S.base (S.cones.map (·.p)) y = 1} := by
    refine closure_minimal ?_ (hε_lc.isClosed_fiber 1)
    rintro _ ⟨b, rfl⟩
    exact (hε_eta b).trans (orbifoldOrientationChar_eq_one _ _ hbase b)
  exact hcl (denseRange_etaHom _ z)

/-! ### Pure Group-Theory Proof of the Nil Torus-Bundle Pullback -/

/-- Normal form for the torus circle bundle `SeifertGroup { b := b₀, base := .orientable 1, cones := [] }`:
every element has the form `u₀^m * v₀^n * h₀^k`. -/
private lemma torus_bundle_normal_form (b₀ : ℤ)
    (w : SeifertGroup { b := b₀, base := .orientable 1, cones := [] }) :
    ∃ m n k : ℤ,
      w = SeifertGroup.surfU { b := b₀, base := .orientable 1, cones := [] } ⟨0, Nat.zero_lt_one⟩ ^ m *
          SeifertGroup.surfV { b := b₀, base := .orientable 1, cones := [] } ⟨0, Nat.zero_lt_one⟩ ^ n *
          SeifertGroup.h { b := b₀, base := .orientable 1, cones := [] } ^ k := by
  let T : SeifertSymbol := { b := b₀, base := .orientable 1, cones := [] }
  let u₀ : SeifertGroup T := SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩
  let v₀ : SeifertGroup T := SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩
  let h₀ : SeifertGroup T := SeifertGroup.h T
  have hu_h : u₀ * h₀ = h₀ * u₀ := SeifertGroup.surfUComm T ⟨0, Nat.zero_lt_one⟩
  have hv_h : v₀ * h₀ = h₀ * v₀ := SeifertGroup.surfVComm T ⟨0, Nat.zero_lt_one⟩
  have hcomm_rel : u₀ * v₀ * u₀⁻¹ * v₀⁻¹ = h₀ ^ b₀ := by
    have hrel := SeifertGroup.surfRel T
    have h1 : (List.ofFn (SeifertGroup.a T)).prod = 1 := rfl
    have h2 : (List.ofFn fun j : Fin T.base.crosscapCount => (SeifertGroup.crosscap T j) ^ 2).prod = 1 := rfl
    have h3 : (List.ofFn fun j : Fin T.base.orientGenus =>
        SeifertGroup.surfU T j * SeifertGroup.surfV T j *
          (SeifertGroup.surfU T j)⁻¹ * (SeifertGroup.surfV T j)⁻¹).prod =
        u₀ * v₀ * u₀⁻¹ * v₀⁻¹ := by
      change (List.ofFn fun j : Fin 1 =>
        SeifertGroup.surfU T j * SeifertGroup.surfV T j *
          (SeifertGroup.surfU T j)⁻¹ * (SeifertGroup.surfV T j)⁻¹).prod = u₀ * v₀ * u₀⁻¹ * v₀⁻¹
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rfl
    rw [h1, h2, h3, one_mul, mul_one] at hrel
    exact hrel
  have hvu : v₀ * u₀ = u₀ * v₀ * h₀ ^ (-b₀) := by
    have h1 : u₀ * v₀ = h₀ ^ b₀ * (v₀ * u₀) := by
      calc u₀ * v₀ = (u₀ * v₀ * u₀⁻¹ * v₀⁻¹) * (v₀ * u₀) := by group
        _ = h₀ ^ b₀ * (v₀ * u₀) := by rw [hcomm_rel]
    have hcomm_u : Commute u₀ h₀ := hu_h
    have hcomm_v : Commute v₀ h₀ := hv_h
    calc v₀ * u₀ = h₀ ^ (-b₀) * (h₀ ^ b₀ * (v₀ * u₀)) := by
          rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      _ = h₀ ^ (-b₀) * (u₀ * v₀) := by rw [← h1]
      _ = u₀ * v₀ * h₀ ^ (-b₀) := by
          rw [← mul_assoc, ← (hcomm_u.zpow_right (-b₀)).eq, mul_assoc,
            ← (hcomm_v.zpow_right (-b₀)).eq, ← mul_assoc]
  have hpow_h_u : ∀ a c : ℤ, h₀ ^ c * u₀ ^ a = u₀ ^ a * h₀ ^ c := fun a c =>
    ((Commute.zpow_right (Commute.zpow_left hu_h a) c)).symm
  have hpow_h_v : ∀ a c : ℤ, h₀ ^ c * v₀ ^ a = v₀ ^ a * h₀ ^ c := fun a c =>
    ((Commute.zpow_right (Commute.zpow_left hv_h a) c)).symm
  have hvn_u : ∀ n : ℤ, v₀ ^ n * u₀ = u₀ * v₀ ^ n * h₀ ^ (-(n * b₀)) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc v₀ ^ ((n : ℤ) + 1) * u₀ = v₀ ^ (n : ℤ) * (v₀ * u₀) := by rw [zpow_add_one, mul_assoc]
        _ = v₀ ^ (n : ℤ) * (u₀ * v₀ * h₀ ^ (-b₀)) := by rw [hvu]
        _ = (v₀ ^ (n : ℤ) * u₀) * v₀ * h₀ ^ (-b₀) := by group
        _ = (u₀ * v₀ ^ (n : ℤ) * h₀ ^ (-((n : ℤ) * b₀))) * v₀ * h₀ ^ (-b₀) := by rw [ih]
        _ = u₀ * v₀ ^ (n : ℤ) * (h₀ ^ (-((n : ℤ) * b₀)) * v₀) * h₀ ^ (-b₀) := by group
        _ = u₀ * v₀ ^ (n : ℤ) * (v₀ * h₀ ^ (-((n : ℤ) * b₀))) * h₀ ^ (-b₀) := by
            rw [← (Commute.zpow_right hv_h _).eq]
        _ = u₀ * (v₀ ^ (n : ℤ) * v₀) * (h₀ ^ (-((n : ℤ) * b₀)) * h₀ ^ (-b₀)) := by group
        _ = u₀ * v₀ ^ ((n : ℤ) + 1) * h₀ ^ (-(((n : ℤ) + 1) * b₀)) := by
            rw [← zpow_add_one, ← zpow_add]; congr 2; ring
    | pred n ih =>
      have hv_inv_u : v₀⁻¹ * u₀ = u₀ * v₀⁻¹ * h₀ ^ b₀ := by
        calc v₀⁻¹ * u₀ = v₀⁻¹ * (u₀ * v₀ * h₀ ^ (-b₀)) * v₀⁻¹ * h₀ ^ b₀ := by
              have h1 := hpow_h_v (-1) (-b₀)
              rw [zpow_neg_one] at h1
              calc v₀⁻¹ * u₀ = v₀⁻¹ * u₀ * (v₀ * v₀⁻¹) * (h₀ ^ (-b₀) * h₀ ^ b₀) := by
                    rw [mul_inv_cancel, mul_one, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
                _ = v₀⁻¹ * (u₀ * v₀) * (v₀⁻¹ * h₀ ^ (-b₀)) * h₀ ^ b₀ := by group
                _ = v₀⁻¹ * (u₀ * v₀) * (h₀ ^ (-b₀) * v₀⁻¹) * h₀ ^ b₀ := by rw [← h1]
                _ = v₀⁻¹ * (u₀ * v₀ * h₀ ^ (-b₀)) * v₀⁻¹ * h₀ ^ b₀ := by group
          _ = v₀⁻¹ * (v₀ * u₀) * v₀⁻¹ * h₀ ^ b₀ := by rw [← hvu]
          _ = u₀ * v₀⁻¹ * h₀ ^ b₀ := by group
      calc v₀ ^ (-(n : ℤ) - 1) * u₀ = v₀ ^ (-(n : ℤ)) * (v₀⁻¹ * u₀) := by
            rw [zpow_sub_one, mul_assoc]
        _ = v₀ ^ (-(n : ℤ)) * (u₀ * v₀⁻¹ * h₀ ^ b₀) := by rw [hv_inv_u]
        _ = (v₀ ^ (-(n : ℤ)) * u₀) * v₀⁻¹ * h₀ ^ b₀ := by group
        _ = (u₀ * v₀ ^ (-(n : ℤ)) * h₀ ^ (-(-(n : ℤ) * b₀))) * v₀⁻¹ * h₀ ^ b₀ := by rw [ih]
        _ = u₀ * v₀ ^ (-(n : ℤ)) * (h₀ ^ (-(-(n : ℤ) * b₀)) * v₀⁻¹) * h₀ ^ b₀ := by group
        _ = u₀ * v₀ ^ (-(n : ℤ)) * (v₀⁻¹ * h₀ ^ (-(-(n : ℤ) * b₀))) * h₀ ^ b₀ := by
            have h1 := hpow_h_v (-1) (-(-(n : ℤ) * b₀))
            rw [zpow_neg_one] at h1; rw [h1]
        _ = u₀ * (v₀ ^ (-(n : ℤ)) * v₀⁻¹) * (h₀ ^ (-(-(n : ℤ) * b₀)) * h₀ ^ b₀) := by group
        _ = u₀ * v₀ ^ (-(n : ℤ) - 1) * h₀ ^ (-((-(n : ℤ) - 1) * b₀)) := by
            rw [← zpow_sub_one, ← zpow_add]; congr 2; ring
  have hvn_um : ∀ n m : ℤ, v₀ ^ n * u₀ ^ m = u₀ ^ m * v₀ ^ n * h₀ ^ (-(n * m * b₀)) := by
    intro n m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      calc v₀ ^ n * u₀ ^ ((m : ℤ) + 1) = (v₀ ^ n * u₀ ^ (m : ℤ)) * u₀ := by
            rw [zpow_add_one, ← mul_assoc]
        _ = u₀ ^ (m : ℤ) * v₀ ^ n * h₀ ^ (-(n * (m : ℤ) * b₀)) * u₀ := by rw [ih]
        _ = u₀ ^ (m : ℤ) * v₀ ^ n * (h₀ ^ (-(n * (m : ℤ) * b₀)) * u₀) := by group
        _ = u₀ ^ (m : ℤ) * v₀ ^ n * (u₀ * h₀ ^ (-(n * (m : ℤ) * b₀))) := by
            rw [← (Commute.zpow_right hu_h _).eq]
        _ = u₀ ^ (m : ℤ) * (v₀ ^ n * u₀) * h₀ ^ (-(n * (m : ℤ) * b₀)) := by group
        _ = u₀ ^ (m : ℤ) * (u₀ * v₀ ^ n * h₀ ^ (-(n * b₀))) * h₀ ^ (-(n * (m : ℤ) * b₀)) := by
            rw [hvn_u n]
        _ = (u₀ ^ (m : ℤ) * u₀) * v₀ ^ n * (h₀ ^ (-(n * b₀)) * h₀ ^ (-(n * (m : ℤ) * b₀))) := by
            group
        _ = u₀ ^ ((m : ℤ) + 1) * v₀ ^ n * h₀ ^ (-(n * ((m : ℤ) + 1) * b₀)) := by
            rw [← zpow_add_one, ← zpow_add]; congr 2; ring
    | pred m ih =>
      have hvn_uinv : v₀ ^ n * u₀⁻¹ = u₀⁻¹ * v₀ ^ n * h₀ ^ (n * b₀) := by
        have h1 := hpow_h_u (-1) (-(n * b₀))
        rw [zpow_neg_one] at h1
        calc v₀ ^ n * u₀⁻¹ = u₀⁻¹ * (u₀ * v₀ ^ n * h₀ ^ (-(n * b₀))) * u₀⁻¹ * h₀ ^ (n * b₀) := by
              calc v₀ ^ n * u₀⁻¹ = (u₀⁻¹ * u₀) * v₀ ^ n * u₀⁻¹ * (h₀ ^ (-(n * b₀)) * h₀ ^ (n * b₀)) := by
                    rw [inv_mul_cancel, one_mul, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
                _ = u₀⁻¹ * (u₀ * v₀ ^ n) * (u₀⁻¹ * h₀ ^ (-(n * b₀))) * h₀ ^ (n * b₀) := by group
                _ = u₀⁻¹ * (u₀ * v₀ ^ n) * (h₀ ^ (-(n * b₀)) * u₀⁻¹) * h₀ ^ (n * b₀) := by rw [← h1]
                _ = u₀⁻¹ * (u₀ * v₀ ^ n * h₀ ^ (-(n * b₀))) * u₀⁻¹ * h₀ ^ (n * b₀) := by group
          _ = u₀⁻¹ * (v₀ ^ n * u₀) * u₀⁻¹ * h₀ ^ (n * b₀) := by rw [← hvn_u n]
          _ = u₀⁻¹ * v₀ ^ n * h₀ ^ (n * b₀) := by group
      calc v₀ ^ n * u₀ ^ (-(m : ℤ) - 1) = (v₀ ^ n * u₀ ^ (-(m : ℤ))) * u₀⁻¹ := by
            rw [zpow_sub_one, ← mul_assoc]
        _ = u₀ ^ (-(m : ℤ)) * v₀ ^ n * h₀ ^ (-(n * -(m : ℤ) * b₀)) * u₀⁻¹ := by rw [ih]
        _ = u₀ ^ (-(m : ℤ)) * v₀ ^ n * (h₀ ^ (-(n * -(m : ℤ) * b₀)) * u₀⁻¹) := by group
        _ = u₀ ^ (-(m : ℤ)) * v₀ ^ n * (u₀⁻¹ * h₀ ^ (-(n * -(m : ℤ) * b₀))) := by
            have h1 := hpow_h_u (-1) (-(n * -(m : ℤ) * b₀))
            rw [zpow_neg_one] at h1; rw [h1]
        _ = u₀ ^ (-(m : ℤ)) * (v₀ ^ n * u₀⁻¹) * h₀ ^ (-(n * -(m : ℤ) * b₀)) := by group
        _ = u₀ ^ (-(m : ℤ)) * (u₀⁻¹ * v₀ ^ n * h₀ ^ (n * b₀)) * h₀ ^ (-(n * -(m : ℤ) * b₀)) := by
            rw [hvn_uinv]
        _ = (u₀ ^ (-(m : ℤ)) * u₀⁻¹) * v₀ ^ n * (h₀ ^ (n * b₀) * h₀ ^ (-(n * -(m : ℤ) * b₀))) := by
            group
        _ = u₀ ^ (-(m : ℤ) - 1) * v₀ ^ n * h₀ ^ (-(n * (-(m : ℤ) - 1) * b₀)) := by
            rw [← zpow_sub_one, ← zpow_add]; congr 2; ring
  let H : Subgroup (SeifertGroup T) :=
    { carrier := { x | ∃ m n k : ℤ, x = u₀ ^ m * v₀ ^ n * h₀ ^ k }
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨m₁, n₁, k₁, rfl⟩ ⟨m₂, n₂, k₂, rfl⟩
        refine ⟨m₁ + m₂, n₁ + n₂, k₁ + k₂ - n₁ * m₂ * b₀, ?_⟩
        calc (u₀ ^ m₁ * v₀ ^ n₁ * h₀ ^ k₁) * (u₀ ^ m₂ * v₀ ^ n₂ * h₀ ^ k₂)
            = u₀ ^ m₁ * v₀ ^ n₁ * (h₀ ^ k₁ * u₀ ^ m₂) * v₀ ^ n₂ * h₀ ^ k₂ := by group
          _ = u₀ ^ m₁ * v₀ ^ n₁ * (u₀ ^ m₂ * h₀ ^ k₁) * v₀ ^ n₂ * h₀ ^ k₂ := by rw [hpow_h_u]
          _ = u₀ ^ m₁ * (v₀ ^ n₁ * u₀ ^ m₂) * (h₀ ^ k₁ * v₀ ^ n₂) * h₀ ^ k₂ := by group
          _ = u₀ ^ m₁ * (u₀ ^ m₂ * v₀ ^ n₁ * h₀ ^ (-(n₁ * m₂ * b₀))) *
                (v₀ ^ n₂ * h₀ ^ k₁) * h₀ ^ k₂ := by rw [hvn_um, hpow_h_v]
          _ = u₀ ^ m₁ * u₀ ^ m₂ * v₀ ^ n₁ * (h₀ ^ (-(n₁ * m₂ * b₀)) * v₀ ^ n₂) *
                h₀ ^ k₁ * h₀ ^ k₂ := by group
          _ = u₀ ^ m₁ * u₀ ^ m₂ * v₀ ^ n₁ * (v₀ ^ n₂ * h₀ ^ (-(n₁ * m₂ * b₀))) *
                h₀ ^ k₁ * h₀ ^ k₂ := by rw [hpow_h_v]
          _ = (u₀ ^ m₁ * u₀ ^ m₂) * (v₀ ^ n₁ * v₀ ^ n₂) *
                (h₀ ^ (-(n₁ * m₂ * b₀)) * h₀ ^ k₁ * h₀ ^ k₂) := by group
          _ = u₀ ^ (m₁ + m₂) * v₀ ^ (n₁ + n₂) * h₀ ^ (k₁ + k₂ - n₁ * m₂ * b₀) := by
              rw [← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add]; congr 2; ring
      inv_mem' := by
        rintro _ ⟨m, n, k, rfl⟩
        refine ⟨-m, -n, -k - n * m * b₀, ?_⟩
        have hmul : (u₀ ^ (-m) * v₀ ^ (-n) * h₀ ^ (-k - n * m * b₀)) *
            (u₀ ^ m * v₀ ^ n * h₀ ^ k) = 1 := by
          calc (u₀ ^ (-m) * v₀ ^ (-n) * h₀ ^ (-k - n * m * b₀)) * (u₀ ^ m * v₀ ^ n * h₀ ^ k)
              = u₀ ^ (-m) * v₀ ^ (-n) * (h₀ ^ (-k - n * m * b₀) * u₀ ^ m) * v₀ ^ n * h₀ ^ k := by
                  group
            _ = u₀ ^ (-m) * v₀ ^ (-n) * (u₀ ^ m * h₀ ^ (-k - n * m * b₀)) * v₀ ^ n * h₀ ^ k := by
                  rw [hpow_h_u]
            _ = u₀ ^ (-m) * (v₀ ^ (-n) * u₀ ^ m) * (h₀ ^ (-k - n * m * b₀) * v₀ ^ n) * h₀ ^ k := by
                  group
            _ = u₀ ^ (-m) * (u₀ ^ m * v₀ ^ (-n) * h₀ ^ (-(-n * m * b₀))) *
                  (v₀ ^ n * h₀ ^ (-k - n * m * b₀)) * h₀ ^ k := by rw [hvn_um, hpow_h_v]
            _ = (u₀ ^ (-m) * u₀ ^ m) * v₀ ^ (-n) * (h₀ ^ (-(-n * m * b₀)) * v₀ ^ n) *
                  h₀ ^ (-k - n * m * b₀) * h₀ ^ k := by group
            _ = (u₀ ^ (-m) * u₀ ^ m) * v₀ ^ (-n) * (v₀ ^ n * h₀ ^ (-(-n * m * b₀))) *
                  h₀ ^ (-k - n * m * b₀) * h₀ ^ k := by rw [hpow_h_v]
            _ = (u₀ ^ (-m) * u₀ ^ m) * (v₀ ^ (-n) * v₀ ^ n) *
                  (h₀ ^ (-(-n * m * b₀)) * h₀ ^ (-k - n * m * b₀) * h₀ ^ k) := by group
            _ = 1 := by
                rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul,
                  ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
                  ← zpow_add, ← zpow_add]
                have hz : -(-n * m * b₀) + (-k - n * m * b₀) + k = 0 := by ring
                rw [hz, zpow_zero]
        exact inv_eq_of_mul_eq_one_left hmul }
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of { r | SeifertRel T r }, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    cases g with
    | h => exact ⟨0, 0, 1, by simp [h₀, SeifertGroup.h]⟩
    | a i => exact Fin.elim0 i
    | surfU j =>
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
      subst hj
      exact ⟨1, 0, 0, by simp [u₀, SeifertGroup.surfU]⟩
    | surfV j =>
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
      subst hj
      exact ⟨0, 1, 0, by simp [v₀, SeifertGroup.surfV]⟩
    | crosscap j => exact Fin.elim0 j
  have hw : w ∈ H := by rw [htop]; trivial
  exact hw

private lemma nil_euler_zero_of_lattice_rat_hom
    (S : SeifertSymbol) (he_ne : S.eulerNumber ≠ 0)
    (L : Subgroup (SeifertBaseGroup S)) [L.Normal] [L.FiniteIndex]
    (hLP : L ≤ (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker)
    (hh_mem₀ : seifertFibreGen S ∈ L.comap (seifertBaseProj S))
    (φ₀ : (L.comap (seifertBaseProj S)) →* Multiplicative ℚ)
    (hφ₀_h : Multiplicative.toAdd (φ₀ ⟨seifertFibreGen S, hh_mem₀⟩) = 1) : False := by
  let π := seifertBaseProj S
  let ε := orbifoldOrientationChar S.base (S.cones.map (·.p))
  let Γ₀ : Subgroup (SeifertGroup S) := L.comap π
  let Γpos : Subgroup (SeifertGroup S) := ε.ker.comap π
  have hΓ₀_le : Γ₀ ≤ Γpos := fun g hg => hLP hg
  have hh_cent_pos : ∀ g ∈ Γpos, g * seifertFibreGen S = seifertFibreGen S * g := by
    intro g hg
    have h1 := seifertFibreGen_conj S g
    have hε : ε (π g) = 1 := hg
    rw [hε, Units.val_one, zpow_one] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  -- Transfer `φ₀` from `H₀ = Γ₀.subgroupOf Γpos` (normal of finite index in `Γpos`) to `Γpos`.
  let H₀ : Subgroup Γpos := Γ₀.subgroupOf Γpos
  have hΓ₀_norm : Γ₀.Normal := inferInstance
  have hΓ₀_fi : Γ₀.FiniteIndex := inferInstance
  have hH₀_norm : H₀.Normal := hΓ₀_norm.subgroupOf Γpos
  have hH₀_fi : H₀.FiniteIndex := inferInstance
  let Q := Γpos ⧸ H₀
  have hQ_fin : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  let t : Q → Γpos := Quotient.out
  have ht_mk : ∀ q : Q, (QuotientGroup.mk (t q) : Q) = q := QuotientGroup.out_eq'
  have htrans_mem : ∀ (q : Q) (g : Γpos),
      (t q * g * (t (q * QuotientGroup.mk g))⁻¹).1 ∈ Γ₀ := by
    intro q g
    have h1 : (t q * g * (t (q * QuotientGroup.mk g))⁻¹) ∈ H₀ := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, ht_mk, ht_mk, mul_inv_cancel]
    exact h1
  let step : Q → Γpos → ℚ := fun q g =>
    Multiplicative.toAdd (φ₀ ⟨(t q * g * (t (q * QuotientGroup.mk g))⁻¹).1, htrans_mem q g⟩)
  let ψ : Γpos →* Multiplicative ℚ :=
    { toFun := fun g => Multiplicative.ofAdd (∑ q : Q, step q g)
      map_one' := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_one]
        refine Finset.sum_eq_zero fun q _ => ?_
        have h1 : (⟨(t q * 1 * (t (q * QuotientGroup.mk 1))⁻¹).1, htrans_mem q 1⟩ : Γ₀) = 1 := by
          apply Subtype.ext
          change (t q).1 * 1 * ((t (q * QuotientGroup.mk (1 : Γpos))).1)⁻¹ = 1
          rw [mul_one, QuotientGroup.mk_one, mul_one, mul_inv_cancel]
        exact (congrArg (fun z : Γ₀ => Multiplicative.toAdd (φ₀ z)) h1).trans
          (by rw [map_one, toAdd_one])
      map_mul' := fun g₁ g₂ => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_ofAdd]
        have hsplit : ∀ q : Q, step q (g₁ * g₂) =
            step q g₁ + step (q * QuotientGroup.mk g₁) g₂ := by
          intro q
          have hprod :
              (⟨(t q * (g₁ * g₂) * (t (q * QuotientGroup.mk (g₁ * g₂)))⁻¹).1,
                  htrans_mem q (g₁ * g₂)⟩ : Γ₀) =
              ⟨(t q * g₁ * (t (q * QuotientGroup.mk g₁))⁻¹).1, htrans_mem q g₁⟩ *
              ⟨(t (q * QuotientGroup.mk g₁) * g₂ *
                (t (q * QuotientGroup.mk g₁ * QuotientGroup.mk g₂))⁻¹).1,
                  htrans_mem (q * QuotientGroup.mk g₁) g₂⟩ := by
            apply Subtype.ext
            change (t q).1 * (g₁.1 * g₂.1) * ((t (q * QuotientGroup.mk (g₁ * g₂))).1)⁻¹ =
              ((t q).1 * g₁.1 * ((t (q * QuotientGroup.mk g₁)).1)⁻¹) *
              ((t (q * QuotientGroup.mk g₁)).1 * g₂.1 *
                ((t (q * QuotientGroup.mk g₁ * QuotientGroup.mk g₂)).1)⁻¹)
            rw [QuotientGroup.mk_mul, ← mul_assoc q]
            group
          exact (congrArg (fun z : Γ₀ => Multiplicative.toAdd (φ₀ z)) hprod).trans
            (by rw [map_mul, toAdd_mul])
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        exact Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk g₁)) _ _ (fun _ => rfl) }
  let hpos : Γpos := ⟨seifertFibreGen S, hΓ₀_le hh_mem₀⟩
  have hψ_h : Multiplicative.toAdd (ψ hpos) = (Fintype.card Q : ℚ) := by
    change ∑ q : Q, step q hpos = _
    have hq_one : (QuotientGroup.mk hpos : Q) = 1 :=
      (QuotientGroup.eq_one_iff hpos).mpr hh_mem₀
    have hterm : ∀ q : Q, step q hpos = 1 := by
      intro q
      have heq : (⟨(t q * hpos * (t (q * QuotientGroup.mk hpos))⁻¹).1,
          htrans_mem q hpos⟩ : Γ₀) = ⟨seifertFibreGen S, hh_mem₀⟩ := by
        apply Subtype.ext
        change (t q).1 * seifertFibreGen S *
          ((t (q * QuotientGroup.mk hpos)).1)⁻¹ = seifertFibreGen S
        rw [hq_one, mul_one, hh_cent_pos (t q).1 (t q).2, mul_inv_cancel_right]
      exact (congrArg (fun z : Γ₀ => Multiplicative.toAdd (φ₀ z)) heq).trans hφ₀_h
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_ne : (Fintype.card Q : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  -- Step 4: Build `χ_Q : Γpos →* Multiplicative ℚ` with `toAdd (χ_Q h) ≠ 0` and `χ_Q (c_j^2) = 1`.
  have hχ_exists : ∃ χQ : Γpos →* Multiplicative ℚ,
      Multiplicative.toAdd (χQ hpos) ≠ 0 ∧
      ∀ (j : Fin S.base.crosscapCount),
        ∀ hc2 : (SeifertGroup.crosscap S j) ^ 2 ∈ Γpos,
          Multiplicative.toAdd (χQ ⟨(SeifertGroup.crosscap S j) ^ 2, hc2⟩) = 0 := by
    by_cases hcc0 : 0 < S.base.crosscapCount
    · let d₀ : SeifertGroup S := SeifertGroup.crosscap S ⟨0, hcc0⟩
      have hd₀_conj : ∀ z ∈ Γpos, d₀ * z * d₀⁻¹ ∈ Γpos := by
        intro z hz
        change ε (π (d₀ * z * d₀⁻¹)) = 1
        rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, show ε (π z) = 1 from hz,
          mul_one, mul_inv_cancel]
      let conjD : Γpos →* Γpos :=
        { toFun := fun z => ⟨d₀ * z.1 * d₀⁻¹, hd₀_conj z.1 z.2⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun a b => by apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
      let χQ : Γpos →* Multiplicative ℚ :=
        { toFun := fun z => ψ z * (ψ (conjD z))⁻¹
          map_one' := by simp
          map_mul' := fun a b => by
            rw [map_mul, map_mul, map_mul, mul_inv]
            ac_rfl }
      refine ⟨χQ, ?_, fun j hc2 => ?_⟩
      · have hdh : conjD hpos = hpos⁻¹ := by
          apply Subtype.ext
          exact SeifertGroup.crosscapInv S ⟨0, hcc0⟩
        change Multiplicative.toAdd (ψ hpos * (ψ (conjD hpos))⁻¹) ≠ 0
        rw [hdh, map_inv, inv_inv, toAdd_mul, hψ_h]
        intro h2
        apply hcard_ne
        linarith
      · have hu_mem : d₀ * (SeifertGroup.crosscap S j)⁻¹ ∈ Γpos := by
          change ε (π (d₀ * (SeifertGroup.crosscap S j)⁻¹)) = 1
          rw [map_mul, map_inv, map_mul, map_inv]
          have hd : ε (π d₀) = -1 := rfl
          have hc : ε (π (SeifertGroup.crosscap S j)) = -1 := rfl
          rw [hd, hc, inv_neg, inv_one, neg_mul_neg, one_mul]
        have hconj_eq : conjD ⟨(SeifertGroup.crosscap S j) ^ 2, hc2⟩ =
            ⟨d₀ * (SeifertGroup.crosscap S j)⁻¹, hu_mem⟩ *
            ⟨(SeifertGroup.crosscap S j) ^ 2, hc2⟩ *
            (⟨d₀ * (SeifertGroup.crosscap S j)⁻¹, hu_mem⟩)⁻¹ := by
          apply Subtype.ext
          simp only [conjD, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv]
          group
        change Multiplicative.toAdd (ψ _ * (ψ (conjD _))⁻¹) = 0
        rw [hconj_eq, toAdd_mul, toAdd_inv, ψ.map_mul, ψ.map_mul, ψ.map_inv, toAdd_mul,
          toAdd_mul, toAdd_inv]
        ring
    · refine ⟨ψ, by rw [hψ_h]; exact hcard_ne, fun j _ => ?_⟩
      exfalso
      exact hcc0 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  obtain ⟨χQ, hχ_h, hχ_cc⟩ := hχ_exists
  -- Step 5: Evaluate `χQ` on `SeifertGroup.surfRel S` and `SeifertGroup.conePow S` to get
  -- `S.eulerNumber * toAdd (χQ h) = 0`, contradicting `S.eulerNumber ≠ 0`.
  let qval : Γpos → ℚ := fun z => Multiplicative.toAdd (χQ z)
  have hq_pow : ∀ (a : Γpos) (n : ℕ), qval (a ^ n) = (n : ℚ) * qval a := fun a n => by
    change Multiplicative.toAdd (χQ (a ^ n)) = (n : ℚ) * Multiplicative.toAdd (χQ a)
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
  have hq_zpow : ∀ (a : Γpos) (k : ℤ), qval (a ^ k) = (k : ℚ) * qval a := fun a k => by
    change Multiplicative.toAdd (χQ (a ^ k)) = (k : ℚ) * Multiplicative.toAdd (χQ a)
    rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
  have ha_mem : ∀ i : Fin S.cones.length, SeifertGroup.a S i ∈ Γpos := fun i => rfl
  have hu_mem : ∀ j : Fin S.base.orientGenus, SeifertGroup.surfU S j ∈ Γpos := fun j => rfl
  have hv_mem : ∀ j : Fin S.base.orientGenus, SeifertGroup.surfV S j ∈ Γpos := fun j => rfl
  have hcc_mem : ∀ j : Fin S.base.crosscapCount, (SeifertGroup.crosscap S j) ^ 2 ∈ Γpos := fun j => by
    change ε (π ((SeifertGroup.crosscap S j) ^ 2)) = 1
    rw [map_pow, map_pow]
    have hc : ε (π (SeifertGroup.crosscap S j)) = -1 := rfl
    rw [hc]; norm_num
  have ha_val : ∀ i : Fin S.cones.length,
      qval ⟨SeifertGroup.a S i, ha_mem i⟩ =
        -((S.cones.get i).q : ℚ) / ((S.cones.get i).p : ℚ) * qval hpos := by
    intro i
    have hpow : (⟨SeifertGroup.a S i, ha_mem i⟩ : Γpos) ^ (S.cones.get i).p =
        hpos ^ (-((S.cones.get i).q : ℤ)) :=
      Subtype.ext (SeifertGroup.conePow S i)
    have hq := congrArg qval hpow
    rw [hq_pow, hq_zpow] at hq
    have hp_ne : ((S.cones.get i).p : ℚ) ≠ 0 := by
      have hp := (S.cones.get i).hp
      exact_mod_cast (show (S.cones.get i).p ≠ 0 by omega)
    field_simp [hp_ne]
    push_cast at hq
    linarith
  have hprod_sub : ∀ (L : List Γpos),
      qval L.prod = (L.map (fun z => qval z)).sum := by
    intro L
    induction L with
    | nil => exact map_one χQ |> congrArg Multiplicative.toAdd
    | cons x t ih =>
      rw [List.prod_cons, List.map_cons, List.sum_cons, ← ih]
      exact congrArg Multiplicative.toAdd (map_mul χQ x t.prod)
  have hsurf_pos :
      (List.ofFn fun i => (⟨SeifertGroup.a S i, ha_mem i⟩ : Γpos)).prod *
      ((List.ofFn fun j =>
          (⟨SeifertGroup.surfU S j, hu_mem j⟩ : Γpos) * ⟨SeifertGroup.surfV S j, hv_mem j⟩ *
          (⟨SeifertGroup.surfU S j, hu_mem j⟩)⁻¹ * (⟨SeifertGroup.surfV S j, hv_mem j⟩)⁻¹).prod *
       (List.ofFn fun j => (⟨(SeifertGroup.crosscap S j) ^ 2, hcc_mem j⟩ : Γpos)).prod) =
      hpos ^ S.b := by
    apply Subtype.ext
    have hval_prod : ∀ {α : Type} (f : α → Γpos) (l : List α),
        ((l.map f).prod : Γpos).1 = (l.map (fun x => (f x).1)).prod := by
      intro α f l
      induction l with
      | nil => rfl
      | cons x t ih => simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, List.ofFn_eq_map]
    rw [hval_prod, hval_prod, hval_prod]
    simpa [List.ofFn_eq_map, Subgroup.coe_mul, Subgroup.coe_inv, hpos, seifertFibreGen,
      SeifertGroup.h] using SeifertGroup.surfRel S
  have hqsurf := congrArg qval hsurf_pos
  have hq_mul : ∀ a b : Γpos, qval (a * b) = qval a + qval b := fun a b =>
    congrArg Multiplicative.toAdd (map_mul χQ a b)
  rw [hq_mul, hq_mul, hprod_sub, hprod_sub, hprod_sub, hq_zpow] at hqsurf
  have hcomm_sum :
      ((List.ofFn fun j : Fin S.base.orientGenus =>
        (⟨SeifertGroup.surfU S j, hu_mem j⟩ : Γpos) * ⟨SeifertGroup.surfV S j, hv_mem j⟩ *
        (⟨SeifertGroup.surfU S j, hu_mem j⟩)⁻¹ * (⟨SeifertGroup.surfV S j, hv_mem j⟩)⁻¹).map
          qval).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [List.mem_ofFn] at hz
    obtain ⟨j, rfl⟩ := hz
    have hq_inv : ∀ a : Γpos, qval a⁻¹ = -qval a := fun a =>
      congrArg Multiplicative.toAdd (map_inv χQ a)
    rw [hq_mul, hq_mul, hq_mul, hq_inv, hq_inv]
    ring
  have hcc_sum :
      ((List.ofFn fun j : Fin S.base.crosscapCount =>
        (⟨(SeifertGroup.crosscap S j) ^ 2, hcc_mem j⟩ : Γpos)).map qval).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [List.mem_ofFn] at hz
    obtain ⟨j, rfl⟩ := hz
    exact hχ_cc j (hcc_mem j)
  have ha_sum :
      ((List.ofFn fun i : Fin S.cones.length =>
        (⟨SeifertGroup.a S i, ha_mem i⟩ : Γpos)).map qval).sum =
      -((S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum) * qval hpos := by
    rw [List.map_ofFn, Function.comp_def]
    simp_rw [ha_val, show ∀ a b c : ℚ, -a / b * c = (a / b) * (-c) from fun a b c => by ring]
    have h1 : (List.ofFn fun i : Fin S.cones.length =>
        ((S.cones.get i).q : ℚ) / ((S.cones.get i).p : ℚ) * (-qval hpos)) =
        (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).map (· * (-qval hpos)) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [h1, List.sum_map_mul_right, mul_neg, neg_mul, List.map_id']
  rw [hcomm_sum, hcc_sum, add_zero, add_zero, ha_sum] at hqsurf
  have he_mul : S.eulerNumber * qval hpos = 0 := by
    unfold SeifertSymbol.eulerNumber
    linarith
  exact (mul_eq_zero.mp he_mul).elim he_ne hχ_h

/-- **Pure Group-Theory Proof of the Nil Torus-Bundle Pullback:**
For any normalized Seifert symbol `S` with `S.eulerNumber ≠ 0` and infinite-order fibre `h`,
and any normal finite-index orientation-preserving subgroup `L ≤ ker ε` with `L ≃* ℤ²`,
the preimage `L.comap (seifertBaseProj S)` is isomorphic to `SeifertGroup (b₀, Σ₁; ∅)` with
`b₀ ≠ 0`. Proved directly via the central extension presentation and rational transfer,
requiring no topological covering theory input. -/
theorem nil_lattice_preimage_iso_torus_bundle
    (S : SeifertSymbol) (he_ne : S.eulerNumber ≠ 0)
    (hh_inf : ∀ k : ℤ, (seifertFibreGen S) ^ k = 1 → k = 0)
    (L : Subgroup (SeifertBaseGroup S)) [L.Normal] [L.FiniteIndex]
    (eL : L ≃* (Fin 2 → Multiplicative ℤ))
    (hLP : L ≤ (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker) :
    ∃ b₀ : ℤ, b₀ ≠ 0 ∧
      Nonempty ((L.comap (seifertBaseProj S)) ≃*
        SeifertGroup { b := b₀, base := .orientable 1, cones := [] }) := by
  let π := seifertBaseProj S
  let ε := orbifoldOrientationChar S.base (S.cones.map (·.p))
  let Γ₀ : Subgroup (SeifertGroup S) := L.comap π
  let Γpos : Subgroup (SeifertGroup S) := ε.ker.comap π
  have hΓ₀_le : Γ₀ ≤ Γpos := fun g hg => hLP hg
  have hh_mem₀ : seifertFibreGen S ∈ Γ₀ := by
    change π (seifertFibreGen S) ∈ L
    have hk : π (seifertFibreGen S) = 1 := seifertFibreGen_mem_ker S
    rw [hk]
    exact L.one_mem
  have hh_cent_pos : ∀ g ∈ Γpos, g * seifertFibreGen S = seifertFibreGen S * g := by
    intro g hg
    have h1 := seifertFibreGen_conj S g
    have hε : ε (π g) = 1 := hg
    rw [hε, Units.val_one, zpow_one] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  -- Step 1: Pick lifts `x, y ∈ Γ₀` of the two basis generators of `L ≃* ℤ²`.
  obtain ⟨x, hx⟩ := seifertBaseProj_surjective S
    (eL.symm (Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))).1
  obtain ⟨y, hy⟩ := seifertBaseProj_surjective S
    (eL.symm (Pi.mulSingle (1 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))).1
  have hx₀ : x ∈ Γ₀ := by
    change π x ∈ L; rw [hx]; exact (eL.symm _).2
  have hy₀ : y ∈ Γ₀ := by
    change π y ∈ L; rw [hy]; exact (eL.symm _).2
  have hcomm_ker : x * y * x⁻¹ * y⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy]
    change (eL.symm _).1 * (eL.symm _).1 * ((eL.symm _).1)⁻¹ * ((eL.symm _).1)⁻¹ = 1
    have hL_comm : ∀ a b : L, a * b = b * a := fun a b =>
      eL.injective (by rw [map_mul, map_mul, mul_comm])
    have hxy : (eL.symm (Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) *
        (eL.symm (Pi.mulSingle (1 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) =
        (eL.symm (Pi.mulSingle (1 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) *
        (eL.symm (Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) := hL_comm _ _
    have hxy' := congrArg Subtype.val hxy
    simp only [Subgroup.coe_mul] at hxy'
    rw [hxy']; group
  obtain ⟨b₀, hb₀_eq⟩ := seifertBaseProj_ker_eq_zpow S _ hcomm_ker
  -- Step 2: Construct the isomorphism `Φ : SeifertGroup T_b₀ ≃* Γ₀`.
  let T : SeifertSymbol := { b := b₀, base := .orientable 1, cones := [] }
  let Φ : SeifertGroup T →* Γ₀ :=
    SeifertGroup.lift
      ⟨seifertFibreGen S, hh_mem₀⟩
      (fun i => Fin.elim0 i)
      (fun _ => ⟨x, hx₀⟩)
      (fun _ => ⟨y, hy₀⟩)
      (fun j => Fin.elim0 j)
      (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
      (fun _ => Subtype.ext (hh_cent_pos x (hΓ₀_le hx₀)))
      (fun _ => Subtype.ext (hh_cent_pos y (hΓ₀_le hy₀)))
      (fun j => Fin.elim0 j)
      (by
        apply Subtype.ext
        simpa [T, BaseSurface.orientGenus, BaseSurface.crosscapCount, Subgroup.coe_mul,
          Subgroup.coe_inv, Subgroup.coe_zpow] using hb₀_eq)
  have hΦ_h : Φ (SeifertGroup.h T) = ⟨seifertFibreGen S, hh_mem₀⟩ := by
    simp [Φ, SeifertGroup.lift, SeifertGroup.h]
  have hΦ_u : Φ (SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩) = ⟨x, hx₀⟩ := by
    simp [Φ, SeifertGroup.lift, SeifertGroup.surfU]
  have hΦ_v : Φ (SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩) = ⟨y, hy₀⟩ := by
    simp [Φ, SeifertGroup.lift, SeifertGroup.surfV]
  have hπ_Φ_val : ∀ m n k : ℤ,
      eL ⟨π (Φ (SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩ ^ m *
          SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩ ^ n *
          SeifertGroup.h T ^ k)).1, (Φ _).2⟩ =
        fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then m else n) := by
    intro m n k
    have hval : (Φ (SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩ ^ m *
        SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩ ^ n *
        SeifertGroup.h T ^ k)).1 = x ^ m * y ^ n * seifertFibreGen S ^ k := by
      simp only [map_mul, map_zpow, hΦ_u, hΦ_v, hΦ_h, Subgroup.coe_mul, Subgroup.coe_zpow]
    have hL_eq : (⟨π (Φ (SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩ ^ m *
        SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩ ^ n *
        SeifertGroup.h T ^ k)).1, (Φ _).2⟩ : L) =
        (eL.symm (Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) ^ m *
        (eL.symm (Pi.mulSingle (1 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) ^ n := by
      apply Subtype.ext
      change π (Φ (SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩ ^ m *
        SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩ ^ n *
        SeifertGroup.h T ^ k)).1 = _
      rw [hval, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
        seifertFibreGen_mem_ker S, one_zpow, mul_one, hx, hy,
        Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow]
    rw [hL_eq, map_mul, map_zpow, map_zpow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro w hw
      obtain ⟨m, n, k, rfl⟩ := torus_bundle_normal_form b₀ w
      have h1 := hπ_Φ_val m n k
      have h2 : (⟨π (Φ (SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩ ^ m *
          SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩ ^ n *
          SeifertGroup.h T ^ k)).1, (Φ _).2⟩ : L) = 1 := by
        apply Subtype.ext
        change π (Φ (SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩ ^ m *
          SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩ ^ n *
          SeifertGroup.h T ^ k)).1 = 1
        rw [hw, Subgroup.coe_one, map_one]
      rw [h2, map_one] at h1
      have hm : m = 0 := by
        have h0 := congrFun h1 0
        simpa using (Multiplicative.ofAdd.injective h0.symm)
      have hn : n = 0 := by
        have h0 := congrFun h1 1
        simpa using (Multiplicative.ofAdd.injective h0.symm)
      subst hm; subst hn
      simp only [zpow_zero, one_mul] at hw ⊢
      have hk : seifertFibreGen S ^ k = 1 := by
        have hval := congrArg Subtype.val hw
        change (Φ (SeifertGroup.h T ^ k)).1 = 1 at hval
        simpa [map_zpow, hΦ_h] using hval
      rw [hh_inf k hk, zpow_zero]
    · intro g
      let v := eL ⟨π g.1, g.2⟩
      let m : ℤ := (v 0).toAdd
      let n : ℤ := (v 1).toAdd
      have hπ_eq : π (x ^ m * y ^ n) = π g.1 := by
        have h1 : (⟨π (x ^ m * y ^ n), Γ₀.mul_mem (Γ₀.zpow_mem hx₀ m) (Γ₀.zpow_mem hy₀ n)⟩ : L) =
            ⟨π g.1, g.2⟩ := by
          apply eL.injective
          have h2 : (⟨π (x ^ m * y ^ n),
              Γ₀.mul_mem (Γ₀.zpow_mem hx₀ m) (Γ₀.zpow_mem hy₀ n)⟩ : L) =
              (eL.symm (Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) ^ m *
              (eL.symm (Pi.mulSingle (1 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)))) ^ n := by
            apply Subtype.ext
            change π (x ^ m * y ^ n) = _
            rw [map_mul, map_zpow, map_zpow, hx, hy, Subgroup.coe_mul, Subgroup.coe_zpow,
              Subgroup.coe_zpow]
          rw [h2, map_mul, map_zpow, map_zpow, MulEquiv.apply_symm_apply,
            MulEquiv.apply_symm_apply]
          ext i
          fin_cases i <;> simp [m, n, v]
        exact congrArg Subtype.val h1
      have hker : (x ^ m * y ^ n)⁻¹ * g.1 ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_eq, inv_mul_cancel]
      obtain ⟨k, hk⟩ := seifertBaseProj_ker_eq_zpow S _ hker
      refine ⟨SeifertGroup.surfU T ⟨0, Nat.zero_lt_one⟩ ^ m *
        SeifertGroup.surfV T ⟨0, Nat.zero_lt_one⟩ ^ n *
        SeifertGroup.h T ^ k, Subtype.ext ?_⟩
      simp only [map_mul, map_zpow, hΦ_u, hΦ_v, hΦ_h, Subgroup.coe_mul, Subgroup.coe_zpow]
      rw [← hk, mul_inv_cancel_left]
  let eΦ : Γ₀ ≃* SeifertGroup T := (MulEquiv.ofBijective Φ hΦ_bij).symm
  refine ⟨b₀, ?_, ⟨eΦ⟩⟩
  intro hb₀_zero
  -- If `b₀ = 0`, build `φ₀ : Γ₀ →* Multiplicative ℚ` sending `h ↦ ofAdd 1`.
  let ψ₀ : SeifertGroup T →* Multiplicative ℚ :=
    SeifertGroup.lift
      (Multiplicative.ofAdd (1 : ℚ))
      (fun i => Fin.elim0 i)
      (fun _ => 1)
      (fun _ => 1)
      (fun j => Fin.elim0 j)
      (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
      (fun _ => by simp)
      (fun _ => by simp)
      (fun j => Fin.elim0 j)
      (by simp [T, BaseSurface.orientGenus, BaseSurface.crosscapCount, hb₀_zero])
  let φ₀ : Γ₀ →* Multiplicative ℚ := ψ₀.comp eΦ.toMonoidHom
  have hφ₀_h : Multiplicative.toAdd (φ₀ ⟨seifertFibreGen S, hh_mem₀⟩) = 1 := by
    have h1 : eΦ ⟨seifertFibreGen S, hh_mem₀⟩ = SeifertGroup.h T :=
      eΦ.symm.injective (by rw [MulEquiv.symm_apply_apply]; exact hΦ_h.symm)
    change Multiplicative.toAdd (ψ₀ (eΦ ⟨seifertFibreGen S, hh_mem₀⟩)) = 1
    rw [h1]
    simp [ψ₀, SeifertGroup.lift, SeifertGroup.h]
  exact nil_euler_zero_of_lattice_rat_hom S he_ne L hLP hh_mem₀ φ₀ hφ₀_h

/-! ### The two competitor theorems -/

/-- **Piece P3 (Nil Competitor Seifert Realization with Completed-Fibre Matching, Subsection 4.2, Nil):** -/
theorem nil_competitor_seifert_with_fibre_iso
    (hOrb : OrbifoldBaseFactsInput)
    (hEuc : EuclideanLatticeInput)
    (hCryst : PlaneLatticeRecognition)
    (hWilkes : WilkesSeifertGeometryInput)
    (S : SeifertSymbol) (heuc : S.isEuclideanBase) (he_ne : S.eulerNumber ≠ 0)
    (hPi_tf : ∀ (x : completion (GrpCat.of (SeifertGroup S))) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (SeifertGroup S))) :
    ∃ (S' : SeifertSymbol),
      S'.isEuclideanBase ∧
      Nonempty (G ≃* SeifertGroup S') ∧
      ∃ (Ψ : completion (GrpCat.of (SeifertGroup S')) ≅
            completion (GrpCat.of (SeifertGroup S))),
        ∀ x, x ∈ seifertCompletedFibre S' ↔ (profHom Ψ.hom) x ∈ seifertCompletedFibre S := by
  have hχ : S.orbifoldEulerChar = 0 := heuc
  have hord := cone_orders_gt_one S
  have hχB : orbChi S.base (S.cones.map (·.p)) = 0 := (orbChi_seifertSymbol S).trans hχ
  obtain ⟨hB_RF, -, ⟨U, hUfi, g_cov, hg_cov, -, hU⟩, -⟩ := hOrb S.base _ hord hχB.le
  obtain ⟨L, hLn, hLfi, eL, hLP, hfaith, hdet, -⟩ := hEuc S.base _ hord hχB
  have hh_inf := (hWilkes.2.1 S hχ.le).1
  obtain ⟨b₀, hb₀, hpull⟩ := nil_lattice_preimage_iso_torus_bundle S he_ne hh_inf L eL hLP
  have hfp := isFinitelyPresented_orbifoldGroup S.base (S.cones.map (·.p))
  have hSfg : Group.FG (SeifertGroup S) := SeifertGroup.fg S
  have hBfg : Group.FG (SeifertBaseGroup S) := Group.fg_of_surjective (seifertBaseProj_surjective S)
  obtain ⟨-, -, hiso, hcl, htf, hreal⟩ := nil_seifert_recognition_step (SeifertBaseGroup S) L ⟨eL⟩
    U g_cov hg_cov hU (SeifertGroup S) (seifertBaseProj S) (seifertBaseProj_surjective S)
    (seifertFibreGen S) (seifertFibreGen_mem_ker S) (seifertBaseProj_ker_eq_zpow S) hh_inf
    (seifertFibreGen_conj_or S) b₀ hb₀ hpull hPi_tf G hG_RF Φ
  have hiso' : IsIso (lift (GrpCat.ofHom (competitorHom S Φ).range.subtype)) := hiso
  have hAfg : Group.FG (competitorHom S Φ).range :=
    Group.fg_of_surjective (competitorHom S Φ).rangeRestrict_surjective
  obtain ⟨L', hL'n, hL'fi, eL', hfaith', hcoset⟩ := exists_faithful_lattice
    (isResiduallyFinite_of_le_completion (competitorHom S Φ).range) hB_RF
    (asIso (lift (GrpCat.ofHom (competitorHom S Φ).range.subtype))) L eL hfaith
  -- The determinant on the lattice of the competitor is the orientation character of the base.
  have hdet' : ∀ a : (competitorHom S Φ).range,
      (mulAutZPowMatrix ((eL'.symm.trans
        (flatLatticeConjAct L' eL' (QuotientGroup.mk a))).trans eL')).det =
        (baseProfOriChar S a.1 : ℤ) := by
    intro a
    obtain ⟨b, hb, hab⟩ := hcoset a
    have hb' : a.1⁻¹ * etaHom (SeifertBaseGroup S) b ∈
        Subgroup.topologicalClosure (L.map (etaHom (SeifertBaseGroup S))) := by
      have ha : profHom (asIso (lift (GrpCat.ofHom (competitorHom S Φ).range.subtype))).hom
          (etaHom _ a) = a.1 := liftHom_eta (competitorHom S Φ).range.subtype a
      rwa [ha] at hb
    rw [hab, hdet b, baseProfOriChar_eq_of_mem_closure S L hLP a.1 b hb']
  obtain ⟨base', orders', horders', hχ', eA, heA⟩ := hCryst _ L' eL' hfaith' fun a ha =>
    competitor_range_no_reflection S hG_RF Φ htf a (Units.ext ((hdet' a).symm.trans ha))
  obtain ⟨S', hS', hrest⟩ := seifert_with_fibre_iso_of_base hOrb S hG_RF Φ hcl hreal base' orders'
    horders' hχ'.le eA fun a => Units.ext ((heA a).trans (hdet' a))
  exact ⟨S', hS'.trans hχ', hrest⟩

/-- **Piece P4 (Hyperbolic Competitor Seifert Realization with Completed-Fibre Matching, Subsection 4.2, Hyperbolic base):** -/
theorem hyperbolic_competitor_seifert_with_fibre_iso
    (hPro2 : ProTwoDetectionStmt)
    (hSurf : SurfaceFiniteCoverInput)
    (hOrb : OrbifoldBaseFactsInput)
    (hGoelCoc : OrientableHypRecognitionInput)
    (hGoelNEC : NECRecognitionInput)
    (hWilkes : WilkesSeifertGeometryInput)
    (S : SeifertSymbol) (hhyp : S.isHyperbolicBase)
    (hPi_tf : ∀ (x : completion (GrpCat.of (SeifertGroup S))) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (SeifertGroup S))) :
    ∃ (S' : SeifertSymbol),
      S'.isHyperbolicBase ∧
      Nonempty (G ≃* SeifertGroup S') ∧
      ∃ (Ψ : completion (GrpCat.of (SeifertGroup S')) ≅
            completion (GrpCat.of (SeifertGroup S))),
        ∀ x, x ∈ seifertCompletedFibre S' ↔ (profHom Ψ.hom) x ∈ seifertCompletedFibre S := by
  have hχ : S.orbifoldEulerChar < 0 := hhyp
  have hord := cone_orders_gt_one S
  have hχB : orbChi S.base (S.cones.map (·.p)) < 0 := (orbChi_seifertSymbol S).trans_lt hχ
  obtain ⟨-, -, ⟨U, hUfi, g_cov, -, hg_cov, hU⟩, -⟩ := hOrb S.base _ hord hχB.le
  have hh_inf := (hWilkes.2.1 S hχ.le).1
  have hfp := isFinitelyPresented_orbifoldGroup S.base (S.cones.map (·.p))
  have hSfg : Group.FG (SeifertGroup S) := SeifertGroup.fg S
  obtain ⟨hiso, hcl, htf, hreal⟩ := hyperbolic_seifert_recognition_step hPro2 hSurf
    (SeifertBaseGroup S) U g_cov (hg_cov hχB) hU (SeifertGroup S) (seifertBaseProj S)
    (seifertBaseProj_surjective S) (seifertFibreGen S) (seifertFibreGen_mem_ker S) (seifertBaseProj_ker_eq_zpow S)
    hh_inf (seifertFibreGen_conj_or S) hPi_tf G hG_RF Φ
  have hiso' : IsIso (lift (GrpCat.ofHom (competitorHom S Φ).range.subtype)) := hiso
  have hAfg : Group.FG (competitorHom S Φ).range :=
    Group.fg_of_surjective (competitorHom S Φ).rangeRestrict_surjective
  have hA_RF : IsResiduallyFinite (competitorHom S Φ).range :=
    isResiduallyFinite_of_le_completion _
  let ΦA : completion (GrpCat.of (competitorHom S Φ).range) ≅
      completion (GrpCat.of (SeifertBaseGroup S)) :=
    asIso (lift (GrpCat.ofHom (competitorHom S Φ).range.subtype))
  -- Recognition of the base orbifold together with its orientation character.
  obtain ⟨base', orders', horders', hχ', eA, heA⟩ : ∃ (base' : BaseSurface) (orders' : List ℕ),
      (∀ p ∈ orders', 1 < p) ∧ orbChi base' orders' = S.orbifoldEulerChar ∧
      ∃ eA : (competitorHom S Φ).range ≃* OrbifoldGroup base' orders',
        ∀ a, orbifoldOrientationChar base' orders' (eA a) = baseProfOriChar S a.1 := by
    cases hbase : S.base.isOrientable with
    | true =>
      obtain ⟨eA⟩ := hGoelCoc S hhyp hbase _ hA_RF ⟨ΦA⟩
      exact ⟨S.base, S.cones.map (·.p), hord, orbChi_seifertSymbol S, eA, fun a =>
        (orbifoldOrientationChar_eq_one _ _ hbase _).trans
          (baseProfOriChar_eq_one S hbase a.1).symm⟩
    | false =>
      obtain ⟨g', hg', orders', horders', hχ', eA, heA⟩ := hGoelNEC S hhyp hbase _ hA_RF ΦA
        ((baseProfOriChar S).comp (competitorHom S Φ).range.subtype)
        (fun a => congrArg (baseProfOriChar S)
          (liftHom_eta (competitorHom S Φ).range.subtype a).symm)
        (competitor_range_no_reflection S hG_RF Φ htf)
      exact ⟨.nonorientable g' hg', orders', horders', hχ', eA, heA⟩
  obtain ⟨S', hS', hrest⟩ := seifert_with_fibre_iso_of_base hOrb S hG_RF Φ hcl hreal base' orders'
    horders' (hχ'.trans_lt hχ).le eA heA
  exact ⟨S', (hS'.trans hχ').trans_lt hχ, hrest⟩

end BridsonSeifertProfinite.Proofs
