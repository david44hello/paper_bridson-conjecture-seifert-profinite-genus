-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Helper3_Section4RealizeAndScale
public import BridsonSeifertProfinite.Proofs.Helper5_ProductBridge
public import BridsonSeifertProfinite.Proofs.Helper10_Section4GeometriesCore
public import BridsonSeifertProfinite.Proofs.Helper11_BridgeAndSection4Prep
public import BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import BridsonSeifertProfinite.Proofs.Helper1_TowerCore
import all BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Section 4 Nil Competitor Recognition Assembly (Subsection 4.2, Nil)

Assembles the complete Nil recognition step directly from `Helper10_Section4GeometriesCore`, `Helper11_BridgeAndSection4Prep`, `Helper13_Section4AssemblyCore`,
`Lemma42Main`, and `Helper3_Section4RealizeAndScale`:
Given a Nil Seifert extension `1 → ⟨hPi⟩ ≅ ℤ → Π → B → 1` over a Euclidean orbifold base `B`
with normal finite-index translation lattice `L ≃* ℤ²` such that the pullback `πPi⁻¹(L)` is
isomorphic to the torus circle bundle `SeifertGroup (b₀, Σ₁; ∅)` with `b₀ ≠ 0`
(`[Wilkes Props 4.1, 4.6]`), and `completion Π` is torsion-free,
for ANY finitely generated residually finite competitor `G` with `Φ : completion G ≅ completion Π`:
1. `rationalB1 G₀ = 2` (derived from `torus_circle_bundle_rationalB1_eq_two` + `abelianization_iso_of_sameFiniteQuotientSet`!),
2. `L' = A ∩ cl(L) ≃* ℤ²`, `completion A ≅ completion B`, and `closure K = H` (from `Helper10_Section4GeometriesCore`!),
3. `G` is torsion-free,
4. `A ⧸ L' ≃* B ⧸ L` acts faithfully on `L'` with the same determinant character as `B ⧸ L` on `L`
   (and `Helper3_Section4RealizeAndScale` `bieberbach_cocycle_averaging` produces the plane crystallographic action!),
5. Given the resulting plane crystallographic orbifold realization `eA : A ≃* OrbifoldGroup base' orders'`
   with exact cone orders and positive-genus surface cover (matching the orientation character),
   `K ≃* ℤ` (Lemma 4.2) and `∃ S', S'.base = base' ∧ S'.cones.map (·.p) = orders' ∧ Nonempty (G ≃* SeifertGroup S')`! -/

/-- The closure of a normal finite-index subgroup in the completion is open and meets the discrete
group in the subgroup itself. -/
private lemma closure_finiteIndex_open_comap {X : Type} [Group X] (N : Subgroup X) [N.Normal]
    [N.FiniteIndex] :
    IsOpen (Subgroup.topologicalClosure (N.map (etaHom X)) : Set (completion (GrpCat.of X))) ∧
      (Subgroup.topologicalClosure (N.map (etaHom X))).comap (etaHom X) = N := by
  obtain ⟨V, -, hVo, hV⟩ := exists_open_normal_comap_eta N
  have h1 := subHat_range_comap V hVo
  rw [hV, subHat_range] at h1
  rw [h1]
  exact ⟨hVo, hV⟩

/-- Preimages of one open subgroup of `Q̂` in two finitely generated groups with isomorphic
completions over `Q̂` have the same rational first Betti number. -/
private lemma rationalB1_comap_eq_of_completion_iso {G Pi : Type} [Group G] [Group.FG G]
    [Group Pi] [Group.FG Pi] {Q : ProfiniteGrp.{0}}
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi))
    (p : completion (GrpCat.of Pi) ⟶ Q) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    rationalB1 ((V.comap (profHom (Φ.hom ≫ p))).comap (etaHom G)) =
      rationalB1 ((V.comap (profHom p)).comap (etaHom Pi)) := by
  have hfi : ∀ {X : Type} [Group X] (q : X →* Q), (V.comap q).FiniteIndex := fun q => by
    have : Finite (Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  have hΦ := continuous_profHom Φ.hom
  have hΦ' := continuous_profHom Φ.inv
  have hdG : DenseRange ((profHom Φ.hom).comp (etaHom G)) :=
    (Function.RightInverse.surjective (profHom_hom_inv Φ)).denseRange.comp (denseRange_etaHom G) hΦ
  have hdPi : DenseRange ((profHom Φ.inv).comp (etaHom Pi)) :=
    (Function.RightInverse.surjective (profHom_inv_hom Φ)).denseRange.comp (denseRange_etaHom Pi)
      hΦ'
  have h1 : ((V.comap (profHom (Φ.hom ≫ p))).comap ((profHom Φ.inv).comp (etaHom Pi))) =
      (V.comap (profHom p)).comap (etaHom Pi) := by
    ext x
    change profHom p (profHom Φ.hom (profHom Φ.inv (etaHom Pi x))) ∈ V ↔ _
    rw [profHom_hom_inv]
    rfl
  have : ((V.comap (profHom (Φ.hom ≫ p))).comap (etaHom G)).FiniteIndex :=
    hfi ((profHom (Φ.hom ≫ p)).comp (etaHom G))
  have : ((V.comap (profHom p)).comap (etaHom Pi)).FiniteIndex :=
    hfi ((profHom p).comp (etaHom Pi))
  have : ((V.comap (profHom p)).comap ((profHom Φ.hom).comp (etaHom G))).FiniteIndex :=
    hfi ((profHom p).comp ((profHom Φ.hom).comp (etaHom G)))
  have : ((V.comap (profHom (Φ.hom ≫ p))).comap
      ((profHom Φ.inv).comp (etaHom Pi))).FiniteIndex :=
    hfi ((profHom (Φ.hom ≫ p)).comp ((profHom Φ.inv).comp (etaHom Pi)))
  apply le_antisymm
  · rw [← h1]
    exact rationalB1_trace_le _ hdPi (V.comap (profHom (Φ.hom ≫ p)))
      (hV.preimage (continuous_profHom _))
  · exact rationalB1_trace_le _ hdG (V.comap (profHom p)) (hV.preimage (continuous_profHom _))

theorem nil_seifert_recognition_step
    (B : Type) [Group B] [Group.FG B] [Group.IsFinitelyPresented B]
    (L : Subgroup B) [L.Normal] [L.FiniteIndex]
    (eL : Nonempty (L ≃* (Fin 2 → Multiplicative ℤ)))
    (U : Subgroup B) [U.FiniteIndex]
    (g_cov : ℕ) (hg_cov : 1 ≤ g_cov)
    (hU : Nonempty (U ≃* OrientableSurfaceGroup g_cov))
    (Pi : Type) [Group Pi] [Group.FG Pi]
    (πPi : Pi →* B) (hπPi : Function.Surjective πPi)
    (hPi : Pi) (hhPi_ker : hPi ∈ πPi.ker)
    (hhPi_gen : ∀ y ∈ πPi.ker, ∃ k : ℤ, y = hPi ^ k)
    (hhPi_inf : ∀ k : ℤ, hPi ^ k = 1 → k = 0)
    (hsignPi : ∀ x : Pi, x * hPi * x⁻¹ = hPi ∨ x * hPi * x⁻¹ = hPi⁻¹)
    (b₀ : ℤ) (hb₀ : b₀ ≠ 0)
    (hpullback_torus : Nonempty ((L.comap πPi) ≃*
      SeifertGroup { b := b₀, base := .orientable 1, cones := [] }))
    (hPiHat_tf : ∀ (x : completion (GrpCat.of Pi)) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) :
    let f : completion (GrpCat.of G) ⟶ completion (GrpCat.of B) :=
      Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom πPi)
    let discreteHom : G →* completion (GrpCat.of B) := (profHom f).comp (eta (GrpCat.of G)).hom
    let A : Subgroup (completion (GrpCat.of B)) := discreteHom.range
    let LHat : Subgroup (completion (GrpCat.of B)) :=
      Subgroup.topologicalClosure (L.map (eta (GrpCat.of B)).hom)
    rationalB1 ((LHat.comap (profHom f)).comap (eta (GrpCat.of G)).hom) = 2 ∧
    Nonempty (LHat.subgroupOf A ≃* (Fin 2 → Multiplicative ℤ)) ∧
    CategoryTheory.IsIso (lift (GrpCat.ofHom A.subtype)) ∧
    closure (etaFn (GrpCat.of G) '' (discreteHom.ker : Set G)) =
      ((profHom f).ker : Set (completion (GrpCat.of G))) ∧
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
    (∀ (base' : BaseSurface) (orders' : List ℕ), (∀ p ∈ orders', 1 < p) →
      (∀ i : Fin orders'.length,
        orderOf (PresentedGroup.of (.a i) : OrbifoldGroup base' orders') = orders'.get i) →
      ∀ (U' : Subgroup (OrbifoldGroup base' orders')) [U'.FiniteIndex]
        (g' : ℕ), 1 ≤ g' → Nonempty (U' ≃* OrientableSurfaceGroup g') →
      ∀ (eA : A ≃* OrbifoldGroup base' orders'),
        let π' : G →* OrbifoldGroup base' orders' := eA.toMonoidHom.comp discreteHom.rangeRestrict
        (∀ (g : G) (y : G), y ∈ discreteHom.ker →
          (∀ j : Fin orders'.length, π' g = PresentedGroup.of (.a j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.orientGenus, π' g = PresentedGroup.of (.surfU j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.orientGenus, π' g = PresentedGroup.of (.surfV j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.crosscapCount, π' g = PresentedGroup.of (.crosscap j) → g * y * g⁻¹ = y⁻¹)) →
        Nonempty (discreteHom.ker ≃* Multiplicative ℤ) ∧
        ∃ S' : SeifertSymbol,
          S'.base = base' ∧
          S'.cones.map (·.p) = orders' ∧
          ∃ e : G ≃* SeifertGroup S',
            discreteHom.ker.map e.toMonoidHom =
              Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S'))) := by
  intro f discreteHom A LHat
  obtain ⟨hLo, hLc⟩ := closure_finiteIndex_open_comap L
  -- Part 1: the Betti number of the preimage of the lattice.
  have hpre : (LHat.comap (profHom (hatMap πPi))).comap (etaHom Pi) = L.comap πPi := by
    ext x
    rw [Subgroup.mem_comap, Subgroup.mem_comap, hatMap_eta, Subgroup.mem_comap]
    exact SetLike.ext_iff.mp hLc (πPi x)
  have hpre_fi : (L.comap πPi).FiniteIndex := inferInstance
  have hpre_fg : Group.FG (L.comap πPi) := inferInstance
  have hb1 : rationalB1 ((LHat.comap (profHom f)).comap (etaHom G)) = 2 := by
    obtain ⟨e⟩ := hpullback_torus
    refine (rationalB1_comap_eq_of_completion_iso Φ (hatMap πPi) LHat hLo).trans ?_
    rw [hpre, rationalB1_congr e]
    exact torus_circle_bundle_rationalB1_eq_two b₀ hb₀
  -- Parts 2-4: the lattice, the base and the density of the kernel.
  have hf_apply : ∀ x, profHom f x = profHom (hatMap πPi) (profHom Φ.hom x) := fun _ => rfl
  have hf_surj : Function.Surjective (profHom f) := fun z => by
    obtain ⟨y, hy⟩ := hatMap_surjective πPi hπPi z
    exact ⟨profHom Φ.inv y, by rw [hf_apply, profHom_hom_inv]; exact hy⟩
  obtain ⟨hL', hiso, hcl⟩ := nil_lattice_and_base_recognition B L eL G hG_RF f hf_surj hb1
  -- Part 5: the competitor as a dense subgroup of the completion of `Pi`.
  let ψ : G →* completion (GrpCat.of Pi) := (profHom Φ.hom).comp (etaHom G)
  have hψ_inj : Function.Injective ψ :=
    (Function.LeftInverse.injective (profHom_inv_hom Φ)).comp (etaHom_injective hG_RF)
  have htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1 := fun g n hn hg =>
    hψ_inj ((hPiHat_tf (ψ g) n hn (by rw [← map_pow, hg, map_one])).trans (map_one ψ).symm)
  refine ⟨hb1, hL', hiso, hcl, htf, ?_⟩
  -- Part 6: the fibre and the Seifert presentation.
  have hclPi : closure (ψ '' (discreteHom.ker : Set G)) =
      closure (Subgroup.zpowers (etaHom Pi hPi) : Set (completion (GrpCat.of Pi))) := by
    have hΦ := continuous_profHom Φ.hom
    rw [← image_ker_eq_zpowers (etaHom Pi) πPi hhPi_ker hhPi_gen, closure_etaHom_ker πPi hπPi,
      MonoidHom.coe_comp, Set.image_comp, hΦ.isClosedMap.closure_image_eq_of_continuous hΦ]
    refine (congrArg _ hcl).trans (Set.Subset.antisymm ?_ fun y hy => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · refine ⟨profHom Φ.inv y, ?_, profHom_hom_inv Φ y⟩
      change profHom (hatMap πPi) (profHom Φ.hom (profHom Φ.inv y)) = 1
      rw [profHom_hom_inv]
      exact hy
  intro base' orders' horders' hexact U' _ g' hg' hU' eA π' hact
  have hπ'_surj : Function.Surjective π' :=
    eA.surjective.comp discreteHom.rangeRestrict_surjective
  have hker : π'.ker = discreteHom.ker :=
    (MonoidHom.ker_mulEquiv_comp discreteHom.rangeRestrict eA).trans
      discreteHom.ker_rangeRestrict
  have hclπ' : closure (ψ '' (π'.ker : Set G)) =
      closure (Subgroup.zpowers (etaHom Pi hPi) : Set (completion (GrpCat.of Pi))) := by
    rw [hker]
    exact hclPi
  have hψ_ker : ∀ x ∈ π'.ker, ψ x ∈
      closure (Subgroup.zpowers (etaHom Pi hPi) : Set (completion (GrpCat.of Pi))) :=
    fun x hx => hclπ' ▸ subset_closure ⟨x, hx, rfl⟩
  have hsign : ∀ g : G,
      (∀ x ∈ π'.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π'.ker, g * x * g⁻¹ = x⁻¹) := fun g =>
    (sign_on_closure (denseRange_etaHom Pi) hsignPi (ψ g)).imp
      (fun hg x hx => hψ_inj (by simpa only [map_mul, map_inv] using hg _ (hψ_ker x hx)))
      (fun hg x hx => hψ_inj (by simpa only [map_mul, map_inv] using hg _ (hψ_ker x hx)))
  -- The closed kernel upstairs is the completion of `ℤ`.
  have hPi_sub : Function.Injective (subHat πPi.ker) :=
    (lem_cyclic_kernel_unconditional πPi hπPi
      (fun x hx y hy => by
        obtain ⟨m, rfl⟩ := hhPi_gen x hx
        obtain ⟨n, rfl⟩ := hhPi_gen y hy
        exact zpow_mul_comm hPi m n)
      (fun g => (hsignPi g).imp
        (fun hg x hx => by obtain ⟨m, rfl⟩ := hhPi_gen x hx; rw [← conj_zpow, hg])
        (fun hg x hx => by obtain ⟨m, rfl⟩ := hhPi_gen x hx; rw [← conj_zpow, hg, inv_zpow]))
      U (Or.inr ⟨g_cov, hg_cov, hU⟩)).2.2.1
  have hfp := isFinitelyPresented_orbifoldGroup base' orders'
  obtain ⟨-, -, -, hZ⟩ := lem_cyclic_kernel_unconditional π' hπ'_surj
    (fun x hx y hy => hψ_inj (by
      rw [map_mul, map_mul]
      exact comm_on_closure _ (hψ_ker x hx) _ (hψ_ker y hy)))
    hsign U' (Or.inr ⟨g', hg', hU'⟩)
  obtain ⟨eG⟩ := hZ (closure_ker_equiv_zhat πPi hhPi_ker hhPi_gen hhPi_inf hPi_sub Φ π' hclπ')
  obtain ⟨z, hz_ker, hz_gen, hz_inf⟩ := exists_ker_generator π' eG
  have hz : z ∈ discreteHom.ker := hker ▸ hz_ker
  obtain ⟨S', hbase', hord', e, hez⟩ :=
    realize_seifert_presentation_of_torsion_free base' orders' horders' hexact G htf π' hπ'_surj
      z hz_ker hz_gen hz_inf (fun i g hg => (hact g z hz).1 i hg)
      (fun j g hg => (hact g z hz).2.1 j hg) (fun j g hg => (hact g z hz).2.2.1 j hg)
      (fun j g hg => (hact g z hz).2.2.2 j hg)
  refine ⟨⟨(MulEquiv.subgroupCongr hker).symm.trans eG⟩, S', hbase', hord', e, ?_⟩
  ext w
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := hz_gen x (hker.symm ▸ hx)
    exact ⟨k, by rw [map_zpow, hez]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨z ^ k, hker ▸ Subgroup.zpow_mem _ hz_ker k, by rw [map_zpow, hez]⟩

/-- **General Determinant Character Preservation Under Completion Intertwining (for Nonorientable
Nil Bases, Subsection 4.2, Nil):**
Given finite groups `F, F'` acting on `L ≃* ℤ^d`, `L' ≃* ℤ^d`, an isomorphism `eF : F' ≃* F`,
and a continuous isomorphism `eLHat : completion L' ≅ completion L` intertwining the actions,
the determinant character on `L'` equals the determinant character on `L` (even when `det = -1`
occurs for orientation-reversing elements!). -/
theorem det_eq_of_completion_intertwining
    (d : ℕ) (F F' : Type) [Group F] [Group F']
    (L L' : Type) [Group L] [Group L']
    (eL : L ≃* (Fin d → Multiplicative ℤ))
    (eL' : L' ≃* (Fin d → Multiplicative ℤ))
    (act : F →* MulAut L) (act' : F' →* MulAut L')
    (eF : F' ≃* F)
    (eLHat : completion (GrpCat.of L') ≅ completion (GrpCat.of L))
    (hinter : ∀ (f' : F') (x : L'),
      (profHom eLHat.hom) ((eta (GrpCat.of L')).hom (act' f' x)) =
        (profHom (ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (act (eF f')).toMonoidHom)))
          ((profHom eLHat.hom) ((eta (GrpCat.of L')).hom x))) :
    ∀ f' : F',
      (mulAutZPowMatrix ((eL'.symm.trans (act' f')).trans eL')).det =
        (mulAutZPowMatrix ((eL.symm.trans (act (eF f'))).trans eL)).det := by
  have hdetmod : ∀ (m : ℕ) (α : (Fin d → Multiplicative ℤ) ≃* (Fin d → Multiplicative ℤ)),
      ((mulAutZPowMatrix α).map (Int.cast : ℤ → ZMod m)).det =
        (((mulAutZPowMatrix α).det : ℤ) : ZMod m) := fun m α =>
    ((Int.castRingHom (ZMod m)).map_det (mulAutZPowMatrix α)).symm
  intro f'
  refine int_eq_of_forall_zmod fun m _ => ?_
  obtain ⟨P, hP, hconj⟩ := exists_mod_conjugator eL eL' act act' eF eLHat hinter m
  have h1 := congrArg Matrix.det (hconj f')
  rw [Matrix.det_mul, Matrix.det_mul, hdetmod, hdetmod, mul_comm] at h1
  exact ((Matrix.isUnit_iff_isUnit_det P).mp hP).mul_right_cancel h1

end BridsonSeifertProfinite.Proofs
