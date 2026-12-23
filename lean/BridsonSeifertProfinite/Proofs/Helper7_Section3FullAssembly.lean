-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.Helper2_Theorem33Core
public import BridsonSeifertProfinite.Proofs.Helper5_ProductBridge
public import BridsonSeifertProfinite.Proofs.Section3AbelianCore
public import BridsonSeifertProfinite.Proofs.Section3Main
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Intermediate Assembly of Section 3 (Theorem 3.1(a)–(c) and Theorem 3.3)
Assembles Theorem 3.1(a),(b),(c) and Theorem 3.3 from `Helper1_Theorem21Full`, `Helper2_Theorem33Core`, `Helper5_ProductBridge`,
`Section3AbelianCore`, and `Section3Main` given `ProTwoDetectionStmt`, `SurfaceFiniteCoverInput`,
`IndividualProfiniteRigid`, and the `[BHMS, BW]` separability inputs. The top-level printed
statements (including Corollary 3.2, `IsFP2Q`, `AffineLangWeilInput`, and
`HasSameFiniteQuotientSet`) are in `Section3PrintedTheorems` and `PaperMainTheorems`. -/

/-- **Individual Fuchsian recognition input (`[GoelCoc Thm 1.1, GoelNonCoc Cor B]`):**
Stated cleanly for arbitrary finitely generated residually finite competitors `A` of `Gamma`. -/
def IndividualProfiniteRigid (Gamma : Type) [Group Gamma] : Prop :=
  ∀ (A : Type) [Group A] [Group.FG A],
    IsResiduallyFinite A →
    Nonempty (completion (GrpCat.of A) ≅ completion (GrpCat.of Gamma)) →
    Nonempty (A ≃* Gamma)

/-! ### Shared coordinate recovery step -/

private lemma map_eta_apply {G D : Type} [Group G] [Group D] (φ : G →* D) (x : G) :
    profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ)) (etaFn (GrpCat.of G) x) =
      etaFn (GrpCat.of D) (φ x) :=
  ConcreteCategory.congr_hom
    (lift_eta (G := GrpCat.of G) (P := completion (GrpCat.of D))
      (GrpCat.ofHom φ ≫ eta (GrpCat.of D))) x

private lemma map_surjective {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) :
    Function.Surjective (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f))) := by
  have hcont := continuous_profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f))
  rw [← Set.range_eq_univ, ← (isCompact_range hcont).isClosed.closure_eq]
  refine Set.eq_univ_of_univ_subset
    ((denseRange (GrpCat.of B)).closure_range.symm.subset.trans (closure_mono ?_))
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨etaFn (GrpCat.of A) a, map_eta_apply f a⟩

/-- Every subgroup of a profinite completion is residually finite. -/
private lemma isResiduallyFinite_subgroup_completion {X : Type} [Group X]
    (A : Subgroup (completion (GrpCat.of X))) : IsResiduallyFinite A := by
  intro a ha
  have hex : ∃ N : FiniteIndexNormalSubgroup (GrpCat.of X),
      a.1.val N ≠ (1 : completion (GrpCat.of X)).val N := by
    by_contra hall
    push Not at hall
    exact ha (Subtype.ext (ProfiniteGrp.limit_ext _ _ _ hall))
  obtain ⟨N, hN⟩ := hex
  have hfin : Finite (X ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  let ev : completion (GrpCat.of X) →* X ⧸ N.toSubgroup :=
    { toFun := fun y => y.val N
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨X ⧸ N.toSubgroup, inferInstance, hfin, ev.comp A.subtype, hN⟩

/-- Topological finite generation of a kernel is transported along an isomorphism of the source. -/
private lemma ker_tfg_of_iso_comp {A B C : ProfiniteGrp.{0}} (Φ : A ≅ B) (p : B ⟶ C)
    (hp : ∃ S : Finset B, (∀ x ∈ S, x ∈ (profHom p).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set B)) = (profHom p).ker) :
    ∃ S : Finset A, (∀ x ∈ S, x ∈ (profHom (Φ.hom ≫ p)).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set A)) = (profHom (Φ.hom ≫ p)).ker := by
  obtain ⟨S, -, hS⟩ := hp
  let h : A ≃ₜ B :=
    { toFun := profHom Φ.hom
      invFun := profHom Φ.inv
      left_inv := fun x => ProfiniteGrp.inv_hom_apply Φ x
      right_inv := fun x => ProfiniteGrp.hom_inv_apply Φ x
      continuous_toFun := continuous_profHom _
      continuous_invFun := continuous_profHom _ }
  have hset : ((Subgroup.closure ((S.image (profHom Φ.inv) : Finset A) : Set A) : Subgroup A) :
      Set A) = h ⁻¹' (Subgroup.closure (S : Set B) : Set B) := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, Subgroup.coe_map]
    exact h.symm.image_eq_preimage_symm _
  have htop : Subgroup.topologicalClosure
      (Subgroup.closure ((S.image (profHom Φ.inv) : Finset A) : Set A)) =
        (profHom (Φ.hom ≫ p)).ker := by
    apply SetLike.coe_injective
    rw [Subgroup.topologicalClosure_coe, hset, ← h.preimage_closure,
      ← Subgroup.topologicalClosure_coe, hS]
    rfl
  refine ⟨S.image (profHom Φ.inv), fun x hx => ?_, htop⟩
  rw [← htop]
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)

/-- Recovery of one discrete coordinate from an isomorphism `Ĝ ≅ D̂` and a surjection `D ↠ Γ`
whose completion has topologically finitely generated kernel. -/
private lemma exists_coordinate_recovery
    (hPro2 : ProTwoDetectionStmt)
    {G D Gamma : Type} [Group G] [Group.FG G] [Group D] [Group Gamma]
    (M : FuchsianBaseModel)
    (hSurf : M.IsSurface → SurfaceFiniteCoverInput)
    (H : Subgroup Gamma) [H.FiniteIndex] (hH_iso : Nonempty (H ≃* M.grp))
    (hRigid : IndividualProfiniteRigid Gamma)
    (Φ₀ : completion (GrpCat.of G) ≅ completion (GrpCat.of D))
    (p : D →* Gamma) (hp : Function.Surjective p)
    (hker : ∃ S : Finset (completion (GrpCat.of D)),
      (∀ x ∈ S, x ∈ (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom p))).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set (completion (GrpCat.of D)))) =
        (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom p))).ker) :
    ∃ (u : G →* Gamma) (α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma)),
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom =
        Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom p) := by
  have hf_surj : Function.Surjective
      (profHom (Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom p))) := fun z => by
    obtain ⟨y, rfl⟩ := map_surjective p hp z
    exact ⟨profHom Φ₀.inv y, congrArg
      (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom p)))
      (ProfiniteGrp.hom_inv_apply Φ₀ y)⟩
  obtain ⟨u, α, -, hα, -⟩ := cor_fuchsian_recovery_from_pro2 hPro2 G Gamma M hSurf H hH_iso
    (Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom p)) hf_surj
    (ker_tfg_of_iso_comp Φ₀ _ hker) (by
      intro discreteHom hiso
      have hFG : Group.FG discreteHom.range :=
        Group.fg_of_surjective discreteHom.rangeRestrict_surjective
      exact hRigid discreteHom.range (isResiduallyFinite_subgroup_completion _)
        ⟨asIso (lift (GrpCat.ofHom discreteHom.range.subtype))⟩)
  exact ⟨u, α, hα⟩

/-- **Theorem 3.1(a) & 3.1(b) Assembly (Grothendieck Embedding & Factor-Aut Realization):**
Let `X = ∀ j : Fin s, Γ j` where each `Γ j` is finitely generated, has a finite-index subgroup
isomorphic to a model `M j : FuchsianBaseModel` (nonabelian finite-rank free or genus `≥ 2`
closed orientable surface), and satisfies `IndividualProfiniteRigid (Γ j)` (`[GoelCoc, GoelNonCoc]`).
Let `D = X × (Fin b → Multiplicative ℤ)`.
For ANY finitely generated residually finite group `G` with an isomorphism of profinite
completions `Φ₀ : completion (GrpCat.of G) ≅ completion (GrpCat.of D)`:
1. There exists an injective Grothendieck homomorphism `φ : G →* D` (`Function.Injective φ ∧ IsGrothendieckHom φ`).
2. When `b = 0`, `φ` realizes `Φ₀` up to postcomposition by continuous automorphisms `α j` of the
   individual completed factors: for every `j : Fin s`, there exists
   `α : completion (Γ j) ≅ completion (Γ j)` with
   `profiniteCompletion.map (GrpCat.ofHom (eval_j ∘ fst ∘ φ)) ≫ α.hom = Φ₀.hom ≫ profiniteCompletion.map (GrpCat.ofHom (eval_j ∘ fst))`! -/
theorem thm_products_embedding_and_realization_assembled
    (hPro2 : ProTwoDetectionStmt)
    {s b : ℕ}
    (Γ : Fin s → Type) [∀ j, Group (Γ j)] [∀ j, Group.FG (Γ j)]
    (M : Fin s → FuchsianBaseModel)
    (hSurf : ∀ j, (M j).IsSurface → SurfaceFiniteCoverInput)
    (H : ∀ j : Fin s, Subgroup (Γ j)) [∀ j, (H j).FiniteIndex]
    (hH_iso : ∀ j : Fin s, Nonempty (H j ≃* (M j).grp))
    (hRigid : ∀ j : Fin s, IndividualProfiniteRigid (Γ j))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ₀ : completion (GrpCat.of G) ≅
      completion (GrpCat.of ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)))) :
    ∃ φ : G →* ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)),
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (b = 0 → ∀ j : Fin s,
        ∃ α : completion (GrpCat.of (Γ j)) ≅ completion (GrpCat.of (Γ j)),
          ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp ((MonoidHom.fst _ _).comp φ))) ≫ α.hom =
          Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp (MonoidHom.fst _ _)))) := by
  have hrec : ∀ j : Fin s, ∃ (uj : G →* Γ j)
      (αj : completion (GrpCat.of (Γ j)) ≅ completion (GrpCat.of (Γ j))),
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uj) ≫ αj.hom =
        Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp (MonoidHom.fst _ _))) := fun j =>
    exists_coordinate_recovery hPro2 (M j) (hSurf j) (H j) (hH_iso j) (hRigid j) Φ₀ _
      (fun g => ⟨(Pi.mulSingle j g, 1), Pi.mulSingle_eq_same j g⟩)
      (coord_proj_ker_tfg_of_product Γ j)
  choose uj αj hαj using hrec
  let u : G →* ∀ j : Fin s, Γ j := MonoidHom.pi uj
  obtain ⟨Φ, hΦ⟩ := exists_adjusted_product_iso Γ Φ₀ u αj hαj
  have hXfg : Group.FG (∀ j : Fin s, Γ j) := group_fg_pi_of_fg
  obtain ⟨-, eK, -, ⟨r, hr⟩, hgroth_of_ret⟩ := section3_abelian_retraction_full u Φ hΦ
  have hgroth : IsGrothendieckHom (u.prod (abRetractHom eK r)) := hgroth_of_ret r hr
  exact ⟨u.prod (abRetractHom eK r), injective_of_rf_of_isGrothendieckHom _ hG_RF hgroth, hgroth,
    fun _ j => ⟨αj j, hαj j⟩⟩

/-- **Theorem 3.1(c) Assembly (Surjectivity from Finite-Index Separability):**
Given an injective Grothendieck homomorphism `φ : G →* D`, a finite-index subgroup `D₀ ≤ D`,
and the `[BHMS Thm D, BW Thm B]` separability of `φ.range ∩ D₀` in `D₀` (every `x ∈ D₀ \ φ.range`
is separated from `φ.range ∩ D₀` by a finite quotient of `D₀`), `φ` is surjective (`Nonempty (G ≃* D)`)! -/
theorem thm_products_fp2_onto_assembled
    {G D : Type} [Group G] [Group D]
    (φ : G →* D) (hinj : Function.Injective φ) (hgroth : IsGrothendieckHom φ)
    (D₀ : Subgroup D) [D₀.FiniteIndex]
    (hD0_closed : ∀ x : D₀, (x : D) ∉ φ.range →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : D₀ →* Q),
        ∀ y : D₀, (y : D) ∈ φ.range → q y ≠ q x) :
    Function.Surjective φ ∧ Nonempty (G ≃* D) := by
  have hD₀_le : D₀ ≤ φ.range := by
    intro x hx
    by_contra hxnot
    obtain ⟨Q, hGrpQ, hFinQ, q, hsep⟩ := hD0_closed ⟨x, hx⟩ hxnot
    obtain ⟨y, hy_range, hy_eq⟩ :=
      dense_in_finiteIndex_of_isGrothendieckHom φ hgroth D₀ Q q ⟨x, hx⟩
    exact hsep y hy_range hy_eq
  have hsurj : Function.Surjective φ := by
    intro d
    obtain ⟨g, hg, h, hh, rfl⟩ := coset_meeting_of_isGrothendieckHom φ hgroth D₀ d
    exact φ.range.mul_mem hg (hD₀_le hh)
  exact ⟨hsurj, ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩⟩

/-- **Strong Abstract Stallings–Bieri Embedding Assembly (No `SurfaceFiniteCoverInput`, No `BHMS Thm D` Needed for Embedding):**
For `D = ∀ i : Fin s, FreeGroup (Fin (rank i))` (`3 ≤ s`, `∀ i, 2 ≤ rank i`), `χ : D →* ℤ^m`
surjective on every factor, and ANY finitely generated residually finite `G` with
`Φ₀ : completion G ≅ completion χ.ker`, produces an injective Grothendieck homomorphism
`φ : G →* χ.ker` (using `stallings_subdirect_bridge`, `T = D ∩ ker λ`, `stallings_coabelian_map_and_iso`,
and `ProfiniteSubgroupInjective T`), which is additionally surjective whenever `u.range` is
profinitely closed in `D` (the `[BHMS Thm D]` + `IsFP2Q G` clause). -/
theorem stallings_embedding_assembled
    (hPro2 : ProTwoDetectionStmt)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (hS_coord_ker_fg : ∀ i : Fin s,
      Group.FG ((Pi.evalMonoidHom (fun i => FreeGroup (Fin (rank i))) i).comp χ.ker.subtype).ker)
    (hS_sep : ProfiniteSubgroupInjective χ.ker)
    (hAnyKer_sep : ∀ (lam : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ)),
      (∀ i : Fin s, Function.Surjective (fun x => lam (Pi.mulSingle i x))) →
      ProfiniteSubgroupInjective lam.ker)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ₀ : completion (GrpCat.of G) ≅ completion (GrpCat.of χ.ker)) :
    ∃ φ : G →* χ.ker,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      ((∀ (u : G →* (∀ i : Fin s, FreeGroup (Fin (rank i)))),
          Function.Injective u →
          ∀ x : (∀ i : Fin s, FreeGroup (Fin (rank i))), x ∉ u.range →
            ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
              (q : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* Q),
              ∀ y ∈ u.range, q y ≠ q x) →
        Function.Surjective φ) := by
  let Γ : Fin s → Type := fun i => FreeGroup (Fin (rank i))
  let D := ∀ i : Fin s, Γ i
  have hp_surj : ∀ i : Fin s,
      Function.Surjective ((Pi.evalMonoidHom Γ i).comp χ.ker.subtype) := by
    intro i x
    have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨y, hy⟩ := hχ_factor_surj j (χ (Pi.mulSingle i x))⁻¹
    have hy' : χ (Pi.mulSingle j y) = (χ (Pi.mulSingle i x))⁻¹ := hy
    refine ⟨⟨Pi.mulSingle i x * Pi.mulSingle j y, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, hy', mul_inv_cancel]
    · change (Pi.mulSingle i x : D) i * (Pi.mulSingle j y : D) i = x
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hj.symm, mul_one]
  have hrec : ∀ i : Fin s, ∃ (ui : G →* Γ i)
      (αi : completion (GrpCat.of (Γ i)) ≅ completion (GrpCat.of (Γ i))),
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom ui) ≫ αi.hom =
        Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom ((Pi.evalMonoidHom Γ i).comp χ.ker.subtype)) := fun i => by
    obtain ⟨e⟩ := model_free_equiv (rank i) (hrank i)
    exact exists_coordinate_recovery hPro2 (.free (rank i) (hrank i)) (fun h => False.elim h) ⊤
      ⟨Subgroup.topEquiv.trans e.symm⟩ (hFreeRigid i) Φ₀ _ (hp_surj i)
      (completion_ker_tfg_of_fg_ker _ (hp_surj i) (hS_coord_ker_fg i))
  choose ui αi hαi using hrec
  let u : G →* D := MonoidHom.pi ui
  obtain ⟨lamProf, hlam_factor_surj, hu_inj_prof, hu_closure⟩ :=
    stallings_subdirect_bridge (by omega) rank χ hχ_factor_surj hS_sep G Φ₀ ui αi fun i =>
      (hαi i).trans (congrArg (fun q => Φ₀.hom ≫ q)
        (ProfiniteGrp.profiniteCompletion.map_comp (GrpCat.ofHom χ.ker.subtype)
          (GrpCat.ofHom (Pi.evalMonoidHom Γ i))))
  have hu_inj : Function.Injective u := by
    intro g₁ g₂ hg
    apply (etaFn_injective_iff_residuallyFinite (GrpCat.of G)).mpr
      ((isResiduallyFinite_iff_mathlib G).mp hG_RF)
    apply hu_inj_prof
    rw [map_eta_apply, map_eta_apply, hg]
  -- Step 2: `T = { x : D | lamProf (η x) = 1 }` contains `u.range` and is dense in `ker lamProf`.
  let T : Subgroup D := ((profHom lamProf).comp (eta (GrpCat.of D)).hom).ker
  have hu_le_T : u.range ≤ T := by
    rintro _ ⟨g, rfl⟩
    have hmem : etaFn (GrpCat.of D) (u g) ∈ ((profHom lamProf).ker : Set _) := by
      rw [← hu_closure]
      exact subset_closure ⟨u g, ⟨g, rfl⟩, rfl⟩
    exact hmem
  have hT_dense : closure (etaFn (GrpCat.of D) '' (T : Set D)) =
      ((profHom lamProf).ker : Set (completion (GrpCat.of D))) := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ (isClosed_singleton.preimage (continuous_profHom lamProf))
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    · rw [← hu_closure]
      exact closure_mono (Set.image_mono hu_le_T)
  -- Step 3: `stallings_coabelian_map_and_iso` gives `T = lam.ker` (factorwise surj) and `T ≃* χ.ker`.
  obtain ⟨-, ⟨lam, hlam_ker, hlam_surj⟩, ⟨eT⟩⟩ :=
    stallings_coabelian_map_and_iso rank χ hχ_factor_surj T lamProf
      (fun _ => Iff.rfl) hT_dense hlam_factor_surj
  -- Step 4: `T` carries its full profinite topology in `D`, so `uT : G →* T` is Grothendieck.
  have hT_sep : ProfiniteSubgroupInjective T := hlam_ker ▸ hAnyKer_sep lam hlam_surj
  have hTsub_inj : Function.Injective
      (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom T.subtype))) :=
    completion_subtype_injective_of_profiniteSubgroupInjective T hT_sep
  let uT : G →* T := u.codRestrict T (fun g => hu_le_T ⟨g, rfl⟩)
  have hmap_comp : ∀ z : completion (GrpCat.of G),
      profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom T.subtype))
        (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uT)) z) =
      profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) z :=
    congrFun ((denseRange (GrpCat.of G)).equalizer
      ((continuous_profHom _).comp (continuous_profHom _)) (continuous_profHom _)
      (funext fun g => by
        change profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom T.subtype))
          (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uT)) (etaFn (GrpCat.of G) g)) =
          profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) (etaFn (GrpCat.of G) g)
        rw [map_eta_apply, map_eta_apply, map_eta_apply]
        rfl))
  have huT_bij : Function.Bijective
      (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uT))) := by
    refine ⟨fun z₁ z₂ hz => hu_inj_prof ?_, fun w => ?_⟩
    · change profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) z₁ =
        profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) z₂
      rw [← hmap_comp z₁, ← hmap_comp z₂, hz]
    · have hw_mem : profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom T.subtype)) w ∈
          Set.range (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))) := by
        rw [range_completion_map u, hu_closure, ← hT_dense]
        have h1 : profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom T.subtype)) w ∈
            Set.range (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom T.subtype))) :=
          ⟨w, rfl⟩
        rwa [range_completion_map T.subtype, Subgroup.range_subtype] at h1
      obtain ⟨z, hz⟩ := hw_mem
      refine ⟨z, hTsub_inj ((hmap_comp z).trans hz)⟩
  have huT_iso : CategoryTheory.IsIso
      (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uT)) := by
    let eCont : ContinuousMulEquiv (completion (GrpCat.of G)) (completion (GrpCat.of T)) :=
      { MulEquiv.ofBijective _ huT_bij with
        continuous_toFun := continuous_profHom _
        continuous_invFun := (Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective _ huT_bij) (continuous_profHom _)).symm.continuous }
    let eIso := ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso eCont
    have heq : eIso.hom = ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom uT) :=
      ConcreteCategory.hom_ext _ _ fun _ => rfl
    rw [← heq]
    exact ⟨⟨eIso.inv, eIso.hom_inv_id, eIso.inv_hom_id⟩⟩
  have huT_groth : IsGrothendieckHom uT :=
    (isGrothendieckHom_iff_profiniteCompletion_isIso uT).mpr huT_iso
  let φ : G →* χ.ker := eT.toMonoidHom.comp uT
  refine ⟨φ, eT.injective.comp (fun g₁ g₂ h => hu_inj (congrArg Subtype.val h)),
    isGrothendieckHom_comp_mulEquiv huT_groth eT, fun hclosed => ?_⟩
  have hT_le_u : T ≤ u.range := by
    intro x hx
    by_contra hxnot
    obtain ⟨Q, hGQ, hFinQ, q, hq⟩ := hclosed u hu_inj x hxnot
    let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
    let qhat : completion (GrpCat.of D) ⟶ PQ := lift (P := PQ) (GrpCat.ofHom q)
    have hdisc : DiscreteTopology PQ := ⟨rfl⟩
    have hopen : IsOpen (profHom qhat ⁻¹' ({q x} : Set PQ)) :=
      (isOpen_discrete _).preimage (continuous_profHom qhat)
    have hx_cl : etaFn (GrpCat.of D) x ∈ closure (etaFn (GrpCat.of D) '' (u.range : Set D)) := by
      rw [hu_closure]; exact hx
    have hx_eq : profHom qhat (etaFn (GrpCat.of D) x) = q x :=
      ConcreteCategory.congr_hom (lift_eta (G := GrpCat.of D) (P := PQ) (GrpCat.ofHom q)) x
    have hx_in : etaFn (GrpCat.of D) x ∈ profHom qhat ⁻¹' ({q x} : Set PQ) := hx_eq
    obtain ⟨_, hy1, y, hy2, rfl⟩ := mem_closure_iff.mp hx_cl _ hopen hx_in
    have hqy : profHom qhat (etaFn (GrpCat.of D) y) = q y :=
      ConcreteCategory.congr_hom (lift_eta (G := GrpCat.of D) (P := PQ) (GrpCat.ofHom q)) y
    exact hq y hy2 (hqy.symm.trans hy1)
  have huT_surj : Function.Surjective uT := by
    intro t
    obtain ⟨g, hg⟩ := hT_le_u t.2
    exact ⟨g, Subtype.ext hg⟩
  exact eT.surjective.comp huT_surj

/-- **Theorem 3.3 Intermediate Assembly (Stallings–Bieri Subdirect Rigidity from `Φ₀` and
`[BHMS, BW]` Separability — No `SurfaceFiniteCoverInput`):** -/
theorem thm_stallings_assembled
    (hPro2 : ProTwoDetectionStmt)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (hS_coord_ker_fg : ∀ i : Fin s,
      Group.FG ((Pi.evalMonoidHom (fun i => FreeGroup (Fin (rank i))) i).comp χ.ker.subtype).ker)
    (hS_sep : ProfiniteSubgroupInjective χ.ker)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ₀ : completion (GrpCat.of G) ≅ completion (GrpCat.of χ.ker))
    (hG_closed_in_D : ∀ (u : G →* (∀ i : Fin s, FreeGroup (Fin (rank i)))),
      Function.Injective u →
      Function.Injective (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))) →
      ∀ x : (∀ i : Fin s, FreeGroup (Fin (rank i))), x ∉ u.range →
        ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
          (q : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* Q),
          ∀ y ∈ u.range, q y ≠ q x) :
    Nonempty (G ≃* χ.ker) := by
  let Γ : Fin s → Type := fun i => FreeGroup (Fin (rank i))
  -- Each coordinate projection of `χ.ker` is onto, correcting `χ` on a different coordinate.
  have hp_surj : ∀ i : Fin s,
      Function.Surjective ((Pi.evalMonoidHom Γ i).comp χ.ker.subtype) := by
    intro i x
    have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨y, hy⟩ := hχ_factor_surj j (χ (Pi.mulSingle i x))⁻¹
    have hy' : χ (Pi.mulSingle j y) = (χ (Pi.mulSingle i x))⁻¹ := hy
    refine ⟨⟨Pi.mulSingle i x * Pi.mulSingle j y, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, hy', mul_inv_cancel]
    · change (Pi.mulSingle i x : ∀ k, Γ k) i * (Pi.mulSingle j y : ∀ k, Γ k) i = x
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hj.symm, mul_one]
  have hrec : ∀ i : Fin s, ∃ (ui : G →* Γ i)
      (αi : completion (GrpCat.of (Γ i)) ≅ completion (GrpCat.of (Γ i))),
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom ui) ≫ αi.hom =
        Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom ((Pi.evalMonoidHom Γ i).comp χ.ker.subtype)) := fun i => by
    obtain ⟨e⟩ := model_free_equiv (rank i) (hrank i)
    exact exists_coordinate_recovery hPro2 (.free (rank i) (hrank i)) (fun h => False.elim h) ⊤
      ⟨Subgroup.topEquiv.trans e.symm⟩ (hFreeRigid i) Φ₀ _ (hp_surj i)
      (completion_ker_tfg_of_fg_ker _ (hp_surj i) (hS_coord_ker_fg i))
  choose ui αi hαi using hrec
  obtain ⟨lamProf, hlam_factor_surj, hu_inj_prof, hu_closure⟩ :=
    stallings_subdirect_bridge (by omega) rank χ hχ_factor_surj hS_sep G Φ₀ ui αi fun i =>
      (hαi i).trans (congrArg (fun q => Φ₀.hom ≫ q)
        (ProfiniteGrp.profiniteCompletion.map_comp (GrpCat.ofHom χ.ker.subtype)
          (GrpCat.ofHom (Pi.evalMonoidHom Γ i))))
  have hu_inj : Function.Injective (MonoidHom.pi ui) := by
    intro g₁ g₂ hg
    apply (etaFn_injective_iff_residuallyFinite (GrpCat.of G)).mpr
      ((isResiduallyFinite_iff_mathlib G).mp hG_RF)
    apply hu_inj_prof
    rw [map_eta_apply, map_eta_apply, hg]
  exact thm_stallings_from_embedding_and_closedness rank χ hχ_factor_surj G hG_RF
    (MonoidHom.pi ui) lamProf hlam_factor_surj hu_inj_prof hu_closure
    (hG_closed_in_D _ hu_inj hu_inj_prof)

end BridsonSeifertProfinite.Proofs
