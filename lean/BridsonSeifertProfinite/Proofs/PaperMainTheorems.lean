-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.Helper4_Theorem51Boundary
public import BridsonSeifertProfinite.Proofs.Helper6_Lemma22CommAlg
public import BridsonSeifertProfinite.Proofs.Helper7_Section3FullAssembly
public import BridsonSeifertProfinite.Proofs.Helper8_Section3FP2AndBHMS
public import BridsonSeifertProfinite.Proofs.Helper9_Theorem51FullAssembly
public import BridsonSeifertProfinite.Proofs.Helper11_BridgeAndSection4Prep
public import BridsonSeifertProfinite.Proofs.Helper12_Lemma22FinalAssembly
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Helper24_Section4X1X2
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import BridsonSeifertProfinite.Proofs.Section3PrintedTheorems
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Main theorems of Sections 2, 3 and 5, Lemma 4.2 and Proposition 4.3

Combines Lemma 2.2 (`pro_two_detection_of_langWeil`) and the passage from equal finite quotients
to isomorphic completions (`completion_iso_of_sameFiniteQuotientSet`) with the proofs in the other
files. Every statement takes the printed hypotheses and named inputs. -/

/-! #### Section 2: Recovering Discrete Quotients -/

/-- **Lemma 2.2 (Pro-2 Detection):** from ONLY Affine Lang–Weil (`[LW, TaoLW Thm 9.0.3]`). -/
theorem paper_lem_2_2_pro_two_detection
    (hLW : AffineLangWeilInput) : ProTwoDetectionStmt :=
  pro_two_detection_of_langWeil hLW

/-- **Lemma 2.3 (Tower Comparison — 100% Unconditional):**
For any finitely presented group `J` and descending towers of finite-index normal subgroups
`J_seq T i`, the normalized rational first Betti numbers `b₁(J_seq T i) / [J : J_seq T i]`
converge, and any two towers with the same intersection have the same limit. -/
theorem paper_lem_2_3_compare_towers
    (J : Type) [Group J] [Group.IsFinitelyPresented J]
    {Tower : Type}
    (J_seq : Tower → ℕ → Subgroup J)
    [∀ T i, (J_seq T i).Normal]
    [∀ T i, (J_seq T i).FiniteIndex]
    (hdesc : ∀ T i, J_seq T (i + 1) ≤ J_seq T i) :
    (∀ T : Tower, ∃ L : ℝ,
      Tendsto (fun i => (rationalB1 (J_seq T i) : ℝ) / ((J_seq T i).index : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : Tower, (⨅ i, J_seq T₁ i) = (⨅ i, J_seq T₂ i) →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (rationalB1 (J_seq T₁ i) : ℝ) / ((J_seq T₁ i).index : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (rationalB1 (J_seq T₂ i) : ℝ) / ((J_seq T₂ i).index : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) :=
  lem_compare_towers_unconditional J J_seq hdesc

/-- **Theorem 2.1 (Kernel Density):** from ONLY `AffineLangWeilInput` and textbook
`SurfaceFiniteCoverInput`. -/
theorem paper_thm_2_1_kernel_density
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (G : Type) [Group G] [Group.FG G]
    (P : ProfiniteGrp.{0})
    (f : completion (GrpCat.of G) ⟶ P)
    (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker)
    (M : FuchsianBaseModel)
    (P_open : Subgroup P) (hP_open : IsOpen (P_open : Set P))
    (hP_model : Nonempty (ContinuousMulEquiv P_open (completion (GrpCat.of M.grp)))) :
    let discreteHom : G →* P := (profHom f).comp (eta (GrpCat.of G)).hom
    let naturalMap : completion (GrpCat.of discreteHom.range) ⟶ P :=
      lift (GrpCat.ofHom discreteHom.range.subtype)
    (profHom naturalMap).ker = ⊥ ∧
    CategoryTheory.IsIso naturalMap ∧
    closure (etaFn (GrpCat.of G) '' (discreteHom.ker : Set G)) =
      ((profHom f).ker : Set (completion (GrpCat.of G))) :=
  thm_kernel_density_from_pro2 (pro_two_detection_of_langWeil hLW) G P f hf_surj
    hker_tfg M (fun _ => hSurf) P_open hP_open hP_model

/-- **Corollary 2.4 (Fuchsian Quotient Recovery):** from ONLY `AffineLangWeilInput`,
`SurfaceFiniteCoverInput`, and `[GoelCoc Thm 1.1, GoelNonCoc Cor B]`. -/
theorem paper_cor_2_4_fuchsian_recovery
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (G Gamma : Type) [Group G] [Group.FG G] [Group Gamma]
    (M : FuchsianBaseModel)
    (H : Subgroup Gamma) [H.FiniteIndex] (hH_iso : Nonempty (H ≃* M.grp))
    (hRigid : IndividualProfiniteRigid Gamma)
    (f : completion (GrpCat.of G) ⟶ completion (GrpCat.of Gamma))
    (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker) :
    ∃ (u : G →* Gamma)
      (α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma)),
      Function.Surjective u ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom = f ∧
      closure (etaFn (GrpCat.of G) '' (u.ker : Set G)) =
        ((profHom f).ker : Set (completion (GrpCat.of G))) :=
  cor_fuchsian_recovery_printed (pro_two_detection_of_langWeil hLW) hSurf G Gamma M H hH_iso
    hRigid f hf_surj hker_tfg

/-! #### Section 3: Products, Bridson's Conjecture, and Subdirect Kernels -/

/-- **Theorem 3.1 (Products of Fuchsian and Free Abelian Groups — All Three Claims):**
Directly from `Φ₀ : completion G ≅ completion D` and real `IsFP2Q G`. -/
theorem paper_thm_3_1_products
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hSurfRF : SurfaceResiduallyFreeInput)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s b : ℕ}
    (Γ : Fin s → Type) [∀ j, Group (Γ j)] [∀ j, Group.FG (Γ j)]
    (M : Fin s → FuchsianBaseModel)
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
            (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp (MonoidHom.fst _ _)))) ∧
      (IsFP2Q G → Function.Surjective φ) :=
  thm_products_printed (pro_two_detection_of_langWeil hLW) hSurf hSurfRF hBHMS_D hBW_B
    Γ M H hH_iso hRigid G hG_RF Φ₀

private lemma freeGroup_fg_local (k : ℕ) : Group.FG (FreeGroup (Fin k)) := by
  refine Group.fg_iff.mpr ⟨Set.range (FreeGroup.of : Fin k → FreeGroup (Fin k)), ?_,
    Set.finite_range _⟩
  rw [eq_top_iff]
  intro w _
  clear * -
  induction w using FreeGroup.induction_on with
  | one => exact one_mem _
  | of a => exact Subgroup.subset_closure ⟨a, rfl⟩
  | inv_of a => exact inv_mem (Subgroup.subset_closure ⟨a, rfl⟩)
  | mul _ _ hx hy => exact mul_mem hx hy

/-- **Corollary 3.2(a) (Bridson's Conjecture — Directly from `HasSameFiniteQuotientSet`,
no `SurfaceFiniteCoverInput`):** -/
theorem paper_cor_3_2a_bridson_conjecture
    (hLW : AffineLangWeilInput)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {n : ℕ} (r : Fin n → ℕ)
    (hFreeRigid : ∀ i : Fin n, 2 ≤ r i → IndividualProfiniteRigid (FreeGroup (Fin (r i))))
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (hsame : HasSameFiniteQuotientSet G (∀ i : Fin n, FreeGroup (Fin (r i)))) :
    Nonempty (G ≃* (∀ i : Fin n, FreeGroup (Fin (r i)))) := by
  have : Group.FG G := isFP2Q_imp_fg hG_FP2
  have : ∀ i : Fin n, Group.FG (FreeGroup (Fin (r i))) := fun i => freeGroup_fg_local (r i)
  have : Group.FG (∀ i : Fin n, FreeGroup (Fin (r i))) := group_fg_pi_of_fg
  obtain ⟨Φ₀⟩ := completion_iso_of_sameFiniteQuotientSet G (∀ i : Fin n, FreeGroup (Fin (r i))) hsame
  exact cor_bridson_printed_fp2 (pro_two_detection_of_langWeil hLW) hBHMS_D hBW_B
    r hFreeRigid G hG_RF hG_FP2 Φ₀

/-- **Corollary 3.2(b)–(c) (`F_r × F_r` Profinite Genus — Directly from `HasSameFiniteQuotientSet`,
no `SurfaceFiniteCoverInput`):** -/
theorem paper_cor_3_2bc_square_genus
    (hLW : AffineLangWeilInput)
    (r : ℕ) (hr : 2 ≤ r)
    (hFreeRigid : IndividualProfiniteRigid (FreeGroup (Fin r)))
    (bridsonFamily : ℕ → Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)))
    (hfg : ∀ n, (bridsonFamily n).FG)
    (hgroth : ∀ n, IsGrothendieckHom (bridsonFamily n).subtype)
    (hnoniso : ∀ m n, m ≠ n → ¬ Nonempty (bridsonFamily m ≃* bridsonFamily n)) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      HasSameFiniteQuotientSet G (FreeGroup (Fin r) × FreeGroup (Fin r)) →
      ∃ φ : G →* (FreeGroup (Fin r) × FreeGroup (Fin r)),
        Function.Injective φ ∧ IsGrothendieckHom φ ∧
        ∃ H : GrothSquareSubgroup r, Nonempty (G ≃* H.1)) ∧
    Countable (GrothSquareIsoClass r) ∧
    Infinite (GrothSquareIsoClass r) ∧
    (∀ H : GrothSquareSubgroup r,
      IsResiduallyFinite H.1 ∧
      HasSameFiniteQuotientSet H.1 (FreeGroup (Fin r) × FreeGroup (Fin r))) := by
  have hmain := cor_bridson_printed_square_genus (pro_two_detection_of_langWeil hLW)
    r hr hFreeRigid bridsonFamily hfg hgroth hnoniso
  refine ⟨?_, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩
  intro G _ _ hG_RF hsame
  have : Group.FG (FreeGroup (Fin r)) := freeGroup_fg_local r
  have : Group.FG (FreeGroup (Fin r) × FreeGroup (Fin r)) := inferInstance
  exact hmain.1 G hG_RF
    (completion_iso_of_sameFiniteQuotientSet G (FreeGroup (Fin r) × FreeGroup (Fin r)) hsame)

/-- **Abstract Subdirect Embedding (Finitely Generated Competitors of Stallings–Bieri Subdirect
Products — Directly from `HasSameFiniteQuotientSet`, no `SurfaceFiniteCoverInput`, `BHMS Thm D`
needed only for surjectivity under `IsFP2Q G`):** -/
theorem paper_abstract_stallings_embedding
    (hLW : AffineLangWeilInput)
    (hBHMS_A : BHMSThmAInput)
    (hBHMS_P32 : BHMSProp32_3Input)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G χ.ker) :
    ∃ φ : G →* χ.ker,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (BHMSThmDInput → IsFP2Q G → Function.Surjective φ) := by
  have hS_fg := stallings_coord_ker_fg_of_bhms hBHMS_P32 hs rank χ hχ_factor_surj
  have hS_group_fg : Group.FG χ.ker := by
    let i0 : Fin s := ⟨0, by omega⟩
    let p0 : χ.ker →* FreeGroup (Fin (rank i0)) :=
      (Pi.evalMonoidHom (fun i => FreeGroup (Fin (rank i))) i0).comp χ.ker.subtype
    have : Group.FG p0.ker := hS_fg i0
    have : Group.FG (FreeGroup (Fin (rank i0))) := freeGroup_fg_local (rank i0)
    let i1 : Fin s := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hp0_surj : Function.Surjective p0 := by
      intro x
      obtain ⟨y, hy⟩ := hχ_factor_surj i1 (χ (Pi.mulSingle i0 x))⁻¹
      dsimp only at hy
      let z : ∀ i : Fin s, FreeGroup (Fin (rank i)) := Pi.mulSingle i0 x * Pi.mulSingle i1 y
      have hz : z ∈ χ.ker := by
        show χ z = 1
        rw [map_mul, hy, mul_inv_cancel]
      refine ⟨⟨z, hz⟩, ?_⟩
      change z i0 = x
      simp [z, Pi.mulSingle_eq_of_ne hi01]
    obtain ⟨S1, hS1_gen, hS1_fin⟩ := Group.fg_iff.mp ‹Group.FG p0.ker›
    obtain ⟨S2, hS2_gen, hS2_fin⟩ := Group.fg_iff.mp ‹Group.FG (FreeGroup (Fin (rank i0)))›
    let liftS2 : Set χ.ker := (fun y => Classical.choose (hp0_surj y)) '' S2
    refine Group.fg_iff.mpr ⟨(Subtype.val '' S1) ∪ liftS2, ?_,
      (hS1_fin.image _).union (hS2_fin.image _)⟩
    rw [eq_top_iff]
    intro x _
    have hmap : p0 x ∈ Subgroup.closure (p0 '' ((Subtype.val '' S1) ∪ liftS2)) := by
      have hsub : S2 ⊆ p0 '' ((Subtype.val '' S1) ∪ liftS2) := by
        intro y hy
        refine ⟨Classical.choose (hp0_surj y), Or.inr ⟨y, hy, rfl⟩,
          Classical.choose_spec (hp0_surj y)⟩
      have hcl : Subgroup.closure S2 ≤ Subgroup.closure (p0 '' ((Subtype.val '' S1) ∪ liftS2)) :=
        Subgroup.closure_mono hsub
      rw [hS2_gen] at hcl
      exact hcl trivial
    rw [← MonoidHom.map_closure] at hmap
    obtain ⟨w, hw_cl, hw_eq⟩ := hmap
    have hker : w⁻¹ * x ∈ p0.ker := by
      show p0 (w⁻¹ * x) = 1
      rw [map_mul, map_inv, hw_eq, inv_mul_cancel]
    have hker_mem : (⟨w⁻¹ * x, hker⟩ : p0.ker) ∈ Subgroup.closure S1 := by
      rw [hS1_gen]; trivial
    have hker_in : w⁻¹ * x ∈ Subgroup.closure ((Subtype.val '' S1) ∪ liftS2) := by
      have h1 : w⁻¹ * x ∈ (Subgroup.closure S1).map p0.ker.subtype := ⟨⟨w⁻¹ * x, hker⟩, hker_mem, rfl⟩
      rw [MonoidHom.map_closure] at h1
      exact Subgroup.closure_mono Set.subset_union_left h1
    simpa [mul_assoc] using mul_mem hw_cl hker_in
  obtain ⟨Φ₀⟩ := completion_iso_of_sameFiniteQuotientSet G χ.ker hsame
  exact stallings_embedding_printed (pro_two_detection_of_langWeil hLW)
    hBHMS_A hBHMS_P32 hBW_B hs rank hrank χ hχ_factor_surj hFreeRigid G hG_RF Φ₀

/-- **Theorem 3.3 (Stallings–Bieri Subdirect Rigidity — Directly from `HasSameFiniteQuotientSet`,
no `SurfaceFiniteCoverInput`):** -/
theorem paper_thm_3_3_stallings
    (hLW : AffineLangWeilInput)
    (hBHMS_A : BHMSThmAInput)
    (hBHMS_P32 : BHMSProp32_3Input)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (hsame : HasSameFiniteQuotientSet G χ.ker) :
    Nonempty (G ≃* χ.ker) := by
  have : Group.FG G := isFP2Q_imp_fg hG_FP2
  obtain ⟨φ, hinj, -, honto⟩ := paper_abstract_stallings_embedding hLW
    hBHMS_A hBHMS_P32 hBW_B hs rank hrank χ hχ_factor_surj hFreeRigid G hG_RF hsame
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, honto hBHMS_D hG_FP2⟩⟩

/-! #### Section 4: Lemma 4.2 & Proposition 4.3 -/

/-- **Lemma 4.2 (Cyclic Kernel — 100% Unconditional):**
Given `[Group.FG G]`, `[Group.IsFinitelyPresented B]`, a surjection `π : G →* B` with abelian
`±1`-acted kernel `π.ker`, and a finite-index subgroup `U ≤ B` that is either a finite-rank
free group or a positive-genus closed orientable surface group, `π.ker` is finitely generated,
inherits the full profinite topology of `G` (`ProfiniteSubgroupInjective`), injects on
completions, and if `closure (η '' π.ker) ≃ₜ* completion ℤ` then `π.ker ≃* ℤ`. -/
theorem paper_lem_4_2_cyclic_kernel
    {G B : Type} [Group G] [Group.FG G] [Group B] [Group.IsFinitelyPresented B]
    (π : G →* B) (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (U : Subgroup B) [U.FiniteIndex] (hU : IsFreeOrPosGenusSurface U) :
    π.ker.FG ∧
    ProfiniteSubgroupInjective π.ker ∧
    Function.Injective (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom π.ker.subtype)) ∧
    (Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (π.ker.map (eta (GrpCat.of G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ)))) →
      Nonempty (π.ker ≃* Multiplicative ℤ)) :=
  lem_cyclic_kernel_unconditional π hπ_surj hK_comm hK_sign U hU

/-- **Proposition 4.3 (Nonorientable Example with Same Finite Quotients, Nonisomorphic,
Non-Fibering):**
`(-1, ℝP²; (5, 1), (5, 4))` and `(-1, ℝP²; (5, 2), (5, 3))` have the same finite quotients,
nonisomorphic fundamental groups, finite abelianizations, and have no nontrivial homomorphism
to `ℤ` (hence neither manifold fibres over `S¹`). -/
theorem paper_prop_4_3_nonorientable_example
    (hOrb : OrbifoldBaseFactsInput)
    (hHypAct : HyperbolicActionInput)
    (hBCR52 : BCRNoFiniteNormalInput)
    (hWilkes : WilkesSeifertGeometryInput) :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    ¬ Nonempty (SeifertGroup seifertRP2_23 ≃* SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    (∀ φ : SeifertGroup seifertRP2_14 →* Multiplicative ℤ, ∀ x, φ x = 1) ∧
    (∀ φ : SeifertGroup seifertRP2_23 →* Multiplicative ℤ, ∀ x, φ x = 1) := by
  have h14_hyp : seifertRP2_14.isHyperbolicBase := by
    unfold SeifertSymbol.isHyperbolicBase SeifertSymbol.orbifoldEulerChar seifertRP2_14
      BaseSurface.eulerChar
    norm_num
  have h23_hyp : seifertRP2_23.isHyperbolicBase := by
    unfold SeifertSymbol.isHyperbolicBase SeifertSymbol.orbifoldEulerChar seifertRP2_23
      BaseSurface.eulerChar
    norm_num
  have hord : ∀ (S : SeifertSymbol), S.isHyperbolicBase →
      ∀ i : Fin S.cones.length, orderOf (seifertBaseConeGen S i) = (S.cones.get i).p := by
    intro S hS i
    have hlt : ∀ p ∈ S.cones.map (·.p), 1 < p := by
      intro p hp
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
      exact c.hp
    have h := (hOrb S.base _ hlt ((orbChi_seifertSymbol S).le.trans (le_of_lt hS))).2.1
      (i.cast (List.length_map _).symm)
    exact h.trans (by simp)
  obtain ⟨hfacts, act, hact⟩ := hHypAct
  obtain ⟨hfin14, hnonconj14⟩ := hfacts seifertRP2_14 h14_hyp
  obtain ⟨hfin23, hnonconj23⟩ := hfacts seifertRP2_23 h23_hyp
  exact prop_nonorientable_example_from_piece_D
    (hWilkes.2.1 seifertRP2_23 (le_of_lt h23_hyp)).1
    (hyperbolic_base_no_cyclic_normal hOrb hBCR52 seifertRP2_14 h14_hyp hfin14)
    (hyperbolic_base_no_cyclic_normal hOrb hBCR52 seifertRP2_23 h23_hyp hfin23)
    (hord seifertRP2_14 h14_hyp)
    (hord seifertRP2_23 h23_hyp)
    hfin14 hfin23 hnonconj14 hnonconj23
    (act seifertRP2_14 h14_hyp)
    (act seifertRP2_23 h23_hyp)
    (hact seifertRP2_14 seifertRP2_23 h14_hyp h23_hyp)

/-! #### Section 5: Unified Theorem 5.1 (All Three Cases from `[Xu §8.1]`) -/

/-- The three-case classification of fundamental groups of compact connected orientable Seifert
fibred 3-manifolds with nonempty boundary (`[Xu §8.1, Cor 8.3]`):
1. Solid torus (`ℤ`) or thickened torus (`ℤ²`),
2. Twisted interval bundle over the Klein bottle (`IsSplitInversionZByZ`),
3. Extension `1 → ⟨h⟩ ≅ ℤ → Π → B → 1` with sign action over a virtually nonabelian free
   boundary base `B = F_ℓ * C_{p_1} * ⋯ * C_{p_a}` (`p_i ≥ 2`), where `Π` is torsion-free.
   The manifold is aspherical (the paper gives the reason in Section 5), and the group of a
   finite-dimensional aspherical space is torsion-free. This is assumed. -/
def IsBoundarySeifertGroup (Pi : Type) [Group Pi] : Prop :=
  (∃ r : ℕ, (r = 1 ∨ r = 2) ∧ Nonempty (Pi ≃* (Fin r → Multiplicative ℤ))) ∨
  Nonempty (IsSplitInversionZByZ Pi) ∨
  (Group.FG Pi ∧
    ∃ (a ℓ : ℕ) (p : Fin a → ℕ) (_ : ∀ i, 2 ≤ p i)
      (U : Subgroup (BoundaryBaseGroup ℓ p)) (_ : U.FiniteIndex)
      (r : ℕ) (_ : 2 ≤ r) (_ : Nonempty (U ≃* FreeGroup (Fin r)))
      (πPi : Pi →* BoundaryBaseGroup ℓ p) (_ : Function.Surjective πPi)
      (hPi : Pi) (_ : hPi ∈ πPi.ker)
      (_ : ∀ y ∈ πPi.ker, ∃ k : ℤ, y = hPi ^ k)
      (_ : ∀ k : ℤ, hPi ^ k = 1 → k = 0)
      (_ : ∀ x : Pi, x * hPi * x⁻¹ = hPi ∨ x * hPi * x⁻¹ = hPi⁻¹),
      ∀ (x : Pi) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)

/-- Finite subgroups of the completion of a free product of a free group and finite cyclic groups
(`[GoelNonCoc, Proposition 4.2(1)]`, going back to Herfort and Ribes (1985)). -/
def FreeProductFiniteSubgroupInput : Prop :=
  ∀ {a ℓ : ℕ} (p : Fin a → ℕ), (∀ i, 2 ≤ p i) →
    ∀ C : Subgroup (completion (GrpCat.of (BoundaryBaseGroup ℓ p))), Finite C →
      ∃ u : completion (GrpCat.of (BoundaryBaseGroup ℓ p)), ∀ c ∈ C,
        ∃ b : BoundaryBaseGroup ℓ p, u * c * u⁻¹ = etaHom (BoundaryBaseGroup ℓ p) b

/-- **Theorem 5.1 (Unified — All Three Boundary Seifert Cases Directly from
`HasSameFiniteQuotientSet`, no `SurfaceFiniteCoverInput`):**
Every compact connected orientable Seifert fibred 3-manifold group with nonempty boundary is
determined by its finite quotients among finitely generated residually finite groups (from
`AffineLangWeilInput`, `[GoelNonCoc Thm A]` and `[GoelNonCoc Prop 4.2(1)]` for virtually free
boundary bases, and the facts in `IsBoundarySeifertGroup`). -/
theorem paper_thm_5_1_boundary
    (hLW : AffineLangWeilInput)
    (hB_rigid : ∀ {a ℓ : ℕ} (p : Fin a → ℕ), (∀ i, 2 ≤ p i) →
      (∃ (U : Subgroup (BoundaryBaseGroup ℓ p)) (_ : U.FiniteIndex)
        (r : ℕ), 2 ≤ r ∧ Nonempty (U ≃* FreeGroup (Fin r))) →
      IndividualProfiniteRigid (BoundaryBaseGroup ℓ p))
    (hFP_fin : FreeProductFiniteSubgroupInput)
    (Pi : Type) [Group Pi] (hPi_bnd : IsBoundarySeifertGroup Pi)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G Pi) :
    Nonempty (G ≃* Pi) := by
  rcases hPi_bnd with ⟨r, _, ⟨ePi⟩⟩ | ⟨hK⟩ |
    ⟨hFG_Pi, a, ℓ, p, hp, U, hU_fi, r, hr, hU, πPi, hπPi, hPi, hhPi_ker, hhPi_gen, hhPi_inf,
      hsignPi, hPi_tf⟩
  · have hsame' : HasSameFiniteQuotientSet G (Fin r → Multiplicative ℤ) := by
      intro Q _ _
      rw [hsame Q]
      exact ⟨fun ⟨f, hf⟩ => ⟨f.comp ePi.symm.toMonoidHom, hf.comp ePi.symm.surjective⟩,
             fun ⟨g, hg⟩ => ⟨g.comp ePi.toMonoidHom, hg.comp ePi.surjective⟩⟩
    obtain ⟨eG⟩ := iso_zpow_of_sameFiniteQuotientSet_zpow G hG_RF r hsame'
    exact ⟨eG.trans ePi.symm⟩
  · obtain ⟨hK'⟩ := hK
    exact kleinBottleGroup_profinite_rigid G Pi hG_RF hK' hsame
  · have : Group.FG Pi := hFG_Pi
    have : U.FiniteIndex := hU_fi
    obtain ⟨Φ⟩ := completion_iso_of_sameFiniteQuotientSet G Pi hsame
    have hPiHat_tf := boundary_completion_torsion_free p U r hU Pi πPi hπPi hPi hhPi_ker
      hhPi_gen hhPi_inf hsignPi hPi_tf (hFP_fin p hp)
    exact thm_boundary_hyperbolic_assembled (pro_two_detection_of_langWeil hLW)
      p hp U r hr hU (hB_rigid p hp ⟨U, hU_fi, r, hr, hU⟩)
      Pi πPi hπPi hPi hhPi_ker hhPi_gen hhPi_inf hsignPi hPiHat_tf G hG_RF Φ

end BridsonSeifertProfinite.Proofs
