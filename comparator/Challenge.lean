-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.Helper4_Theorem51Boundary
public import BridsonSeifertProfinite.Proofs.Helper6_Lemma22CommAlg
public import BridsonSeifertProfinite.Proofs.Helper7_Section3FullAssembly
public import BridsonSeifertProfinite.Proofs.Helper8_Section3FP2AndBHMS
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Helper19_Section4FlatConcrete
public import BridsonSeifertProfinite.Proofs.Helper24_Section4X1X2
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import BridsonSeifertProfinite.Proofs.PaperMainTheorems
public import BridsonSeifertProfinite.Proofs.Section3PrintedTheorems
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite

open scoped BigOperators Classical
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion
open BridsonSeifertProfinite.Proofs

/-! ### Part I: Deepened Printed Main Theorems (All 12 Numbered Claims + Abstract Subdirect Embedding — 15 Declarations) -/

theorem paper_lem_2_2_pro_two_detection
    (hLW : AffineLangWeilInput) : ProTwoDetectionStmt := by
  sorry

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
        L₁ = L₂) := by
  sorry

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
      ((profHom f).ker : Set (completion (GrpCat.of G))) := by
  sorry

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
        ((profHom f).ker : Set (completion (GrpCat.of G))) := by
  sorry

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
      (IsFP2Q G → Function.Surjective φ) := by
  sorry

theorem paper_cor_3_2a_bridson_conjecture
    (hLW : AffineLangWeilInput)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {n : ℕ} (r : Fin n → ℕ)
    (hFreeRigid : ∀ i : Fin n, 2 ≤ r i → IndividualProfiniteRigid (FreeGroup (Fin (r i))))
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (hsame : HasSameFiniteQuotientSet G (∀ i : Fin n, FreeGroup (Fin (r i)))) :
    Nonempty (G ≃* (∀ i : Fin n, FreeGroup (Fin (r i)))) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
      Nonempty (π.ker ≃* Multiplicative ℤ)) := by
  sorry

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
  sorry

theorem paper_thm_4_1a_rigid
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hOrb : OrbifoldBaseFactsInput)
    (hBCR : BCRFiniteSubgroupInput)
    (hGoelCoc : OrientableHypRecognitionInput)
    (hGoelNEC : NECRecognitionInput)
    (hEuc : EuclideanLatticeInput)
    (hCryst : PlaneCrystallographicActionInput)
    (hWilkes : WilkesSeifertGeometryInput)
    (hPlatycosms : PlatycosmsInput)
    (S : SeifertSymbol) (hnot : ¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G (SeifertGroup S)) :
    Nonempty (G ≃* SeifertGroup S) := by
  sorry

theorem paper_thm_4_1b_genus
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hOrb : OrbifoldBaseFactsInput)
    (hHypAct : HyperbolicActionInput)
    (hBCR : BCRFiniteSubgroupInput)
    (hBCR52 : BCRNoFiniteNormalInput)
    (hGoelCoc : OrientableHypRecognitionInput)
    (hGoelNEC : NECRecognitionInput)
    (hWilkes : WilkesSeifertGeometryInput)
    (S : SeifertSymbol) (hhyp : S.isHyperbolicBase) (he0 : S.eulerNumber = 0) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      (HasSameFiniteQuotientSet G (SeifertGroup S) ↔
        ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧ Nonempty (G ≃* SeifertGroup S'))) ∧
    (∀ u : ℕ, Nat.Coprime u S.lcmOrders →
      ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧
        S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) ∧
        IsResiduallyFinite (SeifertGroup S')) ∧
    (∀ S₁ S₂ : SeifertSymbol, S.CommonUnitRelated S₁ → S.CommonUnitRelated S₂ →
      (Nonempty (SeifertGroup S₁ ≃* SeifertGroup S₂) ↔ S₁.DiscreteEquiv S₂)) := by
  sorry

theorem paper_cor_4_4_prescribed
    (hLW : AffineLangWeilInput)
    (hSurf : SurfaceFiniteCoverInput)
    (hOrb : OrbifoldBaseFactsInput)
    (hHypAct : HyperbolicActionInput)
    (hBCR : BCRFiniteSubgroupInput)
    (hBCR52 : BCRNoFiniteNormalInput)
    (hGoelCoc : OrientableHypRecognitionInput)
    (hGoelNEC : NECRecognitionInput)
    (hWilkes : WilkesSeifertGeometryInput)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : SeifertSymbol,
      S.isHyperbolicBase ∧ S.eulerNumber = 0 ∧
      Finite (Abelianization (SeifertGroup S)) ∧
      ∃ reps : Fin m → SeifertSymbol,
        (∀ i, IsResiduallyFinite (SeifertGroup (reps i)) ∧
          HasSameFiniteQuotientSet (SeifertGroup (reps i)) (SeifertGroup S)) ∧
        (∀ i j, Nonempty (SeifertGroup (reps i) ≃* SeifertGroup (reps j)) → i = j) ∧
        (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
          HasSameFiniteQuotientSet G (SeifertGroup S) →
          ∃ i, Nonempty (G ≃* SeifertGroup (reps i))) := by
  sorry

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
  sorry

/-! ### Part II: Standalone Declarations Proved with No Outside Input (4 Declarations) -/

theorem stallings_bieri_factor_surj (s : ℕ) (i : Fin s) :
    Function.Surjective (fun x : FreeGroup (Fin 2) => stallingsBieriSum s (Pi.mulSingle i x)) := by
  sorry

theorem prop_nonorientable_example_unconditional :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    (∀ φ : SeifertGroup seifertRP2_14 →* Multiplicative ℤ, ∀ x, φ x = 1) ∧
    (∀ φ : SeifertGroup seifertRP2_23 →* Multiplicative ℤ, ∀ x, φ x = 1) := by
  sorry

theorem group_fg_of_augmentation_ideal_fg (G : Type*) [Group G]
    (S : Finset (MonoidAlgebra ℚ G))
    (hS_aug : ∀ a ∈ S, augmentationMap G a = 0)
    (hS_gen : ∀ x : MonoidAlgebra ℚ G, augmentationMap G x = 0 →
      ∃ c : S → MonoidAlgebra ℚ G, x = ∑ a : S, c a * a.1) :
    Group.FG G := by
  sorry

theorem isGrothendieckHom_iff_profiniteCompletion_isIso {G D : Type} [Group G] [Group D]
    (φ : G →* D) :
    IsGrothendieckHom φ ↔
      CategoryTheory.IsIso (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ)) := by
  sorry

end BridsonSeifertProfinite
