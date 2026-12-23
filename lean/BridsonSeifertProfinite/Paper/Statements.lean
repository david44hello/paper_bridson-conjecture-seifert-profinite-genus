-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
import BridsonSeifertProfinite.Proofs.Section2Main
import BridsonSeifertProfinite.Proofs.Section3Main
import BridsonSeifertProfinite.Proofs.Lemma42Main
import BridsonSeifertProfinite.Proofs.Section4Main
import BridsonSeifertProfinite.Proofs.Section5
import BridsonSeifertProfinite.Proofs.Witnesses

@[expose] public section

namespace BridsonSeifertProfinite

/-! **Note on the older declarations:** The declarations in this file that take structures from
`Defs/PaperInterfaces.lean` are kept for compatibility with earlier releases. Their structures
assume outside results and also steps of the paper itself, so they do not prove its theorems.
They are not in `CLAIM_MAP.tsv` or `comparator/`. The main theorems are in
`BridsonSeifertProfinite/Paper/MainTheorems.lean`. -/

open scoped BigOperators
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Section 2: Recovering Discrete Quotients -/

theorem lem_pro_two_detection (M : ProTwoModel) : M.ProTwoInj :=
  Proofs.lem_pro_two_detection M

theorem lem_compare_towers (TC : TowerComparisonModel) :
    (∀ T : TC.Tower, ∃ L : ℝ,
      Tendsto (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : TC.Tower, TC.towerIntersection T₁ = TC.towerIntersection T₂ →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (TC.towerB1Q T₁ i : ℝ) / (TC.towerIndex T₁ i : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (TC.towerB1Q T₂ i : ℝ) / (TC.towerIndex T₂ i : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) :=
  Proofs.lem_compare_towers TC

theorem thm_kernel_density {G : Type} [Group G] [Group.FG G] {P : ProfiniteGrp.{0}}
    (K : KernelDensitySystem G P) :
    (profHom K.naturalMap).ker = ⊥ ∧
    CategoryTheory.IsIso K.naturalMap ∧
    closure (etaFn (GrpCat.of G) '' (K.discreteHom.ker : Set G)) =
      ((profHom K.f).ker : Set _) :=
  Proofs.thm_kernel_density K

theorem cor_fuchsian_recovery {G Gamma : Type} [Group G] [Group.FG G] [Group Gamma]
    (F : FuchsianRecoverySystem G Gamma) :
    ∃ (u : G →* Gamma)
      (α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma)),
      Function.Surjective u ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom = F.kd.f ∧
      closure (etaFn (GrpCat.of G) '' (u.ker : Set G)) =
        ((profHom F.kd.f).ker : Set _) :=
  Proofs.cor_fuchsian_recovery F

/-! ### Section 3: Products, Bridson's Conjecture, and Subdirect Kernels -/

theorem thm_products_embedding (P : ProductProfiniteSystem) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) ∧
      (P.G_isFP2Q → Function.Surjective φ) :=
  Proofs.thm_products_embedding_of_fuchsianRecovery (@Proofs.cor_fuchsian_recovery) P

theorem thm_products_prescribed_iso (P : ProductProfiniteSystem) (hb : P.b = 0) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      P.RealizesUpToFactorAuts φ ∧
      (P.G_isFP2Q → Function.Surjective φ) :=
  Proofs.thm_products_prescribed_iso_of_fuchsianRecovery (@Proofs.cor_fuchsian_recovery) P hb

theorem thm_products_fp2_onto (P : ProductProfiniteSystem) (hfp2 : P.G_isFP2Q) :
    ∃ φ : P.G →* P.D,
      Function.Bijective φ ∧
      IsGrothendieckHom φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) :=
  Proofs.thm_products_fp2_onto_of_fuchsianRecovery (@Proofs.cor_fuchsian_recovery) P hfp2

theorem cor_bridson_fp2_rigidity (B : BridsonConjectureSystem) :
    Nonempty (B.prodFP2.G ≃* B.prodFP2.D) :=
  Proofs.cor_bridson_fp2_rigidity_of_fuchsianRecovery (@Proofs.cor_fuchsian_recovery) B

/-- Corollary 3.2(b) upper bound (`Countable B.GenusClass`), independent of any lower bound. -/
theorem cor_bridson_square_genus_countable (B : BridsonConjectureSystem) :
    Countable B.GenusClass :=
  Proofs.cor_bridson_square_genus_countable_of_fuchsianRecovery (@Proofs.cor_fuchsian_recovery) B

/-- Corollary 3.2(b) full countably infinite genus, separating `[Bridson Thm 4.3]` into `LB`. -/
theorem cor_bridson_square_genus_countable_infinite (B : BridsonConjectureSystem)
    (LB : BridsonLowerBound B) :
    Countable B.GenusClass ∧ Infinite B.GenusClass :=
  Proofs.cor_bridson_square_genus_countable_infinite_of_fuchsianRecovery
    (@Proofs.cor_fuchsian_recovery) B LB

theorem cor_bridson_square_embedding (B : BridsonConjectureSystem) :
    ∀ c : B.GenusClass,
      ∃ φ : (B.memberSys c).G →* (FreeGroup (Fin B.r) × FreeGroup (Fin B.r)),
        Function.Injective φ ∧ IsGrothendieckHom φ :=
  Proofs.cor_bridson_square_embedding_of_fuchsianRecovery (@Proofs.cor_fuchsian_recovery) B

theorem public_abstract_stallings_embedding (St : StallingsSubdirectSystem) :
    ∃ φ : St.G →* St.χ.ker,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (St.G_isFP2Q → Function.Surjective φ) :=
  Proofs.public_abstract_stallings_embedding_of_fuchsianRecovery
    (@Proofs.cor_fuchsian_recovery) St

theorem thm_stallings (St : StallingsSubdirectSystem) (hfp2 : St.G_isFP2Q) :
    Nonempty (St.G ≃* St.χ.ker) :=
  Proofs.thm_stallings_of_fuchsianRecovery (@Proofs.cor_fuchsian_recovery) St hfp2

/-- The sum `stallingsBieriSum s` maps each factor `F_2` onto `ℤ`. Theorem 3.3 needs this as a hypothesis. -/
theorem stallings_bieri_factor_surj (s : ℕ) (i : Fin s) :
    Function.Surjective (fun x : FreeGroup (Fin 2) => stallingsBieriSum s (Pi.mulSingle i x)) :=
  Proofs.stallings_bieri_factor_surj s i

/-! ### Section 4: Closed Orientable Seifert Three-Manifolds -/

theorem lem_cyclic_kernel (C : CyclicKernelSystem) :
    C.K.FG ∧ ProfiniteSubgroupInjective C.K ∧
    (Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (C.K.map (eta (GrpCat.of C.G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ)))) →
      Nonempty (C.K ≃* Multiplicative ℤ)) :=
  Proofs.lem_cyclic_kernel C

theorem thm_closed_genus_rigid (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hnot : ¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0))
    (G : Type) [Group G] [Group.FG G] (hRF : IsResiduallyFinite G)
    (hprof : HasSameFiniteQuotientSet G (SeifertGroup S)) :
    Nonempty (G ≃* SeifertGroup S) :=
  Proofs.thm_closed_genus_rigid_proof C S hnot G hRF hprof

theorem thm_closed_genus_hyperbolic_zero_euler (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hhyp : S.isHyperbolicBase) (he0 : S.eulerNumber = 0) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      HasSameFiniteQuotientSet G (SeifertGroup S) →
      ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧ Nonempty (G ≃* SeifertGroup S')) ∧
    (∀ u : ℕ, Nat.Coprime u S.lcmOrders →
      ∃ S' : SeifertSymbol,
        S.CommonUnitRelated S' ∧
        S'.base = S.base ∧
        S'.eulerNumber = 0 ∧
        S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) ∧
        Group.FG (SeifertGroup S') ∧
        IsResiduallyFinite (SeifertGroup S') ∧
        HasSameFiniteQuotientSet (SeifertGroup S') (SeifertGroup S)) ∧
    (∀ S' : SeifertSymbol, S'.eulerNumber = 0 →
      (Nonempty (SeifertGroup S' ≃* SeifertGroup S) ↔ S.DiscreteEquiv S')) :=
  Proofs.thm_closed_genus_hyperbolic_zero_euler_proof C S hhyp he0

theorem prop_nonorientable_example (C : ClosedSeifertSystem) :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    ¬ Nonempty (SeifertGroup seifertRP2_23 ≃* SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    ¬ C.FibresOverCircle seifertRP2_14 ∧
    ¬ C.FibresOverCircle seifertRP2_23 :=
  Proofs.prop_nonorientable_example_proof C

theorem cor_prescribed (C : ClosedSeifertSystem) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : SeifertSymbol,
      S.isHyperbolicBase ∧
      S.eulerNumber = 0 ∧
      C.IsRationalHomologySphere S ∧
      ∃ reps : Fin m → SeifertSymbol,
        (∀ i : Fin m, S.CommonUnitRelated (reps i) ∧
          Group.FG (SeifertGroup (reps i)) ∧
          IsResiduallyFinite (SeifertGroup (reps i)) ∧
          HasSameFiniteQuotientSet (SeifertGroup (reps i)) (SeifertGroup S)) ∧
        (∀ i j : Fin m, Nonempty (SeifertGroup (reps i) ≃* SeifertGroup (reps j)) → i = j) ∧
        (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
          HasSameFiniteQuotientSet G (SeifertGroup S) →
          ∃ i : Fin m, Nonempty (G ≃* SeifertGroup (reps i))) :=
  Proofs.cor_prescribed_proof C m hm

/-! ### Section 5: Compact Orientable Seifert Groups with Nonempty Boundary -/

theorem thm_boundary (B : BoundarySeifertSystem) :
    Nonempty (B.G ≃* B.Pi) :=
  Proofs.thm_boundary_proof B

/-! ### Standalone Unconditional Showcase Theorems (Zero Interface Hypotheses) -/

theorem prop_nonorientable_example_unconditional :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    (∀ φ : SeifertGroup seifertRP2_14 →* Multiplicative ℤ, ∀ x, φ x = 1) ∧
    (∀ φ : SeifertGroup seifertRP2_23 →* Multiplicative ℤ, ∀ x, φ x = 1) :=
  Proofs.prop_nonorientable_example_unconditional_proof

theorem group_fg_of_augmentation_ideal_fg (G : Type*) [Group G]
    (S : Finset (MonoidAlgebra ℚ G))
    (hS_aug : ∀ a ∈ S, augmentationMap G a = 0)
    (hS_gen : ∀ x : MonoidAlgebra ℚ G, augmentationMap G x = 0 →
      ∃ c : S → MonoidAlgebra ℚ G, x = ∑ a : S, c a * a.1) :
    Group.FG G :=
  Proofs.group_fg_of_augmentation_ideal_fg G S hS_aug hS_gen

theorem isGrothendieckHom_iff_profiniteCompletion_isIso {G D : Type} [Group G] [Group D]
    (φ : G →* D) :
    IsGrothendieckHom φ ↔
      CategoryTheory.IsIso (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ)) :=
  Proofs.isGrothendieckHom_iff_profiniteCompletion_isIso φ

theorem interfaces_nonvacuous :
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
  Proofs.interfaces_nonvacuous_proof

end BridsonSeifertProfinite
