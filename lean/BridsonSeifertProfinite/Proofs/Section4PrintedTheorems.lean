-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Helper11_BridgeAndSection4Prep
public import BridsonSeifertProfinite.Proofs.Helper12_Lemma22FinalAssembly
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Helper19_Section4FlatConcrete
public import BridsonSeifertProfinite.Proofs.Helper20_Section4P2AndP5
public import BridsonSeifertProfinite.Proofs.Helper21_Section4Compare
public import BridsonSeifertProfinite.Proofs.Helper22_Section4NilAndHypCompetitors
public import BridsonSeifertProfinite.Proofs.Helper24_Section4X1X2
public import BridsonSeifertProfinite.Proofs.Helper28_SeifertTorsionFree
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import BridsonSeifertProfinite.Proofs.Section4Cyclotomic
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import BridsonSeifertProfinite.Proofs.Section4Main
public import BridsonSeifertProfinite.Proofs.Section4Presentations
public import BridsonSeifertProfinite.Proofs.Section4S2xRAndMirror

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Section 4 Printed Main Theorems: Theorem 4.1(a), Theorem 4.1(b), and Corollary 4.4

Assembles all six closed orientable Seifert 3-manifold geometries (`S³`, `S² × ℝ`, Flat, Nil,
`ℍ² × ℝ`, `SL₂(ℝ)̃`) into the printed statements of Theorem 4.1 and Corollary 4.4 directly from
`HasSameFiniteQuotientSet` and the explicit, named outside literature inputs in `Section4Inputs`. -/

/-! #### Assembly helpers -/

/-- The three maximal-finite-subgroup clauses for the orientation-preserving base subgroup. -/
private def FiniteSubgroupClauses (S : SeifertSymbol) : Prop :=
  let P : Subgroup (SeifertBaseGroup S) :=
    (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
  let j : P →* completion (GrpCat.of P) := (eta (GrpCat.of P)).hom
  (∀ C : Subgroup (completion (GrpCat.of P)), Finite C →
    ∃ u : completion (GrpCat.of P), ∀ c ∈ C, ∃ b : P, u * c * u⁻¹ = j b) ∧
  (∀ C : Subgroup P, Maximal (fun D : Subgroup P => Finite D) C →
    Maximal (fun D : Subgroup (completion (GrpCat.of P)) => Finite D) (C.map j)) ∧
  (∀ C₁ C₂ : Subgroup P,
    Maximal (fun D : Subgroup P => Finite D) C₁ →
    Maximal (fun D : Subgroup P => Finite D) C₂ →
    (∃ u : completion (GrpCat.of P),
      (C₁.map j).map (MulAut.conj u).toMonoidHom = C₂.map j) →
    ∃ b : P, C₁.map (MulAut.conj b).toMonoidHom = C₂)

private lemma one_lt_of_mem_orders (S : SeifertSymbol) :
    ∀ p ∈ S.cones.map (·.p), 1 < p := by
  intro p hp
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
  exact c.hp

private lemma isResiduallyFinite_subgroup {X : Type} [Group X] (hX : IsResiduallyFinite X)
    (H : Subgroup X) : IsResiduallyFinite H := by
  intro x hx
  obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hX x.1 fun h => hx (Subtype.ext h)
  exact ⟨Q, hQ, hfin, φ.comp H.subtype, hφ⟩

private lemma seifertBaseProj_surjective (S : SeifertSymbol) :
    Function.Surjective (seifertBaseProj S) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← PresentedGroup.closure_range_of
      { r : FreeGroup (OrbifoldGen S.base (S.cones.map (·.p)).length) |
        OrbifoldRel S.base (S.cones.map (·.p)) r }, Subgroup.closure_le]
  rintro _ ⟨y, rfl⟩
  cases y with
  | a i => exact ⟨SeifertGroup.a S (i.cast (List.length_map _)), rfl⟩
  | surfU j => exact ⟨SeifertGroup.surfU S j, rfl⟩
  | surfV j => exact ⟨SeifertGroup.surfV S j, rfl⟩
  | crosscap j => exact ⟨SeifertGroup.crosscap S j, rfl⟩

/-- For a Euclidean base, the three clauses follow from the translation lattice. -/
private lemma euclidean_finiteSubgroupClauses (hOrb : OrbifoldBaseFactsInput)
    (hEuc : EuclideanLatticeInput) (S : SeifertSymbol) (heuc : S.isEuclideanBase) :
    FiniteSubgroupClauses S := by
  have hχ : orbChi S.base (S.cones.map (·.p)) = 0 := (orbChi_seifertSymbol S).trans heuc
  have hB_RF : IsResiduallyFinite (SeifertBaseGroup S) :=
    (hOrb S.base _ (one_lt_of_mem_orders S) hχ.le).1
  obtain ⟨L, hLn, hLfi, eL, hLP, -, -, hcyc, hfixed⟩ :=
    hEuc S.base _ (one_lt_of_mem_orders S) hχ
  have hG : Group.FG (SeifertGroup S) := SeifertGroup.fg S
  have hB : Group.FG (SeifertBaseGroup S) := Group.fg_of_surjective (seifertBaseProj_surjective S)
  let P : Subgroup (SeifertBaseGroup S) :=
    (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
  have hPfi : P.FiniteIndex :=
    Subgroup.finiteIndex_ker (orbifoldOrientationChar S.base (S.cones.map (·.p)))
  have hPfg : Group.FG P := inferInstance
  have hLn' : (L.subgroupOf P).Normal := hLn.subgroupOf P
  have hLfi' : (L.subgroupOf P).FiniteIndex := inferInstance
  refine euclidean_bcr_clauses_of_lattice P (isResiduallyFinite_subgroup hB_RF P)
    (L.subgroupOf P) ⟨(Subgroup.subgroupOfEquivOfLe hLP).trans eL⟩ hcyc ?_
  intro x hx v hv hxv
  exact Subtype.ext (hfixed x (fun h => hx (Subgroup.mem_subgroupOf.mpr h)) v.1
    (Subgroup.mem_subgroupOf.mp hv) (congrArg Subtype.val hxv))

/-- `SeifertGroup S` is residually finite whenever `χ(S) ≤ 0`. -/
private lemma seifertGroup_isResiduallyFinite (hOrb : OrbifoldBaseFactsInput)
    (hWilkes : WilkesSeifertGeometryInput) (S : SeifertSymbol) (hχ : S.orbifoldEulerChar ≤ 0) :
    IsResiduallyFinite (SeifertGroup S) := by
  obtain ⟨hB_RF, -, ⟨U, hU, g, hg, -, eU⟩, -⟩ :=
    hOrb S.base _ (one_lt_of_mem_orders S) ((orbChi_seifertSymbol S).le.trans hχ)
  exact seifertGroup_isResiduallyFinite_of_base_rf S hB_RF U g hg eU (hWilkes.2.1 S hχ).1

private lemma orderOf_seifertBaseConeGen (hOrb : OrbifoldBaseFactsInput) (S : SeifertSymbol)
    (hχ : S.orbifoldEulerChar ≤ 0) (i : Fin S.cones.length) :
    orderOf (seifertBaseConeGen S i) = (S.cones.get i).p := by
  have h := (hOrb S.base _ (one_lt_of_mem_orders S)
    ((orbChi_seifertSymbol S).le.trans hχ)).2.1 (i.cast (List.length_map _).symm)
  refine Eq.trans h ?_
  simp

private lemma isHyperbolicBase_of_commonUnit {S S' : SeifertSymbol} (hhyp : S.isHyperbolicBase)
    (hcur : S.CommonUnitRelated S') : S'.isHyperbolicBase := by
  obtain ⟨hbase, -, -, u, -, hperm⟩ := hcur
  have hord : List.Perm (S.cones.map (·.p)) (S'.cones.map (·.p)) := by
    have hmap := hperm.symm.map Prod.fst
    simpa [SeifertSymbol.conePairs, List.map_map, Function.comp_def] using hmap
  unfold SeifertSymbol.isHyperbolicBase at hhyp ⊢
  rwa [← orbifoldEulerChar_eq_of_perm_orders hbase hord]

/-- The unified comparison, applied to the inverse of a fibre-preserving isomorphism `Ψ`. -/
private lemma compare_of_competitor (hOrb : OrbifoldBaseFactsInput)
    (hWilkes : WilkesSeifertGeometryInput) (S S' : SeifertSymbol)
    (hχ : S.orbifoldEulerChar ≤ 0) (hχ' : S'.orbifoldEulerChar ≤ 0)
    (hEuc : S.orbifoldEulerChar = 0 ∨ S'.orbifoldEulerChar = 0 → EuclideanLatticeInput)
    (hcl : FiniteSubgroupClauses S) (hcl' : FiniteSubgroupClauses S')
    (Ψ : completion (GrpCat.of (SeifertGroup S')) ≅ completion (GrpCat.of (SeifertGroup S)))
    (hΨ : ∀ x, x ∈ seifertCompletedFibre S' ↔ (profHom Ψ.hom) x ∈ seifertCompletedFibre S) :
    (S.eulerNumber ≠ 0 → S.DiscreteEquiv S') ∧
    (S.eulerNumber = 0 → S.CommonUnitRelated S') := by
  refine (seifert_compare_of_completed_fibre_iso hOrb S S' hχ hχ' hEuc (hWilkes.2.1 S hχ).1
    (hWilkes.2.1 S' hχ').1 hcl hcl' Ψ.symm fun x => ?_).2
  have hx : profHom Ψ.hom (profHom Ψ.inv x) = x := ProfiniteGrp.hom_inv_apply Ψ x
  have h := hΨ (profHom Ψ.inv x)
  rw [hx] at h
  exact h.symm

/-- **Theorem 4.1(a) (Profinite Rigidity Outside Hyperbolic Base with `e = 0`):**
For every normalized closed orientable Seifert symbol `S` not in the `ℍ² × ℝ` geometry
(`¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0)`), `SeifertGroup S` is profinitely rigid among
finitely generated residually finite groups. -/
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
  rcases lt_trichotomy S.orbifoldEulerChar 0 with hhyp | heuc | hsph
  · have he_ne : S.eulerNumber ≠ 0 := fun he0 => hnot ⟨hhyp, he0⟩
    have hG : Group.FG (SeifertGroup S) := SeifertGroup.fg S
    obtain ⟨Φ⟩ := completion_iso_of_sameFiniteQuotientSet G (SeifertGroup S) hsame
    obtain ⟨S', hS', ⟨eG⟩, Ψ, hΨ⟩ := hyperbolic_competitor_seifert_with_fibre_iso
      (pro_two_detection_of_langWeil hLW) hSurf hOrb hGoelCoc hGoelNEC hWilkes S hhyp
      (seifert_completion_torsion_free_of_clauses hOrb S (le_of_lt hhyp) (hBCR S hhyp).1
        (hWilkes.2.1 S (le_of_lt hhyp)).1 (hWilkes.2.1 S (le_of_lt hhyp)).2)
      G hG_RF Φ
    have hde : S.DiscreteEquiv S' := (compare_of_competitor hOrb hWilkes S S' (le_of_lt hhyp)
      (le_of_lt hS') (fun h => (h.elim (ne_of_lt hhyp) (ne_of_lt hS')).elim)
      (hBCR S hhyp) (hBCR S' hS') Ψ hΨ).1 he_ne
    obtain ⟨eS⟩ := seifertGroup_iso_of_discreteEquiv S S' hde
    exact ⟨eG.trans eS⟩
  · by_cases he0 : S.eulerNumber = 0
    · exact flat_profinite_rigid_from_platycosms hPlatycosms (SeifertGroup S)
        (hWilkes.2.2 S heuc he0)
        (seifert_completion_torsion_free_of_clauses hOrb S (le_of_eq heuc)
          (euclidean_finiteSubgroupClauses hOrb hEuc S heuc).1
          (hWilkes.2.1 S (le_of_eq heuc)).1 (hWilkes.2.1 S (le_of_eq heuc)).2)
        G hG_RF hsame
    · have hG : Group.FG (SeifertGroup S) := SeifertGroup.fg S
      obtain ⟨Φ⟩ := completion_iso_of_sameFiniteQuotientSet G (SeifertGroup S) hsame
      obtain ⟨S', hS', ⟨eG⟩, Ψ, hΨ⟩ := nil_competitor_seifert_with_fibre_iso
        hOrb hEuc (planeCrystallographic_of_concrete_action hCryst) hWilkes S heuc he0
        (seifert_completion_torsion_free_of_clauses hOrb S (le_of_eq heuc)
          (euclidean_finiteSubgroupClauses hOrb hEuc S heuc).1
          (hWilkes.2.1 S (le_of_eq heuc)).1 (hWilkes.2.1 S (le_of_eq heuc)).2)
        G hG_RF Φ
      have hde : S.DiscreteEquiv S' := (compare_of_competitor hOrb hWilkes S S' (le_of_eq heuc)
        (le_of_eq hS') (fun _ => hEuc) (euclidean_finiteSubgroupClauses hOrb hEuc S heuc)
        (euclidean_finiteSubgroupClauses hOrb hEuc S' hS') Ψ hΨ).1 he0
      obtain ⟨eS⟩ := seifertGroup_iso_of_discreteEquiv S S' hde
      exact ⟨eG.trans eS⟩
  · by_cases he0 : S.eulerNumber = 0
    · exact s2xR_seifert_profinite_rigid S hsph he0 G hG_RF hsame
    · have : Finite (SeifertGroup S) := hWilkes.1 S hsph he0
      exact iso_of_sameFiniteQuotientSet_of_finite G (SeifertGroup S) hG_RF hsame

/-- **Theorem 4.1(b) (Complete Profinite Genus in the `ℍ² × ℝ` Geometry):**
For every normalized closed orientable Seifert symbol `S` with hyperbolic base (`χ < 0`) and
`e(S) = 0`:
1. A finitely generated residually finite group `G` has the same finite quotients as
   `SeifertGroup S` if and only if `G ≃* SeifertGroup S'` for some `S'` with
   `S.CommonUnitRelated S'`.
2. Every coprime multiplier `u` (`gcd(u, lcmOrders S) = 1`) is realized by a symbol `S'` with
   `S.CommonUnitRelated S'`, cone pairs `(p_i, (u * q_i) % p_i)`, and `SeifertGroup S'`
   residually finite.
3. Within the genus list, `SeifertGroup S₁ ≃* SeifertGroup S₂ ↔ S₁.DiscreteEquiv S₂` (no
   further identifications). -/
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
  refine ⟨fun G _ _ hG_RF => ⟨fun hsame => ?_, ?_⟩, fun u hu => ?_, fun S₁ S₂ hcur₁ hcur₂ => ?_⟩
  · have hG : Group.FG (SeifertGroup S) := SeifertGroup.fg S
    obtain ⟨Φ⟩ := completion_iso_of_sameFiniteQuotientSet G (SeifertGroup S) hsame
    obtain ⟨S', hS', eG, Ψ, hΨ⟩ := hyperbolic_competitor_seifert_with_fibre_iso
      (pro_two_detection_of_langWeil hLW) hSurf hOrb hGoelCoc hGoelNEC hWilkes S hhyp
      (seifert_completion_torsion_free_of_clauses hOrb S (le_of_lt hhyp) (hBCR S hhyp).1
        (hWilkes.2.1 S (le_of_lt hhyp)).1 (hWilkes.2.1 S (le_of_lt hhyp)).2)
      G hG_RF Φ
    exact ⟨S', (compare_of_competitor hOrb hWilkes S S' (le_of_lt hhyp) (le_of_lt hS')
      (fun h => (h.elim (ne_of_lt hhyp) (ne_of_lt hS')).elim)
      (hBCR S hhyp) (hBCR S' hS') Ψ hΨ).2 he0, eG⟩
  · rintro ⟨S', hcur, ⟨eG⟩⟩ Q _ _
    rw [← seifertGroup_sameFiniteQuotients_of_commonUnit S S' hcur Q]
    exact ⟨fun ⟨f, hf⟩ => ⟨f.comp eG.symm.toMonoidHom, hf.comp eG.symm.surjective⟩,
      fun ⟨f, hf⟩ => ⟨f.comp eG.toMonoidHom, hf.comp eG.surjective⟩⟩
  · obtain ⟨S', hcur, -, -, hpairs⟩ :=
      seifert_common_unit_zero_euler_integrality_proof S he0 u hu
    exact ⟨S', hcur, hpairs, seifertGroup_isResiduallyFinite hOrb hWilkes S'
      (le_of_lt (isHyperbolicBase_of_commonUnit hhyp hcur))⟩
  · have hhyp₁ : S₁.isHyperbolicBase := isHyperbolicBase_of_commonUnit hhyp hcur₁
    have hhyp₂ : S₂.isHyperbolicBase := isHyperbolicBase_of_commonUnit hhyp hcur₂
    refine ⟨fun hiso => ?_, fun hde => ?_⟩
    · obtain ⟨hfacts, act, hact⟩ := hHypAct
      obtain ⟨hfin₁, hconj₁⟩ := hfacts S₁ hhyp₁
      obtain ⟨hfin₂, hconj₂⟩ := hfacts S₂ hhyp₂
      exact seifert_discreteEquiv_of_iso_piece_D S₁ S₂ (hcur₁.1.symm.trans hcur₂.1)
        hcur₁.2.2.1 hcur₂.2.2.1 (hWilkes.2.1 S₂ (le_of_lt hhyp₂)).1
        (hyperbolic_base_no_cyclic_normal hOrb hBCR52 S₁ hhyp₁ hfin₁)
        (hyperbolic_base_no_cyclic_normal hOrb hBCR52 S₂ hhyp₂ hfin₂)
        (orderOf_seifertBaseConeGen hOrb S₁ (le_of_lt hhyp₁))
        (orderOf_seifertBaseConeGen hOrb S₂ (le_of_lt hhyp₂)) hfin₁ hfin₂ hconj₁ hconj₂
        (act S₁ hhyp₁) (act S₂ hhyp₂) (hact S₁ S₂ hhyp₁ hhyp₂) hiso
    · obtain ⟨e⟩ := seifertGroup_iso_of_discreteEquiv S₁ S₂ hde
      exact ⟨e.symm⟩

/-- **Corollary 4.4 (Prescribed Finite Profinite Genus Among Rational Homology 3-Spheres):**
For every `m ≥ 1`, there exists a closed orientable Seifert symbol `S` with hyperbolic base,
`e(S) = 0`, and finite abelianization (hence rational homology 3-sphere by Poincaré duality)
whose profinite genus among finitely generated residually finite groups has size exactly `m`. -/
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
  obtain ⟨p, _, _, _, _, S, _, hbase, hhyp, he0, reps, hcur, hdistinct, hexhaust⟩ :=
    cyclotomic_prescribed_genus_core_proof m hm
  obtain ⟨hgenus, -, hiso_iff⟩ :=
    paper_thm_4_1b_genus hLW hSurf hOrb hHypAct hBCR hBCR52 hGoelCoc hGoelNEC hWilkes S hhyp he0
  refine ⟨S, hhyp, he0, (rp2_presentation_finite_ab_and_no_hom_int (SeifertGroup S) S
    (SeifertGroup.rp2Presentation S hbase)).1, reps, fun i => ⟨?_, ?_⟩, fun i j hiso => ?_, ?_⟩
  · exact seifertGroup_isResiduallyFinite hOrb hWilkes (reps i)
      (le_of_lt (isHyperbolicBase_of_commonUnit hhyp (hcur i)))
  · exact seifertGroup_sameFiniteQuotients_of_commonUnit S (reps i) (hcur i)
  · exact hdistinct i j ((hiso_iff (reps i) (reps j) (hcur i) (hcur j)).mp hiso)
  · intro G _ _ hG_RF hsame
    obtain ⟨S', hcurS', ⟨eG⟩⟩ := (hgenus G hG_RF).mp hsame
    obtain ⟨i, hde⟩ := hexhaust S' hcurS'
    obtain ⟨eS⟩ := seifertGroup_iso_of_discreteEquiv (reps i) S' hde
    exact ⟨i, ⟨eG.trans eS⟩⟩

end BridsonSeifertProfinite.Proofs
