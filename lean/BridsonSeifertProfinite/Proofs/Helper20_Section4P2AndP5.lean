-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper10_Section4GeometriesCore
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 20: Section 4 Pieces P2 (Euclidean 3 Clauses) & P5 (`SeifertGroup S` RF for `χ ≤ 0`)

1. **Piece P2 (`euclidean_bcr_clauses_of_lattice`):** Derives all three `BCRFiniteSubgroupInput`
   clauses for the orientation-preserving subgroup `P` of a Euclidean orbifold base directly from
   `Helper 10`'s `euclidean_max_finite_subgroups_conj`.
2. **Piece P5 (`seifertGroup_isResiduallyFinite_of_base_rf`):** Proves `IsResiduallyFinite (SeifertGroup S)`
   for every symbol with `χ ≤ 0` (residually finite base with positive-genus surface cover and
   infinite-order fibre `h`), directly from `Lemma42Main.lem_cyclic_kernel_unconditional`. -/

/-! ### Finite subgroups under conjugation -/

/-- If a conjugate of a maximal finite subgroup `C` lies in a finite subgroup `E`, then that
conjugate is all of `E`. -/
private lemma map_conj_eq_of_maximal_finite {P : Type} [Group P] {C E : Subgroup P}
    (hC : Maximal (fun D : Subgroup P => Finite D) C) (hE : Finite E) (b : P)
    (hb : ∀ x ∈ C, b * x * b⁻¹ ∈ E) : C.map (MulAut.conj b).toMonoidHom = E := by
  have hfin : Finite (E.map (MulAut.conj b⁻¹).toMonoidHom) :=
    Set.Finite.image (MulAut.conj b⁻¹).toMonoidHom (Set.toFinite (E : Set P))
  have hle : C ≤ E.map (MulAut.conj b⁻¹).toMonoidHom := fun x hx =>
    ⟨b * x * b⁻¹, hb x hx, by simp [mul_assoc]⟩
  have hge := hC.le_of_ge hfin hle
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hb x hx
  · exact ⟨b⁻¹ * y * b, hge ⟨y, hy, by simp⟩, by simp [mul_assoc]⟩

/-- **Piece P2 (Three Finite-Subgroup Clauses for a Euclidean Base, Subsection 4.3, Euclidean base):** -/
theorem euclidean_bcr_clauses_of_lattice
    (P : Type) [Group P] [Group.FG P] (hP_RF : IsResiduallyFinite P)
    (L : Subgroup P) [L.Normal] [L.FiniteIndex]
    (eL : Nonempty (L ≃* (Fin 2 → Multiplicative ℤ)))
    (hcyc : IsCyclic (P ⧸ L))
    (hfixed : ∀ x : P, x ∉ L → ∀ v ∈ L, x * v * x⁻¹ = v → v = 1) :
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
      ∃ b : P, C₁.map (MulAut.conj b).toMonoidHom = C₂) := by
  intro j
  obtain ⟨hconj1, hconj2⟩ :=
    euclidean_max_finite_subgroups_conj 2 P L eL hcyc hfixed
  have hj : Function.Injective j :=
    (etaFn_injective_iff_residuallyFinite (GrpCat.of P)).mpr
      ((isResiduallyFinite_iff_mathlib P).mp hP_RF)
  refine ⟨fun C hC => ?_, fun C hC => ⟨?_, fun D hD hCD => ?_⟩, fun C₁ C₂ hC₁ hC₂ => ?_⟩
  · obtain ⟨u, -, hu⟩ := hconj1 C hC
    exact ⟨u, hu⟩
  · have := hC.prop
    exact Set.Finite.image j (Set.toFinite (C : Set P))
  · have hD' : Finite D := hD
    obtain ⟨u, -, hu⟩ := hconj1 D hD'
    -- The discrete subgroup `E` with `j(E) = u D u⁻¹`.
    let E : Subgroup P := (D.map (MulAut.conj u).toMonoidHom).comap j
    have hEmap : E.map j = D.map (MulAut.conj u).toMonoidHom := by
      refine Subgroup.map_comap_eq_self ?_
      rintro _ ⟨d, hd, rfl⟩
      obtain ⟨b, hb⟩ := hu d hd
      exact ⟨b, hb.symm⟩
    have hcardE : Nat.card E = Nat.card D := by
      rw [← Subgroup.card_map_of_injective hj, hEmap,
        Subgroup.card_map_of_injective (MulAut.conj u).injective]
    have hE : Finite E := Nat.finite_of_card_ne_zero (hcardE ▸ Nat.card_pos.ne')
    obtain ⟨b, hb⟩ := hconj2 C E hC.prop hE u fun x hx => by
      rw [show E.map (eta (GrpCat.of P)).hom = D.map (MulAut.conj u).toMonoidHom from hEmap]
      exact ⟨j x, hCD ⟨x, hx, rfl⟩, rfl⟩
    have hcardC : Nat.card C = Nat.card E := by
      rw [← map_conj_eq_of_maximal_finite hC hE b hb,
        Subgroup.card_map_of_injective (MulAut.conj b).injective]
    refine (Subgroup.eq_of_le_of_card_ge hCD ?_).ge
    rw [Subgroup.card_map_of_injective hj, hcardC, hcardE]
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := hconj2 C₁ C₂ hC₁.prop hC₂.prop u fun x hx =>
      hu.le ⟨j x, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨b, map_conj_eq_of_maximal_finite hC₁ hC₂.prop b hb⟩

/-! ### The base projection of a Seifert group and its fibre kernel -/

private lemma int_units_mul_self_val (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Every `x : SeifertGroup S` conjugates the fibre `h` to `h ^ ε(x)`, with `ε` the orientation
character of the base orbifold. -/
private lemma seifertFibreGen_conj (S : SeifertSymbol) (x : SeifertGroup S) :
    x * seifertFibreGen S * x⁻¹ = seifertFibreGen S ^
      ((orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S x) : ℤˣ) : ℤ) := by
  have hx : x ∈ Subgroup.closure (Set.range
      (PresentedGroup.of : SeifertGen S → SeifertGroup S)) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    cases y with
    | h =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of .h)) = 1 := map_one _
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_cancel_right _ _
    | a i =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.a i))) = 1 := rfl
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_eq_of_eq_mul (SeifertGroup.coneComm S i)
    | surfU j =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.surfU j))) = 1 := rfl
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_eq_of_eq_mul (SeifertGroup.surfUComm S j)
    | surfV j =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.surfV j))) = 1 := rfl
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_eq_of_eq_mul (SeifertGroup.surfVComm S j)
    | crosscap j =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.crosscap j))) = -1 := rfl
      rw [h1, Units.val_neg, Units.val_one, zpow_neg_one]
      exact SeifertGroup.crosscapInv S j
  | one => simp
  | mul x y _ _ hx hy =>
    have hxy : x * y * seifertFibreGen S * (x * y)⁻¹ =
        x * (y * seifertFibreGen S * y⁻¹) * x⁻¹ := by group
    rw [hxy, hy, ← conj_zpow, hx, ← zpow_mul, map_mul, map_mul, Units.val_mul]
  | inv x _ hx =>
    rw [map_inv, map_inv, Int.units_inv_eq_self]
    set e : ℤˣ := orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S x)
    have h1 : x⁻¹ * (x * seifertFibreGen S * x⁻¹) ^ (e : ℤ) * x⁻¹⁻¹ =
        seifertFibreGen S ^ (e : ℤ) := by
      rw [conj_zpow]; group
    rw [← h1, hx, ← zpow_mul, int_units_mul_self_val, zpow_one]

private lemma seifertFibreGen_conj_zpow (S : SeifertSymbol) (x : SeifertGroup S) (k : ℤ) :
    x * seifertFibreGen S ^ k * x⁻¹ = seifertFibreGen S ^
      (((orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S x) : ℤˣ) : ℤ) *
        k) := by
  rw [← conj_zpow, seifertFibreGen_conj, ← zpow_mul]

private lemma seifertFibre_normal (S : SeifertSymbol) :
    (Subgroup.zpowers (seifertFibreGen S)).Normal := by
  refine ⟨fun n hn x => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  rw [seifertFibreGen_conj_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _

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

/-- The kernel of the canonical base projection is the cyclic subgroup generated by the fibre. -/
private lemma seifertBaseProj_ker (S : SeifertSymbol) :
    (seifertBaseProj S).ker = Subgroup.zpowers (seifertFibreGen S) := by
  have := seifertFibre_normal S
  refine le_antisymm ?_ ?_
  · let quo : SeifertGroup S →* SeifertGroup S ⧸ Subgroup.zpowers (seifertFibreGen S) :=
      QuotientGroup.mk' _
    have hquo_h : quo (seifertFibreGen S) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    let genMap : OrbifoldGen S.base (S.cones.map (·.p)).length →
        SeifertGroup S ⧸ Subgroup.zpowers (seifertFibreGen S) := fun y =>
      match y with
      | .a i => quo (SeifertGroup.a S (i.cast (List.length_map _)))
      | .surfU j => quo (SeifertGroup.surfU S j)
      | .surfV j => quo (SeifertGroup.surfV S j)
      | .crosscap j => quo (SeifertGroup.crosscap S j)
    have hrels : ∀ r ∈ { r : FreeGroup (OrbifoldGen S.base
        (S.cones.map (fun cc : ConeData => cc.p)).length) |
        OrbifoldRel S.base (S.cones.map (fun cc : ConeData => cc.p)) r },
        FreeGroup.lift genMap r = 1 := by
      rintro r hr
      cases hr with
      | conePow i =>
        rw [map_pow, FreeGroup.lift_apply_of]
        have hget : (S.cones.map (·.p)).get i = (S.cones.get (i.cast (List.length_map _))).p := by
          simp
        rw [hget]
        change quo (SeifertGroup.a S (i.cast (List.length_map _))) ^ _ = 1
        rw [← map_pow, SeifertGroup.conePow, map_zpow]
        change quo (seifertFibreGen S) ^ _ = 1
        rw [hquo_h, one_zpow]
      | surfRel =>
        have hrel := congrArg quo (SeifertGroup.surfRel S)
        have hr1 : quo (SeifertGroup.h S ^ S.b) = 1 := by
          rw [map_zpow]
          change quo (seifertFibreGen S) ^ _ = 1
          rw [hquo_h, one_zpow]
        rw [hr1] at hrel
        rw [← hrel]
        simp only [map_mul, orbifoldSurfaceWord, map_list_prod, List.map_ofFn,
          Function.comp_def, FreeGroup.lift_apply_of, map_inv, map_pow, genMap]
        congr 2
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp
    let back : SeifertBaseGroup S →* SeifertGroup S ⧸ Subgroup.zpowers (seifertFibreGen S) :=
      PresentedGroup.toGroup hrels
    have hback : back.comp (seifertBaseProj S) = quo := by
      refine PresentedGroup.ext fun y => ?_
      cases y with
      | h => exact hquo_h.symm
      | a i => rfl
      | surfU j => rfl
      | surfV j => rfl
      | crosscap j => rfl
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have h1 : quo x = 1 := by
      rw [← hback, MonoidHom.comp_apply, hx, map_one]
    exact (QuotientGroup.eq_one_iff _).mp h1
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    rfl

private lemma isFinitelyPresented_orbifoldGroup (base : BaseSurface) (orders : List ℕ) :
    Group.IsFinitelyPresented (OrbifoldGroup base orders) := by
  have hgen : Finite (OrbifoldGen base orders.length) := by
    refine Finite.of_surjective (Sum.elim (Sum.elim OrbifoldGen.a OrbifoldGen.surfU)
      (Sum.elim OrbifoldGen.surfV OrbifoldGen.crosscap)) ?_
    rintro (i | j | j | j)
    · exact ⟨Sum.inl (Sum.inl i), rfl⟩
    · exact ⟨Sum.inl (Sum.inr j), rfl⟩
    · exact ⟨Sum.inr (Sum.inl j), rfl⟩
    · exact ⟨Sum.inr (Sum.inr j), rfl⟩
  have hrel : Finite { w : FreeGroup (OrbifoldGen base orders.length) |
      OrbifoldRel base orders w } := by
    refine Set.Finite.subset ((Set.finite_range fun i : Fin orders.length =>
      (FreeGroup.of (OrbifoldGen.a i) : FreeGroup (OrbifoldGen base orders.length)) ^
        orders.get i).union (Set.finite_singleton
          ((List.ofFn fun i : Fin orders.length => FreeGroup.of (OrbifoldGen.a i)).prod *
            orbifoldSurfaceWord base orders.length))) ?_
    rintro _ (i | _)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr rfl
  infer_instance

/-- **Piece P5 (Residual Finiteness of `SeifertGroup S` for `χ ≤ 0`, Subsection 4.1):** -/
theorem seifertGroup_isResiduallyFinite_of_base_rf
    (S : SeifertSymbol)
    (hB_RF : IsResiduallyFinite (SeifertBaseGroup S))
    (U : Subgroup (SeifertBaseGroup S)) [U.FiniteIndex]
    (g : ℕ) (hg : 1 ≤ g) (hU : Nonempty (U ≃* OrientableSurfaceGroup g))
    (hh_inf : ∀ k : ℤ, (seifertFibreGen S) ^ k = 1 → k = 0) :
    IsResiduallyFinite (SeifertGroup S) := by
  have hker := seifertBaseProj_ker S
  have hsurj := seifertBaseProj_surjective S
  have hG : Group.FG (SeifertGroup S) := SeifertGroup.fg S
  have hB : Group.IsFinitelyPresented (SeifertBaseGroup S) :=
    isFinitelyPresented_orbifoldGroup S.base (S.cones.map (·.p))
  have hcomm : ∀ x ∈ (seifertBaseProj S).ker, ∀ y ∈ (seifertBaseProj S).ker, x * y = y * x := by
    rw [hker]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact zpow_mul_comm (seifertFibreGen S) m n
  have hsign : ∀ y : SeifertGroup S, (∀ x ∈ (seifertBaseProj S).ker, y * x * y⁻¹ = x) ∨
      (∀ x ∈ (seifertBaseProj S).ker, y * x * y⁻¹ = x⁻¹) := by
    intro y
    rw [hker]
    rcases Int.units_eq_one_or
      (orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S y)) with hy | hy
    · refine Or.inl ?_
      rintro _ ⟨m, rfl⟩
      change y * seifertFibreGen S ^ m * y⁻¹ = seifertFibreGen S ^ m
      rw [seifertFibreGen_conj_zpow, hy, Units.val_one, one_mul]
    · refine Or.inr ?_
      rintro _ ⟨m, rfl⟩
      change y * seifertFibreGen S ^ m * y⁻¹ = (seifertFibreGen S ^ m)⁻¹
      rw [seifertFibreGen_conj_zpow, hy, Units.val_neg, Units.val_one, neg_one_mul, zpow_neg]
  have hinj : ProfiniteSubgroupInjective (seifertBaseProj S).ker :=
    (lem_cyclic_kernel_unconditional (seifertBaseProj S) hsurj hcomm hsign U
      (Or.inr ⟨g, hg, hU⟩)).2.1
  intro x hx
  by_cases hπx : seifertBaseProj S x = 1
  · -- `x = h ^ k` with `k ≠ 0` is detected by reduction modulo `|k| + 1` on the fibre.
    obtain ⟨k, hk⟩ : ∃ k : ℤ, seifertFibreGen S ^ k = x :=
      Subgroup.mem_zpowers_iff.mp (hker ▸ MonoidHom.mem_ker.mpr hπx)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hx (by rw [← hk, zpow_zero])
    have hmem : ∀ m : Multiplicative ℤ,
        zpowersHom (SeifertGroup S) (seifertFibreGen S) m ∈ (seifertBaseProj S).ker := fun m => by
      rw [hker]
      exact ⟨m.toAdd, rfl⟩
    let fibre : Multiplicative ℤ ≃* (seifertBaseProj S).ker :=
      MulEquiv.ofBijective ((zpowersHom (SeifertGroup S) (seifertFibreGen S)).codRestrict _ hmem) <|
        by
        refine ⟨(injective_iff_map_eq_one _).mpr fun m hm => ?_, fun y => ?_⟩
        · exact hh_inf m.toAdd (congrArg Subtype.val hm)
        · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hker.le y.2)
          exact ⟨Multiplicative.ofAdd m, Subtype.ext hm⟩
    let red : (seifertBaseProj S).ker →* Multiplicative (ZMod (k.natAbs + 1)) :=
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (k.natAbs + 1)))).comp
        fibre.symm.toMonoidHom
    obtain ⟨F, hFg, hFf, ψ, hψ⟩ := hinj (Multiplicative (ZMod (k.natAbs + 1))) red
    refine ⟨F, hFg, hFf, ψ, fun hψx => hk0 ?_⟩
    have hfib : fibre (Multiplicative.ofAdd k) = ⟨x, hπx⟩ := Subtype.ext hk
    have hred : red ⟨x, hπx⟩ = Multiplicative.ofAdd ((k : ℤ) : ZMod (k.natAbs + 1)) := by
      rw [← hfib]
      change Multiplicative.ofAdd
        (((fibre.symm (fibre (Multiplicative.ofAdd k))).toAdd : ℤ) : ZMod (k.natAbs + 1)) = _
      rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]
    have hzero : ((k : ℤ) : ZMod (k.natAbs + 1)) = 0 :=
      Multiplicative.ofAdd.injective (hred.symm.trans (hψ ⟨x, hπx⟩ hψx))
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd k (k.natAbs + 1)).mp hzero
    exact Int.eq_zero_of_abs_lt_dvd hdvd (by push_cast; rw [Int.abs_eq_natAbs]; omega)
  · obtain ⟨Q, hQg, hQf, φ, hφ⟩ := hB_RF _ hπx
    exact ⟨Q, hQg, hQf, φ.comp (seifertBaseProj S), hφ⟩

end BridsonSeifertProfinite.Proofs
