-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.Helper7_Section3FullAssembly
public import BridsonSeifertProfinite.Proofs.Helper8_Section3FP2AndBHMS
public import BridsonSeifertProfinite.Proofs.Section3Main
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Printed Section 3 Theorems (Theorem 3.1, Corollary 3.2, Theorem 3.3)

Joins `Helper7_Section3FullAssembly` and `Helper8_Section3FP2AndBHMS` to produce the exact
printed statements of Theorem 3.1, Corollary 3.2 (both parts), and Theorem 3.3 resting ONLY
on `ProTwoDetectionStmt` (Lemma 2.2) and named published outside inputs (`[GoelCoc, GoelNonCoc]`,
`[BHMS]`, `[BW]`, `[Bridson]`, plus textbook `SurfaceFiniteCoverInput`). -/

/-- **Full Printed Theorem 3.1 (All Three Claims):**
Let `X = ∀ j : Fin s, Γ j` where each `Γ j` is finitely generated, has a finite-index subgroup
isomorphic to a model `M j : FuchsianBaseModel`, and satisfies `IndividualProfiniteRigid (Γ j)`
(`[GoelCoc Thm 1.1, GoelNonCoc Cor B]`). Let `D = X × ℤ^b`.
For ANY finitely generated residually finite group `G` with `Φ₀ : completion G ≅ completion D`:
1. There exists an injective Grothendieck homomorphism `φ : G →* D`.
2. When `b = 0`, `φ` realizes `Φ₀` up to postcomposition by automorphisms of the completed factors.
3. If `G` is of type `IsFP2Q G`, then `φ` is surjective (`Nonempty (G ≃* D)`). -/
theorem thm_products_printed
    (hPro2 : ProTwoDetectionStmt)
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
  obtain ⟨φ, hinj, hgroth, hreal⟩ :=
    thm_products_embedding_and_realization_assembled hPro2 Γ M (fun _ _ => hSurf) H hH_iso hRigid
      G hG_RF Φ₀
  refine ⟨φ, hinj, hgroth, hreal, fun hfp2 => ?_⟩
  exact (thm_products_fp2_surjective_of_bhms_bw hBHMS_D hBW_B hSurfRF Γ M H hH_iso hfp2 φ
    hinj hgroth).1

private lemma freeGroup_fin0_subsingleton : Subsingleton (FreeGroup (Fin 0)) := by
  refine ⟨fun x y => ?_⟩
  have h1 : ∀ w : FreeGroup (Fin 0), w = 1 := fun w => by
    induction w using FreeGroup.induction_on with
    | one => rfl
    | of a => exact Fin.elim0 a
    | inv_of a => exact Fin.elim0 a
    | mul x y hx hy => rw [hx, hy, mul_one]
  rw [h1 x, h1 y]

private def freeGroup_fin1_equiv_int : FreeGroup (Fin 1) ≃* Multiplicative ℤ where
  toFun := FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
  invFun := fun k => (FreeGroup.of (0 : Fin 1)) ^ (Multiplicative.toAdd k)
  left_inv := fun w => by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of a =>
      have ha : a = 0 := Fin.eq_zero a
      subst ha
      simp
    | inv_of a =>
      have ha : a = 0 := Fin.eq_zero a
      subst ha
      simp
    | mul x y hx hy =>
      simp only [map_mul, toAdd_mul, zpow_add, hx, hy]
  right_inv := fun k => by
    simp only [map_zpow, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    simp
  map_mul' := map_mul _

private noncomputable def completionIsoOfMulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    completion (GrpCat.of A) ≅ completion (GrpCat.of B) :=
  ProfiniteGrp.profiniteCompletion.mapIso
    { hom := GrpCat.ofHom e.toMonoidHom
      inv := GrpCat.ofHom e.symm.toMonoidHom
      hom_inv_id := by ext x; simp
      inv_hom_id := by ext x; simp }

private lemma freeGroup_fg (k : ℕ) : Group.FG (FreeGroup (Fin k)) := by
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

/-- **Full Printed Corollary 3.2(a) (Bridson's Conjecture — Arbitrary Finite Products of
Finite-Rank Free Groups):**
For ANY finite tuple of ranks `r : Fin n → ℕ` (allowing ranks `0`, `1`, and `≥ 2`) and ANY
residually finite group `G` of type `IsFP2Q G` (NOT assumed finitely generated — `Group.FG G`
is derived from `IsFP2Q G`!), if `completion G ≅ completion (∀ i, FreeGroup (Fin (r i)))`,
then `Nonempty (G ≃* ∀ i, FreeGroup (Fin (r i)))`. -/
theorem cor_bridson_printed_fp2
    (hPro2 : ProTwoDetectionStmt)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {n : ℕ} (r : Fin n → ℕ)
    (hFreeRigid : ∀ i : Fin n, 2 ≤ r i → IndividualProfiniteRigid (FreeGroup (Fin (r i))))
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (Φ₀ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (∀ i : Fin n, FreeGroup (Fin (r i))))) :
    Nonempty (G ≃* (∀ i : Fin n, FreeGroup (Fin (r i)))) := by
  have : Group.FG G := isFP2Q_imp_fg hG_FP2
  let I₂ := { i : Fin n // 2 ≤ r i }
  let I₁ := { i : Fin n // r i = 1 }
  let s : ℕ := Fintype.card I₂
  let b : ℕ := Fintype.card I₁
  let e₂ : Fin s ≃ I₂ := (Fintype.equivFin I₂).symm
  let e₁ : Fin b ≃ I₁ := (Fintype.equivFin I₁).symm
  let r₂ : Fin s → ℕ := fun j => r (e₂ j).1
  have hr₂ : ∀ j : Fin s, 2 ≤ r₂ j := fun j => (e₂ j).2
  let eCast1 : ∀ j : Fin b, FreeGroup (Fin (r (e₁ j).1)) ≃* Multiplicative ℤ := fun j =>
    (FreeGroup.freeGroupCongr (finCongr (e₁ j).2)).trans freeGroup_fin1_equiv_int
  let eD : (∀ i : Fin n, FreeGroup (Fin (r i))) ≃*
      ((∀ j : Fin s, FreeGroup (Fin (r₂ j))) × (Fin b → Multiplicative ℤ)) :=
    { toFun := fun f => (fun j => f (e₂ j).1, fun j => eCast1 j (f (e₁ j).1))
      invFun := fun p i =>
        if h2 : 2 ≤ r i then
          let j := e₂.symm ⟨i, h2⟩
          cast (by
            have hj : (e₂ j).1 = i := congrArg Subtype.val (e₂.apply_symm_apply ⟨i, h2⟩)
            rw [show r₂ j = r i from congrArg r hj]) (p.1 j)
        else if h1 : r i = 1 then
          let j := e₁.symm ⟨i, h1⟩
          cast (by
            have hj : (e₁ j).1 = i := congrArg Subtype.val (e₁.apply_symm_apply ⟨i, h1⟩)
            rw [hj]) ((eCast1 j).symm (p.2 j))
        else 1
      left_inv := fun f => by
        funext i
        by_cases h2 : 2 ≤ r i
        · simp only [h2, ↓reduceDIte]
          set j := e₂.symm ⟨i, h2⟩
          have hj : (e₂ j).1 = i := congrArg Subtype.val (e₂.apply_symm_apply ⟨i, h2⟩)
          have h1 : ∀ (k : Fin n) (hk : k = i),
              cast (congrArg (fun t => FreeGroup (Fin (r t))) hk) (f k) = f i := by
            rintro _ rfl; rfl
          exact h1 (e₂ j).1 hj
        · by_cases h1 : r i = 1
          · simp only [↓reduceDIte, h1]
            set j := e₁.symm ⟨i, h1⟩
            have hj : (e₁ j).1 = i := congrArg Subtype.val (e₁.apply_symm_apply ⟨i, h1⟩)
            rw [MulEquiv.symm_apply_apply]
            have hc : ∀ (k : Fin n) (hk : k = i),
                cast (congrArg (fun t => FreeGroup (Fin (r t))) hk) (f k) = f i := by
              rintro _ rfl; rfl
            exact hc (e₁ j).1 hj
          · simp only [h2, h1, ↓reduceDIte]
            have h0 : r i = 0 := by omega
            have : Subsingleton (FreeGroup (Fin (r i))) :=
              (FreeGroup.freeGroupCongr (finCongr h0)).toEquiv.subsingleton_congr.mpr
                freeGroup_fin0_subsingleton
            exact Subsingleton.elim _ _
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext
        · funext j
          have h2 : 2 ≤ r (e₂ j).1 := (e₂ j).2
          dsimp only
          rw [dite_eq_left h2]
          have hsym : e₂.symm ⟨(e₂ j).1, h2⟩ = j := e₂.symm_apply_apply j
          have hcast : ∀ (j' : Fin s) (hj : j' = j),
              cast (congrArg (fun t => FreeGroup (Fin (r₂ t))) hj) (p₁ j') = p₁ j := by
            rintro _ rfl; rfl
          exact hcast (e₂.symm ⟨(e₂ j).1, h2⟩) hsym
        · funext j
          have h1 : r (e₁ j).1 = 1 := (e₁ j).2
          have h2 : ¬ 2 ≤ r (e₁ j).1 := by omega
          dsimp only
          rw [dite_eq_right h2, dite_eq_left h1]
          have hsym : e₁.symm ⟨(e₁ j).1, h1⟩ = j := e₁.symm_apply_apply j
          have hcast : ∀ (j' : Fin b) (hj : j' = j),
              eCast1 j (cast (congrArg (fun t => FreeGroup (Fin (r (e₁ t).1))) hj)
                ((eCast1 j').symm (p₂ j'))) = p₂ j := by
            rintro j' rfl
            exact (eCast1 j').apply_symm_apply (p₂ j')
          exact hcast (e₁.symm ⟨(e₁ j).1, h1⟩) hsym
      map_mul' := fun f g => by
        apply Prod.ext
        · funext j; rfl
        · funext j; exact map_mul (eCast1 j) (f (e₁ j).1) (g (e₁ j).1) }
  let Φ₁ := Φ₀.trans (completionIsoOfMulEquiv eD)
  have : ∀ j : Fin s, Group.FG (FreeGroup (Fin (r₂ j))) := fun j => freeGroup_fg (r₂ j)
  obtain ⟨eG⟩ := cor_bridson_conjecture_fp2_full hBHMS_D hBW_B r₂ G hG_RF hG_FP2
    (fun _ hRF => by
      obtain ⟨φ, hinj, hgroth, _⟩ := thm_products_embedding_and_realization_assembled
        hPro2 (fun j => FreeGroup (Fin (r₂ j)))
        (fun j => FuchsianBaseModel.free (r₂ j) (hr₂ j))
        (fun _ h => False.elim h)
        (fun _ => ⊤)
        (fun j => ⟨Subgroup.topEquiv.trans (model_free_equiv (r₂ j) (hr₂ j)).some.symm⟩)
        (fun j => hFreeRigid (e₂ j).1 (e₂ j).2)
        G hRF Φ₁
      exact ⟨φ, hinj, hgroth⟩)
  exact ⟨eG.trans eD.symm⟩

/-- **Full Printed Corollary 3.2(b)–(c) (`F_r × F_r` Genus Countably Infinite & Grothendieck
Embeddings for Every Competitor):** -/
theorem cor_bridson_printed_square_genus
    (hPro2 : ProTwoDetectionStmt)
    (r : ℕ) (hr : 2 ≤ r)
    (hFreeRigid : IndividualProfiniteRigid (FreeGroup (Fin r)))
    (bridsonFamily : ℕ → Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)))
    (hfg : ∀ n, (bridsonFamily n).FG)
    (hgroth : ∀ n, IsGrothendieckHom (bridsonFamily n).subtype)
    (hnoniso : ∀ m n, m ≠ n → ¬ Nonempty (bridsonFamily m ≃* bridsonFamily n)) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      Nonempty (completion (GrpCat.of G) ≅
        completion (GrpCat.of (FreeGroup (Fin r) × FreeGroup (Fin r)))) →
      ∃ φ : G →* (FreeGroup (Fin r) × FreeGroup (Fin r)),
        Function.Injective φ ∧ IsGrothendieckHom φ ∧
        ∃ H : GrothSquareSubgroup r, Nonempty (G ≃* H.1)) ∧
    Countable (GrothSquareIsoClass r) ∧
    Infinite (GrothSquareIsoClass r) ∧
    (∀ H : GrothSquareSubgroup r,
      IsResiduallyFinite H.1 ∧
      HasSameFiniteQuotientSet H.1 (FreeGroup (Fin r) × FreeGroup (Fin r))) := by
  have hgen := cor_bridson_square_genus_full r bridsonFamily hfg hgroth hnoniso
  refine ⟨?_, hgen.1, hgen.2.1, hgen.2.2.1⟩
  intro G _ _ hG_RF ⟨Φ₀⟩
  let eSq : (FreeGroup (Fin r) × FreeGroup (Fin r)) ≃*
      ((∀ _ : Fin 2, FreeGroup (Fin r)) × (Fin 0 → Multiplicative ℤ)) :=
    { toFun := fun p => (fun j => if j.1 = 0 then p.1 else p.2, Fin.elim0)
      invFun := fun q => (q.1 0, q.1 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨f, z⟩ => by
        ext j
        · fin_cases j <;> rfl
        · exact Fin.elim0 j
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        ext j
        · fin_cases j <;> rfl
        · exact Fin.elim0 j }
  have : ∀ _ : Fin 2, Group.FG (FreeGroup (Fin r)) := fun _ => freeGroup_fg r
  obtain ⟨φ₀, hinj₀, hgroth₀, _⟩ := thm_products_embedding_and_realization_assembled
    hPro2 (fun _ : Fin 2 => FreeGroup (Fin r))
    (fun _ => FuchsianBaseModel.free r hr)
    (fun _ h => False.elim h)
    (fun _ => ⊤)
    (fun _ => ⟨Subgroup.topEquiv.trans (model_free_equiv r hr).some.symm⟩)
    (fun _ => hFreeRigid)
    G hG_RF (Φ₀.trans (completionIsoOfMulEquiv eSq))
  let φ : G →* (FreeGroup (Fin r) × FreeGroup (Fin r)) := eSq.symm.toMonoidHom.comp φ₀
  have hinj : Function.Injective φ := eSq.symm.injective.comp hinj₀
  have hgroth_φ : IsGrothendieckHom φ := isGrothendieckHom_comp_mulEquiv hgroth₀ eSq.symm
  obtain ⟨H, hH⟩ := hgen.2.2.2 G ⟨φ, hinj, hgroth_φ⟩
  exact ⟨φ, hinj, hgroth_φ, H, hH⟩

/-- **Strong Abstract Stallings–Bieri Embedding (Finitely Generated Competitors — No `SurfaceFiniteCoverInput`,
`BHMS Thm D` Needed Only for Surjectivity Under `IsFP2Q G`):** -/
theorem stallings_embedding_printed
    (hPro2 : ProTwoDetectionStmt)
    (hBHMS_A : BHMSThmAInput)
    (hBHMS_P32 : BHMSProp32_3Input)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ₀ : completion (GrpCat.of G) ≅ completion (GrpCat.of χ.ker)) :
    ∃ φ : G →* χ.ker,
      Function.Injective φ ∧
      IsGrothendieckHom φ ∧
      (BHMSThmDInput → IsFP2Q G → Function.Surjective φ) := by
  obtain ⟨φ, hinj, hgroth, honto⟩ := stallings_embedding_assembled hPro2 hs rank hrank χ
    hχ_factor_surj hFreeRigid
    (stallings_coord_ker_fg_of_bhms hBHMS_P32 hs rank χ hχ_factor_surj)
    (stallings_sep_of_bhms_bw hBHMS_A hBW_B hs rank χ hχ_factor_surj)
    (fun lam hlam => stallings_sep_of_bhms_bw hBHMS_A hBW_B hs rank lam hlam)
    G hG_RF Φ₀
  exact ⟨φ, hinj, hgroth, fun hBHMS_D hfp2 =>
    honto (fun u hu => stallings_fp2_closed_of_bhms_bw hBHMS_D hBW_B rank G hfp2 u hu)⟩

/-- **Full Printed Theorem 3.3 (Stallings–Bieri Subdirect Rigidity — No `SurfaceFiniteCoverInput`):** -/
theorem thm_stallings_printed
    (hPro2 : ProTwoDetectionStmt)
    (hBHMS_A : BHMSThmAInput)
    (hBHMS_P32 : BHMSProp32_3Input)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ) (hrank : ∀ i, 2 ≤ rank i)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hFreeRigid : ∀ i : Fin s, IndividualProfiniteRigid (FreeGroup (Fin (rank i))))
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (Φ₀ : completion (GrpCat.of G) ≅ completion (GrpCat.of χ.ker)) :
    Nonempty (G ≃* χ.ker) := by
  have : Group.FG G := isFP2Q_imp_fg hG_FP2
  obtain ⟨φ, hinj, -, honto⟩ := stallings_embedding_printed hPro2 hBHMS_A hBHMS_P32 hBW_B
    hs rank hrank χ hχ_factor_surj hFreeRigid G hG_RF Φ₀
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, honto hBHMS_D hG_FP2⟩⟩

end BridsonSeifertProfinite.Proofs
