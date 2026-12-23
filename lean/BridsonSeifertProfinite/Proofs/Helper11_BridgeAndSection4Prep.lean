-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.Helper3_Section4RealizeAndScale
public import BridsonSeifertProfinite.Proofs.Helper7_Section3FullAssembly
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.CategoryTheory.CofilteredSystem

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Profinite Completion Bridge, Printed Corollary 2.4, and Section 4 Cores

Proves four clean theorems (Theorems 1, 3, and 4 unconditional; Theorem 2 conditional on
`ProTwoDetectionStmt`, `SurfaceFiniteCoverInput`, and `IndividualProfiniteRigid Gamma`):
1. `completion_iso_of_sameFiniteQuotientSet` (Ribes–Zalesskii Prop 3.2.7 / DFPR 1982):
   Two finitely generated groups with the same set of finite quotients have isomorphic profinite
   completions (bridging the paper's "determined by finite quotients" with `completion G ≅ completion H`).
2. `cor_fuchsian_recovery_printed`: Printed Corollary 2.4 taking `ProTwoDetectionStmt`,
   `SurfaceFiniteCoverInput`, and `IndividualProfiniteRigid Gamma` (matching Section 3).
3. `torus_circle_bundle_rationalB1_eq_two`: For any nonzero integer `b ≠ 0`, the circle bundle
   over the torus `SeifertGroup (b, Σ₁; ∅)` (Euler number `e = -b ≠ 0`) has `rationalB1 = 2`
   (used in Subsection 4.2, Nil).
4. `seifert_mod_euler_scaling_with_ki`: Strengthened Step 3b of `Helper3_Section4RealizeAndScale` also outputting
   `∀ i, ∃ t : ZMod n, (k i : ZMod n) = κ + ((O₁.cones.get i).p : ZMod n) * t` and
   `∀ i, (((O₁.cones.get i).p : ℤ) : ZMod n) = 0 → (lam : ZMod n) * ((O₁.cones.get i).q : ZMod n) = κ * ((O₂.cones.get (σ i)).q : ZMod n)`
   (used in Subsection 4.3, Comparison over the base). -/

/-! ### Theorem 1: compatible surjections and the Hopfian property -/

/-- Evaluation of a point of the completion at a finite-index normal subgroup. -/
private def evalAt {X : Type} [Group X] (N : FiniteIndexNormalSubgroup (GrpCat.of X)) :
    completion (GrpCat.of X) →* X ⧸ N.toSubgroup where
  toFun y := y.val N
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma isOpen_evalAt_preimage {X : Type} [Group X]
    (N : FiniteIndexNormalSubgroup (GrpCat.of X)) (s : Set (X ⧸ N.toSubgroup)) :
    IsOpen (evalAt N ⁻¹' s) := by
  have hcont : Continuous (profHom ((ProfiniteGrp.limitCone (diagram (GrpCat.of X))).π.app N)) :=
    continuous_profHom _
  have hdisc : DiscreteTopology ((diagram (GrpCat.of X)).obj N) := ⟨rfl⟩
  exact (isOpen_discrete (α := (diagram (GrpCat.of X)).obj N) s).preimage hcont

private lemma isClosed_evalAt_preimage {X : Type} [Group X]
    (N : FiniteIndexNormalSubgroup (GrpCat.of X)) (s : Set (X ⧸ N.toSubgroup)) :
    IsClosed (evalAt N ⁻¹' s) :=
  ⟨isOpen_evalAt_preimage N sᶜ⟩

private lemma completion_ext {X : Type} [Group X] {y z : completion (GrpCat.of X)}
    (h : ∀ N, evalAt N y = evalAt N z) : y = z :=
  ProfiniteGrp.limit_ext _ _ _ h

/-- The inverse system of surjections from `A` onto the finite quotients of `B`. -/
private def surjSystem (A B : Type) [Group A] [Group B] :
    FiniteIndexNormalSubgroup (GrpCat.of B) ⥤ Type where
  obj N := {f : A →* B ⧸ N.toSubgroup // Function.Surjective f}
  map {N M} i := ↾fun f =>
    ⟨(QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id B) i.le).comp f.1, by
      intro y
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨a, ha⟩ := f.2 (QuotientGroup.mk b)
      exact ⟨a, by rw [MonoidHom.comp_apply, ha]; rfl⟩⟩
  map_id N := by
    ext f a
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (f.1 a)
    change QuotientGroup.map N.toSubgroup N.toSubgroup (MonoidHom.id B) (𝟙 N : N ⟶ N).le (f.1 a) =
      f.1 a
    rw [← hb]; rfl
  map_comp {N M L} i j := by
    ext f a
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (f.1 a)
    change QuotientGroup.map N.toSubgroup L.toSubgroup (MonoidHom.id B) (i ≫ j).le (f.1 a) =
      QuotientGroup.map M.toSubgroup L.toSubgroup (MonoidHom.id B) j.le
        (QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id B) i.le (f.1 a))
    rw [← hb]; rfl

/-- If every finite quotient of `B` is a quotient of the finitely generated group `A`, then the
completion of `A` maps onto the completion of `B`. -/
private lemma exists_completion_surjection (A B : Type) [Group A] [Group.FG A] [Group B]
    (h : ∀ (Q : Type) [Group Q] [Finite Q],
      (∃ f : B →* Q, Function.Surjective f) → ∃ g : A →* Q, Function.Surjective g) :
    ∃ F : completion (GrpCat.of A) →* completion (GrpCat.of B),
      Continuous F ∧ Function.Surjective F := by
  have hquot : ∀ N : FiniteIndexNormalSubgroup (GrpCat.of B), Finite (B ⧸ N.toSubgroup) :=
    fun N => Subgroup.finite_quotient_of_finiteIndex
  have hfin : ∀ N, Finite ((surjSystem A B).obj N) := fun N => by
    have := hquot N
    have := finite_hom_of_fg_finite A (B ⧸ N.toSubgroup)
    exact Subtype.finite
  have hne : ∀ N, Nonempty ((surjSystem A B).obj N) := fun N => by
    have := hquot N
    obtain ⟨g, hg⟩ := h (B ⧸ N.toSubgroup)
      ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.mk'_surjective _⟩
    exact ⟨⟨g, hg⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (surjSystem A B)
  let g : A →* completion (GrpCat.of B) :=
    { toFun := fun a => ⟨fun N => (s N).1 a, fun N M i =>
        DFunLike.congr_fun (congrArg Subtype.val (hs i)) a⟩
      map_one' := completion_ext fun N => map_one (s N).1
      map_mul' := fun a b => completion_ext fun N => map_mul (s N).1 a b }
  refine ⟨liftHom g, continuous_liftHom g, fun y => ?_⟩
  let C : FiniteIndexNormalSubgroup (GrpCat.of B) → Set (completion (GrpCat.of A)) :=
    fun N => liftHom g ⁻¹' (evalAt N ⁻¹' {evalAt N y})
  have hCcl : ∀ N, IsClosed (C N) := fun N =>
    (isClosed_evalAt_preimage N _).preimage (continuous_liftHom g)
  have hCanti : ∀ N M, N ≤ M → C N ⊆ C M := by
    intro N M hNM x hx
    have h1 : (liftHom g x).val N = y.val N := hx
    have h2 := (liftHom g x).property (homOfLE hNM)
    have h3 := y.property (homOfLE hNM)
    change (liftHom g x).val M = y.val M
    rw [← h2, ← h3, h1]
  have : Nonempty (FiniteIndexNormalSubgroup (GrpCat.of B)) := ⟨{ toSubgroup := ⊤ }⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun N M => ⟨N ⊓ M, hCanti _ _ inf_le_left, hCanti _ _ inf_le_right⟩)
    (fun N => by
      obtain ⟨a, ha⟩ := (s N).2 (evalAt N y)
      refine ⟨etaHom A a, ?_⟩
      change evalAt N (liftHom g (etaHom A a)) = evalAt N y
      rw [liftHom_eta]
      exact ha)
    (fun N => (hCcl N).isCompact) hCcl
  exact ⟨x, completion_ext fun N => Set.mem_iInter.mp hx N⟩

/-- The completion of a finitely generated group is Hopfian: a continuous surjective
endomorphism is injective. -/
private lemma completion_hopfian (A : Type) [Group A] [Group.FG A]
    (F : completion (GrpCat.of A) →* completion (GrpCat.of A)) (hF : Continuous F)
    (hsurj : Function.Surjective F) : Function.Injective F := by
  rw [injective_iff_map_eq_one]
  intro x hx
  refine completion_ext fun N => ?_
  have hquot : Finite (A ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  -- Homomorphisms to the finite quotient with open fibres; precomposition with `F` permutes them.
  let T := {ψ : completion (GrpCat.of A) →* A ⧸ N.toSubgroup // ∀ s, IsOpen (ψ ⁻¹' s)}
  have hT : Finite T := by
    have := finite_hom_of_fg_finite A (A ⧸ N.toSubgroup)
    refine Finite.of_injective (fun ψ : T => ψ.1.comp (etaHom A)) fun ψ₁ ψ₂ h => ?_
    let _ : TopologicalSpace (A ⧸ N.toSubgroup) := ⊥
    have : DiscreteTopology (A ⧸ N.toSubgroup) := ⟨rfl⟩
    exact Subtype.ext (DFunLike.coe_injective
      (completion_funext (continuous_def.mpr fun s _ => ψ₁.2 s)
        (continuous_def.mpr fun s _ => ψ₂.2 s) (DFunLike.congr_fun h)))
  let P : T → T := fun ψ => ⟨ψ.1.comp F, fun s => (ψ.2 s).preimage hF⟩
  have hP : Function.Injective P := fun ψ₁ ψ₂ h =>
    Subtype.ext ((MonoidHom.cancel_right hsurj).mp (congrArg Subtype.val h))
  obtain ⟨ψ, hψ⟩ := (Finite.injective_iff_surjective.mp hP) ⟨evalAt N, isOpen_evalAt_preimage N⟩
  have h1 : ψ.1 (F x) = evalAt N x := DFunLike.congr_fun (congrArg Subtype.val hψ) x
  rw [← h1, hx, map_one, map_one]

/-- **Theorem 1 (Unconditional DFPR / Ribes–Zalesskii Bridge):**
For any two finitely generated groups `G` and `H`, having the same set of finite quotients
(`HasSameFiniteQuotientSet G H`) implies an isomorphism of profinite completions
`completion (GrpCat.of G) ≅ completion (GrpCat.of H)`. -/
theorem completion_iso_of_sameFiniteQuotientSet
    (G H : Type) [Group G] [Group.FG G] [Group H] [Group.FG H]
    (hsame : HasSameFiniteQuotientSet G H) :
    Nonempty (completion (GrpCat.of G) ≅ completion (GrpCat.of H)) := by
  obtain ⟨F, hFc, hFs⟩ := exists_completion_surjection G H fun Q _ _ => (hsame Q).mpr
  obtain ⟨F', hFc', hFs'⟩ := exists_completion_surjection H G fun Q _ _ => (hsame Q).mp
  have hinj : Function.Injective (F'.comp F) :=
    completion_hopfian G (F'.comp F) (hFc'.comp hFc) (hFs'.comp hFs)
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_of_bijective F hFc
    ⟨Function.Injective.of_comp (f := F') hinj, hFs⟩
  exact ⟨ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e⟩

/-- Every subgroup of a profinite completion is residually finite. -/
private lemma isResiduallyFinite_of_le_completion {X : Type} [Group X]
    (A : Subgroup (completion (GrpCat.of X))) : IsResiduallyFinite A := by
  intro a ha
  have hex : ∃ N, evalAt N a.1 ≠ 1 := by
    by_contra hall
    push Not at hall
    exact ha (Subtype.ext (completion_ext hall))
  obtain ⟨N, hN⟩ := hex
  exact ⟨X ⧸ N.toSubgroup, inferInstance, Subgroup.finite_quotient_of_finiteIndex,
    (evalAt N).comp A.subtype, hN⟩

/-- **Theorem 2 (Full Printed Corollary 2.4 with `IndividualProfiniteRigid Gamma`):**
Given `Gamma` finitely generated with a finite-index subgroup `H ≃* M.grp` and
`IndividualProfiniteRigid Gamma` (`[GoelCoc Thm 1.1, GoelNonCoc Cor B]`), for any finitely
generated `G` and continuous surjection `f : completion G ⟶ completion Gamma` with topologically
finitely generated kernel, assuming ONLY `ProTwoDetectionStmt` (Lemma 2.2) and
`SurfaceFiniteCoverInput`, there exist a discrete surjection `u : G →* Gamma` and a continuous
automorphism `α` of `completion Gamma` with `û ≫ α = f` and `closure (η '' ker u) = ker f`. -/
theorem cor_fuchsian_recovery_printed
    (hPro2 : ProTwoDetectionStmt)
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
  refine cor_fuchsian_recovery_from_pro2 hPro2 G Gamma M (fun _ => hSurf) H hH_iso f hf_surj
    hker_tfg ?_
  intro discreteHom hiso
  have hFG : Group.FG discreteHom.range :=
    Group.fg_of_surjective discreteHom.rangeRestrict_surjective
  exact hRigid discreteHom.range (isResiduallyFinite_of_le_completion _)
    ⟨asIso (lift (GrpCat.ofHom discreteHom.range.subtype))⟩

/-! ### Presentation bookkeeping for orientable Seifert abelianizations -/

/-- Elements of `orientableSeifertAbRelSubgroup O` are the integral combinations
`κ • (surface relator) + ∑ i, t i • (cone relator i)`, read off in the last two coordinates. -/
private theorem exists_coeffs_of_mem_orientableSeifertAbRelSubgroup (O : SeifertSymbol)
    {x : (Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) ×
      (Fin O.cones.length → ℤ) × ℤ} (hx : x ∈ orientableSeifertAbRelSubgroup O) :
    ∃ (κ : ℤ) (t : Fin O.cones.length → ℤ),
      (∀ i, x.2.2.1 i = κ + ((O.cones.get i).p : ℤ) * t i) ∧
      x.2.2.2 = -κ * O.b + ∑ i, t i * ((O.cones.get i).q : ℤ) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | rfl
    · refine ⟨0, Pi.single i 1, fun l => ?_, ?_⟩
      · by_cases hl : l = i
        · subst hl; simp
        · simp [Pi.single_eq_of_ne hl]
      · simp [Pi.single_apply]
    · exact ⟨1, 0, fun l => by simp, by simp⟩
  | zero => exact ⟨0, 0, fun l => by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨κ, t, h1, h2⟩ := hx
    obtain ⟨κ', t', h1', h2'⟩ := hy
    refine ⟨κ + κ', t + t', fun l => ?_, ?_⟩
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, h1 l, h1' l]; ring
    · simp only [Prod.snd_add, Pi.add_apply, h2, h2', add_mul, Finset.sum_add_distrib]; ring
  | neg x _ hx =>
    obtain ⟨κ, t, h1, h2⟩ := hx
    refine ⟨-κ, -t, fun l => ?_, ?_⟩
    · simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, h1 l]; ring
    · simp only [Prod.snd_neg, Pi.neg_apply, h2, neg_mul, Finset.sum_neg_distrib]; ring

/-- The surface relation of an orientable `SeifertGroup O` in the additive abelianization. -/
private theorem orientable_ab_surface_relation (O : SeifertSymbol)
    (hO_or : O.base.isOrientable = true) :
    ∑ i, Additive.ofMul (Abelianization.of (PresentedGroup.of (.a i) : SeifertGroup O)) =
      O.b • Additive.ofMul (Abelianization.of (PresentedGroup.of .h : SeifertGroup O)) := by
  obtain ⟨e, he_h, he_a⟩ := orientable_seifertGroup_abelianization_equiv O hO_or
  apply e.injective
  have hrel : (QuotientAddGroup.mk' (orientableSeifertAbRelSubgroup O))
      (0, 0, fun _ => (1 : ℤ), -O.b) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr rfl))
  rw [map_sum, map_zsmul, he_h, Finset.sum_congr rfl fun i _ => he_a i]
  change ∑ i, (QuotientAddGroup.mk' (orientableSeifertAbRelSubgroup O)) _ =
    O.b • (QuotientAddGroup.mk' (orientableSeifertAbRelSubgroup O)) _
  rw [← map_sum, ← map_zsmul, ← sub_eq_zero, ← map_sub, ← hrel]
  congr 1
  ext l <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Pushing a relation `∑ i, a₁ i = b • h₁` through a homomorphism into a quotient `B₂ ⧸ N`. -/
private theorem combination_mem_of_quotient_hom {B₁ B₂ ι : Type*} [AddCommGroup B₁]
    [AddCommGroup B₂] [Fintype ι] (N : AddSubgroup B₂) (φ : B₁ →+ B₂ ⧸ N)
    (a₁ : ι → B₁) (h₁ : B₁) (a₂ : ι → B₂) (h₂ : B₂) (k m : ι → ℤ) (lam b : ℤ)
    (hφ_h : φ h₁ = lam • QuotientAddGroup.mk h₂)
    (hφ_a : ∀ i, φ (a₁ i) = k i • QuotientAddGroup.mk (a₂ i) + m i • QuotientAddGroup.mk h₂)
    (hrel : ∑ i, a₁ i = b • h₁) :
    ∑ i, (k i • a₂ i + m i • h₂) - b • lam • h₂ ∈ N := by
  have h1 := congrArg φ hrel
  rw [map_sum, map_zsmul, hφ_h, Finset.sum_congr rfl fun i _ => hφ_a i] at h1
  have h2 : QuotientAddGroup.mk' N (∑ i, (k i • a₂ i + m i • h₂) - b • lam • h₂) = 0 := by
    simp only [map_sub, map_sum, map_add, map_zsmul]
    exact sub_eq_zero.mpr h1
  exact (QuotientAddGroup.eq_zero_iff _).mp h2

/-- Transporting a combination divisible by `n` through a presentation `B ≃+ A ⧸ R`. -/
private theorem exists_combination_sub_nsmul_mem {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype ι] (R : AddSubgroup A) (e : B ≃+ A ⧸ R) (a : ι → B) (h : B) (α : ι → A) (η : A)
    (he_h : e h = QuotientAddGroup.mk η) (he_a : ∀ i, e (a i) = QuotientAddGroup.mk (α i))
    (n : ℕ) (k m : ι → ℤ) (c : ℤ)
    (hmem : ∑ i, (k i • a i + m i • h) - c • h ∈ AddSubgroup.map (nsmulAddMonoidHom n) ⊤) :
    ∃ w : A, ∑ i, (k i • α i + m i • η) - c • η - n • w ∈ R := by
  obtain ⟨y, -, hy⟩ := hmem
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (e y)
  refine ⟨w, (QuotientAddGroup.eq_zero_iff _).mp ?_⟩
  have h1 : n • e y = ∑ i, (k i • e (a i) + m i • e h) - c • e h := by
    rw [← map_nsmul]
    refine (congrArg e hy).trans ?_
    simp only [map_sub, map_sum, map_add, map_zsmul]
  rw [← hw, he_h, Finset.sum_congr rfl fun i _ => by rw [he_a i]] at h1
  change QuotientAddGroup.mk' R _ = 0
  simp only [map_sub, map_sum, map_add, map_zsmul, map_nsmul]
  exact sub_eq_zero.mpr h1.symm

/-- **Theorem 3 (Nil Circle Bundle Over Torus Has `rationalB1 = 2`, Subsection 4.2, Nil):**
For any nonzero integer `b ≠ 0`, the orientable Seifert symbol `T_b = (b, Σ_1; ∅)` (a circle
bundle over the 2-torus with nonzero Euler number `e = -b ≠ 0`) satisfies
`rationalB1 (SeifertGroup T_b) = 2`. -/
theorem torus_circle_bundle_rationalB1_eq_two (b : ℤ) (hb : b ≠ 0) :
    rationalB1 (SeifertGroup { b := b, base := .orientable 1, cones := [] }) = 2 := by
  let S : SeifertSymbol := { b := b, base := .orientable 1, cones := [] }
  let j₀ : Fin S.base.orientGenus := (0 : Fin 1)
  have hj : ∀ j : Fin S.base.orientGenus, j = j₀ := fun j => Subsingleton.elim (α := Fin 1) j j₀
  let L : HomToRat (SeifertGroup S) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun φ => (Multiplicative.toAdd (Additive.toMul φ (SeifertGroup.surfU S j₀)),
        Multiplicative.toAdd (Additive.toMul φ (SeifertGroup.surfV S j₀)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- The fibre class is torsion in the abelianization, so every rational character kills it.
  have hfib : ∀ φ : SeifertGroup S →* Multiplicative ℚ, φ (SeifertGroup.h S) = 1 := by
    intro φ
    have h1 := orientable_ab_surface_relation S rfl
    have h2 := congrArg (MonoidHom.toAdditiveLeft (Abelianization.lift φ)) h1
    rw [map_sum, map_zsmul] at h2
    have h3 : b • Multiplicative.toAdd (φ (SeifertGroup.h S)) = 0 :=
      h2.symm.trans (Finset.sum_eq_zero fun i _ => (show Fin 0 from i).elim0)
    exact Multiplicative.toAdd.injective ((smul_eq_zero.mp h3).resolve_left hb)
  have hL : Function.Bijective L := by
    constructor
    · intro φ ψ h
      apply Additive.toMul.injective
      refine PresentedGroup.ext fun x => ?_
      cases x with
      | h => exact (hfib _).trans (hfib _).symm
      | a i => exact (show Fin 0 from i).elim0
      | surfU j => rw [hj j]; exact congrArg (fun z => Multiplicative.ofAdd z.1) h
      | surfV j => rw [hj j]; exact congrArg (fun z => Multiplicative.ofAdd z.2) h
      | crosscap j => exact (show Fin 0 from j).elim0
    · rintro ⟨x, y⟩
      let φ : SeifertGroup S →* Multiplicative ℚ :=
        SeifertGroup.lift 1 (fun _ => 1) (fun _ => Multiplicative.ofAdd x)
          (fun _ => Multiplicative.ofAdd y) (fun _ => 1)
          (fun _ => mul_comm _ _) (fun _ => by simp) (fun _ => mul_comm _ _)
          (fun _ => mul_comm _ _) (fun _ => by simp)
          (by simp)
      have hu : φ (SeifertGroup.surfU S j₀) = Multiplicative.ofAdd x := PresentedGroup.toGroup.of _
      have hv : φ (SeifertGroup.surfV S j₀) = Multiplicative.ofAdd y := PresentedGroup.toGroup.of _
      exact ⟨Additive.ofMul φ, Prod.ext (congrArg Multiplicative.toAdd hu)
        (congrArg Multiplicative.toAdd hv)⟩
  change Module.finrank ℚ (HomToRat (SeifertGroup S)) = 2
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **Theorem 4 (Strengthened Section 4.3 Modular Cone & Euler Scaling, Subsection 4.3):**
Strengthening of `Helper3_Section4RealizeAndScale.seifert_mod_euler_scaling_of_ab_hom`:
outputs `κ : ZMod n` satisfying ALL THREE of:
1. `∀ i, ∃ t : ZMod n, (k i : ZMod n) = κ + ((O₁.cones.get i).p : ZMod n) * t`,
2. `∀ i, (((O₁.cones.get i).p : ℤ) : ZMod n) = 0 →
     (lam : ZMod n) * ((O₁.cones.get i).q : ZMod n) = κ * ((O₂.cones.get (σ i)).q : ZMod n)`,
3. `(lam : ZMod n) * (E₁ : ZMod n) = κ * (E₂ : ZMod n)`. -/
theorem seifert_mod_euler_scaling_with_ki
    (O₁ O₂ : SeifertSymbol)
    (hO₁_or : O₁.base.isOrientable = true)
    (hO₂_or : O₂.base.isOrientable = true)
    (σ : Fin O₁.cones.length ≃ Fin O₂.cones.length)
    (horders : ∀ i : Fin O₁.cones.length, (O₂.cones.get (σ i)).p = (O₁.cones.get i).p)
    (n : ℕ) (hn : 0 < n)
    (φ : Additive (Abelianization (SeifertGroup O₁)) →+
      (Additive (Abelianization (SeifertGroup O₂)) ⧸ AddSubgroup.map (nsmulAddMonoidHom n) ⊤))
    (lam : ℤ) (k m : Fin O₁.cones.length → ℤ)
    (hφ_h : φ (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₁)))) =
      lam • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₂)))))
    (hφ_a : ∀ i : Fin O₁.cones.length,
      φ (Additive.ofMul (Abelianization.of (PresentedGroup.of (.a i : SeifertGen O₁)))) =
      k i • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.a (σ i) : SeifertGen O₂)))) +
      m i • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₂)))))
    (hcone_mod : ∀ i : Fin O₁.cones.length,
      (((O₁.cones.get i).p : ℤ) * m i : ZMod n) =
        (k i : ZMod n) * ((O₂.cones.get (σ i)).q : ZMod n) -
          (lam : ZMod n) * ((O₁.cones.get i).q : ZMod n)) :
    let d : ℤ := (O₁.lcmOrders : ℤ)
    let E₁ : ℤ := d * O₁.b + ∑ i : Fin O₁.cones.length,
      ((O₁.lcmOrders / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₁.cones.get i).q : ℤ)
    let E₂ : ℤ := d * O₂.b + ∑ i : Fin O₁.cones.length,
      ((O₁.lcmOrders / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₂.cones.get (σ i)).q : ℤ)
    ∃ κ : ZMod n,
      (∀ i : Fin O₁.cones.length,
        ∃ t : ZMod n, (k i : ZMod n) = κ + ((O₁.cones.get i).p : ZMod n) * t) ∧
      (∀ i : Fin O₁.cones.length, (((O₁.cones.get i).p : ℤ) : ZMod n) = 0 →
        (lam : ZMod n) * ((O₁.cones.get i).q : ZMod n) = κ * ((O₂.cones.get (σ i)).q : ZMod n)) ∧
      (lam : ZMod n) * (E₁ : ZMod n) = κ * (E₂ : ZMod n) := by
  intro d E₁ E₂
  have _ := hn
  obtain ⟨e, he_h, he_a⟩ := orientable_seifertGroup_abelianization_equiv O₂ hO₂_or
  -- Push the surface relation of `O₁` through `φ`, then transport it to the free-module model.
  have hmem := combination_mem_of_quotient_hom _ φ _ _ _ _ k m lam O₁.b hφ_h hφ_a
    (orientable_ab_surface_relation O₁ hO₁_or)
  rw [smul_smul] at hmem
  obtain ⟨w, hrel⟩ := exists_combination_sub_nsmul_mem _ e _ _ _ _ he_h (fun i => he_a (σ i))
    n k m (O₁.b * lam) hmem
  obtain ⟨κ, t, hk, hb⟩ := exists_coeffs_of_mem_orientableSeifertAbRelSubgroup O₂ hrel
  have hk' : ∀ i, (k i : ZMod n) = (κ : ZMod n) +
      ((O₁.cones.get i).p : ZMod n) * (t (σ i) : ZMod n) := by
    intro i
    have h1 := congrArg (Int.cast : ℤ → ZMod n) (hk (σ i))
    rw [horders i] at h1
    simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply] using h1
  have hb' : (∑ i, (m i : ZMod n)) - (lam : ZMod n) * (O₁.b : ZMod n) =
      -(κ : ZMod n) * (O₂.b : ZMod n) +
        ∑ i, (t (σ i) : ZMod n) * ((O₂.cones.get (σ i)).q : ZMod n) := by
    have h1 := congrArg (Int.cast : ℤ → ZMod n) hb
    rw [← Equiv.sum_comp σ] at h1
    simp [Prod.snd_sum] at h1
    linear_combination h1
  have hfinal := seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.1
    (fun i => (O₁.cones.get i).p) (fun i => (O₁.cones.get i).q)
    (fun i => (O₂.cones.get (σ i)).q) (fun i => (m i : ZMod n)) (fun i => (k i : ZMod n))
    (fun i => (t (σ i) : ZMod n)) (O₁.b : ZMod n) (O₂.b : ZMod n) (lam : ZMod n) (κ : ZMod n)
    O₁.lcmOrders (fun i => dvd_lcmOrders_of_mem (List.get_mem _ _))
    (fun i => by simpa using hcone_mod i) hk' hb'
  refine ⟨(κ : ZMod n), fun i => ⟨(t (σ i) : ZMod n), hk' i⟩, fun i hp => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hfinal.1 i
    rw [Int.cast_natCast] at hp
    exact sub_eq_zero.mp (hs.trans (by rw [hp, zero_mul]))
  · simp only [E₁, E₂, d, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    exact hfinal.2

end BridsonSeifertProfinite.Proofs
