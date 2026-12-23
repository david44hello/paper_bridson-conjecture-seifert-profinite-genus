-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.ProfiniteGrothendieckCore
public import BridsonSeifertProfinite.Proofs.Section3Main
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Real `FP₂(ℚ)` Definition, `[BHMS]` / `[BW]` Outside Inputs, and Section 3 Closure

Supplies:
1. Textbook definitions `IsFP2Q`, `IsResiduallyFree`, `IsFinitelyPresented`, and `IsProfiniteClosed`.
2. Five published outside inputs, each stated once for all groups:
   - `BHMSThmAInput` (`[BHMS Thm A]`, arXiv:1205.6175)
   - `BHMSProp32_3Input` (`[BHMS Prop 3.2(3)]`, arXiv:1205.6175)
   - `BHMSThmDInput` (`[BHMS Thm D]`, arXiv:1205.6175)
   - `BWThmBInput` (`[BW Thm B]`, arXiv:0706.4247)
   - `SurfaceResiduallyFreeInput` (`[BW pp. 1–2]`, Baumslag 1962)
3. Our own Section 3 proofs closing Theorem 3.1(c), Corollary 3.2, and all three prepared
   hypotheses of Theorem 3.3 (`Helper7_Section3FullAssembly`). -/

/-- Type `FP₂(ℚ)` (Bieri): the trivial `ℚ[G]`-module `TrivialRat G` admits an exact sequence
`P₂ → P₁ → P₀ → TrivialRat G → 0` of finitely generated projective left `ℚ[G]`-modules. -/
def IsFP2Q (G : Type) [Group G] : Prop :=
  ∃ (P₂ P₁ P₀ : Type)
    (_ : AddCommGroup P₂) (_ : AddCommGroup P₁) (_ : AddCommGroup P₀)
    (_ : Module (MonoidAlgebra ℚ G) P₂)
    (_ : Module (MonoidAlgebra ℚ G) P₁)
    (_ : Module (MonoidAlgebra ℚ G) P₀)
    (_ : Module.Finite (MonoidAlgebra ℚ G) P₂)
    (_ : Module.Finite (MonoidAlgebra ℚ G) P₁)
    (_ : Module.Finite (MonoidAlgebra ℚ G) P₀)
    (_ : Module.Projective (MonoidAlgebra ℚ G) P₂)
    (_ : Module.Projective (MonoidAlgebra ℚ G) P₁)
    (_ : Module.Projective (MonoidAlgebra ℚ G) P₀)
    (f₂ : P₂ →ₗ[MonoidAlgebra ℚ G] P₁)
    (f₁ : P₁ →ₗ[MonoidAlgebra ℚ G] P₀)
    (f₀ : P₀ →ₗ[MonoidAlgebra ℚ G] TrivialRat G),
    Function.Surjective f₀ ∧
    LinearMap.range f₁ = LinearMap.ker f₀ ∧
    LinearMap.range f₂ = LinearMap.ker f₁

/-- A group `G` is residually free if every nonidentity element survives under some homomorphism
to a finitely generated free group (equivalent to mapping nontrivially to an arbitrary free group,
since any reduced word uses finitely many letters). -/
def IsResiduallyFree (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (n : ℕ) (φ : G →* FreeGroup (Fin n)), φ g ≠ 1

/-- A group `G` is finitely presented if it is isomorphic to a `PresentedGroup` with finitely
many generators and finitely many relators. -/
def IsFinitelyPresented (G : Type) [Group G] : Prop :=
  ∃ (n m : ℕ) (rels : Fin m → FreeGroup (Fin n)),
    Nonempty (G ≃* PresentedGroup (Set.range rels))

/-- A subgroup `H ≤ D` is closed (separable) in the profinite topology of `D` if every
`x ∈ D \ H` is separated from `H` by a homomorphism to a finite group. -/
def IsProfiniteClosed {D : Type} [Group D] (H : Subgroup D) : Prop :=
  ∀ x : D, x ∉ H →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : D →* Q), ∀ y ∈ H, q y ≠ q x

/-- Pair projection `p_{ij} : (∀ k, Γ k) →* Γ i × Γ j`. -/
def piPairProj {s : ℕ} (Γ : Fin s → Type) [∀ k, Group (Γ k)] (i j : Fin s) :
    (∀ k : Fin s, Γ k) →* Γ i × Γ j :=
  (Pi.evalMonoidHom Γ i).prod (Pi.evalMonoidHom Γ j)

/-- Virtual Surjection to Pairs (VSP): for every `i ≠ j`, the image of `H` in `Γ i × Γ j`
has finite index. -/
def IsVSP {s : ℕ} {Γ : Fin s → Type} [∀ k, Group (Γ k)]
    (H : Subgroup (∀ k : Fin s, Γ k)) : Prop :=
  ∀ i j : Fin s, i ≠ j → (H.map (piPairProj Γ i j)).FiniteIndex

/-! ### Published Outside Inputs (`[BHMS]`, `[BW]`) — Stated Once for All Groups -/

/-- **`[BHMS Thm A]` (Bridson–Howie–Miller–Short, arXiv:1205.6175, Theorem A):**
A subgroup of a direct product of `s ≥ 2` finitely presented groups whose projection to every
pair of factors has finite index (VSP) is finitely presented. -/
def BHMSThmAInput : Prop :=
  ∀ {s : ℕ}, 2 ≤ s →
  ∀ (Γ : Fin s → Type) [∀ i, Group (Γ i)],
    (∀ i, IsFinitelyPresented (Γ i)) →
    ∀ (H : Subgroup (∀ i : Fin s, Γ i)),
      IsVSP H → IsFinitelyPresented H

/-- **`[BHMS Prop 3.2(3)]` (Bridson–Howie–Miller–Short, arXiv:1205.6175, Proposition 3.2(3)):**
If `H` is a VSP subgroup of a direct product of `s ≥ 2` finitely generated groups `Γ i`, then
the kernel of each coordinate projection `H → Γ i` is finitely generated. -/
def BHMSProp32_3Input : Prop :=
  ∀ {s : ℕ}, 2 ≤ s →
  ∀ (Γ : Fin s → Type) [∀ i, Group (Γ i)] [∀ i, Group.FG (Γ i)],
    ∀ (H : Subgroup (∀ i : Fin s, Γ i)),
      IsVSP H →
      ∀ i : Fin s, Group.FG ((Pi.evalMonoidHom Γ i).comp H.subtype).ker

/-- **`[BHMS Thm D]` (Bridson–Howie–Miller–Short, arXiv:1205.6175, Theorem D):**
Every finitely generated residually free group of type `FP₂(ℚ)` is finitely presented. -/
def BHMSThmDInput : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G],
    IsResiduallyFree G → IsFP2Q G → IsFinitelyPresented G

/-- **`[BW Thm B]` (Bridson–Wilton, arXiv:0706.4247, Theorem B):**
Every finitely presented subgroup of a finitely generated residually free group is closed
(separable) in the profinite topology. -/
def BWThmBInput : Prop :=
  ∀ (D : Type) [Group D] [Group.FG D],
    IsResiduallyFree D →
    ∀ (H : Subgroup D), IsFinitelyPresented H → IsProfiniteClosed H

/-- **`[BW pp. 1–2]` (Bridson–Wilton, arXiv:0706.4247, pp. 1–2; Baumslag 1962):**
Every closed orientable surface group of genus `g ≥ 2` is residually free. -/
def SurfaceResiduallyFreeInput : Prop :=
  ∀ g : ℕ, 2 ≤ g → IsResiduallyFree (OrientableSurfaceGroup g)

/-! ### Step 1: `FP₂(ℚ)` Implies `Group.FG`, Transport, and Finite-Index Inheritance -/

/-- `IsFP2Q G → Group.FG G` (Section 3, Corollary 3.2; immediate from `group_fg_of_fp1_resolution`). -/
theorem isFP2Q_imp_fg {G : Type} [Group G] (hfp2 : IsFP2Q G) : Group.FG G := by
  obtain ⟨_, P₁, P₀, _, _, _, _, _, _, _, _, _, _, _, _, _, f₁, f₀, h0, h1, _⟩ := hfp2
  exact group_fg_of_fp1_resolution G P₁ P₀ f₁ f₀ h0 h1

/-- An injective homomorphism `f : A →* B` with finite-index image has a finite right transversal:
every element of `B` is uniquely `f a * t i`. -/
private theorem exists_finite_transversal {A B : Type} [Group A] [Group B] (f : A →* B)
    (hinj : Function.Injective f) [f.range.FiniteIndex] :
    ∃ (ι : Type) (_ : Finite ι) (t : ι → B) (e : A × ι ≃ B), ∀ a i, e (a, i) = f a * t i := by
  obtain ⟨T, hT, -⟩ := f.range.exists_isComplement_right 1
  refine ⟨T, hT.finite_right, Subtype.val,
    ((MonoidHom.ofInjective hinj).toEquiv.prodCongr (Equiv.refl T)).trans
      (Equiv.ofBijective _ hT), fun a i => rfl⟩

/-- `ℚ[B]` is a finite free left `ℚ[A]`-module along an injective homomorphism `f : A →* B`
with finite-index image. -/
private theorem groupRing_finite_free {A B : Type} [Group A] [Group B] (f : A →* B)
    (hinj : Function.Injective f) [f.range.FiniteIndex]
    [Module (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B)]
    (hsmul : ∀ (a : MonoidAlgebra ℚ A) (b : MonoidAlgebra ℚ B),
      a • b = MonoidAlgebra.mapDomainRingHom ℚ f a * b) :
    Module.Finite (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B) ∧
      Module.Free (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B) := by
  obtain ⟨ι, _, t, e, he⟩ := exists_finite_transversal f hinj
  let Φ : (ι →₀ MonoidAlgebra ℚ A) →ₗ[MonoidAlgebra ℚ A] MonoidAlgebra ℚ B :=
    Finsupp.linearCombination (MonoidAlgebra ℚ A) (fun i => MonoidAlgebra.single (t i) (1 : ℚ))
  have hΦ : ∀ (i : ι) (a : A) (c : ℚ),
      Φ (Finsupp.single i (MonoidAlgebra.single a c)) = MonoidAlgebra.single (e (a, i)) c := by
    intro i a c
    rw [he, Finsupp.linearCombination_single, hsmul, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, mul_one]
  let Ψ₀ : (B →₀ ℚ) →+ (ι →₀ MonoidAlgebra ℚ A) :=
    Finsupp.liftAddHom fun b => (Finsupp.singleAddHom (e.symm b).2).comp
      (MonoidAlgebra.singleAddHom (e.symm b).1)
  let Ψ : MonoidAlgebra ℚ B →+ (ι →₀ MonoidAlgebra ℚ A) :=
    Ψ₀.comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hΨ : ∀ (b : B) (c : ℚ), Ψ (MonoidAlgebra.single b c) =
      Finsupp.single (e.symm b).2 (MonoidAlgebra.single (e.symm b).1 c) := by
    intro b c
    change Finsupp.liftAddHom _ (Finsupp.single b c) = _
    rw [Finsupp.liftAddHom_apply_single]
    rfl
  have hleft : Ψ.comp Φ.toAddMonoidHom = AddMonoidHom.id _ := by
    refine Finsupp.addHom_ext' fun i => MonoidAlgebra.addMonoidHom_ext fun a c => ?_
    change Ψ (Φ (Finsupp.single i (MonoidAlgebra.single a c))) =
      Finsupp.single i (MonoidAlgebra.single a c)
    rw [hΦ, hΨ, Equiv.symm_apply_apply]
  have hright : Φ.toAddMonoidHom.comp Ψ = AddMonoidHom.id _ := by
    refine MonoidAlgebra.addMonoidHom_ext fun b c => ?_
    change Φ (Ψ (MonoidAlgebra.single b c)) = MonoidAlgebra.single b c
    rw [hΨ, hΦ, Prod.mk.eta, Equiv.apply_symm_apply]
  let E : (ι →₀ MonoidAlgebra ℚ A) ≃ₗ[MonoidAlgebra ℚ A] MonoidAlgebra ℚ B :=
    LinearEquiv.ofBijective Φ
      ⟨Function.LeftInverse.injective (g := Ψ) (DFunLike.congr_fun hleft),
        Function.RightInverse.surjective (g := Ψ) (DFunLike.congr_fun hright)⟩
  exact ⟨Module.Finite.equiv E, Module.Free.of_equiv E⟩

/-- Restriction of scalars along a ring extension that is free as a module preserves
projectivity. -/
private theorem projective_restrict {R S P : Type} [Ring R] [Ring S] [AddCommGroup P]
    [Module S P] [Module R S] [Module R P] [IsScalarTower R S P] [IsScalarTower R S S]
    [Module.Free R S] [Module.Projective S P] : Module.Projective R P := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective S P)
  refine Module.Projective.of_split (M := P →₀ S) (s.restrictScalars R)
    ((Finsupp.linearCombination S (id : P → P)).restrictScalars R) ?_
  ext p
  exact LinearMap.congr_fun hs p

/-- The augmentation is compatible with homomorphisms of groups. -/
private theorem augmentationMap_mapDomain {A B : Type} [Group A] [Group B] (f : A →* B)
    (a : MonoidAlgebra ℚ A) :
    augmentationMap B (MonoidAlgebra.mapDomainRingHom ℚ f a) = augmentationMap A a := by
  have h : (augmentationMap B : MonoidAlgebra ℚ B →+* ℚ).toAddMonoidHom.comp
      (MonoidAlgebra.mapDomainRingHom ℚ f).toAddMonoidHom =
      (augmentationMap A : MonoidAlgebra ℚ A →+* ℚ).toAddMonoidHom := by
    refine MonoidAlgebra.addMonoidHom_ext fun g c => ?_
    change augmentationMap B (MonoidAlgebra.mapDomain f (MonoidAlgebra.single g c)) =
      augmentationMap A (MonoidAlgebra.single g c)
    rw [MonoidAlgebra.mapDomain_single, augmentationMap_single, augmentationMap_single]
  exact DFunLike.congr_fun h a

/-- `IsFP2Q` pulls back along an injective homomorphism with finite-index image: restrict a
projective resolution along the finite free extension `ℚ[A] → ℚ[B]`. -/
private theorem isFP2Q_of_injective_finiteIndex {A B : Type} [Group A] [Group B] (f : A →* B)
    (hinj : Function.Injective f) [f.range.FiniteIndex] (h : IsFP2Q B) : IsFP2Q A := by
  obtain ⟨P₂, P₁, P₀, _, _, _, _, _, _, _, _, _, _, _, _, f₂, f₁, f₀, h0, h1, h2⟩ := h
  let ρ : MonoidAlgebra ℚ A →+* MonoidAlgebra ℚ B := MonoidAlgebra.mapDomainRingHom ℚ f
  let _ : Module (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B) := Module.compHom _ ρ
  let _ : Module (MonoidAlgebra ℚ A) P₂ := Module.compHom P₂ ρ
  let _ : Module (MonoidAlgebra ℚ A) P₁ := Module.compHom P₁ ρ
  let _ : Module (MonoidAlgebra ℚ A) P₀ := Module.compHom P₀ ρ
  have : IsScalarTower (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B) (MonoidAlgebra ℚ B) :=
    ⟨fun a b c => mul_assoc (ρ a) b c⟩
  have : IsScalarTower (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B) P₂ :=
    ⟨fun a b c => mul_smul (ρ a) b c⟩
  have : IsScalarTower (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B) P₁ :=
    ⟨fun a b c => mul_smul (ρ a) b c⟩
  have : IsScalarTower (MonoidAlgebra ℚ A) (MonoidAlgebra ℚ B) P₀ :=
    ⟨fun a b c => mul_smul (ρ a) b c⟩
  obtain ⟨_, _⟩ := groupRing_finite_free f hinj fun _ _ => rfl
  let f₀' : P₀ →ₗ[MonoidAlgebra ℚ A] TrivialRat A :=
    { toFun := fun x => ⟨(f₀ x).val⟩
      map_add' := fun x y => TrivialRat.ext (by
        change (f₀ (x + y)).val = (f₀ x + f₀ y).val
        rw [map_add])
      map_smul' := fun a x => TrivialRat.ext (by
        change (f₀ (ρ a • x)).val = augmentationMap A a * (f₀ x).val
        rw [map_smul, ← augmentationMap_mapDomain f a]
        rfl) }
  have hf₀' : ∀ x (q : ℚ), f₀' x = ⟨q⟩ ↔ f₀ x = ⟨q⟩ := fun x q => by
    rw [TrivialRat.ext_iff, TrivialRat.ext_iff]
    exact Iff.rfl
  refine ⟨P₂, P₁, P₀, _, _, _, _, _, _,
    Module.Finite.trans (MonoidAlgebra ℚ B) P₂, Module.Finite.trans (MonoidAlgebra ℚ B) P₁,
    Module.Finite.trans (MonoidAlgebra ℚ B) P₀,
    projective_restrict (S := MonoidAlgebra ℚ B), projective_restrict (S := MonoidAlgebra ℚ B),
    projective_restrict (S := MonoidAlgebra ℚ B),
    f₂.restrictScalars _, f₁.restrictScalars _, f₀', ?_, ?_, ?_⟩
  · rintro ⟨q⟩
    obtain ⟨x, hx⟩ := h0 ⟨q⟩
    exact ⟨x, (hf₀' x q).mpr hx⟩
  · ext x
    exact (SetLike.ext_iff.mp h1 x).trans (hf₀' x 0).symm
  · ext x
    exact SetLike.ext_iff.mp h2 x

/-- `IsFP2Q` is preserved by group isomorphisms. -/
theorem isFP2Q_of_mulEquiv {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsFP2Q G₁) : IsFP2Q G₂ := by
  have : (e.symm : G₂ →* G₁).range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.mpr e.symm.surjective]
    infer_instance
  exact isFP2Q_of_injective_finiteIndex (e.symm : G₂ →* G₁) e.symm.injective h

/-- `IsFP2Q` passes to any finite-index subgroup `H ≤ G` by restricting a projective resolution
over `ℚ[G]` along the finite free ring extension `ℚ[H] → ℚ[G]` (indexed by right cosets). -/
theorem isFP2Q_of_finiteIndex {G : Type} [Group G]
    (hfp2 : IsFP2Q G) (H : Subgroup G) [H.FiniteIndex] : IsFP2Q H := by
  have : H.subtype.range.FiniteIndex := by
    rw [H.range_subtype]
    infer_instance
  exact isFP2Q_of_injective_finiteIndex H.subtype H.subtype_injective hfp2

/-! ### Residual Freeness and Finite Presentation Helpers -/

private theorem isResiduallyFree_of_injective {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) (hB : IsResiduallyFree B) : IsResiduallyFree A := by
  intro g hg
  obtain ⟨n, φ, hφ⟩ := hB (f g) fun h => hg (hf (h.trans (map_one f).symm))
  exact ⟨n, φ.comp f, hφ⟩

private theorem freeGroup_isResiduallyFree {n : ℕ} : IsResiduallyFree (FreeGroup (Fin n)) :=
  fun _ hg => ⟨n, MonoidHom.id _, hg⟩

private theorem int_isResiduallyFree : IsResiduallyFree (Multiplicative ℤ) := by
  refine isResiduallyFree_of_injective (zpowersHom _ (FreeGroup.of (0 : Fin 1))) ?_
    freeGroup_isResiduallyFree
  refine Function.LeftInverse.injective
    (g := FreeGroup.lift fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) fun k => ?_
  rw [zpowersHom_apply, map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, smul_eq_mul, mul_one,
    ofAdd_toAdd]

private theorem isResiduallyFree_pi {ι : Type} {A : ι → Type} [∀ i, Group (A i)]
    (h : ∀ i, IsResiduallyFree (A i)) : IsResiduallyFree (∀ i, A i) := by
  intro g hg
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
  obtain ⟨n, φ, hφ⟩ := h i (g i) hi
  exact ⟨n, φ.comp (Pi.evalMonoidHom A i), hφ⟩

private theorem isResiduallyFree_prod {A B : Type} [Group A] [Group B]
    (hA : IsResiduallyFree A) (hB : IsResiduallyFree B) : IsResiduallyFree (A × B) := by
  rintro ⟨a, b⟩ hg
  by_cases ha : a = 1
  · have hb : b ≠ 1 := fun hb => hg (Prod.ext ha hb)
    obtain ⟨n, φ, hφ⟩ := hB b hb
    exact ⟨n, φ.comp (MonoidHom.snd A B), hφ⟩
  · obtain ⟨n, φ, hφ⟩ := hA a ha
    exact ⟨n, φ.comp (MonoidHom.fst A B), hφ⟩

private theorem fuchsianBaseModel_isResiduallyFree (hSurfRF : SurfaceResiduallyFreeInput)
    (M : FuchsianBaseModel) : IsResiduallyFree M.grp := by
  cases M with
  | free r hr => exact freeGroup_isResiduallyFree (n := r)
  | surface g hg => exact hSurfRF g hg

private theorem freeGroup_isFinitelyPresented (n : ℕ) :
    IsFinitelyPresented (FreeGroup (Fin n)) := by
  refine ⟨n, 0, Fin.elim0, ⟨MulEquiv.ofBijective (PresentedGroup.mk _)
    ⟨?_, PresentedGroup.mk_surjective _⟩⟩⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  change (QuotientGroup.mk' (Subgroup.normalClosure _)).ker = ⊥
  rw [QuotientGroup.ker_mk', Set.range_eq_empty, Subgroup.normalClosure_empty]

/-- Images of injective homomorphisms from `FP₂(ℚ)` groups into f.g. residually free groups are
profinitely closed (`[BHMS Thm D]` and `[BW Thm B]`). -/
private theorem range_isProfiniteClosed_of_fp2 (hBHMS_D : BHMSThmDInput) (hBW_B : BWThmBInput)
    {G D : Type} [Group G] [Group D] [Group.FG D] (hD : IsResiduallyFree D)
    (hfp2 : IsFP2Q G) (u : G →* D) (hinj : Function.Injective u) :
    IsProfiniteClosed u.range := by
  have hfp2' : IsFP2Q u.range := isFP2Q_of_mulEquiv (MonoidHom.ofInjective hinj) hfp2
  have : Group.FG u.range := isFP2Q_imp_fg hfp2'
  exact hBW_B D hD u.range (hBHMS_D u.range
    (isResiduallyFree_of_injective u.range.subtype u.range.subtype_injective hD) hfp2')

/-- An injective Grothendieck homomorphism from an `FP₂(ℚ)` group into a f.g. group with a
residually free finite-index subgroup is surjective. -/
private theorem surjective_of_fp2_of_finiteIndex_residuallyFree
    (hBHMS_D : BHMSThmDInput) (hBW_B : BWThmBInput)
    {G D : Type} [Group G] [Group D] [Group.FG D] (hfp2 : IsFP2Q G)
    (φ : G →* D) (hinj : Function.Injective φ) (hgroth : IsGrothendieckHom φ)
    (D₀ : Subgroup D) [D₀.FiniteIndex] (hRF : IsResiduallyFree D₀) :
    Function.Surjective φ := by
  let ψ : D₀.comap φ →* D₀ :=
    (φ.comp (D₀.comap φ).subtype).codRestrict D₀ fun x => x.2
  have hψ : Function.Injective ψ := fun x y hxy =>
    Subtype.ext (hinj (congrArg Subtype.val hxy))
  have : Group.FG D₀ := Subgroup.fg_of_index_ne_zero D₀
  have hclosed : IsProfiniteClosed ψ.range :=
    range_isProfiniteClosed_of_fp2 hBHMS_D hBW_B hRF
      (isFP2Q_of_finiteIndex hfp2 (D₀.comap φ)) ψ hψ
  have hle : D₀ ≤ φ.range := by
    intro x hx
    by_contra hxφ
    obtain ⟨Q, _, _, q, hq⟩ := hclosed ⟨x, hx⟩ (by
      rintro ⟨g, hg⟩
      exact hxφ ⟨g.1, congrArg Subtype.val hg⟩)
    obtain ⟨y, ⟨g, hg⟩, hyx⟩ :=
      dense_in_finiteIndex_of_isGrothendieckHom φ hgroth D₀ Q q ⟨x, hx⟩
    have hgmem : g ∈ D₀.comap φ := by
      change φ g ∈ D₀
      rw [hg]
      exact y.2
    exact hq y ⟨⟨g, hgmem⟩, Subtype.ext hg⟩ hyx
  intro d
  obtain ⟨g, hg, h, hh, rfl⟩ := coset_meeting_of_isGrothendieckHom φ hgroth D₀ d
  exact φ.range.mul_mem hg (hle hh)

private theorem finiteIndex_pi {s : ℕ} {Γ : Fin s → Type} [∀ j, Group (Γ j)]
    (H : ∀ j, Subgroup (Γ j)) [∀ j, (H j).FiniteIndex] :
    (Subgroup.pi Set.univ H).FiniteIndex := by
  have h : Subgroup.pi Set.univ H = ⨅ j, (H j).comap (Pi.evalMonoidHom Γ j) := by
    ext x
    simp [Subgroup.mem_pi, Subgroup.mem_iInf]
  rw [h]
  exact Subgroup.finiteIndex_iInf fun j => inferInstance

/-! ### Step 2: Theorem 3.1(c) — Full Printed Surjectivity Under Real `IsFP2Q G` -/

/-- **Full Printed Theorem 3.1(c) (Surjectivity Under `IsFP2Q G`):**
Given `Γ j` f.g. with finite-index subgroup `H j ≃* (M j).grp`, `D = (∀ j, Γ j) × ℤ^b`,
an injective Grothendieck homomorphism `φ : G →* D`, and **`IsFP2Q G`**, using ONLY
`[BHMS Thm D]`, `[BW Thm B]`, and `[BW pp. 1–2]`, `φ` is surjective (`Nonempty (G ≃* D)`). -/
theorem thm_products_fp2_surjective_of_bhms_bw
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    (hSurfRF : SurfaceResiduallyFreeInput)
    {s b : ℕ}
    (Γ : Fin s → Type) [∀ j, Group (Γ j)] [∀ j, Group.FG (Γ j)]
    (M : Fin s → FuchsianBaseModel)
    (H : ∀ j : Fin s, Subgroup (Γ j)) [∀ j, (H j).FiniteIndex]
    (hH_iso : ∀ j : Fin s, Nonempty (H j ≃* (M j).grp))
    {G : Type} [Group G]
    (hfp2 : IsFP2Q G)
    (φ : G →* ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)))
    (hinj : Function.Injective φ) (hgroth : IsGrothendieckHom φ) :
    Function.Surjective φ ∧ Nonempty (G ≃* ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ))) := by
  have := finiteIndex_pi H
  let D₀ : Subgroup ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)) :=
    (Subgroup.pi Set.univ H).prod ⊤
  have : D₀.FiniteIndex := ⟨by
    rw [Subgroup.index_prod, Subgroup.index_top, mul_one]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  let toFactors : D₀ →* (∀ j : Fin s, H j) × (Fin b → Multiplicative ℤ) :=
    { toFun := fun x => (fun j => ⟨x.1.1 j, x.2.1 j (Set.mem_univ j)⟩, x.1.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hfactors : Function.Injective toFactors := by
    intro x y hxy
    have hfst := congrArg Prod.fst hxy
    have hsnd := congrArg Prod.snd hxy
    exact Subtype.ext (Prod.ext (funext fun j => congrArg Subtype.val (congrFun hfst j)) hsnd)
  have hH_RF : ∀ j, IsResiduallyFree (H j) := fun j =>
    isResiduallyFree_of_injective (hH_iso j).some.toMonoidHom (hH_iso j).some.injective
      (fuchsianBaseModel_isResiduallyFree hSurfRF (M j))
  have hRF : IsResiduallyFree D₀ :=
    isResiduallyFree_of_injective toFactors hfactors
      (isResiduallyFree_prod (isResiduallyFree_pi hH_RF)
        (isResiduallyFree_pi fun _ => int_isResiduallyFree))
  have hsurj : Function.Surjective φ :=
    surjective_of_fp2_of_finiteIndex_residuallyFree hBHMS_D hBW_B hfp2 φ hinj hgroth D₀ hRF
  exact ⟨hsurj, ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩⟩

/-! ### Step 3: Theorem 3.3 — Derivation of All Three Prepared Hypotheses from `[BHMS]` & `[BW]` -/

/-- `χ.ker` projects onto every pair of distinct factors when `3 ≤ s` and `χ` is surjective on
each factor. -/
private theorem exists_ker_pair {s : ℕ} (hs : 3 ≤ s) {Γ : Fin s → Type} [∀ i, Group (Γ i)]
    {A : Type} [Group A] (χ : (∀ i, Γ i) →* A)
    (hχ : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    {i j : Fin s} (hij : i ≠ j) (a : Γ i) (b : Γ j) :
    ∃ z : χ.ker, piPairProj Γ i j z.1 = (a, b) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin s, k ∉ ({i, j} : Finset (Fin s)) := by
    by_contra hall
    push Not at hall
    have hcard := Finset.card_le_card (fun x _ => hall x : Finset.univ ⊆ ({i, j} : Finset (Fin s)))
    have := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨c, hc⟩ := hχ k (χ (Pi.mulSingle i a * Pi.mulSingle j b))⁻¹
  refine ⟨⟨Pi.mulSingle i a * Pi.mulSingle j b * Pi.mulSingle k c, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, show χ (Pi.mulSingle k c) = _ from hc, mul_inv_cancel]
  · refine Prod.ext ?_ ?_
    · change (Pi.mulSingle i a * Pi.mulSingle j b * Pi.mulSingle k c : ∀ i, Γ i) i = a
      simp [Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_of_ne (Ne.symm hk.1)]
    · change (Pi.mulSingle i a * Pi.mulSingle j b * Pi.mulSingle k c : ∀ i, Γ i) j = b
      simp [Pi.mulSingle_eq_of_ne hij.symm, Pi.mulSingle_eq_of_ne (Ne.symm hk.2)]

/-- If `S` projects onto every pair of distinct factors, then every finite-index subgroup of `S`
virtually surjects to pairs. -/
private theorem isVSP_map_subtype {s : ℕ} {Γ : Fin s → Type} [∀ i, Group (Γ i)]
    (S : Subgroup (∀ i, Γ i))
    (hS : ∀ i j : Fin s, i ≠ j → ∀ (a : Γ i) (b : Γ j), ∃ z : S, piPairProj Γ i j z.1 = (a, b))
    (N : Subgroup S) [N.FiniteIndex] : IsVSP (N.map S.subtype) := by
  intro i j hij
  rw [Subgroup.map_map]
  exact Subgroup.FiniteIndex.map_of_surjective N fun p => hS i j hij p.1 p.2

/-- If every finite-index normal subgroup of `S` is profinitely closed in `D`, then `S` carries
its full profinite topology inside `D`. -/
private theorem profiniteSubgroupInjective_of_closed {D : Type} [Group D] (S : Subgroup D)
    (hclosed : ∀ (N : Subgroup S) [N.FiniteIndex], IsProfiniteClosed (N.map S.subtype)) :
    ProfiniteSubgroupInjective S := by
  intro Q _ _ φ
  have : Finite (S ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let I : Type := { q : Q // q ≠ 1 ∧ ∃ z : S, φ z = q }
  choose z hz using fun q : I => q.2.2
  have hzK : ∀ q : I, (z q).1 ∉ φ.ker.map S.subtype := by
    rintro q ⟨y, hy, hyz⟩
    have hyz' : y = z q := Subtype.ext hyz
    exact q.2.1 ((hz q).symm.trans (hyz' ▸ hy))
  choose F hF hFfin ψ hψ using fun q : I => hclosed φ.ker (z q).1 (hzK q)
  refine ⟨∀ q : I, F q, inferInstance, inferInstance, MonoidHom.pi ψ, fun x hx => ?_⟩
  by_contra hne
  let q : I := ⟨φ x, hne, x, rfl⟩
  have hxq : ψ q x.1 = 1 := congrFun hx q
  refine hψ q (x⁻¹ * z q : S).1 ⟨x⁻¹ * z q, ?_, rfl⟩ ?_
  · change φ (x⁻¹ * z q) = 1
    rw [map_mul, map_inv, hz q, inv_mul_cancel]
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hxq, inv_one, one_mul]

/-- Coordinate projection kernels of `χ.ker` are finitely generated (uses only `[BHMS Prop 3.2(3)]`). -/
theorem stallings_coord_ker_fg_of_bhms
    (hBHMS_P32 : BHMSProp32_3Input)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x))) :
    ∀ i : Fin s,
      Group.FG ((Pi.evalMonoidHom (fun i => FreeGroup (Fin (rank i))) i).comp χ.ker.subtype).ker := by
  have hpair := fun (i j : Fin s) (hij : i ≠ j) => exists_ker_pair hs χ hχ_factor_surj hij
  refine hBHMS_P32 (by omega) _ χ.ker ?_
  have htop := isVSP_map_subtype χ.ker hpair ⊤
  rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype] at htop

/-- `χ.ker` carries its full profinite topology inside `∏ F_{r_i}` (uses only `[BHMS Thm A]` and
`[BW Thm B]`, without `[BHMS Thm D]`). -/
theorem stallings_sep_of_bhms_bw
    (hBHMS_A : BHMSThmAInput)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x))) :
    ProfiniteSubgroupInjective χ.ker := by
  have hpair := fun (i j : Fin s) (hij : i ≠ j) => exists_ker_pair hs χ hχ_factor_surj hij
  have hD_RF : IsResiduallyFree (∀ i : Fin s, FreeGroup (Fin (rank i))) :=
    isResiduallyFree_pi fun _ => freeGroup_isResiduallyFree
  refine profiniteSubgroupInjective_of_closed χ.ker fun N _ => ?_
  exact hBW_B _ hD_RF _
    (hBHMS_A (by omega) _ (fun i => freeGroup_isFinitelyPresented (rank i)) _
      (isVSP_map_subtype χ.ker hpair N))

/-- Images of injective homomorphisms from `FP₂(ℚ)` groups into `∏ F_{r_i}` are profinitely closed
(uses `[BHMS Thm D]` and `[BW Thm B]`). -/
theorem stallings_fp2_closed_of_bhms_bw
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s : ℕ} (rank : Fin s → ℕ)
    (G : Type) [Group G] (hfp2 : IsFP2Q G)
    (u : G →* (∀ i : Fin s, FreeGroup (Fin (rank i))))
    (hu : Function.Injective u) : IsProfiniteClosed u.range :=
  range_isProfiniteClosed_of_fp2 hBHMS_D hBW_B
    (isResiduallyFree_pi fun _ => freeGroup_isResiduallyFree) hfp2 u hu

/-- **Theorem 3.3, the steps of Subsection 3.3:**
For `D = ∀ i : Fin s, FreeGroup (Fin (rank i))` (`3 ≤ s`) and `χ : D →* ℤ^m` surjective on each
factor, `S = χ.ker` projects onto every pair of factors, so `[BHMS Thm A, Prop 3.2(3), Thm D]`
and `[BW Thm B]` yield all three hypotheses needed by `Helper7_Section3FullAssembly`'s `thm_stallings_assembled`:
1. Every coordinate projection `S → F_{r_i}` has finitely generated kernel.
2. `S` inherits the full profinite topology of `D` (`ProfiniteSubgroupInjective S`).
3. For any `G` of type `IsFP2Q G` and any injective `u : G →* D`, `u.range` is profinitely
   closed in `D` (`IsProfiniteClosed u.range`). -/
theorem stallings_hypotheses_of_bhms_bw
    (hBHMS_A : BHMSThmAInput)
    (hBHMS_P32 : BHMSProp32_3Input)
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s m : ℕ} (hs : 3 ≤ s) (rank : Fin s → ℕ)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x))) :
    (∀ i : Fin s,
      Group.FG ((Pi.evalMonoidHom (fun i => FreeGroup (Fin (rank i))) i).comp χ.ker.subtype).ker) ∧
    ProfiniteSubgroupInjective χ.ker ∧
    (∀ (G : Type) [Group G], IsFP2Q G →
      ∀ (u : G →* (∀ i : Fin s, FreeGroup (Fin (rank i)))),
        Function.Injective u → IsProfiniteClosed u.range) :=
  ⟨stallings_coord_ker_fg_of_bhms hBHMS_P32 hs rank χ hχ_factor_surj,
   stallings_sep_of_bhms_bw hBHMS_A hBW_B hs rank χ hχ_factor_surj,
   fun G _ hfp2 u hu => stallings_fp2_closed_of_bhms_bw hBHMS_D hBW_B rank G hfp2 u hu⟩

/-! ### Step 4: Full Printed Corollary 3.2(a), (b), (c) (Bridson's Conjecture) -/

/-- **Corollary 3.2(a) Core (Bridson's Conjecture — Surjectivity & `Group.FG` from `IsFP2Q`):**
Note that `G` is NOT assumed finitely generated (`Group.FG G` is DERIVED from `IsFP2Q G` via
`isFP2Q_imp_fg`, matching Section 3, Corollary 3.2!), and NO surface residual-freeness input is needed
since every factor is free or `ℤ`. Takes the Theorem 3.1(a) embedding property as a hypothesis
so this module builds independently in parallel with `Helper7_Section3FullAssembly`. -/
theorem cor_bridson_conjecture_fp2_full
    (hBHMS_D : BHMSThmDInput)
    (hBW_B : BWThmBInput)
    {s b : ℕ} (r : Fin s → ℕ)
    (G : Type) [Group G] (hG_RF : IsResiduallyFinite G) (hG_FP2 : IsFP2Q G)
    (hEmbed : Group.FG G → IsResiduallyFinite G →
      ∃ φ : G →* ((∀ j : Fin s, FreeGroup (Fin (r j))) × (Fin b → Multiplicative ℤ)),
        Function.Injective φ ∧ IsGrothendieckHom φ) :
    Nonempty (G ≃* ((∀ j : Fin s, FreeGroup (Fin (r j))) × (Fin b → Multiplicative ℤ))) := by
  obtain ⟨φ, hinj, hgroth⟩ := hEmbed (isFP2Q_imp_fg hG_FP2) hG_RF
  have hRF : IsResiduallyFree
      ((∀ j : Fin s, FreeGroup (Fin (r j))) × (Fin b → Multiplicative ℤ)) :=
    isResiduallyFree_prod (isResiduallyFree_pi fun _ => freeGroup_isResiduallyFree)
      (isResiduallyFree_pi fun _ => int_isResiduallyFree)
  have hsurj : Function.Surjective φ :=
    surjective_of_fp2_of_finiteIndex_residuallyFree hBHMS_D hBW_B hG_FP2 φ hinj hgroth ⊤
      (isResiduallyFree_of_injective (Subgroup.subtype ⊤) (Subgroup.subtype_injective ⊤) hRF)
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

/-- **Corollary 3.2(b)–(c) (`F_r × F_r` Genus Countably Infinite & Grothendieck Embeddings):**
For `r ≥ 2`, using `[Bridson Thm 4.3]` (any infinite pairwise-nonisomorphic family of f.g.
Grothendieck subgroups of `F_r × F_r`), the actual isomorphism-class type `GrothSquareIsoClass r`
is countably infinite, every member has the same finite quotients as `F_r × F_r` and is f.g.
residually finite, and every f.g. group admitting a Grothendieck embedding into `F_r × F_r` is
isomorphic to some `H : GrothSquareSubgroup r`. -/
theorem cor_bridson_square_genus_full
    (r : ℕ)
    (bridsonFamily : ℕ → Subgroup (FreeGroup (Fin r) × FreeGroup (Fin r)))
    (hfg : ∀ n, (bridsonFamily n).FG)
    (hgroth : ∀ n, IsGrothendieckHom (bridsonFamily n).subtype)
    (hnoniso : ∀ m n, m ≠ n → ¬ Nonempty (bridsonFamily m ≃* bridsonFamily n)) :
    Countable (GrothSquareIsoClass r) ∧
    Infinite (GrothSquareIsoClass r) ∧
    (∀ H : GrothSquareSubgroup r,
      IsResiduallyFinite H.1 ∧
      HasSameFiniteQuotientSet H.1 (FreeGroup (Fin r) × FreeGroup (Fin r))) ∧
    (∀ (G : Type) [Group G] [Group.FG G],
      (∃ φ : G →* (FreeGroup (Fin r) × FreeGroup (Fin r)),
        Function.Injective φ ∧ IsGrothendieckHom φ) →
      ∃ H : GrothSquareSubgroup r, Nonempty (G ≃* H.1)) := by
  refine ⟨countable_grothSquareIsoClass r,
    infinite_grothSquareIsoClass_of_family r bridsonFamily hfg hgroth hnoniso,
    fun H => ⟨grothSquareSubgroup_isResiduallyFinite r H,
      grothSquareSubgroup_sameFiniteQuotients r H⟩, ?_⟩
  rintro G _ _ ⟨φ, hinj, hφ⟩
  let e : G ≃* φ.range := MonoidHom.ofInjective hinj
  have hrange : IsGrothendieckHom φ.range.subtype := by
    intro Q _ _
    have he : Function.Bijective (fun η : φ.range →* Q => η.comp e.toMonoidHom) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun η => η.comp e.symm.toMonoidHom,
        fun η => by ext x; simp, fun η => by ext x; simp⟩
    exact (Function.Bijective.of_comp_iff' he _).mp (hφ Q)
  exact ⟨⟨φ.range, (inferInstance : Group.FG φ.range), hrange⟩, ⟨e⟩⟩

end BridsonSeifertProfinite.Proofs
