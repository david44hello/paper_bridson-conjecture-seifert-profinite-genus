-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Pro2SchreierAndLemma42Core
public import BridsonSeifertProfinite.Proofs.Theorem21TowerCore
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import BridsonSeifertProfinite.Proofs.Helper1_BettiCore
import BridsonSeifertProfinite.Proofs.Helper1_TowerCore
import BridsonSeifertProfinite.Proofs.Lemma42Main
import BridsonSeifertProfinite.Proofs.Section2Main
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Filter Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 1: Closing Theorem 2.1 (Kernel Density) & Corollary 2.4 (Fuchsian Recovery)
from ONLY Lemma 2.2 (`ProTwoDetection`) and `[GoelCoc Thm 1.1, GoelNonCoc Cor B]` -/

/-- A discrete model `M` is either a nonabelian free group `FreeGroup (Fin r)` (`r ≥ 2`, `δ = 0`)
or a closed orientable surface group `OrientableSurfaceGroup g` (`g ≥ 2`, `δ = 1`, `r = 2g`). -/
inductive FuchsianBaseModel where
  | free (r : ℕ) (hr : 2 ≤ r)
  | surface (g : ℕ) (hg : 2 ≤ g)

def FuchsianBaseModel.grp : FuchsianBaseModel → Type
  | .free r _ => FreeGroup (Fin r)
  | .surface g _ => OrientableSurfaceGroup g

instance instGroupFuchsianBaseModel (M : FuchsianBaseModel) : Group M.grp := by
  cases M <;> unfold FuchsianBaseModel.grp <;> infer_instance

def FuchsianBaseModel.delta : FuchsianBaseModel → ℕ
  | .free _ _ => 0
  | .surface _ _ => 1

def FuchsianBaseModel.abRank : FuchsianBaseModel → ℕ
  | .free r _ => r
  | .surface g _ => 2 * g

def FuchsianBaseModel.IsSurface : FuchsianBaseModel → Prop
  | .free _ _ => False
  | .surface _ _ => True

/-- **Pro-2 detection statement (printed Lemma 2.2):**
For a discrete model `M` (nonabelian finite-rank free or genus `≥ 2` closed orientable surface)
and a finitely generated subgroup `A ≤ completion (GrpCat.of M.grp)` whose completion surjects
onto `completion (GrpCat.of M.grp)` with topologically finitely generated kernel, the map from
`A` to the maximal pro-2 quotient of `completion (GrpCat.of M.grp)` is injective — equivalently,
every nonidentity `a ∈ A` survives in some finite 2-group continuous quotient of
`completion (GrpCat.of M.grp)`. -/
def ProTwoDetectionStmt : Prop :=
  ∀ (M : FuchsianBaseModel) (A : Subgroup (completion (GrpCat.of M.grp)))
    [Group.FG A],
    (∃ (G : Type) (_ : Group G) (_ : Group.FG G)
      (f : completion (GrpCat.of G) ⟶ completion (GrpCat.of M.grp)),
      Function.Surjective (profHom f) ∧
      (∃ S : Finset (completion (GrpCat.of G)),
        (∀ s ∈ S, s ∈ (profHom f).ker) ∧
        Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker) ∧
      ((profHom f).comp (eta (GrpCat.of G)).hom).range = A) →
    ∀ a : A, a ≠ 1 →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (t : ℕ),
        Nat.card Q = 2 ^ t ∧
        ∃ (q : completion (GrpCat.of M.grp) →* Q),
          IsOpen (q.ker : Set (completion (GrpCat.of M.grp))) ∧ q a.1 ≠ 1

/-- **Step 1 (Rational vs mod-2 first Betti number for f.g. groups):**
For every finitely generated group `H` with `Nat.card (H →* Multiplicative (ZMod 2)) = 2 ^ b2`,
`rationalB1 H ≤ b2`. -/
theorem rationalB1_le_b1F2_of_fg {H : Type} [Group H] [Group.FG H]
    (b2 : ℕ) (hb2 : Nat.card (H →* Multiplicative (ZMod 2)) = 2 ^ b2) :
    rationalB1 H ≤ b2 :=
  rationalB1_le_of_hom_zmod_two_card H b2 hb2

/-- **Step 2 (Rational Betti lower bound from surjective profinite completion):**
If `A` and `M` are finitely generated groups and there is a continuous surjection
`completion (GrpCat.of A) →* completion (GrpCat.of M)` (equivalently, `A` maps into `M̂` with
dense image), then `rationalB1 M ≤ rationalB1 A`. -/
theorem rationalB1_le_of_profinite_surj {A M : Type} [Group A] [Group.FG A]
    [Group M] [Group.FG M]
    (π : completion (GrpCat.of A) ⟶ completion (GrpCat.of M))
    (hsurj : Function.Surjective (profHom π)) :
    rationalB1 M ≤ rationalB1 A :=
  rationalB1_le_of_liftHom_surjective (profHom π) (continuous_profHom π) hsurj

/-- **Textbook finite-cover classification for closed orientable surfaces:**
Every finite-index subgroup `H` of `OrientableSurfaceGroup g` (`g ≥ 2`) is isomorphic to
`OrientableSurfaceGroup (1 + H.index * (g - 1))`. (For nonabelian free groups, the analogous
result is ALREADY proved 100% unconditionally in `Lemma42Main.finiteIndex_subgroup_freeGroup_iso`
+ `Theorem21TowerCore.schreier_rationalB1_freeGroup`!) -/
def SurfaceFiniteCoverInput : Prop :=
  ∀ (g : ℕ) (_ : 2 ≤ g) (H : Subgroup (OrientableSurfaceGroup g)) [H.FiniteIndex],
    Nonempty (H ≃* OrientableSurfaceGroup (1 + H.index * (g - 1)))

/-! #### Facts about the two families of models -/

theorem model_free_equiv (r : ℕ) (hr : 2 ≤ r) :
    Nonempty ((FuchsianBaseModel.free r hr).grp ≃* FreeGroup (Fin r)) :=
  ⟨{ toFun := fun x => x
     invFun := fun x => x
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }⟩

theorem model_surface_equiv (g : ℕ) (hg : 2 ≤ g) :
    Nonempty ((FuchsianBaseModel.surface g hg).grp ≃* OrientableSurfaceGroup g) :=
  ⟨{ toFun := fun x => x
     invFun := fun x => x
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }⟩

theorem card_orientableSurfaceGen (g : ℕ) : Nat.card (OrientableSurfaceGen g) = 2 * g := by
  let e : OrientableSurfaceGen g ≃ Fin g ⊕ Fin g :=
    { toFun := fun x => match x with | .a j => Sum.inl j | .b j => Sum.inr j
      invFun := fun x => match x with | .inl j => .a j | .inr j => .b j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin, two_mul]

theorem finite_orientableSurfaceGen (g : ℕ) (hg : 1 ≤ g) : Finite (OrientableSurfaceGen g) :=
  Nat.finite_of_card_ne_zero (by rw [card_orientableSurfaceGen]; omega)

theorem lift_orientableSurfaceRelator {K : Type} [CommGroup K] (g : ℕ)
    (v : OrientableSurfaceGen g → K) : FreeGroup.lift v (orientableSurfaceRelator g) = 1 := by
  rw [orientableSurfaceRelator, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
  simp [mul_comm]

/-- Characters of a surface group are arbitrary functions on the standard generators. -/
theorem nonempty_surface_hom_equiv {K : Type} [CommGroup K] (g : ℕ) :
    Nonempty ((OrientableSurfaceGroup g →* K) ≃ (OrientableSurfaceGen g → K)) :=
  ⟨{ toFun := fun φ x => φ (PresentedGroup.of x)
     invFun := fun v => PresentedGroup.toGroup (f := v) (by
       rintro _ rfl
       exact lift_orientableSurfaceRelator g v)
     left_inv := fun φ => PresentedGroup.ext fun x => by simp
     right_inv := fun v => funext fun x => by simp }⟩

theorem model_hom_card (M : FuchsianBaseModel) :
    Nat.card (M.grp →* Multiplicative (ZMod 2)) = 2 ^ M.abRank := by
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  cases M with
  | free r hr =>
    obtain ⟨e⟩ := model_free_equiv r hr
    rw [Nat.card_congr (e.monoidHomCongrLeftEquiv.trans FreeGroup.lift.symm), Nat.card_fun, h2,
      Nat.card_fin]
    rfl
  | surface g hg =>
    obtain ⟨e⟩ := model_surface_equiv g hg
    obtain ⟨e'⟩ := nonempty_surface_hom_equiv (K := Multiplicative (ZMod 2)) g
    have := finite_orientableSurfaceGen g (by omega)
    rw [Nat.card_congr (e.monoidHomCongrLeftEquiv.trans e'), Nat.card_fun, h2,
      card_orientableSurfaceGen]
    rfl

theorem model_generators (M : FuchsianBaseModel) :
    ∃ z : Fin M.abRank → M.grp, Subgroup.closure (Set.range z) = ⊤ := by
  cases M with
  | free r hr =>
    obtain ⟨e⟩ := model_free_equiv r hr
    refine ⟨fun i : Fin r => e.symm (FreeGroup.of i), ?_⟩
    have h1 := congrArg (Subgroup.map e.symm.toMonoidHom) (FreeGroup.closure_range_of (Fin r))
    rw [MonoidHom.map_closure, ← Set.range_comp,
      Subgroup.map_top_of_surjective _ e.symm.surjective] at h1
    exact h1
  | surface g hg =>
    obtain ⟨e⟩ := model_surface_equiv g hg
    have := finite_orientableSurfaceGen g (by omega)
    let w : Fin (2 * g) ≃ OrientableSurfaceGen g :=
      (Finite.equivFinOfCardEq (card_orientableSurfaceGen g)).symm
    refine ⟨fun i : Fin (2 * g) => e.symm (PresentedGroup.of (w i)), ?_⟩
    have h1 := congrArg (Subgroup.map e.symm.toMonoidHom)
      (PresentedGroup.closure_range_of ({orientableSurfaceRelator g} : Set _))
    rw [MonoidHom.map_closure, ← Set.range_comp,
      Subgroup.map_top_of_surjective _ e.symm.surjective, ← w.surjective.range_comp] at h1
    exact h1

theorem model_fg (M : FuchsianBaseModel) : Group.FG M.grp := by
  obtain ⟨z, hz⟩ := model_generators M
  exact Group.fg_iff.mpr ⟨_, hz, Set.finite_range z⟩

theorem betti_growth_congr {X Y : Type} [Group X] [Group.FG X] [Group Y] (e : X ≃* Y) (c d : ℕ)
    (h : ∀ (N : Subgroup Y) [N.Normal] [N.FiniteIndex], c + d * N.index ≤ rationalB1 N)
    (N : Subgroup X) [hN : N.Normal] [N.FiniteIndex] : c + d * N.index ≤ rationalB1 N := by
  have h1 : (N.map e.toMonoidHom).Normal := hN.map _ e.surjective
  have hidx : (N.map e.toMonoidHom).index = N.index := Subgroup.index_map_equiv N e
  have h2 : (N.map e.toMonoidHom).FiniteIndex :=
    ⟨by rw [hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have h3 := h (N.map e.toMonoidHom)
  have h4 : rationalB1 N = rationalB1 (N.map e.toMonoidHom) := rationalB1_congr (e.subgroupMap N)
  rw [hidx, ← h4] at h3
  exact h3

theorem model_growth (M : FuchsianBaseModel) (N : Subgroup M.grp) [N.Normal] [N.FiniteIndex] :
    1 + M.delta + (M.abRank - 1 - M.delta) * N.index ≤ rationalB1 N := by
  have := model_fg M
  refine betti_growth_congr (MulEquiv.refl M.grp) _ _ ?_ N
  cases M with
  | free r hr =>
    obtain ⟨e⟩ := model_free_equiv r hr
    refine fun N => betti_growth_congr e (1 + 0) (r - 1 - 0) ?_ N
    intro N _ _
    exact (schreier_rationalB1_freeGroup (by omega) N).ge
  | surface g hg =>
    obtain ⟨e⟩ := model_surface_equiv g hg
    refine fun N => betti_growth_congr e (1 + 1) (2 * g - 1 - 1) ?_ N
    intro N _ _
    exact riemann_hurwitz_rationalB1_surface (by omega) N

theorem rationalB1_freeGroup (n : ℕ) : rationalB1 (FreeGroup (Fin n)) = n := by
  let L : HomToRat (FreeGroup (Fin n)) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun φ i => Multiplicative.toAdd (Additive.toMul φ (FreeGroup.of i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro a b hab
      apply Additive.toMul.injective
      apply FreeGroup.ext_hom
      intro i
      exact congrArg Multiplicative.ofAdd (congrFun hab i)
    · intro v
      refine ⟨Additive.ofMul (FreeGroup.lift fun i => Multiplicative.ofAdd (v i)), funext fun i => ?_⟩
      change Multiplicative.toAdd (FreeGroup.lift (fun i => Multiplicative.ofAdd (v i))
        (FreeGroup.of i)) = v i
      rw [FreeGroup.lift_apply_of]
      rfl
  unfold rationalB1
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_fin_fun]

theorem exists_normal_of_index {X : Type} [Group X] (k : ℕ) (hk : 0 < k)
    (φ : X →* Multiplicative (ZMod k)) (x : X) (hx : φ x = Multiplicative.ofAdd 1) :
    ∃ N : Subgroup X, N.Normal ∧ N.FiniteIndex ∧ N.index = k := by
  have : NeZero k := ⟨hk.ne'⟩
  have hsurj : Function.Surjective φ := fun y => by
    refine ⟨x ^ (Multiplicative.toAdd y).val, ?_⟩
    rw [map_pow, hx, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  have hidx : φ.ker.index = k := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
    exact Nat.card_zmod k
  exact ⟨φ.ker, inferInstance, ⟨by rw [hidx]; exact hk.ne'⟩, hidx⟩

theorem model_exists_large_normal (M : FuchsianBaseModel) (k : ℕ) (hk : 0 < k) :
    ∃ N : Subgroup M.grp, N.Normal ∧ N.FiniteIndex ∧ N.index = k := by
  cases M with
  | free r hr =>
    obtain ⟨e⟩ := model_free_equiv r hr
    exact exists_normal_of_index k hk
      ((FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ZMod k)).comp e.toMonoidHom)
      (e.symm (FreeGroup.of ⟨0, by omega⟩)) (by simp)
  | surface g hg =>
    obtain ⟨e⟩ := model_surface_equiv g hg
    obtain ⟨e'⟩ := nonempty_surface_hom_equiv (K := Multiplicative (ZMod k)) g
    let φ : OrientableSurfaceGroup g →* Multiplicative (ZMod k) :=
      PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ZMod k)) (by
        rintro _ rfl
        exact lift_orientableSurfaceRelator g _)
    exact exists_normal_of_index k hk (φ.comp e.toMonoidHom)
      (e.symm (PresentedGroup.of (.a ⟨0, by omega⟩))) (by simp [φ])

/-- Finite-index subgroups of a model are models, with the Euler characteristic multiplied by
the index. `SurfaceFiniteCoverInput` is only required when `M` is a surface model. -/
theorem model_finite_cover {M : FuchsianBaseModel}
    (hSurf : M.IsSurface → SurfaceFiniteCoverInput)
    (M₀ : Subgroup M.grp) [hn : M₀.Normal] [M₀.FiniteIndex] :
    ∃ M' : FuchsianBaseModel, M'.delta = M.delta ∧
      M'.abRank = 1 + M.delta + M₀.index * (M.abRank - 1 - M.delta) ∧
      Nonempty (M₀ ≃* M'.grp) := by
  have hpos : 0 < M₀.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  cases M with
  | free r hr =>
    obtain ⟨e⟩ := model_free_equiv r hr
    have h1 : (M₀.map e.toMonoidHom).Normal := hn.map _ e.surjective
    have hidx : (M₀.map e.toMonoidHom).index = M₀.index := Subgroup.index_map_equiv M₀ e
    have h2 : (M₀.map e.toMonoidHom).FiniteIndex := ⟨by rw [hidx]; exact hpos.ne'⟩
    obtain ⟨r₀, ⟨e₀⟩⟩ := finiteIndex_subgroup_freeGroup_iso r (M₀.map e.toMonoidHom)
    have hr₀ : r₀ = 1 + M₀.index * (r - 1) := by
      rw [← rationalB1_freeGroup r₀, ← rationalB1_congr e₀,
        schreier_rationalB1_freeGroup (by omega), hidx, mul_comm]
    have h3 : 1 ≤ M₀.index * (r - 1) := Nat.mul_pos hpos (by omega)
    obtain ⟨e₁⟩ := model_free_equiv r₀ (by omega)
    exact ⟨.free r₀ (by omega), rfl, by simpa [FuchsianBaseModel.abRank,
      FuchsianBaseModel.delta] using hr₀, ⟨((e.subgroupMap M₀).trans e₀).trans e₁.symm⟩⟩
  | surface g hg =>
    obtain ⟨e⟩ := model_surface_equiv g hg
    have hidx : (M₀.map e.toMonoidHom).index = M₀.index := Subgroup.index_map_equiv M₀ e
    have h2 : (M₀.map e.toMonoidHom).FiniteIndex := ⟨by rw [hidx]; exact hpos.ne'⟩
    obtain ⟨e₀⟩ := hSurf trivial g hg (M₀.map e.toMonoidHom)
    rw [hidx] at e₀
    have h3 : 1 ≤ M₀.index * (g - 1) := Nat.mul_pos hpos (by omega)
    obtain ⟨e₁⟩ := model_surface_equiv (1 + M₀.index * (g - 1)) (by omega)
    refine ⟨.surface (1 + M₀.index * (g - 1)) (by omega), rfl, ?_,
      ⟨((e.subgroupMap M₀).trans e₀).trans e₁.symm⟩⟩
    change 2 * (1 + M₀.index * (g - 1)) = 1 + 1 + M₀.index * (2 * g - 1 - 1)
    have h4 : 2 * g - 1 - 1 = 2 * (g - 1) := by omega
    rw [h4]
    ring

/-- **Step 3 (Open finite-index cover with admissible model & Betti bounds):**
Given `M : FuchsianBaseModel`, an open normal subgroup `W` of `completion (GrpCat.of M.grp)`,
and a threshold `K₀ : ℕ` (plus `SurfaceFiniteCoverInput` for the surface branch; free branch is
100% unconditional), there exists a finite-index normal subgroup `M₀ ◁ M.grp` with
`K₀ ≤ M₀.index`, an admissible model `M' : FuchsianBaseModel` with `M'.delta = M.delta` and
`M'.abRank = 1 + M.delta + M₀.index * (M.abRank - 1 - M.delta)`, and an isomorphism `M₀ ≃* M'.grp`
such that:
1. `Subgroup.topologicalClosure (M₀.map (eta (GrpCat.of M.grp)).hom) ≤ W`,
2. `Nat.card (M₀ →* Multiplicative (ZMod 2)) = 2 ^ M'.abRank`,
3. for every finite-index normal subgroup `N ◁ M₀` (normal in `M₀`, NOT requiring normality in `M`),
   `1 + M.delta + (M'.abRank - 1 - M.delta) * N.index ≤ rationalB1 N`. -/
theorem exists_large_normal_cover_with_betti_bound
    (M : FuchsianBaseModel)
    (hSurf : M.IsSurface → SurfaceFiniteCoverInput)
    (W : Subgroup (completion (GrpCat.of M.grp))) [W.Normal]
    (hW_open : IsOpen (W : Set (completion (GrpCat.of M.grp))))
    (K₀ : ℕ) :
    ∃ (M₀ : Subgroup M.grp) (_ : M₀.Normal) (_ : M₀.FiniteIndex)
      (M' : FuchsianBaseModel),
      K₀ ≤ M₀.index ∧
      M'.delta = M.delta ∧
      M'.abRank = 1 + M.delta + M₀.index * (M.abRank - 1 - M.delta) ∧
      Nonempty (M₀ ≃* M'.grp) ∧
      Subgroup.topologicalClosure (M₀.map (eta (GrpCat.of M.grp)).hom) ≤ W ∧
      Nat.card (M₀ →* Multiplicative (ZMod 2)) = 2 ^ M'.abRank ∧
      (∀ (N : Subgroup M₀) [N.Normal] [N.FiniteIndex],
        1 + M.delta + (M'.abRank - 1 - M.delta) * N.index ≤ rationalB1 N) := by
  obtain ⟨M₂, hM₂n, hM₂f, hM₂i⟩ := model_exists_large_normal M (K₀ + 1) (Nat.succ_pos _)
  have hWq : Finite (completion (GrpCat.of M.grp) ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW_open
  have hWf : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let M₁ : Subgroup M.grp := W.comap (etaHom M.grp)
  have hM₁n : M₁.Normal := inferInstance
  have hM₁f : M₁.FiniteIndex := inferInstance
  have hn : (M₁ ⊓ M₂).Normal := inferInstance
  have hf : (M₁ ⊓ M₂).FiniteIndex := inferInstance
  obtain ⟨M', hδ, hr, ⟨e⟩⟩ := model_finite_cover hSurf (M₁ ⊓ M₂)
  have := model_fg M
  refine ⟨M₁ ⊓ M₂, hn, hf, M', ?_, hδ, hr, ⟨e⟩, ?_, ?_, ?_⟩
  · have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hf.index_ne_zero)
      (Subgroup.index_dvd_of_le (inf_le_right : M₁ ⊓ M₂ ≤ M₂))
    omega
  · refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_of_isOpen _ hW_open)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  · rw [Nat.card_congr e.monoidHomCongrLeftEquiv, model_hom_card]
  · intro N _ _
    rw [← hδ]
    exact betti_growth_congr e _ _ (fun N => model_growth M' N) N

/-! #### Pro-2 detection transported to the trace of a finitely generated dense subgroup -/

/-- Let `κ : M̂₀ → P` be an injective continuous homomorphism with open image, `M₀ ≃* M'.grp`, and let
`f : Ĝ → P` be a continuous homomorphism with topologically finitely generated kernel whose image
contains `κ(M̂₀)`. Every nonidentity element of `G` landing in `κ(M̂₀)` is detected there by an open
normal subgroup of 2-power index. -/
theorem detect_trace_of_pro2 (hPro2 : ProTwoDetectionStmt)
    {G M₀ : Type} [Group G] [Group.FG G] [Group M₀] {P : ProfiniteGrp.{0}}
    (f : completion (GrpCat.of G) ⟶ P) (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker)
    (M' : FuchsianBaseModel) (e : M₀ ≃* M'.grp)
    (κ : completion (GrpCat.of M₀) →* P) (hκc : Continuous κ) (hκi : Function.Injective κ)
    (hκo : IsOpen (κ.range : Set P))
    (y : completion (GrpCat.of M₀)) (hy1 : y ≠ 1) (g : G) (hg : κ y = profHom f (etaHom G g)) :
    ∃ V : Subgroup (completion (GrpCat.of M₀)), V.Normal ∧
      IsOpen (V : Set (completion (GrpCat.of M₀))) ∧ (∃ t, V.index = 2 ^ t) ∧ y ∉ V := by
  obtain ⟨S, hS, hSc⟩ := hker_tfg
  have hfc : Continuous (profHom f) := continuous_profHom f
  -- The open subgroup `O = f⁻¹(κ(M̂₀))` and its trace `G₀` on `G`.
  let O : Subgroup (completion (GrpCat.of G)) := κ.range.comap (profHom f)
  have hO : IsOpen (O : Set (completion (GrpCat.of G))) := hκo.preimage hfc
  have hOq : Finite (completion (GrpCat.of G) ⧸ O) := Subgroup.quotient_finite_of_isOpen O hO
  have hOf : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let G₀ : Subgroup G := O.comap (etaHom G)
  have hG₀f : G₀.FiniteIndex := inferInstance
  have hG₀fg : Group.FG G₀ := inferInstance
  have hrange : (subHat G₀).range = O := subHat_range_comap O hO
  obtain ⟨g₁, hg₁⟩ := exists_factor κ hκi (((profHom f).comp (etaHom G)).comp G₀.subtype)
    (fun x => x.2)
  have hg₁d : DenseRange g₁ := by
    refine denseRange_of_factor κ hκc hκi g₁ ?_
    rintro p hp
    obtain ⟨w, hw⟩ := hf_surj p
    have hwO : w ∈ O := by change profHom f w ∈ κ.range; rw [hw]; exact hp
    have h1 := map_mem_closure hfc (open_subset_closure_eta hO hwO)
      (t := Set.range fun x => κ (g₁ x)) (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, hg₁ ⟨x, hx⟩⟩)
    rwa [hw] at h1
  let g₂ : G₀ →* completion (GrpCat.of M'.grp) := (isoHat e).comp g₁
  have hg₂d : DenseRange g₂ :=
    (isoHat_bijective e).2.denseRange.comp hg₁d (continuous_isoHat e)
  -- `f` restricted to `Ĝ₀` is `κ` composed with the extension of `g₁`.
  have hcomm : ∀ x, κ (liftHom g₁ x) = profHom f (subHat G₀ x) := congrFun
    (completion_funext (hκc.comp (continuous_liftHom g₁)) (hfc.comp (continuous_subHat G₀))
      fun x => by
        rw [liftHom_eta, subHat_eta]
        exact hg₁ x)
  have hiso : ∀ x, liftHom g₂ x = isoHat e (liftHom g₁ x) := congrFun
    (completion_funext (continuous_liftHom g₂) ((continuous_isoHat e).comp (continuous_liftHom g₁))
      fun x => by
        rw [liftHom_eta, liftHom_eta]
        rfl)
  have hkerO : (profHom f).ker ≤ O := fun x hx => by
    change profHom f x ∈ κ.range
    rw [MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _
  have hker : ∀ x, x ∈ (liftHom g₂).ker ↔ subHat G₀ x ∈ (profHom f).ker := fun x => by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hiso, ← hcomm,
      map_eq_one_iff _ (isoHat_bijective e).1, map_eq_one_iff _ hκi]
  have hinj₀ := subHat_injective G₀
  let S₀ : Finset (completion (GrpCat.of G₀)) := S.preimage (subHat G₀) hinj₀.injOn
  have hS₀ : ∀ s ∈ S₀, s ∈ (liftHom g₂).ker := fun s hs =>
    (hker s).mpr (hS _ (Finset.mem_preimage.mp hs))
  have hS₀c : Subgroup.topologicalClosure (Subgroup.closure (S₀ : Set _)) = (liftHom g₂).ker := by
    apply le_antisymm
    · refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr hS₀) ?_
      exact isClosed_singleton.preimage (continuous_liftHom g₂)
    · intro x hx
      let R : Subgroup (completion (GrpCat.of G₀)) :=
        Subgroup.topologicalClosure (Subgroup.closure (S₀ : Set _))
      have hRc : IsClosed ((R.map (subHat G₀) : Subgroup _) : Set (completion (GrpCat.of G))) := by
        rw [Subgroup.coe_map]
        exact ((Subgroup.isClosed_topologicalClosure _).isCompact.image
          (continuous_subHat G₀)).isClosed
      have hle : (profHom f).ker ≤ R.map (subHat G₀) := by
        rw [← hSc]
        refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_) hRc
        intro s hs
        have hsO : s ∈ (subHat G₀).range := by rw [hrange]; exact hkerO (hS s hs)
        obtain ⟨s', rfl⟩ := hsO
        exact ⟨s', Subgroup.le_topologicalClosure _
          (Subgroup.subset_closure (Finset.mem_preimage.mpr hs)), rfl⟩
      obtain ⟨x', hx', hxx'⟩ := hle ((hker x).mp hx)
      rwa [← hinj₀ hxx']
  -- Apply the detection statement to the image of `G₀`.
  have hAfg : Group.FG ((profHom (lift (GrpCat.ofHom g₂))).comp (eta (GrpCat.of G₀)).hom).range :=
    Group.fg_of_surjective (MonoidHom.rangeRestrict_surjective _)
  have hgG₀ : g ∈ G₀ := ⟨y, hg⟩
  have hyg : g₁ ⟨g, hgG₀⟩ = y := hκi ((hg₁ ⟨g, hgG₀⟩).trans hg.symm)
  have hval : ((profHom (lift (GrpCat.ofHom g₂))).comp (eta (GrpCat.of G₀)).hom) ⟨g, hgG₀⟩ =
      isoHat e y := by
    refine (liftHom_eta g₂ ⟨g, hgG₀⟩).trans ?_
    change isoHat e (g₁ ⟨g, hgG₀⟩) = _
    rw [hyg]
  obtain ⟨Q, _, _, t, hQ, q, hqo, hq⟩ := hPro2 M'
    ((profHom (lift (GrpCat.ofHom g₂))).comp (eta (GrpCat.of G₀)).hom).range
    ⟨G₀, inferInstance, hG₀fg, lift (GrpCat.ofHom g₂), liftHom_surjective g₂ hg₂d,
      ⟨S₀, hS₀, hS₀c⟩, rfl⟩ ⟨isoHat e y, ⟨⟨g, hgG₀⟩, hval⟩⟩ (fun h => by
        have h1 : isoHat e y = 1 := congrArg Subtype.val h
        exact hy1 ((map_eq_one_iff _ (isoHat_bijective e).1).mp h1))
  refine ⟨(q.comp (isoHat e)).ker, inferInstance, ?_, ?_, hq⟩
  · exact hqo.preimage (continuous_isoHat e)
  · have hdvd : (q.comp (isoHat e)).ker.index ∣ 2 ^ t := by
      rw [Subgroup.index_ker, ← hQ]
      exact Subgroup.card_subgroup_dvd_card _
    obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨c, hc⟩

/-- The natural map from the completion of the discrete image is injective. -/
theorem naturalMap_ker_eq_bot_from_pro2
    (hPro2 : ProTwoDetectionStmt)
    (G : Type) [Group G] [Group.FG G] (P : ProfiniteGrp.{0})
    (f : completion (GrpCat.of G) ⟶ P) (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker)
    (M : FuchsianBaseModel)
    (hSurf : M.IsSurface → SurfaceFiniteCoverInput)
    (P_open : Subgroup P) (hP_open : IsOpen (P_open : Set P))
    (hP_model : Nonempty (ContinuousMulEquiv P_open (completion (GrpCat.of M.grp)))) :
    (liftHom (((profHom f).comp (etaHom G)).range.subtype)).ker = ⊥ := by
  have hfc : Continuous (profHom f) := continuous_profHom f
  set dh : G →* P := (profHom f).comp (etaHom G) with hdh
  let A : Subgroup P := dh.range
  have hAfg : Group.FG A := Group.fg_of_surjective dh.rangeRestrict_surjective
  let π : completion (GrpCat.of A) →* P := liftHom A.subtype
  have hπc : Continuous π := continuous_liftHom _
  have hπη : ∀ a : A, π (etaHom A a) = a.1 := fun a => liftHom_eta _ a
  change π.ker = ⊥
  by_contra hC
  obtain ⟨c, hc, hc1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hC).imp fun c hc => And.intro c.2
    (fun h : c.1 = 1 => hc (Subtype.ext h))
  obtain ⟨U₀, hU₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := (c : completion (GrpCat.of A)))) (fun h => hc1 h.symm)
  let U : Subgroup (completion (GrpCat.of A)) := U₀.toSubgroup
  have hUn : U.Normal := inferInstance
  have hUo : IsOpen (U : Set (completion (GrpCat.of A))) := U₀.isOpen'
  have hcU : (c : completion (GrpCat.of A)) ∉ U := fun h => hU₀ h rfl
  have hUcl := Subgroup.isClosed_of_isOpen _ hUo
  have hUq : Finite (completion (GrpCat.of A) ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  have hUf : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- `Ĝ → Â → P`.
  let qh : completion (GrpCat.of G) →* completion (GrpCat.of A) :=
    liftHom ((etaHom A).comp dh.rangeRestrict)
  have hqc : Continuous qh := continuous_liftHom _
  have hπq : ∀ x, π (qh x) = profHom f x := congrFun
    (completion_funext (hπc.comp hqc) hfc fun x => by
      rw [liftHom_eta]
      exact hπη _)
  have hqs : Function.Surjective qh := liftHom_surjective _ (by
    unfold DenseRange
    rw [MonoidHom.coe_comp, dh.rangeRestrict_surjective.range_comp]
    exact denseRange_etaHom A)
  have hπs : Function.Surjective π := fun p => by
    obtain ⟨x, hx⟩ := hf_surj p
    exact ⟨qh x, (hπq x).trans hx⟩
  -- A finite set `SE` topologically generating `ker π ∩ U`.
  obtain ⟨S, hS, hSc⟩ := id hker_tfg
  let DC : Subgroup (completion (GrpCat.of A)) := Subgroup.closure (qh '' (S : Set _))
  have hCle : π.ker ≤ DC.topologicalClosure := by
    intro x hx
    obtain ⟨w, rfl⟩ := hqs x
    have hw : w ∈ (profHom f).ker := by
      rw [MonoidHom.mem_ker, ← hπq]; exact hx
    rw [← hSc] at hw
    refine map_mem_closure hqc hw fun v hv => ?_
    change qh v ∈ DC
    have h1 : (Subgroup.closure (S : Set (completion (GrpCat.of G)))).map qh = DC :=
      MonoidHom.map_closure _ _
    rw [← h1]
    exact ⟨v, hv, rfl⟩
  have hSfin : Finite (qh '' (S : Set (completion (GrpCat.of G)))) :=
    (S.finite_toSet.image qh)
  have hDCfg : Group.FG DC := Group.closure_finite_fg _
  have hDE : ∃ SE : Finset (completion (GrpCat.of A)),
      Subgroup.closure (SE : Set (completion (GrpCat.of A))) = U ⊓ DC := by
    have hfg : Group.FG (U.subgroupOf DC) := inferInstance
    obtain ⟨T, hT, hTf⟩ := Group.fg_iff.mp hfg
    let i := DC.subtype.comp (U.subgroupOf DC).subtype
    refine ⟨(hTf.image i).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, ← MonoidHom.map_closure, hT]
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y.2, y.1.2⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨⟨x, hx2⟩, hx1⟩, Subgroup.mem_top _, rfl⟩
  obtain ⟨SE, hSE⟩ := hDE
  have hCU : ∀ x, x ∈ π.ker → x ∈ U →
      x ∈ Subgroup.topologicalClosure (Subgroup.closure (SE : Set _)) := fun x hx hxU => by
    rw [hSE]
    exact hUo.inter_closure ⟨hxU, hCle hx⟩
  -- The open normal subgroup `π(U)` of `P`, pulled back to `M̂`.
  let PU : Subgroup P := U.map π
  have hPUn : PU.Normal := hUn.map π hπs
  have hPUcl : IsClosed (PU : Set P) := by
    rw [Subgroup.coe_map]; exact (hUcl.isCompact.image hπc).isClosed
  have hPUf : PU.FiniteIndex :=
    ⟨fun h0 => hUf.index_ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_map_dvd U hπs))⟩
  have hPUo : IsOpen (PU : Set P) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hPUcl
  obtain ⟨ε⟩ := hP_model
  let ζ : completion (GrpCat.of M.grp) →* P := P_open.subtype.comp ε.symm.toMonoidHom
  have hζc : Continuous ζ := continuous_subtype_val.comp ε.symm.continuous_toFun
  have hζi : Function.Injective ζ := Subtype.val_injective.comp ε.symm.injective
  have hζo : IsOpenMap ζ := hP_open.isOpenMap_subtype_val.comp ε.symm.toHomeomorph.isOpenMap
  let W : Subgroup (completion (GrpCat.of M.grp)) := PU.comap ζ
  have hWn : W.Normal := inferInstance
  obtain ⟨M₀, _, hM₀f, M', hidx, hδ, hr', ⟨e⟩, hclW, -, hgrow⟩ :=
    exists_large_normal_cover_with_betti_bound M hSurf W (hPUo.preimage hζc)
      (Nat.card SE + 2 + M.delta)
  have hMfg := model_fg M
  -- `κ : M̂₀ → P` with open image `P₀ ≤ π(U)`.
  let κ : completion (GrpCat.of M₀) →* P := ζ.comp (subHat M₀)
  have hκc : Continuous κ := hζc.comp (continuous_subHat M₀)
  have hκi : Function.Injective κ := hζi.comp (subHat_injective M₀)
  have hκo : IsOpen (κ.range : Set P) := by
    have h1 : (κ.range : Set P) = ζ '' ((subHat M₀).range : Set _) := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    rw [h1]
    exact hζo _ (isOpen_subHat_range M₀)
  have hκU : κ.range ≤ PU := by
    rintro _ ⟨x, rfl⟩
    have h1 : subHat M₀ x ∈ (subHat M₀).range := ⟨x, rfl⟩
    rw [subHat_range] at h1
    exact hclW h1
  let O₀ : Subgroup (completion (GrpCat.of A)) := κ.range.comap π
  have hO₀o : IsOpen (O₀ : Set (completion (GrpCat.of A))) := hκo.preimage hπc
  have hO₀q : Finite (completion (GrpCat.of A) ⧸ O₀) := Subgroup.quotient_finite_of_isOpen O₀ hO₀o
  have hO₀f : O₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let A₀ : Subgroup A := O₀.comap (etaHom A)
  have hA₀f : A₀.FiniteIndex := inferInstance
  have hA₀fg : Group.FG A₀ := inferInstance
  have hA₀mem : ∀ a : A, a ∈ A₀ ↔ a.1 ∈ κ.range := fun a => by
    change π (etaHom A a) ∈ κ.range ↔ _
    rw [hπη]
  obtain ⟨j, hj⟩ := exists_factor κ hκi (A.subtype.comp A₀.subtype)
    (fun a => (hA₀mem a.1).mp a.2)
  have hj' : ∀ a : A₀, κ (j a) = a.1.1 := hj
  -- `O = U ∩ π⁻¹(P₀)` and its trace `B ◁ A₀`.
  let O : Subgroup (completion (GrpCat.of A)) := U ⊓ O₀
  have hOo : IsOpen (O : Set (completion (GrpCat.of A))) := hUo.inter hO₀o
  have hOf : O.FiniteIndex := inferInstance
  have hOA : O.comap (etaHom A) ≤ A₀ := Subgroup.comap_mono inf_le_right
  let B : Subgroup A₀ := U.comap ((etaHom A).comp A₀.subtype)
  have hBeq : (O.comap (etaHom A)).subgroupOf A₀ = B := by
    ext a
    exact ⟨fun h => h.1, fun h => ⟨h, a.2⟩⟩
  have hBf : B.FiniteIndex := inferInstance
  have hBn : B.Normal := inferInstance
  have hBne1 : B.index ≠ 1 := fun h1 => by
    have hBtop : B = ⊤ := Subgroup.index_eq_one.mp h1
    refine hcU ?_
    have hcO₀ : (c : completion (GrpCat.of A)) ∈ O₀ := by
      change π c ∈ κ.range
      rw [MonoidHom.mem_ker.mp hc]
      exact Subgroup.one_mem _
    refine closure_minimal ?_ hUcl (open_subset_closure_eta hO₀o hcO₀)
    rintro _ ⟨a, ha, rfl⟩
    have h2 : (⟨a, ha⟩ : A₀) ∈ B := by rw [hBtop]; exact Subgroup.mem_top _
    exact h2
  have hBge : 2 ≤ B.index := by
    have := hBf.index_ne_zero
    omega
  have hOP : ∀ p ∈ κ.range, ∃ u ∈ O, π u = p := fun p hp => by
    obtain ⟨u, hu, rfl⟩ := hκU hp
    exact ⟨u, ⟨hu, hp⟩, rfl⟩
  have hBd : DenseRange (j.comp B.subtype) := by
    refine denseRange_of_factor κ hκc hκi _ ?_
    intro p hp
    obtain ⟨u, hu, rfl⟩ := hOP p hp
    refine map_mem_closure hπc (open_subset_closure_eta hOo hu) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨⟨a, ha.2⟩, ha.1⟩, ?_⟩
    rw [hπη]
    exact hj' ⟨a, ha.2⟩
  -- Topological generators of `O`: `SE` together with lifts of generators of `M₀`.
  obtain ⟨z, hz⟩ := model_generators M'
  have hu : ∀ i, ∃ u ∈ O, π u = κ (etaHom M₀ (e.symm (z i))) := fun i => hOP _ ⟨_, rfl⟩
  choose u huO huπ using hu
  let v : SE ⊕ Fin M'.abRank → completion (GrpCat.of A) := Sum.elim Subtype.val u
  have hSEO : ∀ s ∈ SE, s ∈ U ∧ s ∈ π.ker := fun s hs => by
    have h1 : s ∈ U ⊓ DC := hSE ▸ Subgroup.subset_closure hs
    refine ⟨h1.1, ?_⟩
    have h2 : DC ≤ π.ker := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      change π (qh w) = 1
      rw [hπq]
      exact hS w hw
    exact h2 h1.2
  have hkerO₀ : π.ker ≤ O₀ := fun x hx => by
    change π x ∈ κ.range
    rw [MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _
  have hvO : ∀ i, v i ∈ O := fun i => by
    rcases i with s | i
    · exact ⟨(hSEO s.1 s.2).1, hkerO₀ (hSEO s.1 s.2).2⟩
    · exact huO i
  let N : Subgroup (completion (GrpCat.of A)) :=
    Subgroup.topologicalClosure (Subgroup.closure (Set.range v))
  have hNU : N ≤ U := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr (by
    rintro _ ⟨i, rfl⟩
    exact (hvO i).1)) hUcl
  have hNcl : IsClosed (N : Set (completion (GrpCat.of A))) := Subgroup.isClosed_topologicalClosure _
  have hκN : κ.range ≤ N.map π := by
    have hcl : IsClosed ((N.map π : Subgroup P) : Set P) := by
      rw [Subgroup.coe_map]; exact (hNcl.isCompact.image hπc).isClosed
    have hD : ∀ d : M₀, κ (etaHom M₀ d) ∈ N.map π := by
      have h1 : (Subgroup.closure (Set.range z)).map e.symm.toMonoidHom ≤
          (N.map π).comap (κ.comp (etaHom M₀)) := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨u i, Subgroup.le_topologicalClosure _
          (Subgroup.subset_closure ⟨Sum.inr i, rfl⟩), huπ i⟩
      rw [hz, Subgroup.map_top_of_surjective _ e.symm.surjective] at h1
      exact fun d => h1 (Subgroup.mem_top d)
    rintro _ ⟨x, rfl⟩
    refine closure_minimal ?_ hcl
      (map_mem_closure hκc (denseRange_etaHom M₀ x) (t := Set.range fun d => κ (etaHom M₀ d)) ?_)
    · rintro _ ⟨d, rfl⟩; exact hD d
    · rintro _ ⟨d, rfl⟩; exact ⟨d, rfl⟩
  have hgen : O ≤ N := by
    intro x hx
    obtain ⟨n, hn, hnx⟩ := hκN hx.2
    have h1 : x * n⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hnx, mul_inv_cancel]
    have h2 : x * n⁻¹ ∈ U := U.mul_mem hx.1 (U.inv_mem (hNU hn))
    have h3 : Subgroup.topologicalClosure (Subgroup.closure (SE : Set _)) ≤ N :=
      Subgroup.topologicalClosure_mono (Subgroup.closure_mono fun s hs => ⟨Sum.inl ⟨s, hs⟩, rfl⟩)
    have h4 := N.mul_mem (h3 (hCU _ h1 h2)) hn
    rwa [inv_mul_cancel_right] at h4
  have hBfg : Group.FG B := inferInstance
  obtain ⟨bB, hbB⟩ := exists_hom_zmod_two_card B
  have hbB_le : bB ≤ Nat.card SE + M'.abRank := by
    have h1 := card_hom_zmod_two_le O hOo v hvO hgen
    have eB : B ≃* O.comap (etaHom A) :=
      (MulEquiv.subgroupCongr hBeq.symm).trans (Subgroup.subgroupOfEquivOfLe hOA)
    rw [← Nat.card_congr eB.monoidHomCongrLeftEquiv, hbB, Nat.card_sum, Nat.card_fin] at h1
    exact (Nat.pow_le_pow_iff_right (by omega)).mp h1
  have hM₀fg : Group.FG M₀ := inferInstance
  refine tower_core_contradiction j ?_ B hBge hBd bB hbB M.delta (M'.abRank - 1 - M.delta) ?_ hgrow
  · intro a ha
    obtain ⟨g, hg⟩ := a.1.2
    refine detect_trace_of_pro2 hPro2 f hf_surj hker_tfg M' e κ hκc hκi hκo (j a) (fun h => ha ?_) g
      ((hj' a).trans hg.symm)
    have h1 := hj' a
    rw [h, map_one] at h1
    exact Subtype.ext (Subtype.ext h1.symm)
  · have h1 : 1 ≤ M.abRank - 1 - M.delta := by
      cases M with
      | free r hr => change 1 ≤ r - 1 - 0; omega
      | surface g hg => change 1 ≤ 2 * g - 1 - 1; omega
    have h2 : Nat.card SE + 2 + M.delta ≤ M₀.index * (M.abRank - 1 - M.delta) :=
      hidx.trans (Nat.le_mul_of_pos_right _ h1)
    have h3 : 2 * (M'.abRank - 1 - M.delta) ≤ B.index * (M'.abRank - 1 - M.delta) :=
      Nat.mul_le_mul_right _ hBge
    omega

/-- **Step 4 (Full Printed Theorem 2.1 — Kernel Density from Lemma 2.2 + textbook surface covers):**
Let `G` be finitely generated, `f : Ĝ ↠ P` a continuous epimorphism with topologically
finitely generated kernel, and suppose `P` has an open subgroup continuously isomorphic to
`completion (GrpCat.of M.grp)` for some `M : FuchsianBaseModel` (nonabelian finite-rank free
or genus `≥ 2` closed orientable surface). Assuming `ProTwoDetectionStmt` (Lemma 2.2) and
`SurfaceFiniteCoverInput` (only used when `M` is a surface group), the discrete image
`A = ((profHom f).comp (eta (GrpCat.of G)).hom).range` satisfies:
1. `(profHom (lift (GrpCat.ofHom A.subtype))).ker = ⊥`,
2. `CategoryTheory.IsIso (lift (GrpCat.ofHom A.subtype))`,
3. `closure (etaFn (GrpCat.of G) '' ((profHom f).comp (eta (GrpCat.of G)).hom).ker) = (profHom f).ker`. -/
theorem thm_kernel_density_from_pro2
    (hPro2 : ProTwoDetectionStmt)
    (G : Type) [Group G] [Group.FG G]
    (P : ProfiniteGrp.{0})
    (f : completion (GrpCat.of G) ⟶ P)
    (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker)
    (M : FuchsianBaseModel)
    (hSurf : M.IsSurface → SurfaceFiniteCoverInput)
    (P_open : Subgroup P) (hP_open : IsOpen (P_open : Set P))
    (hP_model : Nonempty (ContinuousMulEquiv P_open (completion (GrpCat.of M.grp)))) :
    let discreteHom : G →* P := (profHom f).comp (eta (GrpCat.of G)).hom
    let naturalMap : completion (GrpCat.of discreteHom.range) ⟶ P :=
      lift (GrpCat.ofHom discreteHom.range.subtype)
    (profHom naturalMap).ker = ⊥ ∧
    CategoryTheory.IsIso naturalMap ∧
    closure (etaFn (GrpCat.of G) '' (discreteHom.ker : Set G)) =
      ((profHom f).ker : Set (completion (GrpCat.of G))) := by
  have hC := naturalMap_ker_eq_bot_from_pro2 hPro2 G P f hf_surj hker_tfg M hSurf P_open hP_open
    hP_model
  let K : KernelDensitySystem G P :=
    { f := f
      hf_surj := hf_surj
      δ := 0
      hδ_le := by omega
      r := 2
      hr_pos := by omega
      hcover_and_presentation := fun hne => absurd hC hne }
  exact thm_kernel_density K

/-- **Step 5 (Corollary 2.4 Core — Fuchsian Quotient Recovery from `ProTwoDetectionStmt`,
optional `SurfaceFiniteCoverInput` on surface models, and pointwise recognition `hrecognize`):** -/
theorem cor_fuchsian_recovery_from_pro2
    (hPro2 : ProTwoDetectionStmt)
    (G Gamma : Type) [Group G] [Group.FG G] [Group Gamma]
    (M : FuchsianBaseModel)
    (hSurf : M.IsSurface → SurfaceFiniteCoverInput)
    (H : Subgroup Gamma) [H.FiniteIndex] (hH_iso : Nonempty (H ≃* M.grp))
    (f : completion (GrpCat.of G) ⟶ completion (GrpCat.of Gamma))
    (hf_surj : Function.Surjective (profHom f))
    (hker_tfg : ∃ S : Finset (completion (GrpCat.of G)),
      (∀ s ∈ S, s ∈ (profHom f).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom f).ker)
    (hrecognize :
      let discreteHom : G →* completion (GrpCat.of Gamma) :=
        (profHom f).comp (eta (GrpCat.of G)).hom
      CategoryTheory.IsIso (lift (GrpCat.ofHom discreteHom.range.subtype)) →
      Nonempty (discreteHom.range ≃* Gamma)) :
    ∃ (u : G →* Gamma)
      (α : completion (GrpCat.of Gamma) ≅ completion (GrpCat.of Gamma)),
      Function.Surjective u ∧
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫ α.hom = f ∧
      closure (etaFn (GrpCat.of G) '' (u.ker : Set G)) =
        ((profHom f).ker : Set (completion (GrpCat.of G))) := by
  obtain ⟨e⟩ := hH_iso
  -- `Γ̂` has the open subgroup `cl(H) ≃ Ĥ ≃ M̂`.
  let ρ : completion (GrpCat.of H) →* (subHat H).range := (subHat H).rangeRestrict
  have hρc : Continuous ρ := (continuous_subHat H).subtype_mk _
  obtain ⟨eρ⟩ := nonempty_continuousMulEquiv_of_bijective ρ hρc
    ⟨fun a b hab => subHat_injective H (congrArg Subtype.val hab),
      (subHat H).rangeRestrict_surjective⟩
  obtain ⟨eM⟩ := nonempty_continuousMulEquiv_of_bijective (isoHat e) (continuous_isoHat e)
    (isoHat_bijective e)
  have hC := naturalMap_ker_eq_bot_from_pro2 hPro2 G (completion (GrpCat.of Gamma)) f hf_surj
    hker_tfg M hSurf (subHat H).range (isOpen_subHat_range H) ⟨eρ.symm.trans eM⟩
  let F : FuchsianRecoverySystem G Gamma :=
    { kd :=
        { f := f
          hf_surj := hf_surj
          δ := 0
          hδ_le := by omega
          r := 2
          hr_pos := by omega
          hcover_and_presentation := fun hne => absurd hC hne }
      isCocompact := false
      hδ_match := rfl
      hrecognize_iso := hrecognize }
  exact cor_fuchsian_recovery F

end BridsonSeifertProfinite.Proofs
