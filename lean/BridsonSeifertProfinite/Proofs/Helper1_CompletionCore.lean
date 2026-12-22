-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
import BridsonSeifertProfinite.Proofs.Helper1_BettiCore
import BridsonSeifertProfinite.Proofs.Lemma42Main
import BridsonSeifertProfinite.Proofs.Pro2SchreierAndLemma42Core
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Working lemmas for profinite completions as compact groups -/

/-- The canonical homomorphism `X → X̂`. -/
def etaHom (X : Type) [Group X] : X →* completion (GrpCat.of X) := (eta (GrpCat.of X)).hom

/-- The continuous extension `X̂ → P` of a homomorphism `X → P` to a profinite group. -/
noncomputable def liftHom {X : Type} [Group X] {P : ProfiniteGrp.{0}} (g : X →* P) :
    completion (GrpCat.of X) →* P :=
  profHom (lift (GrpCat.ofHom g))

theorem continuous_profHom {P Q : ProfiniteGrp.{0}} (f : P ⟶ Q) : Continuous (profHom f) :=
  f.hom.continuous_toFun

theorem continuous_liftHom {X : Type} [Group X] {P : ProfiniteGrp.{0}} (g : X →* P) :
    Continuous (liftHom g) := continuous_profHom _

@[simp]
theorem liftHom_eta {X : Type} [Group X] {P : ProfiniteGrp.{0}} (g : X →* P) (x : X) :
    liftHom g (etaHom X x) = g x :=
  ConcreteCategory.congr_hom (lift_eta (G := GrpCat.of X) (P := P) (GrpCat.ofHom g)) x

theorem denseRange_etaHom (X : Type) [Group X] : DenseRange (etaHom X) :=
  denseRange (GrpCat.of X)

theorem completion_funext {X : Type} [Group X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : completion (GrpCat.of X) → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (etaHom X x) = g (etaHom X x)) : f = g :=
  (denseRange_etaHom X).equalizer hf hg (funext h)

/-- A dense homomorphism to a profinite group extends to a surjection of the completion. -/
theorem liftHom_surjective {X : Type} [Group X] {P : ProfiniteGrp.{0}} (g : X →* P)
    (hg : DenseRange g) : Function.Surjective (liftHom g) := by
  have hclosed : IsClosed (Set.range (liftHom g)) :=
    (isCompact_range (continuous_liftHom g)).isClosed
  rw [← Set.range_eq_univ, ← hclosed.closure_eq]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← hg.closure_range]
  refine closure_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨etaHom X x, liftHom_eta g x⟩

/-- Every finite-index normal subgroup is cut out by an open normal subgroup of the completion. -/
theorem exists_open_normal_comap_eta {X : Type} [Group X] (N : Subgroup X) [N.Normal]
    [N.FiniteIndex] :
    ∃ V : Subgroup (completion (GrpCat.of X)),
      V.Normal ∧ IsOpen (V : Set (completion (GrpCat.of X))) ∧ V.comap (etaHom X) = N := by
  have : Finite (X ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (X ⧸ N))
  let q : X →* PQ := QuotientGroup.mk' N
  have hdisc : DiscreteTopology PQ := ⟨rfl⟩
  refine ⟨(liftHom q).ker, inferInstance, ?_, ?_⟩
  · exact (isOpen_discrete ({1} : Set PQ)).preimage (continuous_liftHom q)
  · ext x
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, liftHom_eta]
    exact QuotientGroup.eq_one_iff x

theorem open_subset_closure_eta {X : Type} [Group X] {O : Set (completion (GrpCat.of X))}
    (hO : IsOpen O) : O ⊆ closure (etaHom X '' (etaHom X ⁻¹' O)) := by
  intro x hx
  have h1 := hO.inter_closure ⟨hx, (denseRange_etaHom X) x⟩
  refine closure_mono ?_ h1
  rintro _ ⟨hy, ⟨y, rfl⟩⟩
  exact ⟨y, hy, rfl⟩

/-- The map `Ĥ → X̂` induced by the inclusion of a subgroup. -/
noncomputable def subHat {X : Type} [Group X] (H : Subgroup X) :
    completion (GrpCat.of H) →* completion (GrpCat.of X) :=
  liftHom ((etaHom X).comp H.subtype)

theorem subHat_eta {X : Type} [Group X] (H : Subgroup X) (x : H) :
    subHat H (etaHom H x) = etaHom X x.1 := liftHom_eta _ x

theorem continuous_subHat {X : Type} [Group X] (H : Subgroup X) : Continuous (subHat H) :=
  continuous_liftHom _

theorem subHat_injective {X : Type} [Group X] (H : Subgroup X) [H.FiniteIndex] :
    Function.Injective (subHat H) := by
  have hPI : ProfiniteSubgroupInjective H := by
    intro Q _ _ φ
    obtain ⟨N, hN⟩ := finite_index_normal_core_of_subgroup_sep H Q φ
    refine ⟨X ⧸ N.toSubgroup, inferInstance, Subgroup.finite_quotient_of_finiteIndex,
      QuotientGroup.mk' N.toSubgroup, fun x hx => hN x ((QuotientGroup.eq_one_iff _).mp hx)⟩
  exact completion_map_injective_of_profiniteSubgroupInjective H hPI

theorem isClosed_range_of_continuous {K L : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    [Group L] [TopologicalSpace L] [T2Space L] (κ : K →* L) (hκ : Continuous κ) :
    IsClosed (κ.range : Set L) := by
  rw [MonoidHom.coe_range]
  exact (isCompact_range hκ).isClosed

theorem subHat_range {X : Type} [Group X] (H : Subgroup X) :
    (subHat H).range = Subgroup.topologicalClosure (H.map (etaHom X)) := by
  apply le_antisymm
  · have hpre : IsClosed ((subHat H) ⁻¹'
        (Subgroup.topologicalClosure (H.map (etaHom X)) : Set (completion (GrpCat.of X)))) :=
      (Subgroup.isClosed_topologicalClosure _).preimage (continuous_subHat H)
    rintro _ ⟨y, rfl⟩
    have hsub : closure (Set.range (etaHom H)) ⊆ (subHat H) ⁻¹'
        (Subgroup.topologicalClosure (H.map (etaHom X)) : Set (completion (GrpCat.of X))) := by
      refine closure_minimal ?_ hpre
      rintro _ ⟨h, rfl⟩
      rw [Set.mem_preimage, subHat_eta]
      exact Subgroup.le_topologicalClosure _ ⟨h.1, h.2, rfl⟩
    exact hsub ((denseRange_etaHom H) y)
  · refine Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_range_of_continuous _ (continuous_subHat H))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨etaHom H ⟨x, hx⟩, subHat_eta H _⟩

theorem subHat_range_comap {X : Type} [Group X] (O : Subgroup (completion (GrpCat.of X)))
    (hO : IsOpen (O : Set (completion (GrpCat.of X)))) :
    (subHat (O.comap (etaHom X))).range = O := by
  rw [subHat_range]
  apply le_antisymm
  · refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_of_isOpen _ hO)
    exact Subgroup.map_comap_le _ _
  · exact open_subset_closure_eta hO

theorem isOpen_subHat_range {X : Type} [Group X] (H : Subgroup X) [H.FiniteIndex] :
    IsOpen ((subHat H).range : Set (completion (GrpCat.of X))) := by
  obtain ⟨V, _, hVo, hV⟩ := exists_open_normal_comap_eta H.normalCore
  refine Subgroup.isOpen_mono (H₁ := V) ?_ hVo
  rw [subHat_range]
  refine fun x hx => closure_mono ?_ (open_subset_closure_eta hVo hx)
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y ∈ V.comap (etaHom X) := hy
  rw [hV] at hy'
  exact ⟨y, H.normalCore_le hy', rfl⟩

/-- Open subgroups pull back along dense homomorphisms with the same index. -/
theorem index_comap_of_denseRange {X T : Type*} [Group X] [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] (φ : X →* T) (hφ : DenseRange φ) (V : Subgroup T) [V.Normal]
    (hV : IsOpen (V : Set T)) : (V.comap φ).index = V.index := by
  have htop : V ⊔ φ.range = ⊤ := by
    have hopen : IsOpen ((V ⊔ φ.range : Subgroup T) : Set T) :=
      Subgroup.isOpen_mono le_sup_left hV
    have hclosed := Subgroup.isClosed_of_isOpen _ hopen
    rw [eq_top_iff]
    intro t _
    have hsub : closure (Set.range φ) ⊆ ((V ⊔ φ.range : Subgroup T) : Set T) := by
      refine closure_minimal ?_ hclosed
      rintro _ ⟨x, rfl⟩
      exact (le_sup_right : φ.range ≤ V ⊔ φ.range) ⟨x, rfl⟩
    exact hsub (hφ t)
  rw [Subgroup.index_comap, ← Subgroup.relIndex_sup_left, htop, Subgroup.relIndex_top_right]

/-- Density can be tested after an injective continuous homomorphism of compact groups. -/
theorem denseRange_of_factor {X K L : Type*} [Group X] [Group K] [TopologicalSpace K]
    [CompactSpace K] [Group L] [TopologicalSpace L] [T2Space L]
    (κ : K →* L) (hκ : Continuous κ) (hinj : Function.Injective κ) (g' : X →* K)
    (hdense : (κ.range : Set L) ⊆ closure (Set.range fun x => κ (g' x))) :
    DenseRange g' := fun y => by
  have himg : IsClosed (κ '' closure (Set.range g')) :=
    ((isClosed_closure.isCompact).image hκ).isClosed
  have hsub : closure (Set.range fun x => κ (g' x)) ⊆ κ '' closure (Set.range g') := by
    refine closure_minimal ?_ himg
    rintro _ ⟨x, rfl⟩
    exact ⟨g' x, subset_closure ⟨x, rfl⟩, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hsub (hdense ⟨y, rfl⟩)
  rwa [← hinj hzy]

/-- Factor a homomorphism through an injective homomorphism. -/
theorem exists_factor {X K L : Type*} [Group X] [Group K] [Group L]
    (κ : K →* L) (hinj : Function.Injective κ) (g : X →* L) (hrange : ∀ x, g x ∈ κ.range) :
    ∃ g' : X →* K, ∀ x, κ (g' x) = g x := by
  let e : K ≃* κ.range := MonoidHom.ofInjective hinj
  let g' : X →* K := e.symm.toMonoidHom.comp (g.codRestrict κ.range hrange)
  refine ⟨g', fun x => ?_⟩
  have : e (g' x) = ⟨g x, hrange x⟩ := e.apply_symm_apply _
  exact congrArg Subtype.val this

/-- Factor a homomorphism through an injective continuous homomorphism of compact groups. -/
theorem exists_dense_factor {X K L : Type*} [Group X] [Group K] [TopologicalSpace K]
    [CompactSpace K] [Group L] [TopologicalSpace L] [T2Space L]
    (κ : K →* L) (hκ : Continuous κ) (hinj : Function.Injective κ) (g : X →* L)
    (hrange : ∀ x, g x ∈ κ.range) (hdense : (κ.range : Set L) ⊆ closure (Set.range g)) :
    ∃ g' : X →* K, (∀ x, κ (g' x) = g x) ∧ DenseRange g' := by
  obtain ⟨g', hg'⟩ := exists_factor κ hinj g hrange
  refine ⟨g', hg', denseRange_of_factor κ hκ hinj g' ?_⟩
  rwa [show (fun x => κ (g' x)) = g from funext hg']

/-- A bijective continuous homomorphism of compact Hausdorff groups is a topological isomorphism. -/
theorem nonempty_continuousMulEquiv_of_bijective {K L : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [Group L] [TopologicalSpace L] [T2Space L] (κ : K →* L) (hκ : Continuous κ)
    (hbij : Function.Bijective κ) : Nonempty (ContinuousMulEquiv K L) := by
  let eMul : K ≃* L := MulEquiv.ofBijective κ hbij
  have hcont : Continuous eMul.toEquiv := hκ
  let eTop : K ≃ₜ L := hcont.homeoOfEquivCompactToT2 (f := eMul.toEquiv)
  exact ⟨{ eMul with
    continuous_toFun := eTop.continuous_toFun
    continuous_invFun := eTop.continuous_invFun }⟩

/-- The map of completions induced by an isomorphism of discrete groups. -/
noncomputable def isoHat {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    completion (GrpCat.of X) →* completion (GrpCat.of Y) :=
  liftHom ((etaHom Y).comp e.toMonoidHom)

theorem continuous_isoHat {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    Continuous (isoHat e) := continuous_liftHom _

theorem isoHat_eta {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (x : X) :
    isoHat e (etaHom X x) = etaHom Y (e x) := liftHom_eta _ x

theorem isoHat_symm_isoHat {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (x : completion (GrpCat.of X)) : isoHat e.symm (isoHat e x) = x := by
  have h : (fun x => isoHat e.symm (isoHat e x)) = id :=
    completion_funext ((continuous_isoHat _).comp (continuous_isoHat _)) continuous_id fun x => by
      rw [isoHat_eta, isoHat_eta, MulEquiv.symm_apply_apply]; rfl
  exact congrFun h x

theorem isoHat_bijective {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    Function.Bijective (isoHat e) :=
  ⟨Function.LeftInverse.injective (isoHat_symm_isoHat e),
    Function.RightInverse.surjective (g := isoHat e.symm) (isoHat_symm_isoHat e.symm)⟩

/-- A dense image in the completion of `Y` dominates every mod-`p` count of `Y`. -/
theorem rationalB1_le_of_liftHom_surjective {X Y : Type} [Group X] [Group.FG X]
    [Group Y] [Group.FG Y] (π : completion (GrpCat.of X) →* completion (GrpCat.of Y))
    (hπ : Continuous π) (hsurj : Function.Surjective π) :
    rationalB1 Y ≤ rationalB1 X := by
  refine rationalB1_le_of_hom_zmod_card_le X Y fun p hp => ?_
  have := finite_hom_zmod X p hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  let PZ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod p)))
  let F : (Y →* Multiplicative (ZMod p)) → (X →* Multiplicative (ZMod p)) := fun φ =>
    ((liftHom (P := PZ) φ).comp π).comp (etaHom X)
  refine Nat.card_le_card_of_injective F ?_
  intro a b hab
  have h1 : (fun x => liftHom (P := PZ) a (π x)) = fun x => liftHom (P := PZ) b (π x) :=
    completion_funext ((continuous_liftHom _).comp hπ) ((continuous_liftHom _).comp hπ)
      fun x => congrArg (fun m : X →* Multiplicative (ZMod p) => m x) hab
  apply MonoidHom.ext
  intro y
  obtain ⟨x, hx⟩ := hsurj (etaHom Y y)
  have h2 := congrFun h1 x
  simp only [hx] at h2
  rw [liftHom_eta (P := PZ) a y, liftHom_eta (P := PZ) b y] at h2
  exact h2

/-- A finite topological generating set of the open subgroup `O` of `X̂` bounds the number of
mod-`2` characters of the discrete group `X ∩ O`. -/
theorem card_hom_zmod_two_le {X : Type} [Group X] (O : Subgroup (completion (GrpCat.of X)))
    (hO : IsOpen (O : Set (completion (GrpCat.of X)))) [(O.comap (etaHom X)).FiniteIndex]
    {ι : Type} [Finite ι] (z : ι → completion (GrpCat.of X)) (hz : ∀ i, z i ∈ O)
    (hgen : O ≤ Subgroup.topologicalClosure (Subgroup.closure (Set.range z))) :
    Nat.card ((O.comap (etaHom X)) →* Multiplicative (ZMod 2)) ≤ 2 ^ Nat.card ι := by
  set H := O.comap (etaHom X)
  let PZ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod 2)))
  have hrange : (subHat H).range = O := subHat_range_comap O hO
  have hlift : ∀ i, ∃ w, subHat H w = z i := fun i => by
    have : z i ∈ (subHat H).range := by rw [hrange]; exact hz i
    exact this
  choose w hw using hlift
  let F : (H →* Multiplicative (ZMod 2)) → (ι → Multiplicative (ZMod 2)) := fun φ i =>
    liftHom (P := PZ) φ (w i)
  have hF : Function.Injective F := by
    intro a b hab
    let N : Subgroup (completion (GrpCat.of H)) :=
      MonoidHom.eqLocus (liftHom (P := PZ) a) (liftHom (P := PZ) b)
    have hNclosed : IsClosed (N : Set (completion (GrpCat.of H))) :=
      isClosed_eq (continuous_liftHom _) (continuous_liftHom _)
    have himg : IsClosed ((N.map (subHat H) : Subgroup _) : Set (completion (GrpCat.of X))) := by
      rw [Subgroup.coe_map]
      exact (hNclosed.isCompact.image (continuous_subHat H)).isClosed
    have hle : O ≤ N.map (subHat H) := by
      refine hgen.trans (Subgroup.topologicalClosure_minimal _ ?_ himg)
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, congrFun hab i, hw i⟩
    apply MonoidHom.ext
    intro x
    have hx : etaHom X x.1 ∈ N.map (subHat H) := hle x.2
    obtain ⟨n, hn, hnx⟩ := hx
    rw [← subHat_eta H x] at hnx
    have hnx' := subHat_injective H hnx
    subst hnx'
    have h2 : liftHom (P := PZ) a (etaHom H x) = liftHom (P := PZ) b (etaHom H x) := hn
    rw [liftHom_eta (P := PZ) a x, liftHom_eta (P := PZ) b x] at h2
    exact h2
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  rw [Nat.card_fun]
  have : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  rw [this]

end BridsonSeifertProfinite.Proofs
