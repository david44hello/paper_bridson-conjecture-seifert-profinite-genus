-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Section5
import BridsonSeifertProfinite.Proofs.Helper1_BettiCore
import BridsonSeifertProfinite.Proofs.ProfiniteGrothendieckCore
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Section 4 (Abelianization, Flat, Nil, Euclidean Max Finite)

Proves four completely unconditional Section 4 cores (Subsections 4.2–4.3):
1. `abelianization_iso_of_sameFiniteQuotientSet`: f.g. groups with the same finite quotients have
   isomorphic abelianizations (used in Flat `[Platycosms Table 6]` and Nil).
2. `flat_lattice_recognition`: Flat geometry lattice & action recognition (Subsection 4.2, Flat).
3. `nil_lattice_and_base_recognition`: Nil geometry lattice rank-2, `Â ≅ B̂`, and `cl(K) = H`
   (Subsection 4.2, Nil).
4. `euclidean_max_finite_subgroups_conj`: Euclidean base maximal finite subgroup conjugacy
   transfer between `B` and `B̂` (Subsection 4.3, Euclidean base). -/

/-! ### Finite abelian groups are determined by their homomorphism counts -/

private lemma card_surj_eq (A B : Type) [Group A] [Group B] [Finite A] [Finite B]
    (h : ∀ (Q : Type) [CommGroup Q] [Finite Q], Nat.card (A →* Q) = Nat.card (B →* Q)) :
    ∀ (n : ℕ) (Q : Type) [CommGroup Q] [Finite Q], Nat.card Q = n →
      Nat.card {f : A →* Q // Function.Surjective f} =
        Nat.card {f : B →* Q // Function.Surjective f} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q _ _ hQ
    let _ : Fintype (Subgroup Q) := Fintype.ofFinite _
    have hsplit : ∀ (X : Type) [Group X] [Finite X], Nat.card (X →* Q) =
        ∑ K : Subgroup Q, Nat.card {f : X →* K // Function.Surjective f} := by
      intro X _ _
      have : ∀ K : Subgroup Q, Finite {f : X →* K // Function.Surjective f} := fun K =>
        Finite.of_injective (fun f => (f.1 : X → K)) fun f g hfg =>
          Subtype.ext (DFunLike.coe_injective hfg)
      rw [← Nat.card_sigma]
      refine Nat.card_congr
        { toFun := fun f => ⟨f.range, f.rangeRestrict, f.rangeRestrict_surjective⟩
          invFun := fun s => s.1.subtype.comp s.2.1
          left_inv := fun f => rfl
          right_inv := ?_ }
      rintro ⟨K, f, hf⟩
      have hK : (K.subtype.comp f).range = K := by
        rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf, ← MonoidHom.range_eq_map,
          Subgroup.range_subtype]
      refine Sigma.ext hK ?_
      have key : ∀ (K' : Subgroup Q) (_ : K' = K) (g : {g : X →* K' // Function.Surjective g}),
          (∀ x, (g.1 x : Q) = f x) →
          HEq g (⟨f, hf⟩ : {g : X →* K // Function.Surjective g}) := by
        rintro K' rfl g hg
        exact heq_of_eq (Subtype.ext (MonoidHom.ext fun x => Subtype.ext (hg x)))
      exact key _ hK _ fun x => rfl
    have htop : ∀ (X : Type) [Group X],
        Nat.card {f : X →* (⊤ : Subgroup Q) // Function.Surjective f} =
          Nat.card {f : X →* Q // Function.Surjective f} := by
      intro X _
      let E : (⊤ : Subgroup Q) ≃* Q := Subgroup.topEquiv
      refine Nat.card_congr
        { toFun := fun f => ⟨E.toMonoidHom.comp f.1, E.surjective.comp f.2⟩
          invFun := fun f => ⟨E.symm.toMonoidHom.comp f.1, E.symm.surjective.comp f.2⟩
          left_inv := fun f => rfl
          right_inv := fun f => rfl }
    have h1 := h Q
    rw [hsplit A, hsplit B, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup Q)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup Q))] at h1
    have h2 : ∑ K ∈ Finset.univ.erase (⊤ : Subgroup Q),
        Nat.card {f : A →* K // Function.Surjective f} =
        ∑ K ∈ Finset.univ.erase (⊤ : Subgroup Q),
          Nat.card {f : B →* K // Function.Surjective f} := by
      refine Finset.sum_congr rfl fun K hK => ?_
      have hne : K ≠ ⊤ := (Finset.mem_erase.mp hK).1
      refine ih (Nat.card K) ?_ K rfl
      rw [← hQ]
      refine lt_of_le_of_ne (Subgroup.card_le_card_group K) fun hc => hne ?_
      exact Subgroup.eq_top_of_card_eq K hc
    rw [h2] at h1
    have h3 := Nat.add_right_cancel h1
    rwa [htop A, htop B] at h3

private lemma finite_comm_iso_of_hom_card (A B : Type) [CommGroup A] [CommGroup B] [Finite A]
    [Finite B]
    (h : ∀ (Q : Type) [CommGroup Q] [Finite Q], Nat.card (A →* Q) = Nat.card (B →* Q)) :
    Nonempty (A ≃* B) := by
  have hsurj : ∀ (X Y : Type) [CommGroup X] [CommGroup Y] [Finite X] [Finite Y],
      (∀ (Q : Type) [CommGroup Q] [Finite Q], Nat.card (X →* Q) = Nat.card (Y →* Q)) →
      ∃ f : Y →* X, Function.Surjective f := by
    intro X Y _ _ _ _ hXY
    have h1 := card_surj_eq X Y hXY _ X rfl
    have : Finite {f : X →* X // Function.Surjective f} :=
      Finite.of_injective (fun f => (f.1 : X → X)) fun f g hfg =>
        Subtype.ext (DFunLike.coe_injective hfg)
    have : Nonempty {f : X →* X // Function.Surjective f} :=
      ⟨⟨MonoidHom.id X, Function.surjective_id⟩⟩
    have h2 : 0 < Nat.card {f : Y →* X // Function.Surjective f} := h1 ▸ Nat.card_pos
    obtain ⟨f⟩ := (Nat.card_pos_iff.mp h2).1
    exact ⟨f.1, f.2⟩
  obtain ⟨f, hf⟩ := hsurj A B h
  obtain ⟨g, hg⟩ := hsurj B A fun Q _ _ => (h Q).symm
  have hcard : Nat.card A = Nat.card B :=
    le_antisymm (Nat.card_le_card_of_surjective f hf) (Nat.card_le_card_of_surjective g hg)
  exact ⟨MulEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr ⟨hg, hcard⟩)⟩

private lemma card_addHom_zmod_eq_one (S : Type) [AddCommGroup S] [Finite S] (p : ℕ)
    [Fact p.Prime] (hS : Nat.card S < p) : Nat.card (S →+ ZMod p) = 1 := by
  have hsub : Subsingleton (S →+ ZMod p) := by
    refine ⟨fun a b => AddMonoidHom.ext fun t => ?_⟩
    have hz : ∀ c : S →+ ZMod p, c t = 0 := fun c => by
      have h1 : Nat.card S • c t = 0 := by rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
      rw [nsmul_eq_mul] at h1
      refine (mul_eq_zero.mp h1).resolve_left fun h0 => ?_
      have := Nat.le_of_dvd Nat.card_pos ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      omega
    rw [hz a, hz b]
  exact Nat.card_unique

/-! ### Further working lemmas for profinite completions -/

private lemma compl_mul_comm {X : Type} [Group X] (hX : ∀ x y : X, x * y = y * x)
    (a b : completion (GrpCat.of X)) : a * b = b * a := by
  have h1 : ∀ (x : X) (c : completion (GrpCat.of X)), etaHom X x * c = c * etaHom X x := fun x =>
    congrFun (completion_funext (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const) fun y => by rw [← map_mul, hX, map_mul])
  exact congrFun (completion_funext (f := fun a => a * b) (g := fun a => b * a)
    (continuous_id.mul continuous_const) (continuous_const.mul continuous_id) fun x => h1 x b) a

/-- An element of a profinite group lying in every open normal subgroup is trivial. -/
private lemma eq_one_of_forall_open {P : ProfiniteGrp.{0}} (z : P)
    (h : ∀ W : OpenNormalSubgroup P, z ∈ W.toSubgroup) : z = 1 := by
  by_contra hz
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := z)) (fun h1 => hz h1.symm)
  exact hW (h W) rfl

/-- A point lies in the closure of `S` once every open normal coset of it meets `S`. -/
private lemma mem_closure_of_forall_open {P : ProfiniteGrp.{0}} (z : P) (S : Set P)
    (h : ∀ W : OpenNormalSubgroup P, ∃ s ∈ S, z⁻¹ * s ∈ W.toSubgroup) : z ∈ closure S := by
  rw [mem_closure_iff]
  intro U hU hz
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun y => z * y) ⁻¹' U) (hU.preimage (continuous_const.mul continuous_id))
    (by simpa using hz)
  obtain ⟨s, hs, hsW⟩ := h W
  refine ⟨s, ?_, hs⟩
  have h1 : z * (z⁻¹ * s) ∈ U := hW hsW
  rwa [mul_inv_cancel_left] at h1

/-- Hopf property: a continuous surjection between completions of finitely generated groups with
the same homomorphism counts is injective. -/
private lemma injective_of_surjective_of_hom_card {X Y : Type} [Group X] [Group.FG X] [Group Y]
    [Group.FG Y]
    (hcard : ∀ (Q : Type) [Group Q] [Finite Q], Nat.card (X →* Q) = Nat.card (Y →* Q))
    (κ : completion (GrpCat.of X) →* completion (GrpCat.of Y)) (hκ : Continuous κ)
    (hs : Function.Surjective κ) : Function.Injective κ := by
  rw [injective_iff_map_eq_one]
  intro z hz
  refine eq_one_of_forall_open z fun W => ?_
  have hfin : Finite (completion (GrpCat.of X) ⧸ W.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ W.isOpen'
  let Q := completion (GrpCat.of X) ⧸ W.toSubgroup
  let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
  have hdisc : DiscreteTopology PQ := ⟨rfl⟩
  let F : (Y →* Q) → (X →* Q) := fun ψ => ((liftHom (P := PQ) ψ).comp κ).comp (etaHom X)
  have hF : Function.Injective F := by
    intro a b hab
    have h1 : (fun x => liftHom (P := PQ) a (κ x)) = fun x => liftHom (P := PQ) b (κ x) :=
      completion_funext ((continuous_liftHom _).comp hκ) ((continuous_liftHom _).comp hκ)
        fun x => congrArg (fun m : X →* Q => m x) hab
    apply MonoidHom.ext
    intro y
    obtain ⟨x, hx⟩ := hs (etaHom Y y)
    have h2 := congrFun h1 x
    simp only [hx] at h2
    rw [liftHom_eta (P := PQ) a y, liftHom_eta (P := PQ) b y] at h2
    exact h2
  have : Finite (X →* Q) := finite_hom_of_fg_finite X Q
  have : Finite (Y →* Q) := finite_hom_of_fg_finite Y Q
  have hbij := (Nat.bijective_iff_injective_and_card F).mpr ⟨hF, (hcard Q).symm⟩
  let q : completion (GrpCat.of X) →* PQ := QuotientGroup.mk' W.toSubgroup
  have hq : Continuous q := by
    refine continuous_of_continuousAt_one q ?_
    rw [ContinuousAt, map_one, nhds_discrete PQ, Filter.tendsto_pure]
    filter_upwards [W.isOpen'.mem_nhds W.one_mem'] with w hw
    exact (QuotientGroup.eq_one_iff (N := W.toSubgroup) w).mpr hw
  obtain ⟨ψ, hψ⟩ := hbij.2 (q.comp (etaHom X))
  have h1 : (fun x => liftHom (P := PQ) ψ (κ x)) = q :=
    completion_funext ((continuous_liftHom _).comp hκ) hq
      fun x => congrArg (fun m : X →* Q => m x) hψ
  have h2 : q z = 1 := by rw [← h1]; simp only [hz, map_one]
  exact (QuotientGroup.eq_one_iff (N := W.toSubgroup) z).mp h2

/-- The closure of a normal finite-index subgroup in the completion. -/
private lemma closure_normal_finiteIndex {X : Type} [Group X] (N : Subgroup X) [N.Normal]
    [N.FiniteIndex] :
    (Subgroup.topologicalClosure (N.map (etaHom X))).Normal ∧
      IsOpen (Subgroup.topologicalClosure (N.map (etaHom X)) :
        Set (completion (GrpCat.of X))) ∧
      (Subgroup.topologicalClosure (N.map (etaHom X))).comap (etaHom X) = N := by
  obtain ⟨V, hVn, hVo, hV⟩ := exists_open_normal_comap_eta N
  have h1 : Subgroup.topologicalClosure (N.map (etaHom X)) = V := by
    have h2 := subHat_range_comap V hVo
    rwa [hV, subHat_range] at h2
  rw [h1]
  exact ⟨hVn, hVo, hV⟩

private lemma exists_mul_eq_of_denseRange {X T : Type*} [Group X] [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] (φ : X →* T) (hφ : DenseRange φ) (V : Subgroup T)
    (hV : IsOpen (V : Set T)) (t : T) : ∃ x, ∃ v ∈ V, t = v * φ x := by
  have hopen : IsOpen ((fun s => t * s⁻¹) ⁻¹' (V : Set T)) :=
    hV.preimage (continuous_const.mul continuous_inv)
  obtain ⟨x, hx⟩ := hφ.exists_mem_open hopen ⟨t, by simp [V.one_mem]⟩
  exact ⟨x, t * (φ x)⁻¹, hx, by group⟩

/-- Quotients by open normal subgroups are computed on dense subgroups. -/
private lemma exists_quotient_equiv {X T : Type*} [Group X] [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] (φ : X →* T) (hφ : DenseRange φ) (V : Subgroup T) [V.Normal]
    (hV : IsOpen (V : Set T)) (N : Subgroup X) [N.Normal] (hN : V.comap φ = N) :
    ∃ e : (X ⧸ N) ≃* (T ⧸ V), ∀ x : X, e (QuotientGroup.mk x) = QuotientGroup.mk (φ x) := by
  let q : (X ⧸ N) →* (T ⧸ V) := QuotientGroup.map N V φ hN.ge
  have hq : Function.Bijective q := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      induction x using QuotientGroup.induction_on with
      | H x =>
        refine (QuotientGroup.eq_one_iff x).mpr ?_
        rw [← hN]
        exact (QuotientGroup.eq_one_iff (φ x)).mp hx
    · intro t
      induction t using QuotientGroup.induction_on with
      | H t =>
        obtain ⟨x, v, hv, rfl⟩ := exists_mul_eq_of_denseRange φ hφ V hV t
        refine ⟨QuotientGroup.mk x, ?_⟩
        change (QuotientGroup.mk (φ x) : T ⧸ V) = QuotientGroup.mk v * QuotientGroup.mk (φ x)
        rw [(QuotientGroup.eq_one_iff v).mpr hv, one_mul]
  exact ⟨MulEquiv.ofBijective q hq, fun x => rfl⟩

private lemma exists_iso_of_bijective {P Q : ProfiniteGrp.{0}} (κ : P →* Q) (hκ : Continuous κ)
    (hb : Function.Bijective κ) : ∃ e : P ≅ Q, ∀ x, profHom e.hom x = κ x := by
  let eMul : P ≃* Q := MulEquiv.ofBijective κ hb
  have hcont : Continuous eMul.toEquiv := hκ
  let eTop : P ≃ₜ Q := hcont.homeoOfEquivCompactToT2 (f := eMul.toEquiv)
  let e : P ≃ₜ* Q := { eMul with
    continuous_toFun := eTop.continuous_toFun
    continuous_invFun := eTop.continuous_invFun }
  exact ⟨ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e, fun x => rfl⟩

private lemma profHom_inv_apply {P Q : ProfiniteGrp.{0}} (e : P ≅ Q) (x : P) :
    profHom e.inv (profHom e.hom x) = x := ProfiniteGrp.inv_hom_apply e x

private lemma profHom_hom_apply {P Q : ProfiniteGrp.{0}} (e : P ≅ Q) (x : Q) :
    profHom e.hom (profHom e.inv x) = x := ProfiniteGrp.hom_inv_apply e x

/-- A continuous surjection of completions transports finite quotients backwards. -/
private lemma exists_surjective_of_completion {X Y : Type} [Group X] [Group Y]
    (κ : completion (GrpCat.of X) →* completion (GrpCat.of Y)) (hκ : Continuous κ)
    (hs : Function.Surjective κ) (Q : Type) [Group Q] [Finite Q] (g : Y →* Q)
    (hg : Function.Surjective g) : ∃ f : X →* Q, Function.Surjective f := by
  let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
  have hdisc : DiscreteTopology PQ := ⟨rfl⟩
  refine ⟨((liftHom (P := PQ) g).comp κ).comp (etaHom X), fun q => ?_⟩
  obtain ⟨y, hy⟩ := hg q
  obtain ⟨z, hz⟩ := hs (etaHom Y y)
  have hopen : IsOpen ((fun x => liftHom (P := PQ) g (κ x)) ⁻¹' ({q} : Set PQ)) :=
    (isOpen_discrete _).preimage ((continuous_liftHom _).comp hκ)
  obtain ⟨x, hx⟩ := (denseRange_etaHom X).exists_mem_open hopen
    ⟨z, by rw [Set.mem_preimage, hz, liftHom_eta (P := PQ) g y]; exact hy⟩
  exact ⟨x, hx⟩

private lemma sameFiniteQuotientSet_of_iso {X Y : Type} [Group X] [Group Y]
    (e : completion (GrpCat.of X) ≅ completion (GrpCat.of Y)) : HasSameFiniteQuotientSet X Y := by
  intro Q _ _
  constructor
  · rintro ⟨f, hf⟩
    exact exists_surjective_of_completion (profHom e.inv) (continuous_profHom _)
      (fun x => ⟨_, profHom_inv_apply e x⟩) Q f hf
  · rintro ⟨f, hf⟩
    exact exists_surjective_of_completion (profHom e.hom) (continuous_profHom _)
      (fun x => ⟨_, profHom_hom_apply e x⟩) Q f hf

private lemma sameFiniteQuotientSet_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    HasSameFiniteQuotientSet X Y := by
  intro Q _ _
  exact ⟨fun ⟨f, hf⟩ => ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩,
    fun ⟨f, hf⟩ => ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩⟩

/-- The map of completions induced by a homomorphism of discrete groups. -/
private noncomputable def hatMap {X Y : Type} [Group X] [Group Y] (ψ : X →* Y) :
    completion (GrpCat.of X) →* completion (GrpCat.of Y) :=
  liftHom ((etaHom Y).comp ψ)

private lemma hatMap_eta {X Y : Type} [Group X] [Group Y] (ψ : X →* Y) (x : X) :
    hatMap ψ (etaHom X x) = etaHom Y (ψ x) := liftHom_eta _ x

private lemma continuous_hatMap {X Y : Type} [Group X] [Group Y] (ψ : X →* Y) :
    Continuous (hatMap ψ) := continuous_liftHom _

private lemma hatMap_eq_subHat {X Y : Type} [Group X] [Group Y] (ψ : X →* Y)
    (hinj : Function.Injective ψ) (z : completion (GrpCat.of X)) :
    hatMap ψ z = subHat ψ.range (isoHat (MonoidHom.ofInjective hinj) z) :=
  congrFun (completion_funext (f := hatMap ψ)
    (g := fun z => subHat ψ.range (isoHat (MonoidHom.ofInjective hinj) z))
    (continuous_hatMap ψ) ((continuous_subHat _).comp (continuous_isoHat _)) fun x => by
      rw [hatMap_eta, isoHat_eta, subHat_eta]; rfl) z

private lemma hatMap_injective {X Y : Type} [Group X] [Group Y] (ψ : X →* Y)
    (hinj : Function.Injective ψ) [ψ.range.FiniteIndex] : Function.Injective (hatMap ψ) := by
  intro a b hab
  rw [hatMap_eq_subHat ψ hinj, hatMap_eq_subHat ψ hinj] at hab
  exact (isoHat_bijective _).1 (subHat_injective _ hab)

private lemma hatMap_range {X Y : Type} [Group X] [Group Y] (ψ : X →* Y)
    (hinj : Function.Injective ψ) : (hatMap ψ).range = (subHat ψ.range).range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (hatMap_eq_subHat ψ hinj x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (isoHat_bijective (MonoidHom.ofInjective hinj)).2 y
    exact ⟨x, hatMap_eq_subHat ψ hinj x⟩

/-! ### Lattices -/

private lemma lattice_comm {L : Type} [Group L] {d : ℕ} (e : L ≃* (Fin d → Multiplicative ℤ))
    (x y : L) : x * y = y * x := by
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

private lemma lattice_torsionFree {L : Type} [Group L] {d : ℕ}
    (e : L ≃* (Fin d → Multiplicative ℤ)) (x : L) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) :
    x = 1 := by
  apply e.injective
  rw [map_one]
  funext i
  have h1 : (e x i) ^ n = 1 := by
    have h2 := congrArg (fun v => v i) (congrArg e hx)
    simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply] using h2
  have h3 : (n : ℤ) * Multiplicative.toAdd (e x i) = 0 := by
    have h4 := congrArg Multiplicative.toAdd h1
    simpa using h4
  apply Multiplicative.toAdd.injective
  exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast hn.ne')

/-- An injective endomorphism of a lattice has finite-index image. -/
private lemma lattice_finiteIndex_range {L : Type} [Group L] {d : ℕ}
    (e : L ≃* (Fin d → Multiplicative ℤ)) (ψ : L →* L) (hψ : Function.Injective ψ) :
    ψ.range.FiniteIndex := by
  let _ : CommGroup L := { ‹Group L› with mul_comm := lattice_comm e }
  let E : (Fin d → ℤ) ≃+ Additive L :=
    { toFun := fun v => Additive.ofMul (e.symm fun i => Multiplicative.ofAdd (v i))
      invFun := fun x i => Multiplicative.toAdd (e (Additive.toMul x) i)
      left_inv := fun v => by simp
      right_inv := fun x => by simp
      map_add' := fun v w => congrArg Additive.ofMul (e.symm.map_mul
        (fun i => Multiplicative.ofAdd (v i)) (fun i => Multiplicative.ofAdd (w i))) }
  have : Module.Free ℤ (Additive L) := Module.Free.of_equiv E.toIntLinearEquiv
  have : Module.Finite ℤ (Additive L) := Module.Finite.equiv E.toIntLinearEquiv
  let f : Additive L →ₗ[ℤ] Additive L := (MonoidHom.toAdditive ψ).toIntLinearMap
  have hf : Function.Injective f := hψ
  have hfin : Finite (Additive L ⧸ LinearMap.range f) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hf)
  have hfin' : Finite (L ⧸ ψ.range) := by
    refine Finite.of_surjective (α := Additive L ⧸ LinearMap.range f)
      (Quotient.lift (fun x : Additive L => (QuotientGroup.mk (Additive.toMul x) : L ⧸ ψ.range))
        ?_) ?_
    · intro a b hab
      obtain ⟨c, hc⟩ := (Submodule.quotientRel_def _).mp hab
      refine QuotientGroup.eq.mpr ⟨(Additive.toMul c)⁻¹, ?_⟩
      have h1 : ψ (Additive.toMul c) = Additive.toMul a / Additive.toMul b := hc
      rw [map_inv, h1, inv_div, div_eq_mul_inv, mul_comm]
    · intro x
      induction x using QuotientGroup.induction_on with
      | H x => exact ⟨Submodule.Quotient.mk (Additive.ofMul x), rfl⟩
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The completion of a lattice is torsion-free. -/
private lemma lattice_completion_torsionFree {L : Type} [Group L] {d : ℕ}
    (e : L ≃* (Fin d → Multiplicative ℤ)) (z : completion (GrpCat.of L)) (n : ℕ) (hn : 0 < n)
    (hz : z ^ n = 1) : z = 1 := by
  let ψ : L →* L :=
    { toFun := fun x => x ^ n
      map_one' := one_pow n
      map_mul' := fun x y => Commute.mul_pow (lattice_comm e x y) n }
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    exact fun x hx => lattice_torsionFree e x n hn hx
  have := lattice_finiteIndex_range e ψ hψ
  apply hatMap_injective ψ hψ
  rw [map_one, ← hz]
  exact congrFun (completion_funext (f := hatMap ψ) (g := fun z => z ^ n)
    (continuous_hatMap ψ) (continuous_pow n) fun x => by
      rw [hatMap_eta]; exact map_pow (etaHom L) x n) z

private lemma lattice_fg {L : Type} [Group L] {d : ℕ} (e : L ≃* (Fin d → Multiplicative ℤ)) :
    Group.FG L := by
  have h1 : AddGroup.FG (Fin d → ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  have h2 : Group.FG (Multiplicative (Fin d → ℤ)) := GroupFG.iff_add_fg.mpr h1
  let E : Multiplicative (Fin d → ℤ) →* L :=
    { toFun := fun v => e.symm fun i => Multiplicative.ofAdd (Multiplicative.toAdd v i)
      map_one' := e.symm.map_one
      map_mul' := fun v w => e.symm.map_mul _ _ }
  refine Group.fg_of_surjective (f := E) fun x => ⟨Multiplicative.ofAdd fun i =>
    Multiplicative.toAdd (e x i), ?_⟩
  exact e.symm_apply_apply x

private lemma lattice_rationalB1 {L : Type} [Group L] {d : ℕ}
    (e : L ≃* (Fin d → Multiplicative ℤ)) : rationalB1 L = d := by
  have := lattice_fg e
  obtain ⟨T, _, _, _, hT⟩ := exists_betti_count L
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (Nat.card T + 1)
  have : Fact p.Prime := ⟨hp⟩
  have h1 := hT p hp.pos
  rw [card_addHom_zmod_eq_one T p (by omega), mul_one] at h1
  have h2 : Nat.card (L →* Multiplicative (ZMod p)) = p ^ d := by
    rw [Nat.card_congr ((e.monoidHomCongrLeft (N := Multiplicative (ZMod p))).toEquiv.trans
      ((Pi.monoidHomMulEquiv (fun _ : Fin d => Multiplicative ℤ)
        (Multiplicative (ZMod p))).symm.toEquiv.symm.trans
        (Equiv.piCongrRight fun _ => (zpowersHom (Multiplicative (ZMod p))).symm))),
      Nat.card_fun, Nat.card_fin]
    congr 1
    exact Nat.card_zmod p
  exact Nat.pow_right_injective hp.two_le (h1.symm.trans h2)

/-- Finitely generated torsion-free abelian groups are lattices. -/
private lemma exists_lattice_equiv (X : Type) [Group X] [Group.FG X]
    (hcomm : ∀ x y : X, x * y = y * x)
    (htf : ∀ (x : X) (n : ℕ), 0 < n → x ^ n = 1 → x = 1) :
    ∃ r : ℕ, Nonempty (X ≃* (Fin r → Multiplicative ℤ)) := by
  let _ : CommGroup X := { ‹Group X› with mul_comm := hcomm }
  obtain ⟨n, T, _, _, ⟨f⟩⟩ := exists_abelianization_decomposition X
  have hT : ∀ t : T, t = 0 := by
    intro t
    let x : X := Abelianization.equivOfComm.symm (Additive.toMul (f.symm (0, t)))
    have h1 : x ^ Nat.card T = 1 := by
      have h2 : Nat.card T • f.symm (0, t) = 0 := by
        rw [← map_nsmul, Prod.smul_mk, smul_zero, card_nsmul_eq_zero', Prod.mk_zero_zero, map_zero]
      have h3 := congrArg (fun a => Abelianization.equivOfComm.symm (Additive.toMul a)) h2
      simpa only [toMul_nsmul, map_pow, toMul_zero, map_one] using h3
    have h4 := htf x _ Nat.card_pos h1
    have h5 : Additive.toMul (f.symm (0, t)) = 1 := by
      rw [← map_one (Abelianization.equivOfComm (H := X)), ← h4]
      exact (Abelianization.equivOfComm.apply_symm_apply _).symm
    have h6 : f.symm (0, t) = 0 := h5
    have h7 : ((0 : Fin n →₀ ℤ), t) = 0 := f.symm.injective (h6.trans (map_zero _).symm)
    exact congrArg Prod.snd h7
  refine ⟨n, ⟨{
    toFun := fun x i => Multiplicative.ofAdd
      ((f (Additive.ofMul (Abelianization.equivOfComm x))).1 i)
    invFun := fun v => Abelianization.equivOfComm.symm (Additive.toMul
      (f.symm (Finsupp.equivFunOnFinite.symm fun i => Multiplicative.toAdd (v i), 0)))
    left_inv := fun x => ?_
    right_inv := fun v => ?_
    map_mul' := fun x y => ?_ }⟩⟩
  · have h1 : ((Finsupp.equivFunOnFinite.symm fun i =>
        (f (Additive.ofMul (Abelianization.equivOfComm x))).1 i), (0 : T)) =
        f (Additive.ofMul (Abelianization.equivOfComm x)) :=
      Prod.ext (Finsupp.ext fun i => rfl) (hT _).symm
    simp only [toAdd_ofAdd]
    rw [h1, AddEquiv.symm_apply_apply]
    exact Abelianization.equivOfComm.symm_apply_apply x
  · funext i
    change Multiplicative.ofAdd ((f (Additive.ofMul (Abelianization.equivOfComm
      (Abelianization.equivOfComm.symm (Additive.toMul (f.symm
        (Finsupp.equivFunOnFinite.symm fun i => Multiplicative.toAdd (v i), 0))))))).1 i) = v i
    rw [MulEquiv.apply_symm_apply, ofMul_toMul, AddEquiv.apply_symm_apply]
    rfl
  · funext i
    simp

/-- Right exactness of profinite completion. -/
private lemma mem_closure_ker {X Y : Type} [Group X] [Group Y] (q : X →* Y)
    (hq : Function.Surjective q) (z : completion (GrpCat.of X)) (hz : hatMap q z = 1) :
    z ∈ closure (etaHom X '' (q.ker : Set X)) := by
  refine mem_closure_of_forall_open z _ fun W => ?_
  let N : Subgroup X := W.toSubgroup.comap (etaHom X)
  have hN : N.Normal := W.isNormal'.comap _
  have hNfin : N.FiniteIndex := by
    have : Finite (completion (GrpCat.of X) ⧸ W.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen _ W.isOpen'
    have hW : W.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨?_⟩
    rw [index_comap_of_denseRange (etaHom X) (denseRange_etaHom X) W.toSubgroup W.isOpen']
    exact hW.index_ne_zero
  have hM : (N.map q).Normal := hN.map q hq
  have hMfin : (N.map q).FiniteIndex :=
    ⟨fun h0 => hNfin.index_ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ N.index_map_dvd hq))⟩
  obtain ⟨V, _, hVo, hV⟩ := exists_open_normal_comap_eta (N.map q)
  have hopen : IsOpen (((fun y => z⁻¹ * y) ⁻¹' (W.toSubgroup : Set (completion (GrpCat.of X)))) ∩
      (hatMap q ⁻¹' (V : Set (completion (GrpCat.of Y))))) :=
    (W.isOpen'.preimage (continuous_const.mul continuous_id)).inter
      (hVo.preimage (continuous_hatMap q))
  obtain ⟨x, hx1, hx2⟩ := (denseRange_etaHom X).exists_mem_open hopen
    ⟨z, by simp, by rw [Set.mem_preimage, hz]; exact V.one_mem⟩
  rw [Set.mem_preimage, hatMap_eta] at hx2
  have hx3 : q x ∈ V.comap (etaHom Y) := hx2
  rw [hV] at hx3
  obtain ⟨n, hn, hnx⟩ := hx3
  refine ⟨etaHom X (x * n⁻¹), ⟨x * n⁻¹, ?_, rfl⟩, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hnx, mul_inv_cancel]
  · rw [map_mul, map_inv, ← mul_assoc]
    exact W.toSubgroup.mul_mem hx1 (W.toSubgroup.inv_mem hn)

/-- Continuity can be tested after an injective continuous map of compact Hausdorff spaces. -/
private lemma continuous_of_factor {X K T : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace T] [T2Space T] (κ : K → T) (hκ : Continuous κ)
    (hinj : Function.Injective κ) (g : X → K) (h : Continuous fun x => κ (g x)) : Continuous g :=
  (hκ.isClosedEmbedding hinj).isInducing.continuous_iff.mpr h

/-- **Step 1 (Unconditional Abelianization Rigidity for F.G. Groups):**
Any two finitely generated groups with the same set of finite quotients have isomorphic
abelianizations. -/
theorem abelianization_iso_of_sameFiniteQuotientSet
    (G₁ G₂ : Type) [Group G₁] [Group.FG G₁] [Group G₂] [Group.FG G₂]
    (hsame : HasSameFiniteQuotientSet G₁ G₂) :
    Nonempty (Abelianization G₁ ≃* Abelianization G₂) := by
  obtain ⟨n₁, T₁, _, _, ⟨f₁⟩⟩ := exists_abelianization_decomposition G₁
  obtain ⟨n₂, T₂, _, _, ⟨f₂⟩⟩ := exists_abelianization_decomposition G₂
  have hkey : ∀ (K : Type) [AddCommGroup K] [Finite K],
      Nat.card K ^ n₁ * Nat.card (T₁ →+ K) = Nat.card K ^ n₂ * Nat.card (T₂ →+ K) := by
    intro K _ _
    have h1 := hom_card_eq_of_same_finite_quotient_set hsame (Multiplicative K)
    rwa [Nat.card_congr (Additive.ofMul.trans (homSplitEquiv f₁ K).toEquiv),
      Nat.card_congr (Additive.ofMul.trans (homSplitEquiv f₂ K).toEquiv), Nat.card_prod,
      Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin] at h1
  have hn : n₁ = n₂ := by
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (Nat.card T₁ + Nat.card T₂ + 1)
    have : Fact p.Prime := ⟨hp⟩
    have h1 := hkey (ZMod p)
    rw [card_addHom_zmod_eq_one T₁ p (by omega), card_addHom_zmod_eq_one T₂ p (by omega), Nat.card_zmod, mul_one, mul_one] at h1
    exact Nat.pow_right_injective hp.two_le h1
  subst hn
  obtain ⟨e⟩ := finite_comm_iso_of_hom_card (Multiplicative T₁) (Multiplicative T₂) (by
    intro Q _ _
    have h1 := Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos n₁) (hkey (Additive Q))
    rwa [Nat.card_congr (AddMonoidHom.toMultiplicativeLeft (α := T₁) (β := Q)),
      Nat.card_congr (AddMonoidHom.toMultiplicativeLeft (α := T₂) (β := Q))] at h1)
  let e' : T₁ ≃+ T₂ := AddEquiv.toMultiplicative.symm e
  let E : Additive (Abelianization G₁) ≃+ Additive (Abelianization G₂) :=
    (f₁.trans (AddEquiv.prodCongr (AddEquiv.refl _) e')).trans f₂.symm
  exact ⟨MulEquiv.toAdditive.symm E⟩

/-- Conjugation automorphism on a normal subgroup `N ⊴ A` by `a : A`. -/
def conjOnNormal {A : Type} [Group A] (N : Subgroup A) [N.Normal] (a : A) : N ≃* N where
  toFun y := ⟨a * y.1 * a⁻¹, ‹N.Normal›.conj_mem y.1 y.2 a⟩
  invFun y := ⟨a⁻¹ * y.1 * a, by simpa using ‹N.Normal›.conj_mem y.1 y.2 a⁻¹⟩
  left_inv y := Subtype.ext (by
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one])
  right_inv y := Subtype.ext (by
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one])
  map_mul' _ _ := Subtype.ext conj_mul.symm

/-- **Step 2 (Flat Geometry Lattice, Quotient Action & Abelianization Recognition, Subsection 4.2, Flat):**
Let `Π` be finitely generated with a normal finite-index translation lattice `L ≃* ℤ^d`, and let
`G` be finitely generated and residually finite with `Φ : completion G ≅ completion Π`.
Put `L' := G ∩ Φ⁻¹(cl L)`. Then:
1. `L'` is normal of finite index in `G`,
2. `L' ≃* ℤ^d`,
3. `Abelianization G ≃* Abelianization Π`,
4. There exist an isomorphism `eF : (G ⧸ L') ≃* (Π ⧸ L)` and a continuous isomorphism
   `eLHat : completion L' ≅ completion L` intertwining the conjugation actions of `G ⧸ L'` on
   `completion L'` and `Π ⧸ L` on `completion L` (in particular preserving faithfulness and
   determinant on `L' ⊗ ℤ̂ ≅ L ⊗ ℤ̂`). -/
theorem flat_lattice_recognition
    (d : ℕ) (Pi : Type) [Group Pi] [Group.FG Pi]
    (L : Subgroup Pi) [L.Normal] [L.FiniteIndex]
    (eL : Nonempty (L ≃* (Fin d → Multiplicative ℤ)))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) :
    let L' : Subgroup G :=
      (Subgroup.topologicalClosure (L.map (eta (GrpCat.of Pi)).hom)).comap
        ((profHom Φ.hom).comp (eta (GrpCat.of G)).hom)
    ∃ (_ : L'.Normal),
      L'.FiniteIndex ∧
      Nonempty (L' ≃* (Fin d → Multiplicative ℤ)) ∧
      Nonempty (Abelianization G ≃* Abelianization Pi) ∧
      ∃ (eF : (G ⧸ L') ≃* (Pi ⧸ L))
        (eLHat : completion (GrpCat.of L') ≅ completion (GrpCat.of L)),
        ∀ (g : G) (p : Pi),
          eF (QuotientGroup.mk g) = QuotientGroup.mk p →
          ∀ (x : L'),
            (profHom eLHat.hom) ((eta (GrpCat.of L')).hom (conjOnNormal L' g x)) =
              (profHom (ProfiniteGrp.profiniteCompletion.map
                (GrpCat.ofHom (conjOnNormal L p).toMonoidHom)))
                ((profHom eLHat.hom) ((eta (GrpCat.of L')).hom x)) := by
  intro L'
  obtain ⟨eL⟩ := eL
  let Φh : completion (GrpCat.of G) →* completion (GrpCat.of Pi) := profHom Φ.hom
  have hΦc : Continuous Φh := continuous_profHom _
  have hΦi : Function.Injective Φh := Function.LeftInverse.injective (profHom_inv_apply Φ)
  have hΦs : Function.Surjective Φh := fun x => ⟨_, profHom_hom_apply Φ x⟩
  obtain ⟨hVn, hVo, hVc⟩ := closure_normal_finiteIndex L
  let V : Subgroup (completion (GrpCat.of Pi)) :=
    Subgroup.topologicalClosure (L.map (etaHom Pi))
  have hVr : (subHat L).range = V := subHat_range L
  let φ : G →* completion (GrpCat.of Pi) := Φh.comp (etaHom G)
  have hφ : DenseRange φ := hΦs.denseRange.comp (denseRange_etaHom G) hΦc
  have hL' : V.comap φ = L' := rfl
  have hN : L'.Normal := hVn.comap φ
  have hFI : L'.FiniteIndex := by
    refine ⟨?_⟩
    rw [← hL', index_comap_of_denseRange φ hφ V hVo,
      ← index_comap_of_denseRange (etaHom Pi) (denseRange_etaHom Pi) V hVo, hVc]
    exact Subgroup.FiniteIndex.index_ne_zero
  -- The restriction of `Φ` to the closures of the lattices.
  have hOr : (subHat L').range = V.comap Φh :=
    subHat_range_comap (V.comap Φh) (hVo.preimage hΦc)
  obtain ⟨κ, hκ⟩ := exists_factor (subHat L) (subHat_injective L) (Φh.comp (subHat L'))
    fun x => by
      rw [hVr]
      have h1 : subHat L' x ∈ V.comap Φh := by rw [← hOr]; exact ⟨x, rfl⟩
      exact h1
  have hκc : Continuous κ := by
    refine continuous_of_factor (subHat L) (continuous_subHat L) (subHat_injective L) κ ?_
    rw [show (fun x => subHat L (κ x)) = Φh.comp (subHat L') from funext hκ]
    exact hΦc.comp (continuous_subHat L')
  have hκb : Function.Bijective κ := by
    constructor
    · intro a b hab
      apply subHat_injective L'
      apply hΦi
      have h1 := congrArg (subHat L) hab
      rwa [hκ, hκ] at h1
    · intro y
      obtain ⟨z, hz⟩ := hΦs (subHat L y)
      have h1 : z ∈ (subHat L').range := by
        rw [hOr, Subgroup.mem_comap, hz, ← hVr]
        exact ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := h1
      refine ⟨x, subHat_injective L ?_⟩
      rw [hκ]
      exact hz
  obtain ⟨eLHat, heLHat⟩ := exists_iso_of_bijective κ hκc hκb
  have hFG : Group.FG L' := inferInstance
  have hRF : IsResiduallyFinite L' := by
    intro g hg
    obtain ⟨Q, iQ, fQ, θ, hθ⟩ := hG_RF g.1 fun h => hg (Subtype.ext h)
    exact ⟨Q, iQ, fQ, θ.comp L'.subtype, hθ⟩
  obtain ⟨e₁, he₁⟩ := exists_quotient_equiv φ hφ V hVo L' hL'
  obtain ⟨e₂, he₂⟩ := exists_quotient_equiv (etaHom Pi) (denseRange_etaHom Pi) V hVo L hVc
  refine ⟨hN, hFI, ?_, ?_, e₁.trans e₂.symm, eLHat, ?_⟩
  · refine iso_zpow_of_sameFiniteQuotientSet_zpow L' hRF d fun Q _ _ => ?_
    exact (sameFiniteQuotientSet_of_iso eLHat Q).trans (sameFiniteQuotientSet_of_mulEquiv eL Q)
  · exact abelianization_iso_of_sameFiniteQuotientSet G Pi (sameFiniteQuotientSet_of_iso Φ)
  · intro g p hgp x
    have h1 : (QuotientGroup.mk (φ g) : completion (GrpCat.of Pi) ⧸ V) =
        QuotientGroup.mk (etaHom Pi p) := by
      rw [← he₁, ← he₂, ← hgp, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    have h2 : (φ g)⁻¹ * etaHom Pi p ∈ V := QuotientGroup.eq.mp h1
    have hcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := by
      rw [← hVr]
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [← map_mul, ← map_mul, compl_mul_comm (lattice_comm eL)]
    have hconj : ∀ y : completion (GrpCat.of L),
        subHat L (hatMap (conjOnNormal L p).toMonoidHom y) =
          etaHom Pi p * subHat L y * (etaHom Pi p)⁻¹ :=
      congrFun (completion_funext ((continuous_subHat L).comp (continuous_hatMap _))
        ((continuous_const.mul (continuous_subHat L)).mul continuous_const) fun y => by
          rw [hatMap_eta, subHat_eta, subHat_eta, ← map_inv, ← map_mul, ← map_mul]
          rfl)
    rw [heLHat, heLHat]
    change κ (etaHom L' (conjOnNormal L' g x)) =
      hatMap (conjOnNormal L p).toMonoidHom (κ (etaHom L' x))
    apply subHat_injective L
    rw [hconj, hκ, hκ, MonoidHom.comp_apply, MonoidHom.comp_apply, subHat_eta, subHat_eta]
    have h3 : Φh (etaHom G x.1) ∈ V := x.2
    have h4 : Φh (etaHom G (conjOnNormal L' g x).1) = φ g * Φh (etaHom G x.1) * (φ g)⁻¹ := by
      change φ (g * x.1 * g⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      rfl
    rw [h4]
    have h5 := hcomm _ h2 _ h3
    calc φ g * Φh (etaHom G x.1) * (φ g)⁻¹
        = φ g * (Φh (etaHom G x.1) * ((φ g)⁻¹ * etaHom Pi p)) * (etaHom Pi p)⁻¹ := by group
      _ = etaHom Pi p * Φh (etaHom G x.1) * (etaHom Pi p)⁻¹ := by rw [← h5]; group

/-- **Step 3 (Nil Geometry Lattice Rank-2, `Â ≅ B̂`, and `cl(K) = H`, Subsection 4.2, Nil):**
Let `B` be finitely generated with a normal finite-index subgroup `L ≃* ℤ²`. Let `G` be finitely
generated and residually finite, and `f : completion G ⟶ completion B` a continuous epimorphism.
Put `A := (f ∘ η_G).range ≤ completion B`, `K := (f ∘ η_G).ker ≤ G`, `LHat := cl(η_B(L))`, and
`G₀ := G ∩ f⁻¹(LHat)`. If `rationalB1 G₀ = 2`, then:
1. `L' := LHat.subgroupOf A` satisfies `Nonempty (L' ≃* (Fin 2 → Multiplicative ℤ))`,
2. `CategoryTheory.IsIso (lift (GrpCat.ofHom A.subtype))` (i.e. `completion A ≅ completion B`),
3. `closure (etaFn (GrpCat.of G) '' (K : Set G)) = (profHom f).ker`. -/
theorem nil_lattice_and_base_recognition
    (B : Type) [Group B] [Group.FG B]
    (L : Subgroup B) [L.Normal] [L.FiniteIndex]
    (eL : Nonempty (L ≃* (Fin 2 → Multiplicative ℤ)))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (f : completion (GrpCat.of G) ⟶ completion (GrpCat.of B))
    (hf_surj : Function.Surjective (profHom f))
    (hb1 :
      let LHat : Subgroup (completion (GrpCat.of B)) :=
        Subgroup.topologicalClosure (L.map (eta (GrpCat.of B)).hom)
      rationalB1 ((LHat.comap (profHom f)).comap (eta (GrpCat.of G)).hom) = 2) :
    let discreteHom : G →* completion (GrpCat.of B) := (profHom f).comp (eta (GrpCat.of G)).hom
    let A : Subgroup (completion (GrpCat.of B)) := discreteHom.range
    let LHat : Subgroup (completion (GrpCat.of B)) :=
      Subgroup.topologicalClosure (L.map (eta (GrpCat.of B)).hom)
    Nonempty (LHat.subgroupOf A ≃* (Fin 2 → Multiplicative ℤ)) ∧
    CategoryTheory.IsIso (lift (GrpCat.ofHom A.subtype)) ∧
    closure (etaFn (GrpCat.of G) '' (discreteHom.ker : Set G)) =
      ((profHom f).ker : Set (completion (GrpCat.of G))) := by
  intro discreteHom A LHat
  have _ := hG_RF
  obtain ⟨eL⟩ := eL
  have hLfg : Group.FG L := inferInstance
  obtain ⟨hVn, hVo, hVc⟩ := closure_normal_finiteIndex L
  replace hVn : LHat.Normal := hVn
  replace hVc : LHat.comap (etaHom B) = L := hVc
  have hVr : (subHat L).range = LHat := subHat_range L
  have hd : DenseRange discreteHom :=
    hf_surj.denseRange.comp (denseRange_etaHom G) (continuous_profHom f)
  have hAd : DenseRange A.subtype := by
    refine hd.mono ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨discreteHom g, g, rfl⟩, rfl⟩
  let L' : Subgroup A := LHat.subgroupOf A
  have hL'fi : L'.FiniteIndex := by
    have h1 : LHat.index = L.index := by
      rw [← index_comap_of_denseRange (etaHom B) (denseRange_etaHom B) LHat hVo, hVc]
    refine ⟨?_⟩
    rw [show L' = LHat.comap A.subtype from rfl,
      index_comap_of_denseRange A.subtype hAd LHat hVo, h1]
    exact Subgroup.FiniteIndex.index_ne_zero
  -- `L'` is a quotient of `G₀`.
  let G₀ : Subgroup G := LHat.comap discreteHom
  have hG₀ : rationalB1 G₀ = 2 := hb1
  have hG₀fi : G₀.FiniteIndex := by
    refine ⟨?_⟩
    rw [show G₀ = LHat.comap discreteHom from rfl,
      index_comap_of_denseRange discreteHom hd LHat hVo,
      ← index_comap_of_denseRange (etaHom B) (denseRange_etaHom B) LHat hVo, hVc]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hG₀fg : Group.FG G₀ := inferInstance
  let r : G₀ →* L' :=
    { toFun := fun g => ⟨⟨discreteHom g.1, g.1, rfl⟩, g.2⟩
      map_one' := Subtype.ext (Subtype.ext (map_one discreteHom))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul discreteHom a.1 b.1)) }
  have hr : Function.Surjective r := by
    rintro ⟨⟨_, g, rfl⟩, hg⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  have hL'fg : Group.FG L' := Group.fg_of_surjective hr
  have hle : rationalB1 L' ≤ 2 := hG₀ ▸ rationalB1_le_of_surjective r hr
  -- `L'` is dense in `LHat`, the completion of `L`.
  obtain ⟨g', hg', hg'd⟩ := exists_dense_factor (subHat L) (continuous_subHat L)
    (subHat_injective L) (A.subtype.comp L'.subtype) (fun x => by rw [hVr]; exact x.2) (by
      rw [hVr]
      refine (hAd.open_subset_closure_inter hVo).trans (closure_mono ?_)
      rintro _ ⟨hx, a, rfl⟩
      exact ⟨⟨a, hx⟩, rfl⟩)
  have hg'i : Function.Injective g' := by
    intro a b hab
    have h1 := congrArg (subHat L) hab
    rw [hg', hg'] at h1
    exact Subtype.ext (Subtype.ext h1)
  have hcomm : ∀ x y : L', x * y = y * x := fun x y => hg'i (by
    rw [map_mul, map_mul, compl_mul_comm (lattice_comm eL)])
  have htf : ∀ (x : L') (n : ℕ), 0 < n → x ^ n = 1 → x = 1 := fun x n hn hx => hg'i (by
    rw [map_one]
    refine lattice_completion_torsionFree eL _ n hn ?_
    rw [← map_pow, hx, map_one])
  obtain ⟨s, ⟨eL'⟩⟩ := exists_lattice_equiv L' hcomm htf
  have hκs : Function.Surjective (liftHom g') := liftHom_surjective g' hg'd
  have hge := rationalB1_le_of_liftHom_surjective (liftHom g') (continuous_liftHom g') hκs
  rw [lattice_rationalB1 eL, lattice_rationalB1 eL'] at hge
  rw [lattice_rationalB1 eL'] at hle
  obtain rfl : s = 2 := le_antisymm hle hge
  have hκi : Function.Injective (liftHom g') :=
    injective_of_surjective_of_hom_card (fun Q _ _ => hom_card_eq_of_same_finite_quotient_set
      (sameFiniteQuotientSet_of_mulEquiv (eL'.trans eL.symm)) Q) (liftHom g')
      (continuous_liftHom g') hκs
  -- The natural map from the completion of `A` is an isomorphism.
  let j : completion (GrpCat.of A) →* completion (GrpCat.of B) := liftHom A.subtype
  have hjc : Continuous j := continuous_liftHom A.subtype
  have hjs : Function.Surjective j := liftHom_surjective A.subtype hAd
  have hjκ : ∀ w, j (subHat L' w) = subHat L (liftHom g' w) :=
    congrFun (completion_funext (hjc.comp (continuous_subHat L'))
      ((continuous_subHat L).comp (continuous_liftHom g')) fun x => by
        rw [subHat_eta, liftHom_eta, liftHom_eta, hg']
        rfl)
  have hOr : (subHat L').range = LHat.comap j := by
    have h1 := subHat_range_comap (LHat.comap j) (hVo.preimage hjc)
    have h2 : (LHat.comap j).comap (etaHom A) = L' := by
      ext a
      rw [Subgroup.mem_comap, Subgroup.mem_comap, liftHom_eta]
      rfl
    rwa [h2] at h1
  have hji : Function.Injective j := by
    rw [injective_iff_map_eq_one]
    intro z hz
    have h1 : z ∈ (subHat L').range := by
      rw [hOr, Subgroup.mem_comap, hz]
      exact LHat.one_mem
    obtain ⟨w, rfl⟩ := h1
    rw [hjκ, map_eq_one_iff _ (subHat_injective L), map_eq_one_iff _ hκi] at hz
    rw [hz, map_one]
  refine ⟨⟨eL'⟩, ?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_iso_of_bijective j hjc ⟨hji, hjs⟩
    have h1 : lift (GrpCat.ofHom A.subtype) = e.hom :=
      ConcreteCategory.hom_ext _ _ fun x => (he x).symm
    rw [h1]
    infer_instance
  · let q : G →* A := discreteHom.rangeRestrict
    have hq : Function.Surjective q := discreteHom.rangeRestrict_surjective
    have hfac : ∀ z, j (hatMap q z) = profHom f z :=
      congrFun (completion_funext (hjc.comp (continuous_hatMap q)) (continuous_profHom f)
        fun x => by
          rw [hatMap_eta, liftHom_eta]
          rfl)
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ (isClosed_singleton.preimage (continuous_profHom f))
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro z hz
      have h1 : hatMap q z = 1 := hji (by rw [hfac, map_one]; exact hz)
      have h2 := mem_closure_ker q hq z h1
      rwa [show q.ker = discreteHom.ker from discreteHom.ker_rangeRestrict] at h2

/-- **Step 4 (Euclidean Base Maximal Finite Subgroups Conjugacy, Subsection 4.3, Euclidean base):**
Let `B` be a finitely generated group with a normal finite-index lattice `L ≃* ℤ^d` such that
`B ⧸ L` is cyclic and every `x ∈ B \ L` has trivial centralizer in `L` (so `(1 - f) L` has finite
index in `L`). Put `LHat := Subgroup.topologicalClosure (L.map (eta (GrpCat.of B)).hom)`. Then:
1. Every finite subgroup `C ≤ completion B` is conjugate by some `u ∈ LHat` into `eta B '' B`:
   `∃ u ∈ LHat, ∀ c ∈ C, ∃ b : B, u * c * u⁻¹ = (eta (GrpCat.of B)).hom b`.
2. If two finite subgroups `C₁, C₂ ≤ B` satisfy `g * η(C₁) * g⁻¹ ≤ η(C₂)` for some
   `g : completion B`, then `∃ b : B, ∀ x ∈ C₁, b * x * b⁻¹ ∈ C₂`. -/
theorem euclidean_max_finite_subgroups_conj
    (d : ℕ) (B : Type) [Group B] [Group.FG B]
    (L : Subgroup B) [L.Normal] [L.FiniteIndex]
    (eL : Nonempty (L ≃* (Fin d → Multiplicative ℤ)))
    (hcyc : IsCyclic (B ⧸ L))
    (hfixed : ∀ x : B, x ∉ L → ∀ v ∈ L, x * v * x⁻¹ = v → v = 1) :
    let LHat : Subgroup (completion (GrpCat.of B)) :=
      Subgroup.topologicalClosure (L.map (eta (GrpCat.of B)).hom)
    (∀ (C : Subgroup (completion (GrpCat.of B))), Finite C →
      ∃ u ∈ LHat, ∀ c ∈ C, ∃ b : B, u * c * u⁻¹ = (eta (GrpCat.of B)).hom b) ∧
    (∀ (C₁ C₂ : Subgroup B), Finite C₁ → Finite C₂ →
      ∀ g : completion (GrpCat.of B),
        (∀ x ∈ C₁, g * (eta (GrpCat.of B)).hom x * g⁻¹ ∈ C₂.map (eta (GrpCat.of B)).hom) →
        ∃ b : B, ∀ x ∈ C₁, b * x * b⁻¹ ∈ C₂) := by
  intro LHat
  obtain ⟨eL⟩ := eL
  obtain ⟨hVn, hVo, hVc⟩ := closure_normal_finiteIndex L
  replace hVn : LHat.Normal := hVn
  replace hVc : LHat.comap (etaHom B) = L := hVc
  have hVr : (subHat L).range = LHat := subHat_range L
  have hcomm : ∀ a ∈ LHat, ∀ b ∈ LHat, a * b = b * a := by
    rw [← hVr]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, compl_mul_comm (lattice_comm eL)]
  -- The twisted endomorphism `v ↦ b v b⁻¹ v⁻¹` of the lattice.
  have htw : ∀ b : B, b ∉ L → ∃ ψ : L →* L, Function.Injective ψ ∧ ψ.range.FiniteIndex ∧
      ∀ v : L, ((ψ v : L) : B) = b * v.1 * b⁻¹ * v.1⁻¹ := by
    intro b hb
    let ψ : L →* L :=
      { toFun := fun v => conjOnNormal L b v * v⁻¹
        map_one' := by simp
        map_mul' := fun v w => by
          have h1 := lattice_comm eL (conjOnNormal L b w * w⁻¹) v⁻¹
          calc conjOnNormal L b (v * w) * (v * w)⁻¹
              = conjOnNormal L b v * ((conjOnNormal L b w * w⁻¹) * v⁻¹) := by
                rw [map_mul]; group
            _ = conjOnNormal L b v * v⁻¹ * (conjOnNormal L b w * w⁻¹) := by rw [h1]; group }
    have hψ : ∀ v : L, ((ψ v : L) : B) = b * v.1 * b⁻¹ * v.1⁻¹ := fun v => rfl
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro v hv
      have h1 := congrArg Subtype.val hv
      rw [hψ] at h1
      exact Subtype.ext (hfixed b hb v.1 v.2 (mul_inv_eq_one.mp h1))
    exact ⟨ψ, hinj, lattice_finiteIndex_range eL ψ hinj, hψ⟩
  have htw' : ∀ (b : B) (ψ : L →* L), (∀ v : L, ((ψ v : L) : B) = b * v.1 * b⁻¹ * v.1⁻¹) →
      ∀ y : completion (GrpCat.of L), subHat L (hatMap ψ y) =
        etaHom B b * subHat L y * (etaHom B b)⁻¹ * (subHat L y)⁻¹ := by
    intro b ψ hψ
    refine congrFun (completion_funext ((continuous_subHat L).comp (continuous_hatMap ψ))
      (((continuous_const.mul (continuous_subHat L)).mul continuous_const).mul
        (continuous_subHat L).inv) fun v => ?_)
    rw [hatMap_eta, subHat_eta, subHat_eta, hψ]
    simp only [map_mul, map_inv]
  constructor
  · intro C hC
    obtain ⟨e, he⟩ := exists_quotient_equiv (etaHom B) (denseRange_etaHom B) LHat hVo L hVc
    let q : C →* B ⧸ L := (e.symm.toMonoidHom.comp (QuotientGroup.mk' LHat)).comp C.subtype
    have hq : Function.Injective q := by
      rw [injective_iff_map_eq_one]
      intro c hc
      have h1 : (QuotientGroup.mk c.1 : completion (GrpCat.of B) ⧸ LHat) = 1 :=
        (map_eq_one_iff e.symm e.symm.injective).mp hc
      have h2 : c.1 ∈ (subHat L).range := by
        rw [hVr]
        exact (QuotientGroup.eq_one_iff c.1).mp h1
      obtain ⟨y, hy⟩ := h2
      have h3 : y ^ Nat.card C = 1 := by
        apply subHat_injective L
        rw [map_pow, hy, map_one, ← SubmonoidClass.coe_pow, pow_card_eq_one']
        rfl
      apply Subtype.ext
      rw [← hy, lattice_completion_torsionFree eL y _ Nat.card_pos h3, map_one]
      rfl
    have hCcyc : IsCyclic C := isCyclic_of_injective q hq
    obtain ⟨c₀, hc₀⟩ := IsCyclic.exists_generator (α := C)
    suffices h : ∃ u ∈ LHat, ∃ b : B, u * c₀.1 * u⁻¹ = etaHom B b by
      obtain ⟨u, hu, b, hb⟩ := h
      refine ⟨u, hu, fun c hc => ?_⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hc₀ ⟨c, hc⟩)
      have h1 : c = c₀.1 ^ k := (congrArg Subtype.val hk).symm
      refine ⟨b ^ k, ?_⟩
      rw [h1, ← conj_zpow, hb]
      exact (map_zpow (etaHom B) b k).symm
    by_cases hc : c₀.1 ∈ LHat
    · have h1 : c₀ = 1 := by
        apply hq
        rw [map_one]
        change e.symm (QuotientGroup.mk c₀.1) = 1
        rw [(QuotientGroup.eq_one_iff c₀.1).mpr hc, map_one]
      exact ⟨1, LHat.one_mem, 1, by rw [h1]; simp⟩
    · obtain ⟨b, w, hw, hcw⟩ :=
        exists_mul_eq_of_denseRange (etaHom B) (denseRange_etaHom B) LHat hVo c₀.1
      have hb : b ∉ L := by
        intro hbL
        apply hc
        rw [hcw]
        exact LHat.mul_mem hw (Subgroup.le_topologicalClosure _ ⟨b, hbL, rfl⟩)
      obtain ⟨ψ, hinj, hfi, hψ⟩ := htw b hb
      have hw' : w ∈ (subHat L).range := by rw [hVr]; exact hw
      obtain ⟨w', rfl⟩ := hw'
      have hopen : IsOpen ((hatMap ψ).range : Set (completion (GrpCat.of L))) := by
        rw [hatMap_range ψ hinj]
        exact isOpen_subHat_range ψ.range
      obtain ⟨l, _, ⟨y, rfl⟩, hly⟩ :=
        exists_mul_eq_of_denseRange (etaHom L) (denseRange_etaHom L) (hatMap ψ).range hopen w'
      have hu : subHat L y ∈ LHat := by rw [← hVr]; exact ⟨y, rfl⟩
      have hlm : etaHom B l.1 ∈ LHat := Subgroup.le_topologicalClosure _ ⟨l.1, l.2, rfl⟩
      refine ⟨subHat L y, hu, l.1 * b, ?_⟩
      rw [hcw, hly, map_mul, htw' b ψ hψ, subHat_eta, map_mul]
      set u := subHat L y
      set β := etaHom B b
      set v := etaHom B l.1
      have ha : β * u * β⁻¹ ∈ LHat := hVn.conj_mem u hu β
      have h1 := hcomm _ hu _ (LHat.mul_mem ha (LHat.mul_mem (LHat.inv_mem hu) hlm))
      have h2 := hcomm _ ha _ hlm
      have h3 := hcomm _ (LHat.inv_mem hu) _ hlm
      calc u * (β * u * β⁻¹ * u⁻¹ * v * β) * u⁻¹
          = (u * (β * u * β⁻¹ * (u⁻¹ * v))) * β * u⁻¹ := by group
        _ = (β * u * β⁻¹) * (u⁻¹ * v) * u * β * u⁻¹ := by rw [h1]
        _ = (β * u * β⁻¹) * v * β * u⁻¹ := by rw [h3]; group
        _ = v * β := by rw [h2]; group
  · intro C₁ C₂ hC₁ _ g hg
    let q : C₁ →* B ⧸ L := (QuotientGroup.mk' L).comp C₁.subtype
    have hq : Function.Injective q := by
      rw [injective_iff_map_eq_one]
      intro c hc
      have h1 : c.1 ∈ L := (QuotientGroup.eq_one_iff c.1).mp hc
      have h2 : (⟨c.1, h1⟩ : L) ^ Nat.card C₁ = 1 := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow]
        change c.1 ^ Nat.card C₁ = 1
        rw [← SubmonoidClass.coe_pow, pow_card_eq_one']
        rfl
      have h3 : c.1 = 1 := congrArg Subtype.val (lattice_torsionFree eL _ _ Nat.card_pos h2)
      exact Subtype.ext h3
    have hCcyc : IsCyclic C₁ := isCyclic_of_injective q hq
    obtain ⟨c₁, hc₁⟩ := IsCyclic.exists_generator (α := C₁)
    suffices h : ∃ b : B, b * c₁.1 * b⁻¹ ∈ C₂ by
      obtain ⟨b, hb⟩ := h
      refine ⟨b, fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hc₁ ⟨x, hx⟩)
      have h1 : x = c₁.1 ^ k := (congrArg Subtype.val hk).symm
      rw [h1, ← conj_zpow]
      exact C₂.zpow_mem hb k
    by_cases hc : c₁.1 ∈ L
    · have h1 : c₁ = 1 := by
        apply hq
        rw [map_one]
        exact (QuotientGroup.eq_one_iff c₁.1).mpr hc
      exact ⟨1, by rw [h1]; simp⟩
    · obtain ⟨b₀, u, hu, hgu⟩ :=
        exists_mul_eq_of_denseRange (etaHom B) (denseRange_etaHom B) LHat hVo g
      obtain ⟨c₂, hc₂, hc₂'⟩ := hg c₁.1 c₁.2
      have hc₂'' : etaHom B c₂ = g * etaHom B c₁.1 * g⁻¹ := hc₂'
      have hc' : b₀ * c₁.1 * b₀⁻¹ ∉ L := fun h => hc (by
        have h1 := ‹L.Normal›.conj_mem _ h b₀⁻¹
        have h2 : b₀⁻¹ * (b₀ * c₁.1 * b₀⁻¹) * b₀⁻¹⁻¹ = c₁.1 := by group
        rwa [h2] at h1)
      obtain ⟨ψ, hinj, hfi, hψ⟩ := htw _ hc'
      have hu' : u ∈ (subHat L).range := by rw [hVr]; exact hu
      obtain ⟨y, rfl⟩ := hu'
      have h1 : etaHom B (b₀ * c₁.1 * b₀⁻¹ * c₂⁻¹) = subHat L (hatMap ψ y) := by
        rw [htw' _ ψ hψ, map_mul, map_inv _ c₂, hc₂'', hgu]
        simp only [map_mul, map_inv]
        group
      have h2 : b₀ * c₁.1 * b₀⁻¹ * c₂⁻¹ ∈ L := by
        rw [← hVc, Subgroup.mem_comap, h1, ← hVr]
        exact ⟨_, rfl⟩
      have h3 : etaHom L ⟨_, h2⟩ = hatMap ψ y := subHat_injective L (by rw [subHat_eta, h1])
      have hψn : ψ.range.Normal := ⟨fun n hn x => by
        rwa [lattice_comm eL x n, mul_inv_cancel_right]⟩
      have h4 : (⟨_, h2⟩ : L) ∈ ψ.range := by
        have h5 := (closure_normal_finiteIndex ψ.range).2.2
        rw [← h5, Subgroup.mem_comap, ← subHat_range, ← hatMap_range ψ hinj]
        exact ⟨y, h3.symm⟩
      obtain ⟨v, hv⟩ := h4
      have h6 := congrArg Subtype.val hv
      rw [hψ] at h6
      have h7 : c₂ = v.1 * (b₀ * c₁.1 * b₀⁻¹) * v.1⁻¹ := by
        have h8 := congrArg (fun t => (t⁻¹ * (b₀ * c₁.1 * b₀⁻¹))) h6
        simp only at h8
        calc c₂ = (b₀ * c₁.1 * b₀⁻¹ * c₂⁻¹)⁻¹ * (b₀ * c₁.1 * b₀⁻¹) := by group
          _ = _ := by rw [← h8]; group
      refine ⟨v.1 * b₀, ?_⟩
      have h9 : v.1 * b₀ * c₁.1 * (v.1 * b₀)⁻¹ = c₂ := by rw [h7]; group
      rw [h9]
      exact hc₂

end BridsonSeifertProfinite.Proofs
