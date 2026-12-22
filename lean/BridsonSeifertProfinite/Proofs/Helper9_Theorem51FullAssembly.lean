-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.Helper4_Theorem51Boundary
public import BridsonSeifertProfinite.Proofs.Helper5_ProductBridge
public import BridsonSeifertProfinite.Proofs.Helper7_Section3FullAssembly
public import BridsonSeifertProfinite.Proofs.Helper26_TorsionFreeCompletion
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import BridsonSeifertProfinite.Proofs.Section5
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 9: Full Printed Assembly of Theorem 5.1 (Seifert Groups with Boundary)

Assembles ALL THREE cases of Theorem 5.1 (`[Xu §8.1]`, Section 5) directly from our proved
modules (`Section5`, `Helper4_Theorem51Boundary`, `Lemma42Main`, `Helper1_Theorem21Full`,
`Helper5_ProductBridge`):
1. Solid torus / thickened torus (`ℤ`, `ℤ²`) — 100% unconditional.
2. Twisted interval bundle over the Klein bottle (`KleinBottleGroup`) — 100% unconditional.
3. Hyperbolic / virtually-free boundary Seifert extensions `1 → ⟨h⟩ ≅ ℤ → Π → B → 1` over
   `B = F_ℓ * C_{p_1} * ⋯ * C_{p_a}` (`p_i ≥ 2`, virtually nonabelian free) — from ONLY
   `ProTwoDetectionStmt` (Lemma 2.2), `[GoelNonCoc Thm A]` (`IndividualProfiniteRigid B`), and
   the torsion-free `completion Π` (`Helper26_TorsionFreeCompletion`). -/

/-! ### Completed homomorphisms and isomorphisms of completions -/

/-- The morphism of completions induced by a homomorphism of discrete groups. -/
private noncomputable def hatMap {A B : Type} [Group A] [Group B] (φ : A →* B) :
    completion (GrpCat.of A) ⟶ completion (GrpCat.of B) :=
  lift (GrpCat.ofHom ((etaHom B).comp φ))

private lemma hatMap_eta {A B : Type} [Group A] [Group B] (φ : A →* B) (x : A) :
    profHom (hatMap φ) (etaHom A x) = etaHom B (φ x) :=
  liftHom_eta ((etaHom B).comp φ) x

private lemma hatMap_surjective {A B : Type} [Group A] [Group B] (φ : A →* B)
    (hφ : Function.Surjective φ) : Function.Surjective (profHom (hatMap φ)) := by
  refine liftHom_surjective ((etaHom B).comp φ) ?_
  rw [DenseRange, MonoidHom.coe_comp, hφ.range_comp]
  exact denseRange_etaHom B

private lemma profHom_inv_hom {A B : ProfiniteGrp.{0}} (e : A ≅ B) (x : A) :
    profHom e.inv (profHom e.hom x) = x :=
  ProfiniteGrp.inv_hom_apply e x

private lemma profHom_hom_inv {A B : ProfiniteGrp.{0}} (e : A ≅ B) (x : B) :
    profHom e.hom (profHom e.inv x) = x :=
  ProfiniteGrp.hom_inv_apply e x

private lemma etaHom_injective {X : Type} [Group X] (hX : IsResiduallyFinite X) :
    Function.Injective (etaHom X) :=
  (etaFn_injective_iff_residuallyFinite (GrpCat.of X)).mpr
    ((isResiduallyFinite_iff_mathlib X).mp hX)

private lemma exists_surjective_of_completion_iso {G H : Type} [Group G] [Group H]
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of H)) (Q : Type) [Group Q] [Finite Q]
    (f : G →* Q) (hf : Function.Surjective f) : ∃ g : H →* Q, Function.Surjective g := by
  let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
  have hdisc : DiscreteTopology PQ := ⟨rfl⟩
  let F : completion (GrpCat.of H) →* PQ := (liftHom (P := PQ) f).comp (profHom Φ.inv)
  have hF : Continuous F := (continuous_liftHom (P := PQ) f).comp (continuous_profHom Φ.inv)
  refine ⟨F.comp (etaHom H), fun q => ?_⟩
  obtain ⟨g, hg⟩ := hf q
  have hy : F (profHom Φ.hom (etaHom G g)) = q := by
    change liftHom (P := PQ) f (profHom Φ.inv (profHom Φ.hom (etaHom G g))) = q
    rw [profHom_inv_hom]
    exact (liftHom_eta (P := PQ) f g).trans hg
  exact (denseRange_etaHom H).exists_mem_open
    ((isOpen_discrete ({q} : Set PQ)).preimage hF) ⟨_, hy⟩

/-- Groups with isomorphic profinite completions have the same finite quotients. -/
theorem hasSameFiniteQuotientSet_of_completion_iso {G H : Type} [Group G] [Group H]
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of H)) : HasSameFiniteQuotientSet G H :=
  fun Q _ _ => ⟨fun ⟨f, hf⟩ => exists_surjective_of_completion_iso Φ Q f hf,
    fun ⟨f, hf⟩ => exists_surjective_of_completion_iso Φ.symm Q f hf⟩

/-- Right exactness: the discrete kernel is dense in the kernel of the completed surjection. -/
private lemma closure_etaHom_ker {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) :
    closure (etaHom A '' (f.ker : Set A)) =
      ((profHom (hatMap f)).ker : Set (completion (GrpCat.of A))) := by
  have hc := continuous_profHom (hatMap f)
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_singleton.preimage hc)
    rintro _ ⟨a, ha, rfl⟩
    change profHom (hatMap f) (etaHom A a) = 1
    rw [hatMap_eta, MonoidHom.mem_ker.mp ha, map_one]
  · intro x hx
    have hx1 : profHom (hatMap f) x = 1 := hx
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hO.preimage (continuous_const_mul x)) (show x * 1 ∈ O by rwa [mul_one])
    have hVo : IsOpen (V.toSubgroup : Set (completion (GrpCat.of A))) := V.isOpen'
    have hVfin : Finite (completion (GrpCat.of A) ⧸ V.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen _ hVo
    have hVidx : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let N : Subgroup A := V.toSubgroup.comap (etaHom A)
    have hNidx : N.FiniteIndex := inferInstance
    have hNn : (N.map f).Normal := (inferInstance : N.Normal).map f hf
    have hNf : (N.map f).FiniteIndex :=
      ⟨fun h0 => hNidx.index_ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ N.index_map_dvd hf))⟩
    obtain ⟨W, -, hWo, hW⟩ := exists_open_normal_comap_eta (N.map f)
    obtain ⟨a, ha1, ha2⟩ := (denseRange_etaHom A).exists_mem_open
      ((hVo.preimage (continuous_const_mul x⁻¹)).inter (hWo.preimage hc))
      ⟨x, by simp, by
        change profHom (hatMap f) x ∈ W
        rw [hx1]; exact W.one_mem⟩
    have ha3 : f a ∈ N.map f := by
      rw [← hW, Subgroup.mem_comap, ← hatMap_eta]
      exact ha2
    obtain ⟨n, hn, hna⟩ := ha3
    refine ⟨etaHom A (a * n⁻¹), ?_, a * n⁻¹, ?_, rfl⟩
    · have h1 : x⁻¹ * etaHom A (a * n⁻¹) ∈ V.toSubgroup := by
        rw [map_mul, map_inv, ← mul_assoc]
        exact mul_mem ha1 (inv_mem hn)
      have h2 : x * (x⁻¹ * etaHom A (a * n⁻¹)) ∈ O := hV h1
      rwa [mul_inv_cancel_left] at h2
    · change f (a * n⁻¹) = 1
      rw [map_mul, map_inv, hna, mul_inv_cancel]

/-! ### Residual finiteness -/

private lemma isResiduallyFinite_of_injective {X Y : Type} [Group X] [Group Y] (j : X →* Y)
    (hj : Function.Injective j) (hY : IsResiduallyFinite Y) : IsResiduallyFinite X := by
  intro x hx
  obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hY (j x) fun h => hx (hj (h.trans (map_one j).symm))
  exact ⟨Q, hQ, hfin, φ.comp j, hφ⟩

private lemma isResiduallyFinite_completion (X : Type) [Group X] :
    IsResiduallyFinite (completion (GrpCat.of X)) := by
  intro x hx
  have hex : ∃ N : FiniteIndexNormalSubgroup (GrpCat.of X),
      x.val N ≠ (1 : completion (GrpCat.of X)).val N := by
    by_contra hall
    push Not at hall
    exact hx (ProfiniteGrp.limit_ext _ _ _ hall)
  obtain ⟨N, hN⟩ := hex
  have hfin : Finite (X ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  let ev : completion (GrpCat.of X) →* X ⧸ N.toSubgroup :=
    { toFun := fun y => y.val N
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨X ⧸ N.toSubgroup, inferInstance, hfin, ev, hN⟩

private lemma isResiduallyFinite_of_finiteIndex {B : Type} [Group B] (U : Subgroup B)
    [U.FiniteIndex] (hU : IsResiduallyFinite U) : IsResiduallyFinite B := by
  intro x hx
  by_cases hxU : x ∈ U
  · obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hU ⟨x, hxU⟩ fun h => hx (congrArg Subtype.val h)
    obtain ⟨N, hN⟩ := finite_index_normal_core_of_subgroup_sep U Q φ
    exact ⟨B ⧸ N.toSubgroup, inferInstance, Subgroup.finite_quotient_of_finiteIndex,
      QuotientGroup.mk' N.toSubgroup, fun h => hφ (hN ⟨x, hxU⟩ ((QuotientGroup.eq_one_iff x).mp h))⟩
  · exact ⟨B ⧸ U.normalCore, inferInstance, Subgroup.finite_quotient_of_finiteIndex,
      QuotientGroup.mk' U.normalCore,
      fun h => hxU (U.normalCore_le ((QuotientGroup.eq_one_iff x).mp h))⟩

private lemma isResiduallyFinite_of_ker {A B : Type} [Group A] [Group B] (π : A →* B)
    (hB : IsResiduallyFinite B) (hK : IsResiduallyFinite π.ker)
    (hPI : ProfiniteSubgroupInjective π.ker) : IsResiduallyFinite A := by
  intro x hx
  by_cases hxK : x ∈ π.ker
  · obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hK ⟨x, hxK⟩ fun h => hx (congrArg Subtype.val h)
    obtain ⟨F, hF, hFfin, ψ, hψ⟩ := hPI Q φ
    exact ⟨F, hF, hFfin, ψ, fun h => hφ (hψ ⟨x, hxK⟩ h)⟩
  · obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hB (π x) hxK
    exact ⟨Q, hQ, hfin, φ.comp π, hφ⟩

private lemma isResiduallyFinite_int : IsResiduallyFinite (Multiplicative ℤ) :=
  isResiduallyFinite_of_injective
    (FreeGroup.mulEquivIntOfUnique : FreeGroup Unit ≃* Multiplicative ℤ).symm.toMonoidHom
    (MulEquiv.injective _) freeGroup_isResiduallyFinite

/-! ### Sign actions on closures of cyclic subgroups -/

section SignAction

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]

private lemma conj_eq_self_on_closure {c x : T} (h : x * c * x⁻¹ = c) :
    ∀ y ∈ closure (Subgroup.zpowers c : Set T), x * y * x⁻¹ = y := by
  intro y hy
  have hcl : IsClosed {y : T | x * y * x⁻¹ = y} := isClosed_eq (by fun_prop) continuous_id
  refine closure_minimal ?_ hcl hy
  rintro _ ⟨k, rfl⟩
  change x * c ^ k * x⁻¹ = c ^ k
  rw [← conj_zpow, h]

private lemma conj_eq_inv_on_closure {c x : T} (h : x * c * x⁻¹ = c⁻¹) :
    ∀ y ∈ closure (Subgroup.zpowers c : Set T), x * y * x⁻¹ = y⁻¹ := by
  intro y hy
  have hcl : IsClosed {y : T | x * y * x⁻¹ = y⁻¹} := isClosed_eq (by fun_prop) continuous_inv
  refine closure_minimal ?_ hcl hy
  rintro _ ⟨k, rfl⟩
  change x * c ^ k * x⁻¹ = (c ^ k)⁻¹
  rw [← conj_zpow, h, inv_zpow]

private lemma comm_on_closure {c : T} : ∀ x ∈ closure (Subgroup.zpowers c : Set T),
    ∀ y ∈ closure (Subgroup.zpowers c : Set T), x * y = y * x := by
  intro x hx y hy
  have hcl : IsClosed {x : T | x * c * x⁻¹ = c} := isClosed_eq (by fun_prop) continuous_const
  have hxc : x * c * x⁻¹ = c := by
    refine closure_minimal ?_ hcl hx
    rintro _ ⟨k, rfl⟩
    change c ^ k * c * (c ^ k)⁻¹ = c
    group
  exact mul_inv_eq_iff_eq_mul.mp (conj_eq_self_on_closure hxc y hy)

variable {X : Type*} [Group X] {ψ : X →* T} {h : X}

/-- A sign action on a cyclic subgroup of a dense subgroup extends to the closures. -/
private lemma sign_on_closure (hd : DenseRange ψ)
    (hs : ∀ g : X, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹) (x : T) :
    (∀ y ∈ closure (Subgroup.zpowers (ψ h) : Set T), x * y * x⁻¹ = y) ∨
      ∀ y ∈ closure (Subgroup.zpowers (ψ h) : Set T), x * y * x⁻¹ = y⁻¹ := by
  have hx : x * ψ h * x⁻¹ = ψ h ∨ x * ψ h * x⁻¹ = (ψ h)⁻¹ := by
    refine hd.induction_on (p := fun x => x * ψ h * x⁻¹ = ψ h ∨ x * ψ h * x⁻¹ = (ψ h)⁻¹) x
      ((isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)) fun g => ?_
    simp only [← map_inv, ← map_mul]
    exact (hs g).imp (congrArg ψ) (congrArg ψ)
  exact hx.imp conj_eq_self_on_closure conj_eq_inv_on_closure

/-- Centrality of an element of a dense subgroup is centrality of the closure it generates. -/
private lemma central_iff_closure (hd : DenseRange ψ) (hinj : Function.Injective ψ) :
    (∀ g : X, g * h = h * g) ↔
      ∀ x : T, ∀ y ∈ closure (Subgroup.zpowers (ψ h) : Set T), x * y = y * x := by
  constructor
  · intro hc x y hy
    have hx : x * ψ h * x⁻¹ = ψ h := by
      refine hd.induction_on (p := fun x => x * ψ h * x⁻¹ = ψ h) x
        (isClosed_eq (by fun_prop) continuous_const) fun g => ?_
      rw [← map_mul, hc g, map_mul, mul_inv_cancel_right]
    exact mul_inv_eq_iff_eq_mul.mp (conj_eq_self_on_closure hx y hy)
  · intro hc g
    apply hinj
    rw [map_mul, map_mul]
    exact hc _ _ (subset_closure (Subgroup.mem_zpowers _))

end SignAction

private lemma image_ker_eq_zpowers {X B T : Type*} [Group X] [Group B] [Group T] (ψ : X →* T)
    (π : X →* B) {h : X} (hker : h ∈ π.ker) (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k) :
    ψ '' (π.ker : Set X) = (Subgroup.zpowers (ψ h) : Set T) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, rfl⟩ := hgen y hy
    exact ⟨k, (map_zpow ψ h k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨h ^ k, zpow_mem hker k, map_zpow ψ h k⟩

/-! ### The steps of the hyperbolic case -/

private lemma isFinitelyPresented_boundaryBaseGroup {a : ℕ} (ℓ : ℕ) (p : Fin a → ℕ) :
    Group.IsFinitelyPresented (BoundaryBaseGroup ℓ p) := by
  have hgen : Finite (BoundaryBaseGen a ℓ) := by
    refine Finite.of_surjective (Sum.elim BoundaryBaseGen.c BoundaryBaseGen.x) ?_
    rintro (i | j)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩
  have hrel : Finite { w : FreeGroup (BoundaryBaseGen a ℓ) | BoundaryBaseRel p w } := by
    refine Set.Finite.subset (Set.finite_range fun i : Fin a =>
      (FreeGroup.of (BoundaryBaseGen.c i) : FreeGroup (BoundaryBaseGen a ℓ)) ^ p i) ?_
    rintro _ ⟨i⟩
    exact ⟨i, rfl⟩
  infer_instance

/-- An infinite cyclic kernel, presented by a generator, is isomorphic to `ℤ`. -/
private lemma ker_equiv_int {X B : Type} [Group X] [Group B] (π : X →* B) {h : X}
    (hker : h ∈ π.ker) (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k)
    (hinf : ∀ k : ℤ, h ^ k = 1 → k = 0) : Nonempty (π.ker ≃* Multiplicative ℤ) := by
  let z : Multiplicative ℤ →* π.ker := zpowersHom π.ker ⟨h, hker⟩
  have hz : ∀ k : Multiplicative ℤ, (z k : X) = h ^ k.toAdd := fun k => by simp [z]
  refine ⟨(MulEquiv.ofBijective z ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_one]
    intro k hk
    have h0 := hinf k.toAdd (by rw [← hz, hk, Subgroup.coe_one])
    exact Multiplicative.toAdd.injective h0
  · intro y
    obtain ⟨k, hk⟩ := hgen y.1 y.2
    exact ⟨Multiplicative.ofAdd k, Subtype.ext ((hz _).trans hk.symm)⟩

/-- A group isomorphic to `ℤ` sitting as a kernel has a generator of infinite order. -/
private lemma exists_ker_generator {X B : Type} [Group X] [Group B] (π : X →* B)
    (e : π.ker ≃* Multiplicative ℤ) :
    ∃ h ∈ π.ker, (∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k) ∧ ∀ k : ℤ, h ^ k = 1 → k = 0 := by
  let t : π.ker := e.symm (Multiplicative.ofAdd 1)
  have ht : ∀ k : ℤ, e (t ^ k) = Multiplicative.ofAdd k := fun k => by
    rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨t.1, t.2, fun y hy => ⟨(e ⟨y, hy⟩).toAdd, ?_⟩, fun k hk => ?_⟩
  · have h1 : (⟨y, hy⟩ : π.ker) = t ^ (e ⟨y, hy⟩).toAdd := e.injective (by rw [ht, ofAdd_toAdd])
    exact congrArg Subtype.val h1
  · have h1 : t ^ k = 1 := Subtype.ext hk
    have h2 := ht k
    rw [h1, map_one] at h2
    exact Multiplicative.ofAdd.injective h2.symm

/-- Lemma 4.2 for a generated sign-acted kernel, together with residual finiteness of the
extension over a residually finite base. -/
private lemma cyclic_extension_facts {Pi B : Type} [Group Pi] [Group.FG Pi] [Group B]
    [Group.IsFinitelyPresented B] (hB : IsResiduallyFinite B)
    (π : Pi →* B) (hπ : Function.Surjective π) (U : Subgroup B) [U.FiniteIndex]
    (hU : IsFreeOrPosGenusSurface U) {h : Pi} (hker : h ∈ π.ker)
    (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k) (hinf : ∀ k : ℤ, h ^ k = 1 → k = 0)
    (hsign : ∀ x : Pi, x * h * x⁻¹ = h ∨ x * h * x⁻¹ = h⁻¹) :
    IsResiduallyFinite Pi ∧ Function.Injective (subHat π.ker) := by
  obtain ⟨-, hPI, hinj, -⟩ := lem_cyclic_kernel_unconditional π hπ
    (fun x hx y hy => by
      obtain ⟨m, rfl⟩ := hgen x hx
      obtain ⟨n, rfl⟩ := hgen y hy
      exact zpow_mul_comm h m n)
    (fun g => (hsign g).imp
      (fun hg x hx => by obtain ⟨m, rfl⟩ := hgen x hx; rw [← conj_zpow, hg])
      (fun hg x hx => by obtain ⟨m, rfl⟩ := hgen x hx; rw [← conj_zpow, hg, inv_zpow]))
    U hU
  obtain ⟨e⟩ := ker_equiv_int π hker hgen hinf
  exact ⟨isResiduallyFinite_of_ker π hB
    (isResiduallyFinite_of_injective e.toMonoidHom e.injective isResiduallyFinite_int) hPI, hinj⟩

/-- Recovery of the base quotient on the competitor `G` (Theorem 2.1 and individual rigidity). -/
private lemma exists_base_quotient
    (hPro2 : ProTwoDetectionStmt)
    {G Pi B : Type} [Group G] [Group.FG G] [Group Pi] [Group B]
    (M : FuchsianBaseModel)
    (hSurf : M.IsSurface → SurfaceFiniteCoverInput)
    (U : Subgroup B) [U.FiniteIndex] (hU : Nonempty (U ≃* M.grp))
    (hB_rigid : IndividualProfiniteRigid B)
    (π : Pi →* B) (hπ : Function.Surjective π) {h : Pi} (hker : h ∈ π.ker)
    (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) :
    ∃ u : G →* B, Function.Surjective u ∧
      closure (((profHom Φ.hom).comp (etaHom G)) '' (u.ker : Set G)) =
        closure (Subgroup.zpowers (etaHom Pi h) : Set (completion (GrpCat.of Pi))) := by
  let p := hatMap π
  let f : completion (GrpCat.of G) ⟶ completion (GrpCat.of B) := Φ.hom ≫ p
  have hp_ker : ((profHom p).ker : Set (completion (GrpCat.of Pi))) =
      closure (Subgroup.zpowers (etaHom Pi h) : Set (completion (GrpCat.of Pi))) := by
    rw [← image_ker_eq_zpowers (etaHom Pi) π hker hgen]
    exact (closure_etaHom_ker π hπ).symm
  have hf_apply : ∀ x, profHom f x = profHom p (profHom Φ.hom x) := fun _ => rfl
  have hf_surj : Function.Surjective (profHom f) := fun z => by
    obtain ⟨y, hy⟩ := hatMap_surjective π hπ z
    exact ⟨profHom Φ.inv y, by rw [hf_apply, profHom_hom_inv]; exact hy⟩
  let c : completion (GrpCat.of G) := profHom Φ.inv (etaHom Pi h)
  have hc : c ∈ (profHom f).ker := by
    rw [MonoidHom.mem_ker, hf_apply, profHom_hom_inv, hatMap_eta, MonoidHom.mem_ker.mp hker,
      map_one]
  have htop : Subgroup.topologicalClosure (Subgroup.closure
      (({c} : Finset (completion (GrpCat.of G))) : Set (completion (GrpCat.of G)))) =
        (profHom f).ker := by
    rw [Finset.coe_singleton]
    apply le_antisymm
    · refine Subgroup.topologicalClosure_minimal _ ?_
        (isClosed_singleton.preimage (continuous_profHom f))
      rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact hc
    · intro x hx
      have h1 : profHom Φ.hom x ∈ ((profHom p).ker : Set (completion (GrpCat.of Pi))) := hx
      rw [hp_ker] at h1
      have h2 := image_closure_subset_closure_image (continuous_profHom Φ.inv) ⟨_, h1, rfl⟩
      rw [profHom_inv_hom] at h2
      refine closure_mono ?_ h2
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      change profHom Φ.inv (etaHom Pi h ^ k) ∈ Subgroup.closure {c}
      rw [map_zpow]
      exact zpow_mem (Subgroup.subset_closure (Set.mem_singleton c)) k
  obtain ⟨u, -, hu, -, hcl⟩ := cor_fuchsian_recovery_from_pro2 hPro2 G B M hSurf U hU f hf_surj
    ⟨{c}, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc, htop⟩ (by
      intro discreteHom hiso
      have hFG : Group.FG discreteHom.range :=
        Group.fg_of_surjective discreteHom.rangeRestrict_surjective
      exact hB_rigid discreteHom.range
        (isResiduallyFinite_of_injective discreteHom.range.subtype Subtype.val_injective
          (isResiduallyFinite_completion B))
        ⟨asIso (lift (GrpCat.ofHom discreteHom.range.subtype))⟩)
  refine ⟨u, hu, ?_⟩
  have hΦ := continuous_profHom Φ.hom
  rw [MonoidHom.coe_comp, Set.image_comp, hΦ.isClosedMap.closure_image_eq_of_continuous hΦ,
    ← hp_ker]
  refine (congrArg _ hcl).trans (Set.Subset.antisymm ?_ fun y hy => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · refine ⟨profHom Φ.inv y, ?_, profHom_hom_inv Φ y⟩
    change profHom p (profHom Φ.hom (profHom Φ.inv y)) = 1
    rw [profHom_hom_inv]
    exact hy

/-- The closed kernel upstairs is `ℤ̂`, transported back from the model extension. -/
private lemma closure_ker_equiv_zhat {G Pi B : Type} [Group G] [Group Pi] [Group B]
    (π : Pi →* B) {h : Pi} (hker : h ∈ π.ker) (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k)
    (hinf : ∀ k : ℤ, h ^ k = 1 → k = 0) (hinj : Function.Injective (subHat π.ker))
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) (u : G →* B)
    (hcl : closure (((profHom Φ.hom).comp (etaHom G)) '' (u.ker : Set G)) =
      closure (Subgroup.zpowers (etaHom Pi h) : Set (completion (GrpCat.of Pi)))) :
    Nonempty (ContinuousMulEquiv (Subgroup.topologicalClosure (u.ker.map (etaHom G)))
      (completion (GrpCat.of (Multiplicative ℤ)))) := by
  have hΦ := continuous_profHom Φ.hom
  have hmem : ∀ x, x ∈ Subgroup.topologicalClosure (u.ker.map (etaHom G)) ↔
      profHom Φ.hom x ∈ (subHat π.ker).range := by
    intro x
    have h1 : ((subHat π.ker).range : Set (completion (GrpCat.of Pi))) =
        profHom Φ.hom '' closure (etaHom G '' (u.ker : Set G)) := by
      rw [subHat_range, Subgroup.topologicalClosure_coe, Subgroup.coe_map,
        image_ker_eq_zpowers (etaHom Pi) π hker hgen, ← hcl, MonoidHom.coe_comp, Set.image_comp,
        hΦ.isClosedMap.closure_image_eq_of_continuous hΦ]
    rw [← SetLike.mem_coe (x := profHom Φ.hom x), h1,
      (Function.LeftInverse.injective (profHom_inv_hom Φ)).mem_set_image]
    rfl
  let κ : completion (GrpCat.of π.ker) →* Subgroup.topologicalClosure (u.ker.map (etaHom G)) :=
    ((profHom Φ.inv).comp (subHat π.ker)).codRestrict _ fun x => (hmem _).mpr (by
      rw [MonoidHom.comp_apply, profHom_hom_inv]
      exact ⟨x, rfl⟩)
  have hκ : Continuous κ :=
    ((continuous_profHom Φ.inv).comp (continuous_subHat π.ker)).subtype_mk _
  obtain ⟨eκ⟩ := nonempty_continuousMulEquiv_of_bijective κ hκ ⟨fun x y hxy =>
      hinj (Function.LeftInverse.injective (profHom_hom_inv Φ) (congrArg Subtype.val hxy)),
    fun y => by
      obtain ⟨x, hx⟩ := (hmem y.1).mp y.2
      refine ⟨x, Subtype.ext ?_⟩
      change profHom Φ.inv (subHat π.ker x) = y.1
      rw [hx, profHom_inv_hom]⟩
  obtain ⟨e⟩ := ker_equiv_int π hker hgen hinf
  obtain ⟨eZ⟩ := nonempty_continuousMulEquiv_of_bijective (isoHat e) (continuous_isoHat e)
    (isoHat_bijective e)
  exact ⟨eκ.symm.trans eZ⟩

/-- **Theorem 5.1, Case 1 (Solid Torus & Thickened Torus — 100% Unconditional):**
Any finitely generated residually finite group `G` with `completion G ≅ completion ℤ^r`
is isomorphic to `ℤ^r`. -/
theorem thm_boundary_abelian_assembled
    (r : ℕ) (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (Fin r → Multiplicative ℤ))) :
    Nonempty (G ≃* (Fin r → Multiplicative ℤ)) := by
  exact iso_zpow_of_sameFiniteQuotientSet_zpow G hG_RF r
    (hasSameFiniteQuotientSet_of_completion_iso Φ)

/-- **Theorem 5.1, Case 2 (Twisted Interval Bundle over Klein Bottle — 100% Unconditional):**
Any finitely generated residually finite group `G` with `completion G ≅ completion K`
for any Klein bottle group `K` (`IsSplitInversionZByZ K`, `ℤ ⋉_{-1} ℤ`) is isomorphic to `K`. -/
theorem thm_boundary_klein_assembled
    (G K : Type) [Group G] [Group.FG G] [Group K]
    (hG_RF : IsResiduallyFinite G)
    (hK : IsSplitInversionZByZ K)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of K)) :
    Nonempty (G ≃* K) := by
  exact kleinBottleGroup_profinite_rigid G K hG_RF hK
    (hasSameFiniteQuotientSet_of_completion_iso Φ)

/-- **Theorem 5.1, Case 3 (Virtually-Free / Hyperbolic Boundary Seifert Groups — Full Assembly):**
Let `B = BoundaryBaseGroup ℓ p = F_ℓ * C_{p_1} * ⋯ * C_{p_a}` (`p_i ≥ 2`) have a finite-index
nonabelian free subgroup `U ≃* F_r` (`r ≥ 2`). Let `Pi` be a finitely generated extension
`1 → ⟨hPi⟩ ≅ ℤ → Pi → B → 1` with sign action, whose profinite completion `completion Pi` is
torsion-free.
Assuming ONLY `ProTwoDetectionStmt` (Lemma 2.2) and `[GoelNonCoc Thm A]` (`IndividualProfiniteRigid B`),
every finitely generated residually finite group `G` with `completion G ≅ completion Pi` is
isomorphic to `Pi`. -/
theorem thm_boundary_hyperbolic_assembled
    (hPro2 : ProTwoDetectionStmt)
    {a ℓ : ℕ} (p : Fin a → ℕ) (hp : ∀ i, 2 ≤ p i)
    (U : Subgroup (BoundaryBaseGroup ℓ p)) [U.FiniteIndex]
    (r : ℕ) (hr : 2 ≤ r) (hU : Nonempty (U ≃* FreeGroup (Fin r)))
    (hB_rigid : IndividualProfiniteRigid (BoundaryBaseGroup ℓ p))
    (Pi : Type) [Group Pi] [Group.FG Pi]
    (πPi : Pi →* BoundaryBaseGroup ℓ p) (hπPi : Function.Surjective πPi)
    (hPi : Pi) (hhPi_ker : hPi ∈ πPi.ker)
    (hhPi_gen : ∀ y ∈ πPi.ker, ∃ k : ℤ, y = hPi ^ k)
    (hhPi_inf : ∀ k : ℤ, hPi ^ k = 1 → k = 0)
    (hsignPi : ∀ x : Pi, x * hPi * x⁻¹ = hPi ∨ x * hPi * x⁻¹ = hPi⁻¹)
    (hPiHat_tf : ∀ (x : completion (GrpCat.of Pi)) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) :
    Nonempty (G ≃* Pi) := by
  have hfp := isFinitelyPresented_boundaryBaseGroup ℓ p
  obtain ⟨eU⟩ := hU
  have hB_RF : IsResiduallyFinite (BoundaryBaseGroup ℓ p) := isResiduallyFinite_of_finiteIndex U
    (isResiduallyFinite_of_injective eU.toMonoidHom eU.injective freeGroup_isResiduallyFinite)
  obtain ⟨hPi_RF, hPi_sub⟩ := cyclic_extension_facts hB_RF πPi hπPi U (Or.inl ⟨r, ⟨eU⟩⟩)
    hhPi_ker hhPi_gen hhPi_inf hsignPi
  obtain ⟨eM⟩ := model_free_equiv r hr
  obtain ⟨u, hu, hcl⟩ := exists_base_quotient hPro2 (.free r hr) (fun h => False.elim h) U
    ⟨eU.trans eM.symm⟩ hB_rigid πPi hπPi hhPi_ker hhPi_gen Φ
  -- the competitor as a dense subgroup of the completion of `Pi`
  let ψ : G →* completion (GrpCat.of Pi) := (profHom Φ.hom).comp (etaHom G)
  have hψ_inj : Function.Injective ψ :=
    (Function.LeftInverse.injective (profHom_inv_hom Φ)).comp (etaHom_injective hG_RF)
  have hψ_dense : DenseRange ψ :=
    (Function.RightInverse.surjective (profHom_hom_inv Φ)).denseRange.comp (denseRange_etaHom G)
      (continuous_profHom Φ.hom)
  have hψ_ker : ∀ x ∈ u.ker, ψ x ∈
      closure (Subgroup.zpowers (etaHom Pi hPi) : Set (completion (GrpCat.of Pi))) :=
    fun x hx => hcl ▸ subset_closure ⟨x, hx, rfl⟩
  have hu_sign : ∀ g : G,
      (∀ x ∈ u.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ u.ker, g * x * g⁻¹ = x⁻¹) := fun g =>
    (sign_on_closure (denseRange_etaHom Pi) hsignPi (ψ g)).imp
      (fun hg x hx => hψ_inj (by simpa only [map_mul, map_inv] using hg _ (hψ_ker x hx)))
      (fun hg x hx => hψ_inj (by simpa only [map_mul, map_inv] using hg _ (hψ_ker x hx)))
  obtain ⟨-, -, -, hZ⟩ := lem_cyclic_kernel_unconditional u hu
    (fun x hx y hy => hψ_inj (by
      rw [map_mul, map_mul]
      exact comm_on_closure _ (hψ_ker x hx) _ (hψ_ker y hy)))
    hu_sign U (Or.inl ⟨r, ⟨eU⟩⟩)
  obtain ⟨eG⟩ := hZ (closure_ker_equiv_zhat πPi hhPi_ker hhPi_gen hhPi_inf hPi_sub Φ u hcl)
  obtain ⟨hG, hhG_ker, hhG_gen, hhG_inf⟩ := exists_ker_generator u eG
  have hcent : (∀ g : G, g * hG = hG * g) ↔ (∀ x : Pi, x * hPi = hPi * x) := by
    rw [central_iff_closure hψ_dense hψ_inj, ← image_ker_eq_zpowers ψ u hhG_ker hhG_gen, hcl]
    exact (central_iff_closure (denseRange_etaHom Pi) (etaHom_injective hPi_RF)).symm
  have htf : ∀ {X : Type} [Group X] (j : X →* completion (GrpCat.of Pi)), Function.Injective j →
      ∀ (x : X) (n : ℕ), 0 < n → x ^ n = 1 → x = 1 := fun j hj x n hn hx =>
    hj ((hPiHat_tf (j x) n hn (by rw [← map_pow, hx, map_one])).trans (map_one j).symm)
  exact boundary_seifert_iso_of_torsion_free_extensions p hp G Pi (htf ψ hψ_inj)
    (htf (etaHom Pi) (etaHom_injective hPi_RF)) u hu πPi hπPi hG hhG_ker hhG_gen hhG_inf
    (fun g => (hu_sign g).imp (fun hg => hg hG hhG_ker) (fun hg => hg hG hhG_ker))
    hPi hhPi_ker hhPi_gen hhPi_inf hsignPi hcent

/-- Torsion-free profinite completion for Case 3 boundary Seifert groups, derived from
torsion-freeness of `Pi` and finite-subgroup conjugacy in the completion of `BoundaryBaseGroup`. -/
theorem boundary_completion_torsion_free
    {a ℓ : ℕ} (p : Fin a → ℕ)
    (U : Subgroup (BoundaryBaseGroup ℓ p)) [U.FiniteIndex]
    (r : ℕ) (hU : Nonempty (U ≃* FreeGroup (Fin r)))
    (Pi : Type) [Group Pi] [Group.FG Pi]
    (πPi : Pi →* BoundaryBaseGroup ℓ p) (hπPi : Function.Surjective πPi)
    (hPi : Pi) (hhPi_ker : hPi ∈ πPi.ker)
    (hhPi_gen : ∀ y ∈ πPi.ker, ∃ k : ℤ, y = hPi ^ k)
    (hhPi_inf : ∀ k : ℤ, hPi ^ k = 1 → k = 0)
    (hsignPi : ∀ x : Pi, x * hPi * x⁻¹ = hPi ∨ x * hPi * x⁻¹ = hPi⁻¹)
    (hPi_tf : ∀ (x : Pi) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (hFP : ∀ C : Subgroup (completion (GrpCat.of (BoundaryBaseGroup ℓ p))), Finite C →
      ∃ u : completion (GrpCat.of (BoundaryBaseGroup ℓ p)), ∀ c ∈ C,
        ∃ b : BoundaryBaseGroup ℓ p, u * c * u⁻¹ = etaHom (BoundaryBaseGroup ℓ p) b) :
    ∀ (x : completion (GrpCat.of Pi)) (n : ℕ), 0 < n → x ^ n = 1 → x = 1 := by
  have hfp := isFinitelyPresented_boundaryBaseGroup ℓ p
  obtain ⟨eU⟩ := hU
  have hB_RF : IsResiduallyFinite (BoundaryBaseGroup ℓ p) := isResiduallyFinite_of_finiteIndex U
    (isResiduallyFinite_of_injective eU.toMonoidHom eU.injective freeGroup_isResiduallyFinite)
  refine completion_torsion_free_of_base hB_RF πPi hπPi U (Or.inl ⟨r, ⟨eU⟩⟩)
    hPi hhPi_ker hhPi_gen hhPi_inf hsignPi hPi_tf fun y l hl hy => ?_
  have hC_fin : Finite (Subgroup.zpowers y) := by
    have hstep : ∀ (i : Fin l), ∃ j : Fin l, y ^ j.1 = y ^ i.1 * y := fun i => by
      by_cases h : i.1 + 1 < l
      · exact ⟨⟨i.1 + 1, h⟩, by rw [pow_succ]⟩
      · refine ⟨⟨0, hl.pos⟩, ?_⟩
        have heq : i.1 + 1 = l := by omega
        rw [pow_zero, ← pow_succ, heq, hy]
    have hstep_inv : ∀ (i : Fin l), ∃ j : Fin l, y ^ j.1 = y ^ i.1 * y⁻¹ := fun i => by
      by_cases h : 0 < i.1
      · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
        have heq : i.1 - 1 + 1 = i.1 := by omega
        conv_rhs => rw [← heq, pow_succ, mul_inv_cancel_right]
      · refine ⟨⟨l - 1, by omega⟩, ?_⟩
        have hi0 : i.1 = 0 := by omega
        have hl1 : l - 1 + 1 = l := by omega
        rw [hi0, pow_zero, one_mul, eq_inv_iff_mul_eq_one, ← pow_succ, hl1, hy]
    refine Finite.of_surjective (f := fun i : Fin l =>
        (⟨y ^ i.1, Subgroup.mem_zpowers_iff.mpr ⟨(i.1 : ℤ), by simp⟩⟩ : Subgroup.zpowers y)) fun z => ?_
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
    have hk_ex : ∃ i : Fin l, y ^ i.1 = y ^ k := by
      clear hk z
      induction k using Int.induction_on with
      | zero => exact ⟨⟨0, hl.pos⟩, by simp⟩
      | succ n ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨j, hj⟩ := hstep i
        exact ⟨j, by rw [hj, hi, zpow_add_one]⟩
      | pred n ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨j, hj⟩ := hstep_inv i
        exact ⟨j, by rw [hj, hi, zpow_sub_one]⟩
    obtain ⟨i, hi⟩ := hk_ex
    exact ⟨i, Subtype.ext (hi.trans hk)⟩
  obtain ⟨u, hu⟩ := hFP (Subgroup.zpowers y) hC_fin
  obtain ⟨b, hb⟩ := hu y (Subgroup.mem_zpowers y)
  exact ⟨u, b, hb⟩

end BridsonSeifertProfinite.Proofs
