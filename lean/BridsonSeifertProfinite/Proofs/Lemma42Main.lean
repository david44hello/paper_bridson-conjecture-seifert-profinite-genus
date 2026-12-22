-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.AbelianRetractionCore
public import BridsonSeifertProfinite.Proofs.BoundaryPresentedCore
public import BridsonSeifertProfinite.Proofs.Pro2SchreierAndLemma42Core
public import BridsonSeifertProfinite.Proofs.SurfaceIndex2Core
public import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Group

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Part 1: Finite Generation of `C.K` -/

theorem cyclicKernel_fg (C : CyclicKernelSystem) : C.K.FG := by
  let S : Subgroup C.G := Subgroup.closure (C.relators : Set C.G)
  have hS_le : S ≤ C.K := by rw [Subgroup.closure_le]; exact C.hrelators_sub
  have hS_norm : S.Normal := by
    constructor
    intro x hx g
    rcases C.hK_sign g with hpos | hneg
    · rw [hpos x (hS_le hx)]; exact hx
    · rw [hneg x (hS_le hx)]; exact S.inv_mem hx
  have hK_eq_S : C.K = S := le_antisymm
    (fun x hx => Subgroup.normalClosure_le_normal Subgroup.subset_closure (C.hK_normGen x hx))
    hS_le
  let T : Set C.K := { k : C.K | k.1 ∈ (C.relators : Set C.G) }
  have hT_fin : T.Finite := C.relators.finite_toSet.preimage Subtype.val_injective.injOn
  have hT_gen : Subgroup.closure T = ⊤ := by
    rw [eq_top_iff]
    intro k _
    have hkS : k.1 ∈ S := hK_eq_S ▸ k.2
    have hmap : (Subgroup.closure T).map C.K.subtype = S := by
      rw [MonoidHom.map_closure]
      congr 1
      ext g
      simp only [T, Set.mem_image, Set.mem_ofPred_eq, Subgroup.coe_subtype, Finset.mem_coe]
      exact ⟨fun ⟨a, ha, hga⟩ => hga ▸ ha, fun hg => ⟨⟨g, C.hrelators_sub hg⟩, hg, rfl⟩⟩
    rw [← hmap] at hkS
    obtain ⟨k', hk', hk'eq⟩ := hkS
    have : k' = k := Subtype.ext hk'eq
    rwa [← this]
  exact Group.fg_iff.mpr ⟨T, hT_gen, hT_fin⟩

/-! ### Part 2: `ProfiniteSubgroupInjective C.K` via Split Free Extensions and Finite Heisenberg Groups -/

theorem cyclicKernel_profiniteSubgroupInjective (C : CyclicKernelSystem) :
    ProfiniteSubgroupInjective C.K := by
  classical
  intro Q hGQ hFinQ φ
  let _ : Group Q := hGQ
  have : Finite Q := hFinQ
  -- Since C.K is abelian, φ.range is a finite abelian subgroup of Q.
  let instCommRange : CommGroup φ.range :=
    { (inferInstance : Group φ.range) with
      mul_comm := fun a b => by
        obtain ⟨x, hx⟩ := a.2
        obtain ⟨y, hy⟩ := b.2
        apply Subtype.ext
        change a.1 * b.1 = b.1 * a.1
        rw [← hx, ← hy, ← map_mul, ← map_mul]
        congr 1
        exact Subtype.ext (C.hK_comm x.1 x.2 y.1 y.2) }
  let A : Type := Additive φ.range
  have : Finite A := Finite.of_equiv φ.range Additive.ofMul
  let _ : Fintype A := Fintype.ofFinite A
  let m : ℕ := Fintype.card A
  have hm_pos : 0 < m := Fintype.card_pos
  have hAm : ∀ a : A, m • a = 0 := fun a =>
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := a))
  let qK : C.K →* Multiplicative A :=
    { toFun := fun x => Multiplicative.ofAdd (Additive.ofMul (φ.rangeRestrict x))
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hqK_iff : ∀ x : C.K, qK x = 1 ↔ φ x = 1 := by
    intro x
    constructor
    · intro h
      have h1 : Additive.ofMul (φ.rangeRestrict x) = 0 := congrArg Multiplicative.toAdd h
      have h2 : φ.rangeRestrict x = 1 := congrArg Additive.toMul h1
      exact congrArg Subtype.val h2
    · intro h
      have h1 : φ.rangeRestrict x = 1 := Subtype.ext h
      change Multiplicative.ofAdd (Additive.ofMul (φ.rangeRestrict x)) = 1
      rw [h1]; simp
  obtain ⟨H, hH_fi, hKH, hH_cent, hbase⟩ := C.hvirtual_free_or_surface
  let _ : H.FiniteIndex := hH_fi
  let K_H : Subgroup H := C.K.subgroupOf H
  have hK_H_norm : K_H.Normal :=
    ⟨fun x hx g => C.hK_normal.conj_mem x.1 hx g.1⟩
  have hcent_H : ∀ k ∈ K_H, ∀ h : H, h * k = k * h := by
    intro k hk h
    apply Subtype.ext
    change h.1 * k.1 = k.1 * h.1
    have hconj := hH_cent h.1 h.2 k.1 hk
    calc h.1 * k.1 = (h.1 * k.1 * h.1⁻¹) * h.1 := by group
      _ = k.1 * h.1 := by rw [hconj]
  let eK : K_H ≃* C.K :=
    { toFun := fun k => ⟨k.1.1, k.2⟩
      invFun := fun k => ⟨⟨k.1, hKH k.2⟩, k.2⟩
      left_inv := fun k => by ext; rfl
      right_inv := fun k => by ext; rfl
      map_mul' := fun _ _ => rfl }
  have hsep_H : ∃ (F₀ : Type) (_ : Group F₀) (_ : Finite F₀) (Φ : H →* F₀),
      ∀ k : K_H, Φ k.1 = 1 ↔ qK (eK k) = 1 := by
    rcases hbase with ⟨r, ⟨eFree⟩⟩ | ⟨g, hg, ⟨eSurf⟩⟩
    · let π : H →* FreeGroup (Fin r) := eFree.toMonoidHom.comp (QuotientGroup.mk' K_H)
      have hπ_surj : Function.Surjective π :=
        eFree.surjective.comp (QuotientGroup.mk'_surjective K_H)
      have hπ_ker : π.ker = K_H := by
        ext h
        simp only [MonoidHom.mem_ker, π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [MulEquiv.map_eq_one_iff]
        exact QuotientGroup.eq_one_iff h
      exact free_central_ext_finite_sep K_H hcent_H π hπ_surj hπ_ker A (qK.comp eK.toMonoidHom)
    · let π : H →* SurfaceGroup g :=
        ((orientableSurfaceGroupEquivSurfaceGroup g).toMonoidHom.comp eSurf.toMonoidHom).comp
          (QuotientGroup.mk' K_H)
      have hπ_surj : Function.Surjective π :=
        ((orientableSurfaceGroupEquivSurfaceGroup g).surjective.comp eSurf.surjective).comp
          (QuotientGroup.mk'_surjective K_H)
      have hπ_ker : π.ker = K_H := by
        ext h
        simp only [MonoidHom.mem_ker, π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff]
        exact QuotientGroup.eq_one_iff h
      exact surface_central_ext_finite_sep hg K_H hcent_H π hπ_surj hπ_ker m hm_pos A hAm
        (qK.comp eK.toMonoidHom)
  obtain ⟨F₀, hGF₀, hFinF₀, Φ, hΦ⟩ := hsep_H
  let _ : Group F₀ := hGF₀
  have : Finite F₀ := hFinF₀
  obtain ⟨N, hN⟩ := finite_index_normal_core_of_subgroup_sep H F₀ Φ
  have : Finite (C.G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨C.G ⧸ N.toSubgroup, inferInstance, inferInstance, QuotientGroup.mk' N.toSubgroup, ?_⟩
  intro x hx
  have hxN : x.1 ∈ (N : Subgroup C.G) := (QuotientGroup.eq_one_iff x.1).mp hx
  have hΦ0 : Φ ⟨x.1, hKH x.2⟩ = 1 := hN ⟨x.1, hKH x.2⟩ hxN
  have hq0 : qK x = 1 := (hΦ ⟨⟨x.1, hKH x.2⟩, x.2⟩).mp hΦ0
  exact (hqK_iff x).mp hq0

/-! ### Part 3: Profinite Closure Bridge (`K̄ ≅ ℤ̂ → K ≃* ℤ`) -/

theorem completion_map_injective_of_profiniteSubgroupInjective {G : Type} [Group G]
    (K : Subgroup G) (hPI : ProfiniteSubgroupInjective K) :
    Function.Injective (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom K.subtype)) := by
  let ι : completion (GrpCat.of K) ⟶ completion (GrpCat.of G) :=
    ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom K.subtype)
  change Function.Injective ι.hom.toMonoidHom
  rw [injective_iff_map_eq_one]
  intro z hz
  apply ProfiniteGrp.limit_ext
  intro H
  have : Finite (K ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨F, hGF, hFinF, ψ, hψ⟩ := hPI (K ⧸ H.toSubgroup) (QuotientGroup.mk' H.toSubgroup)
  let _ : Group F := hGF
  have : Finite F := hFinF
  let ψK : K →* F := ψ.comp K.subtype
  have : Finite (K ⧸ ψK.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective ψK)
  have : ψK.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let M : FiniteIndexNormalSubgroup K := FiniteIndexNormalSubgroup.ofSubgroup ψK.ker
  have hMH : M ≤ H := by
    intro k hk
    have hψk : ψ k.1 = 1 := MonoidHom.mem_ker.mp hk
    exact (QuotientGroup.eq_one_iff k).mp (hψ k hψk)
  let PF : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of F)
  let f₁ : completion (GrpCat.of K) ⟶ PF :=
    ι ≫ ProfiniteGrp.ProfiniteCompletion.lift (G := GrpCat.of G) (P := PF) (GrpCat.ofHom ψ)
  let f₂ : completion (GrpCat.of K) ⟶ PF :=
    (ProfiniteGrp.limitCone (diagram (GrpCat.of K))).π.app M ≫
      ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom (QuotientGroup.kerLift ψK))
  have hf_eq : f₁ = f₂ := by
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique (G := GrpCat.of K) (P := PF)
    apply GrpCat.hom_ext
    ext k
    have hιk : ι (etaFn (GrpCat.of K) k) = etaFn (GrpCat.of G) k.1 :=
      ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of K)
          (P := completion (GrpCat.of G))
          (GrpCat.ofHom K.subtype ≫ eta (GrpCat.of G))) k
    have hliftk : (ProfiniteGrp.ProfiniteCompletion.lift (G := GrpCat.of G) (P := PF)
        (GrpCat.ofHom ψ)) (etaFn (GrpCat.of G) k.1) = ψ k.1 :=
      ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of G) (P := PF)
          (GrpCat.ofHom ψ)) k.1
    change (ProfiniteGrp.ProfiniteCompletion.lift (G := GrpCat.of G) (P := PF)
        (GrpCat.ofHom ψ)) (ι (etaFn (GrpCat.of K) k)) =
      QuotientGroup.kerLift ψK (QuotientGroup.mk k)
    rw [hιk, hliftk]
    rfl
  have hval : f₁ z = f₂ z := congrArg (fun m : completion (GrpCat.of K) ⟶ PF => m z) hf_eq
  have hz' : ι z = 1 := hz
  have hf1z : f₁ z = 1 := by
    change (ProfiniteGrp.ProfiniteCompletion.lift (G := GrpCat.of G) (P := PF)
        (GrpCat.ofHom ψ)) (ι z) = 1
    rw [hz', map_one]
  have hf2z : f₂ z = QuotientGroup.kerLift ψK (z.val M) := rfl
  rw [hf1z, hf2z] at hval
  have hval' : (1 : F) = QuotientGroup.kerLift ψK (z.val M) := hval
  have hzM : z.val M = 1 :=
    QuotientGroup.kerLift_injective ψK (hval'.symm.trans (map_one _).symm)
  have hcompat := z.prop (homOfLE hMH)
  change ((diagram (GrpCat.of K)).map (homOfLE hMH)) (z.val M) = z.val H at hcompat
  rw [← hcompat, hzM, map_one]
  rfl

theorem cyclicKernel_iso_int_of_closure_equiv (C : CyclicKernelSystem)
    (hfg : C.K.FG) (hPI : ProfiniteSubgroupInjective C.K)
    (he : Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (C.K.map (eta (GrpCat.of C.G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ))))) :
    Nonempty (C.K ≃* Multiplicative ℤ) := by
  classical
  rcases he with ⟨e⟩
  let instCommK : CommGroup C.K :=
    { (inferInstance : Group C.K) with
      mul_comm := fun a b => Subtype.ext (C.hK_comm a.1 a.2 b.1 b.2) }
  have hFGK : Group.FG C.K := hfg
  let ι : completion (GrpCat.of C.K) ⟶ completion (GrpCat.of C.G) :=
    ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom C.K.subtype)
  let Kbar : Subgroup (completion (GrpCat.of C.G)) :=
    Subgroup.topologicalClosure (C.K.map (eta (GrpCat.of C.G)).hom)
  have hι_eta : ∀ k : C.K, ι (etaFn (GrpCat.of C.K) k) = etaFn (GrpCat.of C.G) k.1 := fun k =>
    ConcreteCategory.congr_hom
      (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of C.K)
        (P := completion (GrpCat.of C.G))
        (GrpCat.ofHom C.K.subtype ≫ eta (GrpCat.of C.G))) k
  have hι_mem : ∀ x : completion (GrpCat.of C.K), ι x ∈ Kbar := by
    have hclosed : IsClosed (ι ⁻¹' (Kbar : Set (completion (GrpCat.of C.G)))) :=
      (Subgroup.isClosed_topologicalClosure _).preimage ι.hom.continuous_toFun
    have hsub : Set.range (etaFn (GrpCat.of C.K)) ⊆
        ι ⁻¹' (Kbar : Set (completion (GrpCat.of C.G))) := by
      rintro _ ⟨k, rfl⟩
      change ι (etaFn (GrpCat.of C.K) k) ∈ Kbar
      rw [hι_eta k]
      exact Subgroup.le_topologicalClosure _ ⟨k.1, k.2, rfl⟩
    have huniv : (Set.univ : Set (completion (GrpCat.of C.K))) ⊆
        ι ⁻¹' (Kbar : Set (completion (GrpCat.of C.G))) := by
      rw [← (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of C.K)).closure_eq]
      exact closure_minimal hsub hclosed
    intro x
    exact huniv (Set.mem_univ x)
  have hι_surj : ∀ y : Kbar, ∃ x : completion (GrpCat.of C.K), ι x = y.1 := by
    have hclosed_range : IsClosed (Set.range (ι : completion (GrpCat.of C.K) → completion (GrpCat.of C.G))) :=
      (isCompact_range ι.hom.continuous_toFun).isClosed
    have hsub : (C.K.map (eta (GrpCat.of C.G)).hom : Set (completion (GrpCat.of C.G))) ⊆
        Set.range (ι : completion (GrpCat.of C.K) → completion (GrpCat.of C.G)) := by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨etaFn (GrpCat.of C.K) ⟨g, hg⟩, hι_eta ⟨g, hg⟩⟩
    have hKbar_sub : (Kbar : Set (completion (GrpCat.of C.G))) ⊆
        Set.range (ι : completion (GrpCat.of C.K) → completion (GrpCat.of C.G)) :=
      closure_minimal hsub hclosed_range
    intro y
    exact hKbar_sub y.2
  have hι_inj : Function.Injective ι :=
    completion_map_injective_of_profiniteSubgroupInjective C.K hPI
  let ιHom : completion (GrpCat.of C.K) →* Kbar :=
    { toFun := fun x => ⟨ι x, hι_mem x⟩
      map_one' := Subtype.ext (map_one ι.hom)
      map_mul' := fun x y => Subtype.ext (map_mul ι.hom x y) }
  have hιHom_bij : Function.Bijective ιHom :=
    ⟨fun x y hxy => hι_inj (congrArg Subtype.val hxy),
     fun y => let ⟨x, hx⟩ := hι_surj y; ⟨x, Subtype.ext hx⟩⟩
  let ιEquiv : completion (GrpCat.of C.K) ≃* Kbar := MulEquiv.ofBijective ιHom hιHom_bij
  have hιEquiv_cont : Continuous ιEquiv := ι.hom.continuous_toFun.subtype_mk hι_mem
  let ιHomeo : completion (GrpCat.of C.K) ≃ₜ Kbar :=
    hιEquiv_cont.homeoOfEquivCompactToT2 (f := ιEquiv.toEquiv)
  let eι : ContinuousMulEquiv (completion (GrpCat.of C.K)) Kbar :=
    { ιEquiv with
      continuous_toFun := ιHomeo.continuous_toFun
      continuous_invFun := ιHomeo.continuous_invFun }
  let eTotal : ContinuousMulEquiv (completion (GrpCat.of C.K))
      (completion (GrpCat.of (Multiplicative ℤ))) :=
    eι.trans e
  let eIso : completion (GrpCat.of C.K) ≅ completion (GrpCat.of (Multiplicative ℤ)) :=
    { hom := ProfiniteGrp.ofHom
        { eTotal.toMonoidHom with continuous_toFun := eTotal.continuous_toFun }
      inv := ProfiniteGrp.ofHom
        { eTotal.symm.toMonoidHom with continuous_toFun := eTotal.symm.continuous_toFun }
      hom_inv_id := by ext x; exact eTotal.symm_apply_apply x
      inv_hom_id := by ext x; exact eTotal.apply_symm_apply x }
  have hcard : ∀ (p : ℕ) [Fact p.Prime], Nat.card (C.K →* Multiplicative (ZMod p)) = p ^ 1 := by
    intro p hp
    have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv (ZMod p) Multiplicative.ofAdd
    let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod p)))
    let eq1 : (C.K →* Multiplicative (ZMod p)) ≃
        (GrpCat.of C.K ⟶ (forget₂ ProfiniteGrp GrpCat).obj PQ) :=
      { toFun := fun f => GrpCat.ofHom f
        invFun := fun f => f.hom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eq2 : (GrpCat.of C.K ⟶ (forget₂ ProfiniteGrp GrpCat).obj PQ) ≃
        (completion (GrpCat.of C.K) ⟶ PQ) :=
      (ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of C.K) PQ).symm
    let eq3 : (completion (GrpCat.of C.K) ⟶ PQ) ≃
        (completion (GrpCat.of (Multiplicative ℤ)) ⟶ PQ) :=
      { toFun := fun f => eIso.inv ≫ f
        invFun := fun g => eIso.hom ≫ g
        left_inv := fun f => by dsimp only; rw [← Category.assoc, eIso.hom_inv_id, Category.id_comp]
        right_inv := fun g => by dsimp only; rw [← Category.assoc, eIso.inv_hom_id, Category.id_comp] }
    let eq4 : (completion (GrpCat.of (Multiplicative ℤ)) ⟶ PQ) ≃
        (GrpCat.of (Multiplicative ℤ) ⟶ (forget₂ ProfiniteGrp GrpCat).obj PQ) :=
      ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of (Multiplicative ℤ)) PQ
    let eq5 : (GrpCat.of (Multiplicative ℤ) ⟶ (forget₂ ProfiniteGrp GrpCat).obj PQ) ≃
        (Multiplicative ℤ →* Multiplicative (ZMod p)) :=
      { toFun := fun f => f.hom
        invFun := fun f => GrpCat.ofHom f
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eq6 : (Multiplicative ℤ →* Multiplicative (ZMod p)) ≃ ZMod p :=
      { toFun := fun f => Multiplicative.toAdd (f (Multiplicative.ofAdd (1 : ℤ)))
        invFun := fun a =>
          { toFun := fun z => Multiplicative.ofAdd ((Multiplicative.toAdd z) • a)
            map_one' := by simp
            map_mul' := fun x y => by simp [add_mul] }
        left_inv := fun f => by
          apply MonoidHom.ext; intro z
          have hz : z = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z) := by
            change z = Multiplicative.ofAdd ((Multiplicative.toAdd z) • (1 : ℤ))
            simp
          conv_rhs => rw [hz]
          rw [map_zpow]
          rfl
        right_inv := fun a => by simp }
    have hEquiv := (((((eq1.trans eq2).trans eq3).trans eq4).trans eq5).trans eq6)
    rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, ZMod.card, pow_one]
  obtain ⟨eZ1⟩ := fg_commGroup_iso_zpow_of_prime_hom_card (G := C.K) 1 hcard
  let e1 : (Fin 1 → Multiplicative ℤ) ≃* Multiplicative ℤ :=
    { toFun := fun v => v 0
      invFun := fun z _ => z
      left_inv := fun v => by funext i; rw [Fin.eq_zero i]
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨eZ1.trans e1⟩

/-- Public companion to `lem_cyclic_kernel`: the induced map `K̂ → Ĝ` on profinite completions
is directly injective in `ProfiniteGrp`. -/
theorem cyclicKernel_completion_map_injective (C : CyclicKernelSystem) :
    Function.Injective (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom C.K.subtype)) :=
  completion_map_injective_of_profiniteSubgroupInjective C.K
    (cyclicKernel_profiniteSubgroupInjective C)

/-! ### Complete Lemma 4.2 Theorem -/

theorem lem_cyclic_kernel (C : CyclicKernelSystem) :
    C.K.FG ∧ ProfiniteSubgroupInjective C.K ∧
    (Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (C.K.map (eta (GrpCat.of C.G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ)))) →
      Nonempty (C.K ≃* Multiplicative ℤ)) := by
  have hfg : C.K.FG := cyclicKernel_fg C
  have hPI : ProfiniteSubgroupInjective C.K := cyclicKernel_profiniteSubgroupInjective C
  exact ⟨hfg, hPI, cyclicKernel_iso_int_of_closure_equiv C hfg hPI⟩

/-! ### Part 4: B.H. Neumann's Lemma (`G` f.g., `B` f.p. ⇒ `ker(G ↠ B)` Finitely Normally Generated) & Sign-Action Centralizer -/

/-- **Unconditional Lemma 4.2 Finite-Normal-Generation Deduction (B.H. Neumann's Lemma):**
If `G` is finitely generated and `π : G →* PresentedGroup R_fin` is a surjection onto a
finitely presented group (`R_fin : Finset (FreeGroup (Fin n))`), then `π.ker` is finitely
generated as a normal subgroup of `G`. -/
theorem ker_finitely_normally_generated_of_fg_fp {G : Type} [Group G] [hFG : Group.FG G]
    {n : ℕ} (R_fin : Finset (FreeGroup (Fin n)))
    (π : G →* PresentedGroup (R_fin : Set (FreeGroup (Fin n))))
    (hπ_surj : Function.Surjective π) :
    ∃ rels : Finset G, (rels : Set G) ⊆ (π.ker : Set G) ∧
      ∀ x ∈ π.ker, x ∈ Subgroup.normalClosure (rels : Set G) := by
  classical
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hFG
  let Sfin : Finset G := hS_fin.toFinset
  let liftB : Fin n → G := fun i => Classical.choose (hπ_surj (PresentedGroup.of i))
  have hliftB : ∀ i : Fin n, π (liftB i) = PresentedGroup.of i :=
    fun i => Classical.choose_spec (hπ_surj (PresentedGroup.of i))
  let liftF : FreeGroup (Fin n) →* G := FreeGroup.lift liftB
  have hπ_liftF : π.comp liftF = PresentedGroup.mk (R_fin : Set (FreeGroup (Fin n))) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, liftF, FreeGroup.lift_apply_of]
    exact hliftB i
  have hπ_liftF_apply : ∀ w : FreeGroup (Fin n),
      π (liftF w) = PresentedGroup.mk (R_fin : Set (FreeGroup (Fin n))) w :=
    fun w => congrArg (fun f : FreeGroup (Fin n) →* _ => f w) hπ_liftF
  let wordOf : G → FreeGroup (Fin n) :=
    fun g => Classical.choose (PresentedGroup.mk_surjective (R_fin : Set (FreeGroup (Fin n))) (π g))
  have hwordOf : ∀ g : G,
      PresentedGroup.mk (R_fin : Set (FreeGroup (Fin n))) (wordOf g) = π g :=
    fun g => Classical.choose_spec
      (PresentedGroup.mk_surjective (R_fin : Set (FreeGroup (Fin n))) (π g))
  let rels₁ : Finset G := R_fin.image liftF
  let rels₂ : Finset G := Sfin.image (fun s => s * (liftF (wordOf s))⁻¹)
  let rels : Finset G := rels₁ ∪ rels₂
  have hrels_sub : (rels : Set G) ⊆ (π.ker : Set G) := by
    intro g hg
    rw [Finset.mem_coe, Finset.mem_union] at hg
    rcases hg with h1 | h2
    · rw [Finset.mem_image] at h1
      rcases h1 with ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hπ_liftF_apply]
      exact PresentedGroup.one_of_mem hr
    · rw [Finset.mem_image] at h2
      rcases h2 with ⟨s, _, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hπ_liftF_apply, hwordOf,
        mul_inv_cancel]
  let N : Subgroup G := Subgroup.normalClosure (rels : Set G)
  have hR_kills : ∀ r ∈ (R_fin : Set (FreeGroup (Fin n))),
      FreeGroup.lift (fun i : Fin n => QuotientGroup.mk' N (liftB i)) r = 1 := by
    intro r hr
    have hcomp : FreeGroup.lift (fun i : Fin n => QuotientGroup.mk' N (liftB i)) =
        (QuotientGroup.mk' N).comp liftF := by
      apply FreeGroup.ext_hom
      intro i
      simp [liftF]
    rw [hcomp, MonoidHom.comp_apply]
    have hrN : liftF r ∈ N :=
      Subgroup.subset_normalClosure (Finset.mem_coe.mpr
        (Finset.mem_union_left rels₂ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)))
    exact (QuotientGroup.eq_one_iff (liftF r)).mpr hrN
  let ψ : PresentedGroup (R_fin : Set (FreeGroup (Fin n))) →* (G ⧸ N) :=
    PresentedGroup.toGroup hR_kills
  have hψ_mk : ψ.comp (PresentedGroup.mk (R_fin : Set (FreeGroup (Fin n)))) =
      (QuotientGroup.mk' N).comp liftF := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, liftF, FreeGroup.lift_apply_of]
    exact PresentedGroup.toGroup.of hR_kills
  have hψ_mk_apply : ∀ w : FreeGroup (Fin n),
      ψ (PresentedGroup.mk (R_fin : Set (FreeGroup (Fin n))) w) = QuotientGroup.mk' N (liftF w) :=
    fun w => congrArg (fun f : FreeGroup (Fin n) →* _ => f w) hψ_mk
  have hψ_pi : ∀ g : G, ψ (π g) = QuotientGroup.mk' N g := by
    let EqSub : Subgroup G :=
      { carrier := { g : G | ψ (π g) = QuotientGroup.mk' N g }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change ψ (π (a * b)) = QuotientGroup.mk' N (a * b)
          rw [map_mul, map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha => by
          change ψ (π a⁻¹) = QuotientGroup.mk' N a⁻¹
          rw [map_inv, map_inv, map_inv, ha] }
    have hS_le : S ≤ (EqSub : Set G) := by
      intro s hs
      have hsfin : s ∈ Sfin := hS_fin.mem_toFinset.mpr hs
      have hdiffN : s * (liftF (wordOf s))⁻¹ ∈ N :=
        Subgroup.subset_normalClosure (Finset.mem_coe.mpr
          (Finset.mem_union_right rels₁ (Finset.mem_image.mpr ⟨s, hsfin, rfl⟩)))
      have hq1 : QuotientGroup.mk' N (s * (liftF (wordOf s))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hdiffN
      rw [map_mul, map_inv] at hq1
      have hqs : QuotientGroup.mk' N s = QuotientGroup.mk' N (liftF (wordOf s)) :=
        eq_of_mul_inv_eq_one hq1
      change ψ (π s) = QuotientGroup.mk' N s
      rw [← hwordOf s, hψ_mk_apply, hqs]
    have htop : EqSub = ⊤ := by
      rw [eq_top_iff, ← hS_gen, Subgroup.closure_le]
      exact hS_le
    intro g
    have hg : g ∈ EqSub := by rw [htop]; trivial
    exact hg
  refine ⟨rels, hrels_sub, fun x hx => ?_⟩
  have hq : QuotientGroup.mk' N x = 1 := by
    rw [← hψ_pi x, MonoidHom.mem_ker.mp hx, map_one]
  exact (QuotientGroup.eq_one_iff x).mp hq

/-- Unconditional Lemma 4.2 finite-generation deduction from a finitely presented quotient and
`±1` conjugation action on the kernel (eliminating the `relators`/`hK_normGen` inputs). -/
theorem ker_fg_of_fg_fp_signAction {G : Type} [Group G] [Group.FG G]
    {n : ℕ} (R_fin : Finset (FreeGroup (Fin n)))
    (π : G →* PresentedGroup (R_fin : Set (FreeGroup (Fin n))))
    (hπ_surj : Function.Surjective π)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹)) :
    π.ker.FG := by
  obtain ⟨rels, hrels_sub, hnormGen⟩ := ker_finitely_normally_generated_of_fg_fp R_fin π hπ_surj
  let S : Subgroup G := Subgroup.closure (rels : Set G)
  have hS_le : S ≤ π.ker := by rw [Subgroup.closure_le]; exact hrels_sub
  have hS_norm : S.Normal := by
    constructor
    intro x hx g
    rcases hK_sign g with hpos | hneg
    · rw [hpos x (hS_le hx)]; exact hx
    · rw [hneg x (hS_le hx)]; exact S.inv_mem hx
  have hK_eq_S : π.ker = S := le_antisymm
    (fun x hx => Subgroup.normalClosure_le_normal Subgroup.subset_closure (hnormGen x hx))
    hS_le
  let T : Set π.ker := { k : π.ker | k.1 ∈ (rels : Set G) }
  have hT_fin : T.Finite := rels.finite_toSet.preimage Subtype.val_injective.injOn
  have hT_gen : Subgroup.closure T = ⊤ := by
    rw [eq_top_iff]
    intro k _
    have hkS : k.1 ∈ S := hK_eq_S ▸ k.2
    have hmap : (Subgroup.closure T).map π.ker.subtype = S := by
      rw [MonoidHom.map_closure]
      congr 1
      ext g
      simp only [T, Set.mem_image, Set.mem_ofPred_eq, Subgroup.coe_subtype, Finset.mem_coe]
      exact ⟨fun ⟨a, ha, hga⟩ => hga ▸ ha, fun hg => ⟨⟨g, hrels_sub hg⟩, hg, rfl⟩⟩
    rw [← hmap] at hkS
    obtain ⟨k', hk', hk'eq⟩ := hkS
    have : k' = k := Subtype.ext hk'eq
    rwa [← this]
  exact Group.fg_iff.mpr ⟨T, hT_gen, hT_fin⟩

/-- Unconditional sign-action centralizer theorem: if `G` acts on an abelian normal subgroup `K`
by `±1`, then the centralizer `C_G(K)` is a normal subgroup containing `K` of index `≤ 2`. -/
theorem centralizer_finiteIndex_of_signAction {G : Type} [Group G]
    (K : Subgroup G) (hK_comm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ K, g * x * g⁻¹ = x) ∨ (∀ x ∈ K, g * x * g⁻¹ = x⁻¹)) :
    ∃ C : Subgroup G,
      (∀ g : G, g ∈ C ↔ ∀ x ∈ K, g * x * g⁻¹ = x) ∧
      K ≤ C ∧ C.Normal ∧ C.FiniteIndex ∧ C.index ≤ 2 := by
  let C : Subgroup G :=
    { carrier := { g : G | ∀ x ∈ K, g * x * g⁻¹ = x }
      one_mem' := by intro x _; simp
      mul_mem' := fun {a b} ha hb x hx => by
        calc (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
          _ = a * x * a⁻¹ := by rw [hb x hx]
          _ = x := ha x hx
      inv_mem' := fun {a} ha x hx => by
        calc a⁻¹ * x * a⁻¹⁻¹ = a⁻¹ * (a * x * a⁻¹) * a := by rw [ha x hx]; group
          _ = x := by group }
  have hK_le : K ≤ C := fun k hk x hx => by
    calc k * x * k⁻¹ = (x * k) * k⁻¹ := by rw [hK_comm k hk x hx]
      _ = x := by group
  have hC_norm : C.Normal := by
    constructor
    intro c hc g x hx
    rcases hK_sign g with hpos | hneg
    · have hginv : g⁻¹ * x * g = x := by
        calc g⁻¹ * x * g = g⁻¹ * (g * x * g⁻¹) * g := by rw [hpos x hx]
          _ = x := by group
      calc (g * c * g⁻¹) * x * (g * c * g⁻¹)⁻¹
          = g * (c * (g⁻¹ * x * g) * c⁻¹) * g⁻¹ := by group
        _ = g * (c * x * c⁻¹) * g⁻¹ := by rw [hginv]
        _ = g * x * g⁻¹ := by rw [hc x hx]
        _ = x := hpos x hx
    · have hginv : g⁻¹ * x * g = x⁻¹ := by
        calc g⁻¹ * x * g = g⁻¹ * (g * x * g⁻¹)⁻¹ * g := by rw [hneg x hx, inv_inv]
          _ = x⁻¹ := by group
      calc (g * c * g⁻¹) * x * (g * c * g⁻¹)⁻¹
          = g * (c * (g⁻¹ * x * g) * c⁻¹) * g⁻¹ := by group
        _ = g * (c * x⁻¹ * c⁻¹) * g⁻¹ := by rw [hginv]
        _ = g * x⁻¹ * g⁻¹ := by rw [hc x⁻¹ (K.inv_mem hx)]
        _ = (g * x * g⁻¹)⁻¹ := by group
        _ = x⁻¹⁻¹ := by rw [hneg x hx]
        _ = x := inv_inv x
  have hsurj_bool : ∃ f : Bool → (G ⧸ C), Function.Surjective f := by
    by_cases hall : ∀ g : G, g ∈ C
    · refine ⟨fun _ => 1, fun q => ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C q
      exact ⟨false, ((QuotientGroup.eq_one_iff g).mpr (hall g)).symm⟩
    · push Not at hall
      obtain ⟨g₀, hg₀⟩ := hall
      have hg₀_neg : ∀ x ∈ K, g₀ * x * g₀⁻¹ = x⁻¹ := (hK_sign g₀).resolve_left hg₀
      have hg₀_inv : ∀ x ∈ K, g₀⁻¹ * x * g₀ = x⁻¹ := fun x hx => by
        calc g₀⁻¹ * x * g₀ = g₀⁻¹ * (g₀ * x * g₀⁻¹)⁻¹ * g₀ := by rw [hg₀_neg x hx, inv_inv]
          _ = x⁻¹ := by group
      refine ⟨fun b => if b then QuotientGroup.mk g₀ else 1, fun q => ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C q
      by_cases hg : g ∈ C
      · exact ⟨false, by simp [(QuotientGroup.eq_one_iff g).mpr hg]⟩
      · have hg_neg : ∀ x ∈ K, g * x * g⁻¹ = x⁻¹ := (hK_sign g).resolve_left hg
        have hmem : g₀⁻¹ * g ∈ C := fun x hx => by
          calc (g₀⁻¹ * g) * x * (g₀⁻¹ * g)⁻¹
              = g₀⁻¹ * (g * x * g⁻¹) * g₀ := by group
            _ = g₀⁻¹ * x⁻¹ * g₀ := by rw [hg_neg x hx]
            _ = x⁻¹⁻¹ := hg₀_inv x⁻¹ (K.inv_mem hx)
            _ = x := inv_inv x
        have heq : (QuotientGroup.mk g₀ : G ⧸ C) = QuotientGroup.mk g :=
          QuotientGroup.eq.mpr hmem
        exact ⟨true, by simp [heq]⟩
  obtain ⟨f, hf⟩ := hsurj_bool
  have hfinQ : Finite (G ⧸ C) := Finite.of_surjective f hf
  have hFI : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hle2 : C.index ≤ 2 := by
    rw [Subgroup.index_eq_card]
    have hcard := Nat.card_le_card_of_surjective f hf
    simpa using hcard
  exact ⟨C, fun _ => Iff.rfl, hK_le, hC_norm, hFI, hle2⟩

/-- Direct builder assembling a `CyclicKernelSystem` from `Group.FG G` and a finitely presented
quotient `π : G →* PresentedGroup R_fin` (discharging `relators`, `hrelators_sub`, and
`hK_normGen` via `ker_finitely_normally_generated_of_fg_fp`). -/
noncomputable def cyclicKernelSystem_of_fp_quotient {G : Type} [Group G] [Group.FG G]
    {n : ℕ} (R_fin : Finset (FreeGroup (Fin n)))
    (π : G →* PresentedGroup (R_fin : Set (FreeGroup (Fin n))))
    (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (hvirtual_free_or_surface :
      ∃ (H : Subgroup G), H.FiniteIndex ∧ π.ker ≤ H ∧
        (∀ h ∈ H, ∀ x ∈ π.ker, h * x * h⁻¹ = x) ∧
        ((∃ r : ℕ, Nonempty ((H ⧸ π.ker.subgroupOf H) ≃* FreeGroup (Fin r))) ∨
         (∃ g : ℕ, 1 ≤ g ∧ Nonempty ((H ⧸ π.ker.subgroupOf H) ≃* OrientableSurfaceGroup g)))) :
    CyclicKernelSystem :=
  let h := ker_finitely_normally_generated_of_fg_fp R_fin π hπ_surj
  { G := G
    K := π.ker
    hK_normal := inferInstance
    hK_comm := hK_comm
    hK_sign := hK_sign
    relators := Classical.choose h
    hrelators_sub := (Classical.choose_spec h).1
    hK_normGen := (Classical.choose_spec h).2
    hvirtual_free_or_surface := hvirtual_free_or_surface }

/-! ### Part 5: Arbitrary `Group.IsFinitelyPresented B` & Index-`≤ 2` Central Cover `H = π⁻¹(U) ∩ C_G(K)` -/

/-- B.H. Neumann's Lemma for ANY finitely presented quotient `[Group.IsFinitelyPresented B]`
(via `Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup`). -/
theorem ker_finitely_normally_generated_of_isFinitelyPresented {G B : Type} [Group G] [Group.FG G]
    [Group B] [Group.IsFinitelyPresented B]
    (π : G →* B) (hπ_surj : Function.Surjective π) :
    ∃ rels : Finset G, (rels : Set G) ⊆ (π.ker : Set G) ∧
      ∀ x ∈ π.ker, x ∈ Subgroup.normalClosure (rels : Set G) := by
  classical
  obtain ⟨n, s, hs_fin, ⟨eB⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := B)
  let R_fin : Finset (FreeGroup (Fin n)) := hs_fin.toFinset
  have hs_eq : s = (R_fin : Set (FreeGroup (Fin n))) := (Set.Finite.coe_toFinset hs_fin).symm
  let ePres : PresentedGroup s ≃* PresentedGroup (R_fin : Set (FreeGroup (Fin n))) :=
    QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure hs_eq)
  let eTotal : B ≃* PresentedGroup (R_fin : Set (FreeGroup (Fin n))) := eB.trans ePres
  let π' : G →* PresentedGroup (R_fin : Set (FreeGroup (Fin n))) := eTotal.toMonoidHom.comp π
  have hπ'_surj : Function.Surjective π' := eTotal.surjective.comp hπ_surj
  have hker_eq : π'.ker = π.ker := by
    ext g
    simp [π', MonoidHom.mem_ker]
  obtain ⟨rels, hsub, hnorm⟩ := ker_finitely_normally_generated_of_fg_fp R_fin π' hπ'_surj
  rw [hker_eq] at hsub
  exact ⟨rels, hsub, fun x hx => hnorm x (hker_eq.symm ▸ hx)⟩

/-- Given a surjection `π : G →* B` whose abelian kernel `K = π.ker` has a `±1` conjugation
action `hK_sign`, and ANY finite-index subgroup `U ≤ B`, the central preimage
`H = π⁻¹(U) ∩ C_G(K)` has finite index in `G`, contains and centralizes `K`, and its image
`U' = (H.map π).subgroupOf U` has index `≤ 2` in `U` with `(H ⧸ K.subgroupOf H) ≃* U'`. -/
theorem central_preimage_cover_of_signAction {G B : Type} [Group G] [Group B]
    (π : G →* B) (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (U : Subgroup B) [U.FiniteIndex] :
    ∃ (H : Subgroup G) (U' : Subgroup U),
      H.FiniteIndex ∧ π.ker ≤ H ∧
      (∀ h ∈ H, ∀ x ∈ π.ker, h * x * h⁻¹ = x) ∧
      U'.FiniteIndex ∧ U'.index ≤ 2 ∧
      Nonempty ((H ⧸ π.ker.subgroupOf H) ≃* U') := by
  obtain ⟨C, hC_mem, hK_le_C, hC_norm, hC_fi, hC_le2⟩ :=
    centralizer_finiteIndex_of_signAction π.ker hK_comm hK_sign
  let _ : C.Normal := hC_norm
  let _ : C.FiniteIndex := hC_fi
  let H : Subgroup G := U.comap π ⊓ C
  have hU_comap_fi : (U.comap π).FiniteIndex := by
    have hidx : (U.comap π).index = U.index := Subgroup.index_comap_of_surjective U hπ_surj
    exact ⟨by rw [hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hfin_Ucomap : Finite (G ⧸ U.comap π) := Subgroup.finite_quotient_of_finiteIndex
  have hfin_C : Finite (G ⧸ C) := Subgroup.finite_quotient_of_finiteIndex
  have hfin_H : Finite (G ⧸ H) := by
    let mapH : (G ⧸ H) → (G ⧸ U.comap π) × (G ⧸ C) :=
      Quotient.lift (fun g => (QuotientGroup.mk g, QuotientGroup.mk g)) (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        exact Prod.ext (QuotientGroup.eq.mpr hmem.1) (QuotientGroup.eq.mpr hmem.2))
    refine Finite.of_injective mapH ?_
    intro q₁ q₂ hEq
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        change (QuotientGroup.mk g₁, QuotientGroup.mk g₁) =
          (QuotientGroup.mk g₂, QuotientGroup.mk g₂) at hEq
        exact QuotientGroup.eq.mpr
          ⟨QuotientGroup.eq.mp (congrArg Prod.fst hEq),
           QuotientGroup.eq.mp (congrArg Prod.snd hEq)⟩
  have hH_fi : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hK_le_H : π.ker ≤ H := fun k hk =>
    ⟨by change π k ∈ U; rw [MonoidHom.mem_ker.mp hk]; exact U.one_mem, hK_le_C hk⟩
  have hH_cent : ∀ h ∈ H, ∀ x ∈ π.ker, h * x * h⁻¹ = x := fun h hh x hx =>
    (hC_mem h).mp hh.2 x hx
  let U' : Subgroup U := (H.map π).subgroupOf U
  -- Well-defined homomorphism q : U →* G ⧸ C sending u ↦ mk' C (lift u), with q.ker = U'!
  let liftU : U → G := fun u => Classical.choose (hπ_surj u.1)
  have hliftU : ∀ u : U, π (liftU u) = u.1 := fun u => Classical.choose_spec (hπ_surj u.1)
  have hq_well : ∀ g₁ g₂ : G, π g₁ = π g₂ → QuotientGroup.mk' C g₁ = QuotientGroup.mk' C g₂ := by
    intro g₁ g₂ hEq
    change (QuotientGroup.mk g₁ : G ⧸ C) = QuotientGroup.mk g₂
    rw [QuotientGroup.eq]
    apply hK_le_C
    rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
  let q : U →* (G ⧸ C) :=
    { toFun := fun u => QuotientGroup.mk' C (liftU u)
      map_one' := by
        have h1 : π (liftU 1) = π 1 := by rw [hliftU 1, map_one]; rfl
        rw [hq_well (liftU 1) 1 h1, map_one]
      map_mul' := fun u₁ u₂ => by
        have hm : π (liftU (u₁ * u₂)) = π (liftU u₁ * liftU u₂) := by
          rw [hliftU (u₁ * u₂), map_mul, hliftU u₁, hliftU u₂]; rfl
        rw [hq_well (liftU (u₁ * u₂)) (liftU u₁ * liftU u₂) hm, map_mul] }
  have hq_ker : q.ker = U' := by
    ext u
    simp only [MonoidHom.mem_ker, U', Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · intro hqu
      have hlC : liftU u ∈ C := (QuotientGroup.eq_one_iff (liftU u)).mp hqu
      have hlU : liftU u ∈ U.comap π := by change π (liftU u) ∈ U; rw [hliftU u]; exact u.2
      exact ⟨liftU u, ⟨hlU, hlC⟩, hliftU u⟩
    · rintro ⟨h, hhH, hπh⟩
      change QuotientGroup.mk' C (liftU u) = 1
      rw [hq_well (liftU u) h ((hliftU u).trans hπh.symm)]
      exact (QuotientGroup.eq_one_iff h).mpr hhH.2
  have hU'_norm : U'.Normal := hq_ker ▸ q.normal_ker
  have hinj_U' : Function.Injective (fun x : U ⧸ U' =>
      QuotientGroup.kerLift q ((QuotientGroup.quotientMulEquivOfEq hq_ker.symm) x)) :=
    (QuotientGroup.kerLift_injective q).comp (QuotientGroup.quotientMulEquivOfEq hq_ker.symm).injective
  have hfin_UU' : Finite (U ⧸ U') := Finite.of_injective _ hinj_U'
  have hU'_fi : U'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hU'_le2 : U'.index ≤ 2 := by
    rw [Subgroup.index_eq_card]
    have h1 : Nat.card (U ⧸ U') ≤ Nat.card (G ⧸ C) := Nat.card_le_card_of_injective _ hinj_U'
    rw [← Subgroup.index_eq_card] at h1
    exact le_trans h1 hC_le2
  -- First Isomorphism Theorem: H ⧸ π.ker.subgroupOf H ≃* U'
  let πH : H →* U' :=
    { toFun := fun h => ⟨⟨π h.1, h.2.1⟩, ⟨h.1, h.2, rfl⟩⟩
      map_one' := by ext; exact map_one π
      map_mul' := fun h₁ h₂ => by ext; exact map_mul π h₁.1 h₂.1 }
  have hπH_surj : Function.Surjective πH := by
    rintro ⟨u, ⟨h, hhH, hπh⟩⟩
    refine ⟨⟨h, hhH⟩, ?_⟩
    apply Subtype.ext
    exact Subtype.ext hπh
  have hπH_ker : πH.ker = π.ker.subgroupOf H := by
    ext h
    simp only [MonoidHom.mem_ker, πH, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
      OneMemClass.coe_one, Subgroup.mem_subgroupOf]
  let eQuot : (H ⧸ π.ker.subgroupOf H) ≃* U' :=
    (QuotientGroup.quotientMulEquivOfEq hπH_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj)
  exact ⟨H, U', hH_fi, hK_le_H, hH_cent, hU'_fi, hU'_le2, ⟨eQuot⟩⟩

/-- End-to-end builder assembling a `CyclicKernelSystem` from `[Group.FG G]`,
`[Group.IsFinitelyPresented B]`, a surjection `π : G →* B` with abelian `±1`-acted kernel,
a finite-index subgroup `U ≤ B`, and explicit index-`≤ 2` cover stability of `U`. -/
noncomputable def cyclicKernelSystem_of_isFinitelyPresented_and_index2_cover
    {G B : Type} [Group G] [Group.FG G] [Group B] [Group.IsFinitelyPresented B]
    (π : G →* B) (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (U : Subgroup B) [U.FiniteIndex]
    (hU_index2_stable : ∀ U' : Subgroup U, U'.FiniteIndex → U'.index ≤ 2 →
      (∃ r : ℕ, Nonempty (U' ≃* FreeGroup (Fin r))) ∨
      (∃ g : ℕ, 1 ≤ g ∧ Nonempty (U' ≃* OrientableSurfaceGroup g))) :
    CyclicKernelSystem :=
  let hnorm := ker_finitely_normally_generated_of_isFinitelyPresented π hπ_surj
  have hcov :
      ∃ (H : Subgroup G), H.FiniteIndex ∧ π.ker ≤ H ∧
        (∀ h ∈ H, ∀ x ∈ π.ker, h * x * h⁻¹ = x) ∧
        ((∃ r : ℕ, Nonempty ((H ⧸ π.ker.subgroupOf H) ≃* FreeGroup (Fin r))) ∨
         (∃ g : ℕ, 1 ≤ g ∧ Nonempty ((H ⧸ π.ker.subgroupOf H) ≃* OrientableSurfaceGroup g))) := by
    obtain ⟨H, U', hH_fi, hK_le, hH_cent, hU'_fi, hU'_le2, ⟨eQuot⟩⟩ :=
      central_preimage_cover_of_signAction π hπ_surj hK_comm hK_sign U
    refine ⟨H, hH_fi, hK_le, hH_cent, ?_⟩
    rcases hU_index2_stable U' hU'_fi hU'_le2 with ⟨r, ⟨eF⟩⟩ | ⟨g, hg, ⟨eS⟩⟩
    · exact Or.inl ⟨r, ⟨eQuot.trans eF⟩⟩
    · exact Or.inr ⟨g, hg, ⟨eQuot.trans eS⟩⟩
  { G := G
    K := π.ker
    hK_normal := inferInstance
    hK_comm := hK_comm
    hK_sign := hK_sign
    relators := Classical.choose hnorm
    hrelators_sub := (Classical.choose_spec hnorm).1
    hK_normGen := (Classical.choose_spec hnorm).2
    hvirtual_free_or_surface := hcov }

/-- Printed virtual-base property in Lemma 4.2: a finite-rank free group or a closed
orientable surface group of genus `g ≥ 1`. -/
def IsFreeOrPosGenusSurface (X : Type) [Group X] : Prop :=
  (∃ r : ℕ, Nonempty (X ≃* FreeGroup (Fin r))) ∨
  (∃ g : ℕ, 1 ≤ g ∧ Nonempty (X ≃* OrientableSurfaceGroup g))

/-! ### Part 6: Unconditional Nielsen–Schreier Finite-Rank Closure for Finite-Index Subgroups of `FreeGroup (Fin r)` -/

/-- Any finitely generated free group `FreeGroup α` has finitely many generators (`Finite α`). -/
theorem finite_of_fg_freeGroup {α : Type*} [hFG : Group.FG (FreeGroup α)] : Finite α := by
  classical
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hFG
  let T : Finset α := hS_fin.toFinset.biUnion fun w => (w.toWord.map Prod.fst).toFinset
  have hmemT : ∀ a : α, a ∈ T := by
    intro a
    by_contra ha
    let χ : FreeGroup α →* Multiplicative (ZMod 2) :=
      FreeGroup.lift fun x => if x = a then Multiplicative.ofAdd (1 : ZMod 2) else 1
    have hkill_list : ∀ L : List (α × Bool), (∀ p ∈ L, p.1 ≠ a) → χ (FreeGroup.mk L) = 1 := by
      intro L
      induction L with
      | nil =>
        intro _
        exact map_one χ
      | cons p t ih =>
        intro hne
        have hmk : FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t := rfl
        rw [hmk, map_mul, ih (fun q hq => hne q (List.mem_cons_of_mem p hq)), mul_one]
        have hp_ne : p.1 ≠ a := hne p List.mem_cons_self
        rcases p with ⟨x, b⟩
        cases b
        · have hinv : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := rfl
          rw [hinv, map_inv]
          simp [χ, hp_ne]
        · have hof : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
          rw [hof]
          simp [χ, hp_ne]
    have hS_ker : S ≤ (χ.ker : Set (FreeGroup α)) := by
      intro w hw
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← FreeGroup.mk_toWord (x := w)]
      apply hkill_list
      intro p hp heq
      apply ha
      refine Finset.mem_biUnion.mpr ⟨w, hS_fin.mem_toFinset.mpr hw, ?_⟩
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, heq⟩
    have htop : χ.ker = ⊤ := by
      rw [eq_top_iff, ← hS_gen, Subgroup.closure_le]
      exact hS_ker
    have ha_ker : FreeGroup.of a ∈ χ.ker := by rw [htop]; trivial
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      simpa [χ] using MonoidHom.mem_ker.mp ha_ker
    have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h1
    exact one_ne_zero h10
  have huniv : (Set.univ : Set α).Finite :=
    T.finite_toSet.subset fun a _ => Finset.mem_coe.mpr (hmemT a)
  exact Set.finite_univ_iff.mp huniv

/-- **Unconditional Nielsen–Schreier Finite-Rank Theorem:**
Every finite-index subgroup `U'` of `FreeGroup (Fin r)` is isomorphic to `FreeGroup (Fin r')`
for some `r' : ℕ`. -/
theorem finiteIndex_subgroup_freeGroup_iso (r : ℕ)
    (U' : Subgroup (FreeGroup (Fin r))) [U'.FiniteIndex] :
    ∃ r' : ℕ, Nonempty (U' ≃* FreeGroup (Fin r')) := by
  have : Group.FG (FreeGroup (Fin r)) :=
    Group.fg_iff.mpr ⟨Set.range FreeGroup.of, by
      rw [eq_top_iff]; intro x _
      exact FreeGroup.induction_on x (Subgroup.one_mem _)
        (fun i => Subgroup.subset_closure ⟨i, rfl⟩)
        (fun i _ => Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩))
        (fun _ _ ha hb => Subgroup.mul_mem _ ha hb),
      Set.finite_range _⟩
  have : Group.FG U' := Subgroup.fg_of_index_ne_zero U'
  let e : U' ≃* FreeGroup (IsFreeGroup.Generators U') := IsFreeGroup.toFreeGroup U'
  have : Group.FG (FreeGroup (IsFreeGroup.Generators U')) :=
    IsMulFG.of_surjective e.toMonoidHom e.surjective
  have : Finite (IsFreeGroup.Generators U') := finite_of_fg_freeGroup
  obtain ⟨r', ⟨eFin⟩⟩ := Finite.exists_equiv_fin (IsFreeGroup.Generators U')
  exact ⟨r', ⟨e.trans (FreeGroup.freeGroupCongr eFin)⟩⟩

/-- **100% Unconditional Virtually-Free Lemma 4.2 Theorem (Zero External Hypotheses):**
Given `[Group.FG G]`, `[Group.IsFinitelyPresented B]`, a surjection `π : G →* B` with abelian
`±1`-acted kernel `π.ker`, and a finite-index free subgroup `U ≤ B` (`U ≃* FreeGroup (Fin r)`),
proves all four Lemma 4.2 conclusions for `π.ker` with ZERO external assumptions. -/
theorem lem_cyclic_kernel_virtually_free
    {G B : Type} [Group G] [Group.FG G] [Group B] [Group.IsFinitelyPresented B]
    (π : G →* B) (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (U : Subgroup B) [U.FiniteIndex] (r : ℕ) (eU : U ≃* FreeGroup (Fin r)) :
    π.ker.FG ∧
    ProfiniteSubgroupInjective π.ker ∧
    Function.Injective (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom π.ker.subtype)) ∧
    (Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (π.ker.map (eta (GrpCat.of G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ)))) →
      Nonempty (π.ker ≃* Multiplicative ℤ)) := by
  have hU_le2 : ∀ U' : Subgroup U, U'.FiniteIndex → U'.index ≤ 2 →
      (∃ r' : ℕ, Nonempty (U' ≃* FreeGroup (Fin r'))) ∨
      (∃ g : ℕ, 1 ≤ g ∧ Nonempty (U' ≃* OrientableSurfaceGroup g)) := by
    intro U' hU'_fi _
    let _ : U'.FiniteIndex := hU'_fi
    let V : Subgroup (FreeGroup (Fin r)) := U'.map eU.toMonoidHom
    have hV_comap : V.comap eU.toMonoidHom = U' := by
      ext x
      simp [V]
    have hV_fi : V.FiniteIndex := by
      have hidx : (V.comap eU.toMonoidHom).index = V.index :=
        Subgroup.index_comap_of_surjective V eU.surjective
      rw [hV_comap] at hidx
      exact ⟨by rw [← hidx]; exact hU'_fi.index_ne_zero⟩
    obtain ⟨r', ⟨eV⟩⟩ := finiteIndex_subgroup_freeGroup_iso r V
    let eU'V : U' ≃* V :=
      { toFun := fun x => ⟨eU x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨eU.symm y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩
          have : eU.symm y.1 = x := by rw [← hxy]; exact eU.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (eU.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eU.apply_symm_apply y.1)
        map_mul' := fun x₁ x₂ => Subtype.ext (eU.map_mul x₁.1 x₂.1) }
    exact Or.inl ⟨r', ⟨eU'V.trans eV⟩⟩
  let C : CyclicKernelSystem :=
    cyclicKernelSystem_of_isFinitelyPresented_and_index2_cover π hπ_surj hK_comm hK_sign U hU_le2
  have hmain := lem_cyclic_kernel C
  have hinj := cyclicKernel_completion_map_injective C
  exact ⟨hmain.1, hmain.2.1, hinj, hmain.2.2⟩

/-- **Full Lemma 4.2 Companion from Printed Hypotheses (Nielsen–Schreier Discharged):**
Given `[Group.FG G]`, `[Group.IsFinitelyPresented B]`, a surjection `π : G →* B` with abelian
`±1`-acted kernel `π.ker`, a finite-index subgroup `U ≤ B` satisfying `IsFreeOrPosGenusSurface U`,
and ONLY the textbook preservation of positive-genus orientable surface groups under index-2
subgroups (the free-group branch is discharged unconditionally via `finiteIndex_subgroup_freeGroup_iso`
and index-1 is handled unconditionally via `Subgroup.topEquiv`), directly proves all four
conclusions for `π.ker`. -/
theorem lem_cyclic_kernel_of_printed_hypotheses
    {G B : Type} [Group G] [Group.FG G] [Group B] [Group.IsFinitelyPresented B]
    (π : G →* B) (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (U : Subgroup B) [U.FiniteIndex] (hU : IsFreeOrPosGenusSurface U)
    (hsurface_index2_preserve : ∀ {g : ℕ}, 1 ≤ g →
      ∀ (Y : Subgroup (OrientableSurfaceGroup g)), Y.FiniteIndex → Y.index = 2 →
        ∃ g' : ℕ, 1 ≤ g' ∧ Nonempty (Y ≃* OrientableSurfaceGroup g')) :
    π.ker.FG ∧
    ProfiniteSubgroupInjective π.ker ∧
    Function.Injective (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom π.ker.subtype)) ∧
    (Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (π.ker.map (eta (GrpCat.of G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ)))) →
      Nonempty (π.ker ≃* Multiplicative ℤ)) := by
  rcases hU with ⟨r, ⟨eF⟩⟩ | ⟨g, hg, ⟨eS⟩⟩
  · exact lem_cyclic_kernel_virtually_free π hπ_surj hK_comm hK_sign U r eF
  · have hU_le2 : ∀ U' : Subgroup U, U'.FiniteIndex → U'.index ≤ 2 →
        (∃ r' : ℕ, Nonempty (U' ≃* FreeGroup (Fin r'))) ∨
        (∃ g' : ℕ, 1 ≤ g' ∧ Nonempty (U' ≃* OrientableSurfaceGroup g')) := by
      intro U' hU'_fi hle2
      have hne0 : U'.index ≠ 0 := hU'_fi.index_ne_zero
      have hcases : U'.index = 1 ∨ U'.index = 2 := by omega
      rcases hcases with h1 | h2
      · have htop : U' = ⊤ := Subgroup.index_eq_one.mp h1
        let eU' : U' ≃* U := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
        exact Or.inr ⟨g, hg, ⟨eU'.trans eS⟩⟩
      · let Y : Subgroup (OrientableSurfaceGroup g) := U'.map eS.toMonoidHom
        have hY_comap : Y.comap eS.toMonoidHom = U' := by ext x; simp [Y]
        have hY_idx : Y.index = 2 := by
          have hidx : (Y.comap eS.toMonoidHom).index = Y.index :=
            Subgroup.index_comap_of_surjective Y eS.surjective
          rw [hY_comap] at hidx
          exact hidx.symm.trans h2
        have hY_fi : Y.FiniteIndex := ⟨by omega⟩
        obtain ⟨g', hg', ⟨eY⟩⟩ := hsurface_index2_preserve hg Y hY_fi hY_idx
        let eU'Y : U' ≃* Y :=
          { toFun := fun x => ⟨eS x.1, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y => ⟨eS.symm y.1, by
              rcases y.2 with ⟨x, hx, hxy⟩
              have : eS.symm y.1 = x := by rw [← hxy]; exact eS.symm_apply_apply x
              rwa [this]⟩
            left_inv := fun x => Subtype.ext (eS.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (eS.apply_symm_apply y.1)
            map_mul' := fun x₁ x₂ => Subtype.ext (eS.map_mul x₁.1 x₂.1) }
        exact Or.inr ⟨g', hg', ⟨eU'Y.trans eY⟩⟩
    let C : CyclicKernelSystem :=
      cyclicKernelSystem_of_isFinitelyPresented_and_index2_cover π hπ_surj hK_comm hK_sign U hU_le2
    have hmain := lem_cyclic_kernel C
    have hinj := cyclicKernel_completion_map_injective C
    exact ⟨hmain.1, hmain.2.1, hinj, hmain.2.2⟩

/-- **100% Unconditional Printed Lemma 4.2 (Zero External Hypotheses — Both Virtually-Free
and Virtually-Surface Branches Discharged Purely in Mathlib!):**
Given `[Group.FG G]`, `[Group.IsFinitelyPresented B]`, a surjection `π : G →* B` with abelian
`±1`-acted kernel `π.ker`, and a finite-index subgroup `U ≤ B` that is either a finite-rank
free group or a positive-genus closed orientable surface group (`IsFreeOrPosGenusSurface U`),
proves ALL FOUR Lemma 4.2 conclusions for `π.ker` with ZERO external hypotheses (discharging
the free branch via Nielsen–Schreier `finiteIndex_subgroup_freeGroup_iso` and the surface
branch via the algebraic index-2 cover theorem `index2_subgroup_orientableSurfaceGroup_iso`). -/
theorem lem_cyclic_kernel_unconditional
    {G B : Type} [Group G] [Group.FG G] [Group B] [Group.IsFinitelyPresented B]
    (π : G →* B) (hπ_surj : Function.Surjective π)
    (hK_comm : ∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x)
    (hK_sign : ∀ g : G, (∀ x ∈ π.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π.ker, g * x * g⁻¹ = x⁻¹))
    (U : Subgroup B) [U.FiniteIndex] (hU : IsFreeOrPosGenusSurface U) :
    π.ker.FG ∧
    ProfiniteSubgroupInjective π.ker ∧
    Function.Injective (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom π.ker.subtype)) ∧
    (Nonempty (ContinuousMulEquiv
      (Subgroup.topologicalClosure (π.ker.map (eta (GrpCat.of G)).hom))
      (completion (GrpCat.of (Multiplicative ℤ)))) →
      Nonempty (π.ker ≃* Multiplicative ℤ)) :=
  lem_cyclic_kernel_of_printed_hypotheses π hπ_surj hK_comm hK_sign U hU
    (fun hg Y _ hidx => ⟨2 * _ - 1, index2_subgroup_orientableSurfaceGroup_iso hg Y hidx⟩)

end BridsonSeifertProfinite.Proofs
