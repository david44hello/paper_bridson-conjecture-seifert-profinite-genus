-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Helper2_Theorem33Core
public import BridsonSeifertProfinite.Proofs.Section3AbelianCore
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 5: Finite-Product Profinite Completion Bridge for Theorems 3.1 & 3.3
1. `profiniteCompletion_pi_iso`: `completion (∀ j, Γ j) ≃ₜ* ∀ j, completion (Γ j)`
2. `exists_factor_aut_product`: combining factor automorphisms `α j` into one product automorphism
3. `exists_adjusted_product_iso`: exact bridge closing `ProductProfiniteSystem.habelian_retraction`
4. `coord_proj_ker_tfg_of_product`: topological finite generation of coordinate projection kernels
5. `stallings_subdirect_bridge`: connecting `Ĝ ≅ Ŝ` + coordinate Corollary 2.4 directly into
   `Helper2_Theorem33Core.thm_stallings_from_embedding_and_closedness`! -/

/-! ### Elementary facts about completed homomorphisms -/

/-- The homomorphism of profinite completions induced by `φ`. -/
private noncomputable abbrev cmap {G D : Type} [Group G] [Group D] (φ : G →* D) :
    completion (GrpCat.of G) →* completion (GrpCat.of D) :=
  profHom (A := completion (GrpCat.of G)) (B := completion (GrpCat.of D))
    (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ))

private lemma cmap_eta {G D : Type} [Group G] [Group D] (φ : G →* D) (x : G) :
    cmap φ (etaFn (GrpCat.of G) x) = etaFn (GrpCat.of D) (φ x) :=
  ConcreteCategory.congr_hom
    (lift_eta (G := GrpCat.of G) (P := completion (GrpCat.of D))
      (GrpCat.ofHom φ ≫ eta (GrpCat.of D))) x

private lemma continuous_profHom {A B : ProfiniteGrp.{0}} (f : A ⟶ B) :
    Continuous (profHom f) :=
  f.hom.continuous_toFun

/-- Continuous maps out of a completion are determined by their values on the group. -/
private lemma eq_of_eta {G X : Type} [Group G] [TopologicalSpace X] [T2Space X]
    {f g : completion (GrpCat.of G) → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : G, f (etaFn (GrpCat.of G) x) = g (etaFn (GrpCat.of G) x))
    (y : completion (GrpCat.of G)) : f y = g y :=
  congrFun ((denseRange (GrpCat.of G)).equalizer hf hg (funext h)) y

private lemma cmap_comp {A B C : Type} [Group A] [Group B] [Group C] (f : A →* B) (g : B →* C)
    (x : completion (GrpCat.of A)) : cmap g (cmap f x) = cmap (g.comp f) x :=
  eq_of_eta (f := fun y => cmap g (cmap f y)) (g := fun y => cmap (g.comp f) y)
    ((continuous_profHom _).comp (continuous_profHom _)) (continuous_profHom _)
    (fun a => by simp only [cmap_eta, MonoidHom.comp_apply]) x

private lemma cmap_id {A : Type} [Group A] (x : completion (GrpCat.of A)) :
    cmap (MonoidHom.id A) x = x :=
  eq_of_eta (f := fun y => cmap (MonoidHom.id A) y) (g := fun y => y)
    (continuous_profHom _) continuous_id (fun a => cmap_eta _ a) x

private lemma cmap_one {A B : Type} [Group A] [Group B] (x : completion (GrpCat.of A)) :
    cmap (1 : A →* B) x = 1 :=
  eq_of_eta (f := fun y => cmap (1 : A →* B) y) (g := fun _ => 1)
    (continuous_profHom _) continuous_const (fun a => cmap_eta _ a) x

private lemma profHom_inv_hom {A B : ProfiniteGrp.{0}} (e : A ≅ B) (x : A) :
    profHom e.inv (profHom e.hom x) = x :=
  ProfiniteGrp.inv_hom_apply e x

private lemma profHom_hom_inv {A B : ProfiniteGrp.{0}} (e : A ≅ B) (x : B) :
    profHom e.hom (profHom e.inv x) = x :=
  ProfiniteGrp.hom_inv_apply e x

private lemma hom_ext_of_profHom {A B : ProfiniteGrp.{0}} {f g : A ⟶ B}
    (h : ∀ x, profHom f x = profHom g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

private lemma isOpen_val {G : Type} [Group G] (H : FiniteIndexNormalSubgroup (GrpCat.of G))
    (q : (diagram (GrpCat.of G)).obj H) :
    IsOpen {y : completion (GrpCat.of G) | y.val H = q} := by
  have hdisc : DiscreteTopology ((diagram (GrpCat.of G)).obj H) := ⟨rfl⟩
  have hcont : Continuous (fun y : completion (GrpCat.of G) => y.val H) :=
    (continuous_apply H).comp continuous_subtype_val
  exact (isOpen_discrete {q}).preimage hcont

private lemma exists_eta_mem {G : Type} [Group G] {U : Set (completion (GrpCat.of G))}
    (hU : IsOpen U) {x : completion (GrpCat.of G)} (hx : x ∈ U) :
    ∃ g : G, etaFn (GrpCat.of G) g ∈ U :=
  (denseRange (GrpCat.of G)).exists_mem_open hU ⟨x, hx⟩

/-- A point of a completion lies in the closure of `S` once every finite coordinate is attained
on `S`. -/
private lemma mem_closure_of_val {G : Type} [Group G] {S : Set (completion (GrpCat.of G))}
    {x : completion (GrpCat.of G)}
    (h : ∀ H : FiniteIndexNormalSubgroup (GrpCat.of G), ∃ y ∈ S, y.val H = x.val H) :
    x ∈ closure S := by
  rw [mem_closure_iff]
  rintro U ⟨s, hsO, rfl⟩ hxU
  obtain ⟨J, fJ, hJ1, hJ2⟩ := isOpen_pi_iff.mp hsO _ hxU
  let M : Subgroup G := iInf fun j : J => j.val.toSubgroup
  have hM : M.Normal := Subgroup.normal_iInf_normal fun j => inferInstance
  have hMfin : M.FiniteIndex := by
    apply Subgroup.finiteIndex_iInf
    infer_instance
  let m : FiniteIndexNormalSubgroup (GrpCat.of G) := { toSubgroup := M }
  obtain ⟨y, hyS, hy⟩ := h m
  refine ⟨y, hJ2 fun a ha => ?_, hyS⟩
  let ma : m ⟶ a := (iInf_le (fun j : J => j.val.toSubgroup) ⟨a, ha⟩).hom
  have hya : y.val a = x.val a := by
    rw [← y.property ma, ← x.property ma, hy]
  change y.val a ∈ fJ a
  rw [hya]
  exact (hJ1 a ha).2

/-- The image of a completed homomorphism is the closure of the discrete image. -/
theorem range_completion_map {A B : Type} [Group A] [Group B] (f : A →* B) :
    Set.range (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f))) =
      closure (etaFn (GrpCat.of B) '' (f.range : Set B)) := by
  have hset : etaFn (GrpCat.of B) '' (f.range : Set B) =
      cmap f '' Set.range (etaFn (GrpCat.of A)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, cmap_eta f a⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, rfl⟩, (cmap_eta f a).symm⟩
  have hcont : Continuous (cmap f) := continuous_profHom _
  change Set.range (cmap f) = _
  rw [hset, hcont.isClosedMap.closure_image_eq_of_continuous hcont,
    (denseRange (GrpCat.of A)).closure_range, Set.image_univ]

private lemma range_cmap {A B : Type} [Group A] [Group B] (f : A →* B) :
    Set.range (cmap f) = closure (etaFn (GrpCat.of B) '' (f.range : Set B)) :=
  range_completion_map f

private lemma cmap_surjective {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) : Function.Surjective (cmap f) := by
  rw [← Set.range_eq_univ, range_cmap, MonoidHom.range_eq_top.mpr hf, Subgroup.coe_top,
    Set.image_univ]
  exact (denseRange (GrpCat.of B)).closure_range

/-- Right exactness of profinite completion: the discrete kernel is dense in the kernel of the
completed map. -/
private lemma closure_eta_ker {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) :
    closure (etaFn (GrpCat.of A) '' (f.ker : Set A)) = ((cmap f).ker : Set _) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_singleton.preimage (continuous_profHom _))
    rintro _ ⟨a, ha, rfl⟩
    change cmap f _ = 1
    rw [cmap_eta, MonoidHom.mem_ker.mp ha]
    rfl
  · intro x hx
    have hx1 : cmap f x = 1 := hx
    apply mem_closure_of_val
    intro H
    have hN : (H.toSubgroup.map f).Normal := H.isNormal'.map f hf
    have hF : (H.toSubgroup.map f).FiniteIndex :=
      ⟨fun h0 => (Subgroup.FiniteIndex.index_ne_zero (H := H.toSubgroup))
        (Nat.eq_zero_of_zero_dvd (h0 ▸ H.toSubgroup.index_map_dvd hf))⟩
    let K : FiniteIndexNormalSubgroup (GrpCat.of B) :=
      { toSubgroup := H.toSubgroup.map f }
    obtain ⟨a, ha1, ha2⟩ := exists_eta_mem (x := x)
      ((isOpen_val H (x.val H)).inter ((isOpen_val K 1).preimage
        (continuous_profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f)))))
      ⟨rfl, congrArg (fun z : completion (GrpCat.of B) => z.val K) hx1⟩
    have ha3 : (etaFn (GrpCat.of B) (f a)).val K = 1 := by
      rw [← cmap_eta]; exact ha2
    obtain ⟨b, hbH, hba⟩ := (QuotientGroup.eq_one_iff (N := H.toSubgroup.map f) (f a)).mp ha3
    refine ⟨etaFn (GrpCat.of A) (a * b⁻¹), ⟨a * b⁻¹, ?_, rfl⟩, ?_⟩
    · change f (a * b⁻¹) = 1
      rw [map_mul, map_inv, hba, mul_inv_cancel]
    · refine Eq.trans ?_ ha1
      change (QuotientGroup.mk (a * b⁻¹) : A ⧸ H.toSubgroup) = QuotientGroup.mk a
      rw [QuotientGroup.eq]
      simpa using hbH

/-- If every finite quotient of `K` is detected by a finite quotient of `D`, then the completed
inclusion is injective. -/
theorem completion_subtype_injective_of_profiniteSubgroupInjective {D : Type} [Group D]
    (K : Subgroup D) (hK : ProfiniteSubgroupInjective K) :
    Function.Injective (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom K.subtype))) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  apply ProfiniteGrp.limit_ext
  intro H
  have hfin : Finite (K ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨F, hGF, hFF, ψ, hψ⟩ := hK (K ⧸ H.toSubgroup) (QuotientGroup.mk' H.toSubgroup)
  have hfin' : Finite (D ⧸ ψ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective ψ)
  have hidx : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let M : FiniteIndexNormalSubgroup (GrpCat.of D) := { toSubgroup := ψ.ker }
  obtain ⟨k, hk1, hk2⟩ := exists_eta_mem (x := z)
    ((isOpen_val H (z.val H)).inter ((isOpen_val M 1).preimage
      (continuous_profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom K.subtype)))))
    ⟨rfl, congrArg (fun y : completion (GrpCat.of D) => y.val M) hz⟩
  have hk3 : (etaFn (GrpCat.of D) (K.subtype k)).val M = 1 := by
    rw [← cmap_eta]; exact hk2
  have hk4 : ψ (k : D) = 1 := (QuotientGroup.eq_one_iff (N := ψ.ker) (k : D)).mp hk3
  exact (Eq.symm hk1).trans (hψ k hk4)

private lemma cmap_subtype_injective {D : Type} [Group D] (K : Subgroup D)
    (hK : ProfiniteSubgroupInjective K) : Function.Injective (cmap K.subtype) :=
  completion_subtype_injective_of_profiniteSubgroupInjective K hK

/-- A continuous bijective homomorphism from a compact group to a Hausdorff group is a
topological isomorphism. -/
private lemma exists_continuousMulEquiv {A B : Type} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace A] [T2Space B] (f : A →* B) (hc : Continuous f)
    (hb : Function.Bijective f) : ∃ e : A ≃ₜ* B, ∀ x, e x = f x :=
  ⟨{ MulEquiv.ofBijective f hb with
      continuous_toFun := hc
      continuous_invFun := (Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective f hb) hc).symm.continuous }, fun _ => rfl⟩

/-- Transport of a topological automorphism to a categorical automorphism. -/
private lemma exists_iso_conj {A : ProfiniteGrp.{0}} {P : Type} [Group P] [TopologicalSpace P]
    (e : A ≃ₜ* P) (σ : P ≃ₜ* P) :
    ∃ Ψ : A ≅ A, ∀ x, e (profHom Ψ.hom x) = σ (e x) :=
  ⟨ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso ((e.trans σ).trans e.symm),
    fun x => e.apply_symm_apply (σ (e x))⟩

/-- **Step 1 (Finite-Product Preservation of Profinite Completion):**
For any finite family of groups `Γ : Fin s → Type`, the canonical continuous map
`x ↦ fun j => profHom (profiniteCompletion.map (GrpCat.ofHom (Pi.evalMonoidHom Γ j))) x`
is a continuous group isomorphism `completion (GrpCat.of (∀ j, Γ j)) ≃ₜ* ∀ j, completion (Γ j)`! -/
theorem profiniteCompletion_pi_iso
    {s : ℕ} (Γ : Fin s → Type) [∀ j, Group (Γ j)] :
    ∃ e : ContinuousMulEquiv (completion (GrpCat.of (∀ j : Fin s, Γ j)))
        (∀ j : Fin s, completion (GrpCat.of (Γ j))),
      ∀ (x : completion (GrpCat.of (∀ j : Fin s, Γ j))) (j : Fin s),
        e x j = profHom (ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (Pi.evalMonoidHom Γ j))) x := by
  let f : completion (GrpCat.of (∀ j : Fin s, Γ j)) →* ∀ j : Fin s, completion (GrpCat.of (Γ j)) :=
    MonoidHom.pi fun j => cmap (Pi.evalMonoidHom Γ j)
  have hc : Continuous f := continuous_pi fun j => continuous_profHom
    (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (Pi.evalMonoidHom Γ j)))
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      have hxj : ∀ j, cmap (Pi.evalMonoidHom Γ j) x = 1 := fun j => congrFun hx j
      apply ProfiniteGrp.limit_ext
      intro H
      let K : ∀ j : Fin s, FiniteIndexNormalSubgroup (GrpCat.of (Γ j)) := fun j =>
        { toSubgroup := H.toSubgroup.comap (MonoidHom.mulSingle Γ j) }
      obtain ⟨g, hg, hgj⟩ := exists_eta_mem (x := x)
        ((isOpen_val H (x.val H)).inter (isOpen_iInter_of_finite fun j =>
          (isOpen_val (K j) 1).preimage (continuous_profHom
            (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (Pi.evalMonoidHom Γ j))))))
        ⟨rfl, Set.mem_iInter.mpr fun j =>
          congrArg (fun z : completion (GrpCat.of (Γ j)) => z.val (K j)) (hxj j)⟩
      have hgH : g ∈ H.toSubgroup := by
        apply Subgroup.pi_mem_of_mulSingle_mem
        intro j
        have h1 : (etaFn (GrpCat.of (Γ j)) (Pi.evalMonoidHom Γ j g)).val (K j) = 1 := by
          rw [← cmap_eta]; exact Set.mem_iInter.mp hgj j
        exact (QuotientGroup.eq_one_iff
          (N := H.toSubgroup.comap (MonoidHom.mulSingle Γ j)) (g j)).mp h1
      exact (Eq.symm hg).trans ((QuotientGroup.eq_one_iff (N := H.toSubgroup) g).mpr hgH)
    · have hd : DenseRange (Pi.map fun j => etaFn (GrpCat.of (Γ j))) :=
        DenseRange.piMap fun j => denseRange (GrpCat.of (Γ j))
      rw [← Set.range_eq_univ, ← (isCompact_range hc).isClosed.closure_eq]
      refine (hd.mono ?_).closure_eq
      rintro _ ⟨p, rfl⟩
      exact ⟨etaFn (GrpCat.of (∀ j : Fin s, Γ j)) p, funext fun j => cmap_eta _ p⟩
  obtain ⟨e, he⟩ := exists_continuousMulEquiv f hc hb
  exact ⟨e, fun x j => congrFun (he x) j⟩

/-- A completed product is determined by its completed coordinates. -/
private lemma pi_coord_injective {s : ℕ} (Γ : Fin s → Type) [∀ j, Group (Γ j)]
    {x y : completion (GrpCat.of (∀ j : Fin s, Γ j))}
    (h : ∀ j, cmap (Pi.evalMonoidHom Γ j) x = cmap (Pi.evalMonoidHom Γ j) y) : x = y := by
  obtain ⟨e, he⟩ := profiniteCompletion_pi_iso Γ
  exact e.injective (funext fun j => by rw [he, he]; exact h j)

/-- Binary version of the product decomposition. -/
private lemma profiniteCompletion_prod_iso (A B : Type) [Group A] [Group B] :
    ∃ e : completion (GrpCat.of (A × B)) ≃ₜ*
        completion (GrpCat.of A) × completion (GrpCat.of B),
      ∀ x, e x = (cmap (MonoidHom.fst A B) x, cmap (MonoidHom.snd A B) x) := by
  let f : completion (GrpCat.of (A × B)) →*
      completion (GrpCat.of A) × completion (GrpCat.of B) :=
    (cmap (MonoidHom.fst A B)).prod (cmap (MonoidHom.snd A B))
  have hc : Continuous f := (continuous_profHom _).prodMk (continuous_profHom _)
  refine exists_continuousMulEquiv f hc ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    have hx1 : cmap (MonoidHom.fst A B) x = 1 := congrArg Prod.fst hx
    have hx2 : cmap (MonoidHom.snd A B) x = 1 := congrArg Prod.snd hx
    apply ProfiniteGrp.limit_ext
    intro H
    let K₁ : FiniteIndexNormalSubgroup (GrpCat.of A) :=
      { toSubgroup := H.toSubgroup.comap (MonoidHom.inl A B) }
    let K₂ : FiniteIndexNormalSubgroup (GrpCat.of B) :=
      { toSubgroup := H.toSubgroup.comap (MonoidHom.inr A B) }
    obtain ⟨g, hg, hg1, hg2⟩ := exists_eta_mem (x := x)
      ((isOpen_val H (x.val H)).inter
        (((isOpen_val K₁ 1).preimage (continuous_profHom
          (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (MonoidHom.fst A B))))).inter
        ((isOpen_val K₂ 1).preimage (continuous_profHom
          (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (MonoidHom.snd A B)))))))
      ⟨rfl, congrArg (fun z : completion (GrpCat.of A) => z.val K₁) hx1,
        congrArg (fun z : completion (GrpCat.of B) => z.val K₂) hx2⟩
    have h1 : (etaFn (GrpCat.of A) (MonoidHom.fst A B g)).val K₁ = 1 := by
      rw [← cmap_eta]; exact hg1
    have h2 : (etaFn (GrpCat.of B) (MonoidHom.snd A B g)).val K₂ = 1 := by
      rw [← cmap_eta]; exact hg2
    have h1' : ((g.1, 1) : A × B) ∈ H.toSubgroup :=
      (QuotientGroup.eq_one_iff (N := H.toSubgroup.comap (MonoidHom.inl A B)) g.1).mp h1
    have h2' : ((1, g.2) : A × B) ∈ H.toSubgroup :=
      (QuotientGroup.eq_one_iff (N := H.toSubgroup.comap (MonoidHom.inr A B)) g.2).mp h2
    have hgH : g ∈ H.toSubgroup := by
      have hmul := H.toSubgroup.mul_mem h1' h2'
      simpa using hmul
    exact (Eq.symm hg).trans ((QuotientGroup.eq_one_iff (N := H.toSubgroup) g).mpr hgH)
  · have hd : DenseRange (Prod.map (etaFn (GrpCat.of A)) (etaFn (GrpCat.of B))) :=
      (denseRange (GrpCat.of A)).prodMap (denseRange (GrpCat.of B))
    rw [← Set.range_eq_univ, ← (isCompact_range hc).isClosed.closure_eq]
    refine (hd.mono ?_).closure_eq
    rintro _ ⟨p, rfl⟩
    exact ⟨etaFn (GrpCat.of (A × B)) p, Prod.ext (cmap_eta _ p) (cmap_eta _ p)⟩

/-- **Step 2 (Combining Coordinate Automorphisms on a Finite Product):**
Given continuous automorphisms `α j : completion (Γ j) ≅ completion (Γ j)` for each `j : Fin s`,
there exists a single continuous automorphism `Ψ : completion (∀ j, Γ j) ≅ completion (∀ j, Γ j)`
acting as `α j` on every coordinate projection! -/
theorem exists_factor_aut_product
    {s : ℕ} (Γ : Fin s → Type) [∀ j, Group (Γ j)]
    (α : ∀ j : Fin s, completion (GrpCat.of (Γ j)) ≅ completion (GrpCat.of (Γ j))) :
    ∃ Ψ : completion (GrpCat.of (∀ j : Fin s, Γ j)) ≅
        completion (GrpCat.of (∀ j : Fin s, Γ j)),
      ∀ j : Fin s,
        Ψ.hom ≫ ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (Pi.evalMonoidHom Γ j)) =
          ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (Pi.evalMonoidHom Γ j)) ≫
            (α j).hom := by
  obtain ⟨e, he⟩ := profiniteCompletion_pi_iso Γ
  let σ : (∀ j : Fin s, completion (GrpCat.of (Γ j))) ≃ₜ*
      (∀ j : Fin s, completion (GrpCat.of (Γ j))) :=
    { toFun := fun y j => profHom (α j).hom (y j)
      invFun := fun y j => profHom (α j).inv (y j)
      left_inv := fun y => funext fun j => profHom_inv_hom (α j) (y j)
      right_inv := fun y => funext fun j => profHom_hom_inv (α j) (y j)
      map_mul' := fun y z => funext fun j => map_mul (profHom (α j).hom) (y j) (z j)
      continuous_toFun := continuous_pi fun j =>
        (continuous_profHom _).comp (continuous_apply j)
      continuous_invFun := continuous_pi fun j =>
        (continuous_profHom _).comp (continuous_apply j) }
  obtain ⟨Ψ, hΨ⟩ := exists_iso_conj e σ
  refine ⟨Ψ, fun j => hom_ext_of_profHom fun x => ?_⟩
  have he' : ∀ y, cmap (Pi.evalMonoidHom Γ j) y = e y j := fun y => (he y j).symm
  change cmap (Pi.evalMonoidHom Γ j) (profHom Ψ.hom x) =
    profHom (α j).hom (cmap (Pi.evalMonoidHom Γ j) x)
  rw [he', he', hΨ]
  rfl

/-- **Step 3 (Exact Theorem 3.1 Bridge for `Section3AbelianCore`):**
Given `Φ₀ : completion G ≅ completion ((∀ j, Γ j) × ℤ^b)`, a map `u : G →* ∀ j, Γ j`, and
coordinate automorphisms `α j` identifying `u_ĵ ≫ α_j` with the `j`-th projection of `Φ₀`,
there exists an adjusted isomorphism `Φ : completion G ≅ completion ((∀ j, Γ j) × ℤ^b)` whose
first projection equals `û`! -/
theorem exists_adjusted_product_iso
    {G : Type} [Group G] {s b : ℕ}
    (Γ : Fin s → Type) [∀ j, Group (Γ j)]
    (Φ₀ : completion (GrpCat.of G) ≅
      completion (GrpCat.of ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ))))
    (u : G →* ∀ j : Fin s, Γ j)
    (α : ∀ j : Fin s, completion (GrpCat.of (Γ j)) ≅ completion (GrpCat.of (Γ j)))
    (hα : ∀ j : Fin s,
      ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp u)) ≫ (α j).hom =
      Φ₀.hom ≫ ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom ((Pi.evalMonoidHom Γ j).comp (MonoidHom.fst _ _)))) :
    ∃ Φ : completion (GrpCat.of G) ≅
        completion (GrpCat.of ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ))),
      Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (MonoidHom.fst _ _)) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) := by
  obtain ⟨ΨX, hΨX⟩ := exists_factor_aut_product Γ (fun j => (α j).symm)
  obtain ⟨e, he⟩ := profiniteCompletion_prod_iso (∀ j : Fin s, Γ j) (Fin b → Multiplicative ℤ)
  let σ : (completion (GrpCat.of (∀ j : Fin s, Γ j)) ×
        completion (GrpCat.of (Fin b → Multiplicative ℤ))) ≃ₜ*
      (completion (GrpCat.of (∀ j : Fin s, Γ j)) ×
        completion (GrpCat.of (Fin b → Multiplicative ℤ))) :=
    { toFun := fun y => (profHom ΨX.hom y.1, y.2)
      invFun := fun y => (profHom ΨX.inv y.1, y.2)
      left_inv := fun y => Prod.ext (profHom_inv_hom ΨX y.1) rfl
      right_inv := fun y => Prod.ext (profHom_hom_inv ΨX y.1) rfl
      map_mul' := fun y z => Prod.ext (map_mul (profHom ΨX.hom) y.1 z.1) rfl
      continuous_toFun := ((continuous_profHom _).comp continuous_fst).prodMk continuous_snd
      continuous_invFun := ((continuous_profHom _).comp continuous_fst).prodMk continuous_snd }
  obtain ⟨ΨD, hΨD⟩ := exists_iso_conj e σ
  refine ⟨Φ₀ ≪≫ ΨD, hom_ext_of_profHom fun x => pi_coord_injective Γ fun j => ?_⟩
  have h1 : cmap (MonoidHom.fst _ _) (profHom ΨD.hom (profHom Φ₀.hom x)) =
      profHom ΨX.hom (cmap (MonoidHom.fst _ _) (profHom Φ₀.hom x)) := by
    have h := congrArg Prod.fst (hΨD (profHom Φ₀.hom x))
    rw [he] at h
    refine h.trans ?_
    change profHom ΨX.hom (e (profHom Φ₀.hom x)).1 = _
    rw [he]
  have h2 : ∀ y, cmap (Pi.evalMonoidHom Γ j) (profHom ΨX.hom y) =
      profHom (α j).inv (cmap (Pi.evalMonoidHom Γ j) y) := fun y =>
    congrArg (fun f => profHom f y) (hΨX j)
  have h3 : profHom (α j).hom (cmap ((Pi.evalMonoidHom Γ j).comp u) x) =
      cmap ((Pi.evalMonoidHom Γ j).comp (MonoidHom.fst _ _)) (profHom Φ₀.hom x) :=
    congrArg (fun f => profHom f x) (hα j)
  change cmap (Pi.evalMonoidHom Γ j)
    (cmap (MonoidHom.fst _ _) (profHom ΨD.hom (profHom Φ₀.hom x))) =
      cmap (Pi.evalMonoidHom Γ j) (cmap u x)
  rw [h1, h2, cmap_comp, ← h3, profHom_inv_hom, cmap_comp]

/-- **Step 4a (General Topological Finite Generation of Completion Kernels):**
If `f : A →* B` is a surjective homomorphism with finitely generated kernel `Group.FG f.ker`,
then the kernel of `profiniteCompletion.map (GrpCat.ofHom f)` is topologically finitely
generated (covers both Theorem 3.1 product kernels and Theorem 3.3 Stallings coordinate kernels!). -/
theorem completion_ker_tfg_of_fg_ker
    {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (hK : Group.FG f.ker) :
    ∃ S : Finset (completion (GrpCat.of A)),
      (∀ x ∈ S, x ∈ (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f))).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set (completion (GrpCat.of A)))) =
        (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f))).ker := by
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp hK
  let j : f.ker →* completion (GrpCat.of A) := (eta (GrpCat.of A)).hom.comp f.ker.subtype
  have hclos : ((Subgroup.closure ((S.image j : Finset _) : Set (completion (GrpCat.of A))) :
      Subgroup _) : Set (completion (GrpCat.of A))) =
      etaFn (GrpCat.of A) '' (f.ker : Set A) := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS]
    ext z
    constructor
    · rintro ⟨k, _, rfl⟩
      exact ⟨k.1, k.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, trivial, rfl⟩
  have htop : Subgroup.topologicalClosure (Subgroup.closure
      ((S.image j : Finset _) : Set (completion (GrpCat.of A)))) = (cmap f).ker := by
    apply SetLike.coe_injective
    rw [Subgroup.topologicalClosure_coe, hclos]
    exact closure_eta_ker f hf
  refine ⟨S.image j, fun x hx => ?_, htop⟩
  change x ∈ (cmap f).ker
  rw [← htop]
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)

/-- **Step 4 (Topological Finite Generation of Coordinate Projection Kernels in Products):**
If every `Γ j` is finitely generated, then for every `j₀ : Fin s`, the kernel of the coordinate
projection `completion ((∀ j, Γ j) × ℤ^b) ⟶ completion (Γ j₀)` is topologically finitely
generated (i.e. equals `Subgroup.topologicalClosure (Subgroup.closure S)` for some finite `S`). -/
theorem coord_proj_ker_tfg_of_product
    {s b : ℕ} (Γ : Fin s → Type) [∀ j, Group (Γ j)] [∀ j, Group.FG (Γ j)]
    (j₀ : Fin s) :
    let D := (∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)
    let proj : completion (GrpCat.of D) ⟶ completion (GrpCat.of (Γ j₀)) :=
      ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom ((Pi.evalMonoidHom Γ j₀).comp (MonoidHom.fst _ _)))
    ∃ S : Finset (completion (GrpCat.of D)),
      (∀ x ∈ S, x ∈ (profHom proj).ker) ∧
      Subgroup.topologicalClosure (Subgroup.closure (S : Set _)) = (profHom proj).ker := by
  intro D proj
  let f : D →* Γ j₀ := (Pi.evalMonoidHom Γ j₀).comp (MonoidHom.fst _ _)
  have hf : Function.Surjective f := fun g => ⟨(Pi.mulSingle j₀ g, 1), Pi.mulSingle_eq_same j₀ g⟩
  -- Erasing the `j₀`-coordinate is an endomorphism of `D` with image `f.ker`.
  let r : D →* D :=
    { toFun := fun x => (Function.update x.1 j₀ 1, x.2)
      map_one' := Prod.ext (Function.update_eq_self j₀ (1 : ∀ j : Fin s, Γ j)) rfl
      map_mul' := fun x y => by
        refine Prod.ext (funext fun k => ?_) rfl
        change Function.update (x.1 * y.1) j₀ 1 k =
          Function.update x.1 j₀ 1 k * Function.update y.1 j₀ 1 k
        by_cases hk : k = j₀
        · subst hk; simp
        · simp [Function.update_of_ne hk] }
  have hr : r.range = f.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Function.update_self j₀ (1 : Γ j₀) y.1
    · intro hx
      have hx1 : x.1 j₀ = 1 := hx
      exact ⟨x, Prod.ext (by change Function.update x.1 j₀ 1 = x.1; rw [← hx1]; simp) rfl⟩
  have hD : Group.FG D := by
    have h1 : Group.FG (∀ j : Fin s, Γ j) := group_fg_pi_of_fg
    have h2 : Group.FG (Fin b → Multiplicative ℤ) := group_fg_pi_of_fg
    exact inferInstanceAs (Group.FG ((∀ j : Fin s, Γ j) × (Fin b → Multiplicative ℤ)))
  have hK : Group.FG f.ker := by
    rw [← hr]
    exact Group.fg_of_surjective r.rangeRestrict_surjective
  exact completion_ker_tfg_of_fg_ker f hf hK

/-- **Step 5 (Exact Theorem 3.3 Completion Bridge into `Helper2_Theorem33Core`):**
Let `D = ∀ i : Fin s, FreeGroup (Fin (rank i))`, `χ : D →* (Fin m → Multiplicative ℤ)`
surjective on each factor, and `S = χ.ker`. Suppose:
1. `S` inherits the full profinite topology of `D` (`ProfiniteSubgroupInjective S`, which
   follows from `[BHMS Thm A, BW Thm B]`),
2. `G` has `Φ₀ : completion G ≅ completion S`,
3. coordinate maps `u_i : G →* FreeGroup (Fin (rank i))` and automorphisms `α_i` satisfy
   `u_î ≫ α_i = Φ₀ ≫ S.subtypê ≫ proj_î` (from Corollary 2.4).
Then for `u := MonoidHom.pi u_i : G →* D`, there exists a continuous homomorphism
`lamProf : completion D ⟶ completion (Fin m → Multiplicative ℤ)` such that:
- `lamProf` is surjective on every completed factor,
- `ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)` is injective, AND
- `closure (etaFn (GrpCat.of D) '' (u.range : Set D)) = (profHom lamProf).ker`! -/
theorem stallings_subdirect_bridge
    {s m : ℕ} (hs : 1 ≤ s) (rank : Fin s → ℕ)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (hS_sep : ProfiniteSubgroupInjective χ.ker)
    (G : Type) [Group G]
    (Φ₀ : completion (GrpCat.of G) ≅ completion (GrpCat.of χ.ker))
    (ui : ∀ i : Fin s, G →* FreeGroup (Fin (rank i)))
    (α : ∀ i : Fin s,
      completion (GrpCat.of (FreeGroup (Fin (rank i)))) ≅
        completion (GrpCat.of (FreeGroup (Fin (rank i)))))
    (hα : ∀ i : Fin s,
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (ui i)) ≫ (α i).hom =
      Φ₀.hom ≫
        ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom χ.ker.subtype) ≫
        ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (Pi.evalMonoidHom (fun i => FreeGroup (Fin (rank i))) i))) :
    let D := ∀ i : Fin s, FreeGroup (Fin (rank i))
    let u : G →* D := MonoidHom.pi ui
    ∃ lamProf : completion (GrpCat.of D) ⟶ completion (GrpCat.of (Fin m → Multiplicative ℤ)),
      (∀ i : Fin s,
        Function.Surjective (fun y : completion (GrpCat.of (FreeGroup (Fin (rank i)))) =>
          profHom lamProf
            (profHom (ProfiniteGrp.profiniteCompletion.map
              (GrpCat.ofHom (MonoidHom.mulSingle (fun i => FreeGroup (Fin (rank i))) i))) y))) ∧
      Function.Injective (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))) ∧
      closure (etaFn (GrpCat.of D) '' (u.range : Set D)) =
        ((profHom lamProf).ker : Set (completion (GrpCat.of D))) := by
  intro D u
  let Γ : Fin s → Type := fun i => FreeGroup (Fin (rank i))
  obtain ⟨Ψ, hΨ⟩ := exists_factor_aut_product Γ α
  have hΨ' : ∀ (i : Fin s) (y : completion (GrpCat.of D)),
      cmap (Pi.evalMonoidHom Γ i) (profHom Ψ.hom y) =
        profHom (α i).hom (cmap (Pi.evalMonoidHom Γ i) y) := fun i y =>
    congrArg (fun f => profHom f y) (hΨ i)
  have hχ : Function.Surjective χ := fun v => by
    obtain ⟨x, hx⟩ := hχ_factor_surj ⟨0, hs⟩ v
    exact ⟨_, hx⟩
  -- The completed inclusion of `χ.ker` is injective with image the completed kernel.
  have hsub_inj : Function.Injective (cmap χ.ker.subtype) := cmap_subtype_injective _ hS_sep
  have hsub_range : Set.range (cmap χ.ker.subtype) = ((cmap χ).ker : Set _) := by
    rw [range_cmap, Subgroup.range_subtype]
    exact closure_eta_ker χ hχ
  -- The two embeddings correspond under the product automorphism.
  have hcompat : ∀ x : completion (GrpCat.of G),
      profHom Ψ.hom (cmap u x) = cmap χ.ker.subtype (profHom Φ₀.hom x) := by
    intro x
    apply pi_coord_injective Γ
    intro i
    have h1 : profHom (α i).hom (cmap (ui i) x) =
        cmap (Pi.evalMonoidHom Γ i) (cmap χ.ker.subtype (profHom Φ₀.hom x)) :=
      congrArg (fun f => profHom f x) (hα i)
    rw [hΨ', cmap_comp, ← h1]
    rfl
  -- The product automorphism respects the completed factor inclusions.
  have hfactor : ∀ (i : Fin s) (y : completion (GrpCat.of (Γ i))),
      profHom Ψ.hom (cmap (MonoidHom.mulSingle Γ i) y) =
        cmap (MonoidHom.mulSingle Γ i) (profHom (α i).hom y) := by
    intro i y
    apply pi_coord_injective Γ
    intro k
    rw [hΨ', cmap_comp, cmap_comp]
    by_cases hk : k = i
    · subst hk
      have hid : (Pi.evalMonoidHom Γ k).comp (MonoidHom.mulSingle Γ k) = MonoidHom.id _ :=
        MonoidHom.ext fun g => Pi.mulSingle_eq_same k g
      rw [hid, cmap_id, cmap_id]
    · have hone : (Pi.evalMonoidHom Γ k).comp (MonoidHom.mulSingle Γ i) = 1 :=
        MonoidHom.ext fun g => Pi.mulSingle_eq_of_ne hk g
      rw [hone, cmap_one, cmap_one, map_one]
  refine ⟨Ψ.hom ≫ ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom χ), fun i z => ?_, ?_, ?_⟩
  · have hsurj : Function.Surjective (cmap (χ.comp (MonoidHom.mulSingle Γ i))) :=
      cmap_surjective _ (hχ_factor_surj i)
    obtain ⟨w, hw⟩ := hsurj z
    refine ⟨profHom (α i).inv w, ?_⟩
    change cmap χ (profHom Ψ.hom (cmap (MonoidHom.mulSingle Γ i) (profHom (α i).inv w))) = z
    rw [hfactor, profHom_hom_inv, cmap_comp, hw]
  · intro (x : completion (GrpCat.of G)) (y : completion (GrpCat.of G)) hxy
    have h1 : cmap χ.ker.subtype (profHom Φ₀.hom x) = cmap χ.ker.subtype (profHom Φ₀.hom y) := by
      rw [← hcompat, ← hcompat]
      exact congrArg (profHom Ψ.hom) hxy
    have h2 := congrArg (profHom Φ₀.inv) (hsub_inj h1)
    rwa [profHom_inv_hom, profHom_inv_hom] at h2
  · rw [← range_cmap]
    ext y
    change (∃ x, cmap u x = y) ↔ profHom Ψ.hom y ∈ ((cmap χ).ker : Set _)
    rw [← hsub_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (hcompat x).symm⟩
    · rintro ⟨w, hw⟩
      refine ⟨profHom Φ₀.inv w, ?_⟩
      have h1 : profHom Ψ.hom (cmap u (profHom Φ₀.inv w)) = profHom Ψ.hom y := by
        rw [hcompat, profHom_hom_inv, hw]
      have h2 := congrArg (profHom Ψ.inv) h1
      rwa [profHom_inv_hom, profHom_inv_hom] at h2

end BridsonSeifertProfinite.Proofs
