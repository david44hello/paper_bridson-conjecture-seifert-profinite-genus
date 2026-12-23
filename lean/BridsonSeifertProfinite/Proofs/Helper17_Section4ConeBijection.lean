-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Cone-Order-Preserving Bijection from `[BCR, Theorem 5.1]` on `P = ker(ε)`

Uses `Helper14_Section4PieceD_Distinctness`'s canonical `SeifertBaseGroup`, `orbifoldOrientationChar`, and `seifertBaseConeGen`,
with the `C ≠ ⊥` guard in `hexh₁` / `hexh₂` so bases without cone points work cleanly. -/

lemma seifertBaseConeGen_mem_oriChar_ker (S : SeifertSymbol) (i : Fin S.cones.length) :
    seifertBaseConeGen S i ∈ (orbifoldOrientationChar S.base (S.cones.map ConeData.p)).ker := by
  change orbifoldOrientationChar S.base (S.cones.map ConeData.p) (seifertBaseConeGen S i) = 1
  simp [orbifoldOrientationChar, seifertBaseConeGen]

/-! ### Maximal finite subgroups under isomorphisms and injective homomorphisms -/

lemma maximal_finite_map_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    {C : Subgroup A} (hC : Maximal (fun D : Subgroup A => Finite D) C) :
    Maximal (fun D : Subgroup B => Finite D) (C.map e.toMonoidHom) := by
  have hfin : Finite C := hC.prop
  refine ⟨Finite.of_surjective _ (e.toMonoidHom.subgroupMap_surjective C), ?_⟩
  intro D hD hCD
  have hDfin : Finite D := hD
  have h1 : Finite (D.map e.symm.toMonoidHom) :=
    Finite.of_surjective _ (e.symm.toMonoidHom.subgroupMap_surjective D)
  have h2 : C ≤ D.map e.symm.toMonoidHom := fun c hc =>
    ⟨e c, hCD ⟨c, hc, rfl⟩, e.symm_apply_apply c⟩
  intro d hd
  exact ⟨e.symm d, hC.le_of_ge h1 h2 ⟨d, hd, rfl⟩, e.apply_symm_apply d⟩

lemma maximal_finite_comap_of_injective {A B : Type*} [Group A] [Group B] (j : A →* B)
    (hj : Function.Injective j) {D : Subgroup B}
    (hD : Maximal (fun D : Subgroup B => Finite D) D) (hr : D ≤ j.range) :
    Maximal (fun D : Subgroup A => Finite D) (D.comap j) := by
  have hfin : Finite D := hD.prop
  refine ⟨Finite.of_injective (fun x : D.comap j => (⟨j x.1, x.2⟩ : D)) ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (hj (congrArg Subtype.val hxy))
  · intro E hE hDE x hx
    have hEfin : Finite E := hE
    have h1 : Finite (E.map j) := Finite.of_surjective _ (j.subgroupMap_surjective E)
    have h2 : D ≤ E.map j := by
      intro d hd
      obtain ⟨a, rfl⟩ := hr hd
      exact ⟨a, hDE hd, rfl⟩
    exact hD.le_of_ge h1 h2 ⟨x, hx, rfl⟩

lemma zpowers_map_conj {A : Type*} [Group A] (g x : A) :
    (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (g * x * g⁻¹) := by
  rw [MonoidHom.map_zpowers]
  rfl

/-! ### The matching of cones, in abstract form

Here `B` is a discrete group with subgroup `P`, `s : P' → B'` and `j : P → P'`, `η : B → B'` are
the canonical maps of completions, and `a` is the family of cone generators. -/

/-- Each cone generator of the first group is carried into a conjugate of a cone subgroup of the
second one. -/
lemma cone_match_of_bcr {ι₁ ι₂ B₁ B₂ B₁' B₂' P₁' P₂' : Type*} [Group B₁] [Group B₂] [Group B₁']
    [Group B₂'] [Group P₁'] [Group P₂'] (P₁ : Subgroup B₁) (P₂ : Subgroup B₂)
    (η₁ : B₁ →* B₁') (η₂ : B₂ →* B₂') (j₁ : P₁ →* P₁') (j₂ : P₂ →* P₂')
    (s₁ : P₁' →* B₁') (s₂ : P₂' →* B₂')
    (hs₁ : ∀ x, s₁ (j₁ x) = η₁ x.1) (hs₂ : ∀ x, s₂ (j₂ x) = η₂ x.1)
    (hj₂ : Function.Injective j₂)
    (Φ : B₁' ≃* B₂') (ΦP : P₁' ≃* P₂') (hΦ : ∀ x, s₂ (ΦP x) = Φ (s₁ x))
    (a₁ : ι₁ → P₁) (a₂ : ι₂ → B₂) (hne : ∀ i, η₁ (a₁ i).1 ≠ 1)
    (hmax₁ : ∀ i, Maximal (fun D : Subgroup P₁ => Finite D) (Subgroup.zpowers (a₁ i)))
    (hexh₂ : ∀ C : Subgroup P₂, C ≠ ⊥ → Maximal (fun D : Subgroup P₂ => Finite D) C →
      ∃ (j : ι₂) (b : B₂),
        (C.map P₂.subtype).map (MulAut.conj b).toMonoidHom = Subgroup.zpowers (a₂ j))
    (hfin₂ : ∀ C : Subgroup P₂', Finite C →
      ∃ u : P₂', ∀ c ∈ C, ∃ b : P₂, u * c * u⁻¹ = j₂ b)
    (hmax' : ∀ C : Subgroup P₁, Maximal (fun D : Subgroup P₁ => Finite D) C →
      Maximal (fun D : Subgroup P₁' => Finite D) (C.map j₁)) (i : ι₁) :
    ∃ (j : ι₂) (g : B₂'),
      Subgroup.zpowers (g * Φ (η₁ (a₁ i).1) * g⁻¹) = Subgroup.zpowers (η₂ (a₂ j)) := by
  have hD := maximal_finite_map_mulEquiv ΦP (hmax' _ (hmax₁ i))
  obtain ⟨u, hu⟩ := hfin₂ _ hD.prop
  have hD' := maximal_finite_map_mulEquiv (MulAut.conj u) hD
  have hr : (((Subgroup.zpowers (a₁ i)).map j₁).map ΦP.toMonoidHom).map
      (MulAut.conj u).toMonoidHom ≤ j₂.range := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨b, hb⟩ := hu c hc
    exact ⟨b, hb.symm⟩
  have hE := maximal_finite_comap_of_injective j₂ hj₂ hD' hr
  have hEmap := Subgroup.map_comap_eq_self hr
  have hzp : (((Subgroup.zpowers (a₁ i)).map j₁).map ΦP.toMonoidHom).map
      (MulAut.conj u).toMonoidHom = Subgroup.zpowers (u * ΦP (j₁ (a₁ i)) * u⁻¹) := by
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers, zpowers_map_conj]
    rfl
  rw [hzp] at hE hEmap
  set E : Subgroup P₂ := (Subgroup.zpowers (u * ΦP (j₁ (a₁ i)) * u⁻¹)).comap j₂
  have hEne : E ≠ ⊥ := by
    intro h0
    rw [h0, Subgroup.map_bot, eq_comm, Subgroup.zpowers_eq_bot, conj_eq_one_iff] at hEmap
    apply hne i
    rw [← hs₁, ← map_eq_one_iff Φ Φ.injective, ← hΦ, hEmap, map_one]
  obtain ⟨j, b, hjb⟩ := hexh₂ E hEne hE
  refine ⟨j, η₂ b * s₂ u, ?_⟩
  have h1 : (E.map P₂.subtype).map η₂ =
      Subgroup.zpowers (s₂ (u * ΦP (j₁ (a₁ i)) * u⁻¹)) := by
    have hcomp : η₂.comp P₂.subtype = s₂.comp j₂ := MonoidHom.ext fun x => (hs₂ x).symm
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hEmap, MonoidHom.map_zpowers]
  have h2 : ((E.map P₂.subtype).map (MulAut.conj b).toMonoidHom).map η₂ =
      ((E.map P₂.subtype).map η₂).map (MulAut.conj (η₂ b)).toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    ext x
    simp
  rw [hjb, h1, zpowers_map_conj, MonoidHom.map_zpowers] at h2
  rw [h2, map_mul, map_mul, map_inv, hΦ, hs₁]
  congr 1
  group

/-- Cone subgroups that become conjugate in the completion of the whole group belong to the same
cone. The orientation-reversing case is reduced to the orientation-preserving one by multiplying
with a discrete element `b`. -/
lemma cone_eq_of_conj_completion {ι B B' P' : Type*} [Group B] [Group B'] [Group P']
    (P : Subgroup B) [P.Normal] (η : B →* B') (j : P →* P') (s : P' →* B')
    (hs : ∀ x, s (j x) = η x.1) (hsinj : Function.Injective s)
    (hcover : ∀ w : B', ∃ b : B, w * (η b)⁻¹ ∈ s.range)
    (a : ι → P)
    (hmax : ∀ i, Maximal (fun D : Subgroup P => Finite D) (Subgroup.zpowers (a i)))
    (hdisj : ∀ i₁ i₂ : ι,
      (∃ b : B, (Subgroup.zpowers (a i₁).1).map (MulAut.conj b).toMonoidHom =
        Subgroup.zpowers (a i₂).1) → i₁ = i₂)
    (hconj : ∀ C₁ C₂ : Subgroup P,
      Maximal (fun D : Subgroup P => Finite D) C₁ →
      Maximal (fun D : Subgroup P => Finite D) C₂ →
      (∃ u : P', (C₁.map j).map (MulAut.conj u).toMonoidHom = C₂.map j) →
      ∃ b : P, C₁.map (MulAut.conj b).toMonoidHom = C₂)
    (i₁ i₂ : ι) (w : B')
    (hw : Subgroup.zpowers (w * η (a i₁).1 * w⁻¹) = Subgroup.zpowers (η (a i₂).1)) :
    i₁ = i₂ := by
  obtain ⟨b, u, hu⟩ := hcover w
  obtain ⟨p, hp⟩ := hconj ((Subgroup.zpowers (a i₁)).map (MulAut.conjNormal b).toMonoidHom)
    (Subgroup.zpowers (a i₂)) (maximal_finite_map_mulEquiv _ (hmax i₁)) (hmax i₂) ⟨u, by
      apply Subgroup.map_injective hsinj
      rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers, zpowers_map_conj, MonoidHom.map_zpowers,
        MonoidHom.map_zpowers, MonoidHom.map_zpowers, hs, ← hw]
      congr 1
      have hval : ((MulAut.conjNormal b (a i₁) : P) : B) = b * (a i₁).1 * b⁻¹ :=
        MulAut.conjNormal_apply b (a i₁)
      change s (u * j (MulAut.conjNormal b (a i₁)) * u⁻¹) = _
      rw [map_mul, map_mul, map_inv, hs, hval, hu, map_mul, map_mul, map_inv]
      group⟩
  refine hdisj i₁ i₂ ⟨p.1 * b, ?_⟩
  have h := congrArg (Subgroup.map P.subtype) hp
  rw [MonoidHom.map_zpowers, zpowers_map_conj, MonoidHom.map_zpowers, MonoidHom.map_zpowers] at h
  rw [zpowers_map_conj]
  refine Eq.trans ?_ h
  congr 1
  have hval : ((MulAut.conjNormal b (a i₁) : P) : B) = b * (a i₁).1 * b⁻¹ :=
    MulAut.conjNormal_apply b (a i₁)
  change _ = p.1 * ((MulAut.conjNormal b (a i₁) : P) : B) * p.1⁻¹
  rw [hval]
  group

/-! ### Completions of the orientation-preserving subgroups -/

lemma etaHom_injective_of_residuallyFinite {X : Type} [Group X] (hX : IsResiduallyFinite X) :
    Function.Injective (etaHom X) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  obtain ⟨Q, _, _, φ, hφ⟩ := hX x hne
  let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
  have h := liftHom_eta (P := PQ) φ x
  rw [hx, map_one] at h
  exact hφ h.symm

lemma subHat_ker_range {X : Type} [Group X] (ε : X →* ℤˣ)
    (εHat : completion (GrpCat.of X) →* ℤˣ) (hlc : IsLocallyConstant εHat)
    (hη : ∀ x, εHat (etaHom X x) = ε x) : (subHat ε.ker).range = εHat.ker := by
  have hcomap : εHat.ker.comap (etaHom X) = ε.ker := by
    ext x
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, hη]
  have h := subHat_range_comap εHat.ker (hlc.isOpen_fiber 1)
  rwa [hcomap] at h

lemma exists_eta_mul_inv_mem_subHat_range {X : Type} [Group X] (ε : X →* ℤˣ)
    (εHat : completion (GrpCat.of X) →* ℤˣ) (hlc : IsLocallyConstant εHat)
    (hη : ∀ x, εHat (etaHom X x) = ε x) (w : completion (GrpCat.of X)) :
    ∃ b : X, w * (etaHom X b)⁻¹ ∈ (subHat ε.ker).range := by
  obtain ⟨b, hb⟩ := (denseRange_etaHom X).exists_mem_open (hlc.isOpen_fiber (εHat w)) ⟨w, rfl⟩
  refine ⟨b, ?_⟩
  have hb' : εHat (etaHom X b) = εHat w := hb
  rw [subHat_ker_range ε εHat hlc hη, MonoidHom.mem_ker, map_mul, map_inv, hb', mul_inv_cancel]

/-- The multiplicative equivalence underlying an isomorphism of profinite groups. -/
def profIsoMulEquiv {A B : ProfiniteGrp.{0}} (Φ : A ≅ B) : A ≃* B where
  toFun := profHom Φ.hom
  invFun := profHom Φ.inv
  left_inv x := ConcreteCategory.congr_hom Φ.hom_inv_id x
  right_inv x := ConcreteCategory.congr_hom Φ.inv_hom_id x
  map_mul' := map_mul _

/-- An isomorphism carrying the image of one injective homomorphism onto that of another restricts
to an isomorphism of their domains. -/
lemma exists_mulEquiv_of_range {A B K L : Type*} [Group A] [Group B] [Group K] [Group L]
    (s : K →* A) (t : L →* B) (hs : Function.Injective s) (ht : Function.Injective t)
    (Φ : A ≃* B) (hr : ∀ x, x ∈ s.range ↔ Φ x ∈ t.range) :
    ∃ e : K ≃* L, ∀ x, t (e x) = Φ (s x) := by
  obtain ⟨f, hf⟩ := exists_factor t ht (Φ.toMonoidHom.comp s) fun x => (hr _).1 ⟨x, rfl⟩
  have hf' : ∀ x, t (f x) = Φ (s x) := hf
  refine ⟨MulEquiv.ofBijective f ⟨fun x y hxy => ?_, fun y => ?_⟩, hf'⟩
  · apply hs
    apply Φ.injective
    rw [← hf', ← hf', hxy]
  · obtain ⟨x, hx⟩ := (hr (Φ.symm (t y))).2 (by rw [Φ.apply_symm_apply]; exact ⟨y, rfl⟩)
    exact ⟨x, ht (by rw [hf', hx, Φ.apply_symm_apply])⟩

/-- If the images of two cone subgroups are conjugate to the same subgroup, they are conjugate to
each other, so a matching of cones is injective. -/
lemma match_injective {ι₁ ι₂ A B : Type*} [Group A] [Group B] (Φ : A ≃* B) (x : ι₁ → A)
    (y : ι₂ → B) (f : ι₁ → ι₂) (g : ι₁ → B)
    (hfg : ∀ i, Subgroup.zpowers (g i * Φ (x i) * (g i)⁻¹) = Subgroup.zpowers (y (f i)))
    (hinj : ∀ (i₁ i₂ : ι₁) (w : A),
      Subgroup.zpowers (w * x i₁ * w⁻¹) = Subgroup.zpowers (x i₂) → i₁ = i₂) :
    Function.Injective f := by
  intro i₁ i₂ h
  refine hinj i₁ i₂ (Φ.symm ((g i₂)⁻¹ * g i₁)) ?_
  apply Subgroup.map_injective (f := Φ.toMonoidHom) Φ.injective
  have h1 := (hfg i₁).trans ((congrArg (fun j => Subgroup.zpowers (y j)) h).trans (hfg i₂).symm)
  have h2 := congrArg (Subgroup.map (MulAut.conj (g i₂)⁻¹).toMonoidHom) h1
  rw [zpowers_map_conj, zpowers_map_conj] at h2
  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers]
  convert h2 using 2
  · simp [mul_assoc]
  · simp [mul_assoc]

/-- **Cone-Order-Preserving Bijection from `[BCR, Theorem 5.1]` on `P = ker(ε)` (Subsection 4.3):**
Given two orbifold base groups `B₁, B₂` (orientable OR nonorientable!) with a completion
isomorphism `ΦB : completion B₁ ≅ completion B₂` respecting the completed orientation character,
suppose on each orientation-preserving subgroup `P_k = ker(orbifoldOrientationChar)`:
1. The three clauses of `BCRFiniteSubgroupInput` (`[BCR, Theorem 5.1]`) hold for `P_k`,
2. Discrete cone-subgroup facts hold: each `⟨a_i⟩ ≤ P_k` is maximal finite in `P_k` of exact
   order `p_i`, every nontrivial maximal finite subgroup of `P_k` is `B_k`-conjugate to some `⟨a_i⟩`,
   distinct cones are not `B_k`-conjugate, and `B_k` is residually finite.
Then there exists a bijection `σ : Fin S₁.cones.length ≃ Fin S₂.cones.length` preserving cone
orders (`(S₂.cones.get (σ i)).p = (S₁.cones.get i).p`) such that each `ΦB(η(a₁ i))` is conjugate
in `completion B₂` to a power `(η(a₂ (σ i))) ^ k_i`. -/
theorem cone_bijection_of_bcr_on_orient_sub
    (S₁ S₂ : SeifertSymbol)
    (ΦB : completion (GrpCat.of (SeifertBaseGroup S₁)) ≅
          completion (GrpCat.of (SeifertBaseGroup S₂)))
    (εHat₁ : completion (GrpCat.of (SeifertBaseGroup S₁)) →* ℤˣ)
    (εHat₂ : completion (GrpCat.of (SeifertBaseGroup S₂)) →* ℤˣ)
    (hεHat₁_lc : IsLocallyConstant εHat₁) (hεHat₂_lc : IsLocallyConstant εHat₂)
    (hεHat₁_eta : ∀ x : SeifertBaseGroup S₁,
      εHat₁ (etaHom (SeifertBaseGroup S₁) x) =
        orbifoldOrientationChar S₁.base (S₁.cones.map ConeData.p) x)
    (hεHat₂_eta : ∀ x : SeifertBaseGroup S₂,
      εHat₂ (etaHom (SeifertBaseGroup S₂) x) =
        orbifoldOrientationChar S₂.base (S₂.cones.map ConeData.p) x)
    (hΦ_ori : ∀ x : completion (GrpCat.of (SeifertBaseGroup S₁)),
      εHat₂ ((profHom ΦB.hom) x) = εHat₁ x)
    (hRF₁ : IsResiduallyFinite (SeifertBaseGroup S₁))
    (hRF₂ : IsResiduallyFinite (SeifertBaseGroup S₂))
    -- Exact cone orders
    (hord₁ : ∀ i : Fin S₁.cones.length, orderOf (seifertBaseConeGen S₁ i) = (S₁.cones.get i).p)
    (hord₂ : ∀ j : Fin S₂.cones.length, orderOf (seifertBaseConeGen S₂ j) = (S₂.cones.get j).p)
    -- Discrete maximal finite subgroups of P_k = ker(ε_k)
    (hmax₁ : ∀ i : Fin S₁.cones.length,
      let P₁ := (orbifoldOrientationChar S₁.base (S₁.cones.map ConeData.p)).ker
      let a₁ : P₁ := ⟨seifertBaseConeGen S₁ i, seifertBaseConeGen_mem_oriChar_ker S₁ i⟩
      Maximal (fun D : Subgroup P₁ => Finite D) (Subgroup.zpowers a₁))
    (hmax₂ : ∀ j : Fin S₂.cones.length,
      let P₂ := (orbifoldOrientationChar S₂.base (S₂.cones.map ConeData.p)).ker
      let a₂ : P₂ := ⟨seifertBaseConeGen S₂ j, seifertBaseConeGen_mem_oriChar_ker S₂ j⟩
      Maximal (fun D : Subgroup P₂ => Finite D) (Subgroup.zpowers a₂))
    (hexh₁ : let P₁ := (orbifoldOrientationChar S₁.base (S₁.cones.map ConeData.p)).ker
      ∀ C : Subgroup P₁, C ≠ ⊥ → Maximal (fun D : Subgroup P₁ => Finite D) C →
        ∃ (i : Fin S₁.cones.length) (b : SeifertBaseGroup S₁),
          (C.map P₁.subtype).map (MulAut.conj b).toMonoidHom =
            Subgroup.zpowers (seifertBaseConeGen S₁ i))
    (hexh₂ : let P₂ := (orbifoldOrientationChar S₂.base (S₂.cones.map ConeData.p)).ker
      ∀ C : Subgroup P₂, C ≠ ⊥ → Maximal (fun D : Subgroup P₂ => Finite D) C →
        ∃ (j : Fin S₂.cones.length) (b : SeifertBaseGroup S₂),
          (C.map P₂.subtype).map (MulAut.conj b).toMonoidHom =
            Subgroup.zpowers (seifertBaseConeGen S₂ j))
    (hdisj₁ : ∀ i₁ i₂ : Fin S₁.cones.length,
      (∃ b : SeifertBaseGroup S₁,
        (Subgroup.zpowers (seifertBaseConeGen S₁ i₁)).map (MulAut.conj b).toMonoidHom =
          Subgroup.zpowers (seifertBaseConeGen S₁ i₂)) →
      i₁ = i₂)
    (hdisj₂ : ∀ j₁ j₂ : Fin S₂.cones.length,
      (∃ b : SeifertBaseGroup S₂,
        (Subgroup.zpowers (seifertBaseConeGen S₂ j₁)).map (MulAut.conj b).toMonoidHom =
          Subgroup.zpowers (seifertBaseConeGen S₂ j₂)) →
      j₁ = j₂)
    -- BCR Theorem 5.1 on P₁ and P₂ (exact 3 clauses of `BCRFiniteSubgroupInput`)
    (hbcr₁ : let P₁ := (orbifoldOrientationChar S₁.base (S₁.cones.map ConeData.p)).ker
      let j₁ : P₁ →* completion (GrpCat.of P₁) := etaHom P₁
      (∀ C : Subgroup (completion (GrpCat.of P₁)), Finite C →
        ∃ u : completion (GrpCat.of P₁), ∀ c ∈ C, ∃ b : P₁, u * c * u⁻¹ = j₁ b) ∧
      (∀ C : Subgroup P₁, Maximal (fun D : Subgroup P₁ => Finite D) C →
        Maximal (fun D : Subgroup (completion (GrpCat.of P₁)) => Finite D) (C.map j₁)) ∧
      (∀ C₁ C₂ : Subgroup P₁,
        Maximal (fun D : Subgroup P₁ => Finite D) C₁ →
        Maximal (fun D : Subgroup P₁ => Finite D) C₂ →
        (∃ u : completion (GrpCat.of P₁),
          (C₁.map j₁).map (MulAut.conj u).toMonoidHom = C₂.map j₁) →
        ∃ b : P₁, C₁.map (MulAut.conj b).toMonoidHom = C₂))
    (hbcr₂ : let P₂ := (orbifoldOrientationChar S₂.base (S₂.cones.map ConeData.p)).ker
      let j₂ : P₂ →* completion (GrpCat.of P₂) := etaHom P₂
      (∀ C : Subgroup (completion (GrpCat.of P₂)), Finite C →
        ∃ u : completion (GrpCat.of P₂), ∀ c ∈ C, ∃ b : P₂, u * c * u⁻¹ = j₂ b) ∧
      (∀ C : Subgroup P₂, Maximal (fun D : Subgroup P₂ => Finite D) C →
        Maximal (fun D : Subgroup (completion (GrpCat.of P₂)) => Finite D) (C.map j₂)) ∧
      (∀ C₁ C₂ : Subgroup P₂,
        Maximal (fun D : Subgroup P₂ => Finite D) C₁ →
        Maximal (fun D : Subgroup P₂ => Finite D) C₂ →
        (∃ u : completion (GrpCat.of P₂),
          (C₁.map j₂).map (MulAut.conj u).toMonoidHom = C₂.map j₂) →
        ∃ b : P₂, C₁.map (MulAut.conj b).toMonoidHom = C₂)) :
    ∃ (σ : Fin S₁.cones.length ≃ Fin S₂.cones.length),
      (∀ i : Fin S₁.cones.length, (S₂.cones.get (σ i)).p = (S₁.cones.get i).p) ∧
      (∀ i : Fin S₁.cones.length,
        ∃ (g : completion (GrpCat.of (SeifertBaseGroup S₂))) (k : ℤ),
          (profHom ΦB.hom) (etaHom (SeifertBaseGroup S₁) (seifertBaseConeGen S₁ i)) =
            g * (etaHom (SeifertBaseGroup S₂) (seifertBaseConeGen S₂ (σ i))) ^ k * g⁻¹) := by
  have hη₁ := etaHom_injective_of_residuallyFinite hRF₁
  have hη₂ := etaHom_injective_of_residuallyFinite hRF₂
  let ε₁ := orbifoldOrientationChar S₁.base (S₁.cones.map ConeData.p)
  let ε₂ := orbifoldOrientationChar S₂.base (S₂.cones.map ConeData.p)
  have hfi₁ : ε₁.ker.FiniteIndex := inferInstance
  have hfi₂ : ε₂.ker.FiniteIndex := inferInstance
  have hs₁ : Function.Injective (subHat ε₁.ker) := subHat_injective _
  have hs₂ : Function.Injective (subHat ε₂.ker) := subHat_injective _
  have hj₁ : Function.Injective (etaHom ε₁.ker) := fun x y hxy =>
    Subtype.ext (hη₁ (by rw [← subHat_eta, ← subHat_eta, hxy]))
  have hj₂ : Function.Injective (etaHom ε₂.ker) := fun x y hxy =>
    Subtype.ext (hη₂ (by rw [← subHat_eta, ← subHat_eta, hxy]))
  let Φ := profIsoMulEquiv ΦB
  have hΦε : ∀ x, εHat₂ (Φ x) = εHat₁ x := hΦ_ori
  obtain ⟨ΦP, hΦP⟩ := exists_mulEquiv_of_range (subHat ε₁.ker) (subHat ε₂.ker) hs₁ hs₂ Φ
    fun x => by
      rw [subHat_ker_range ε₁ εHat₁ hεHat₁_lc hεHat₁_eta,
        subHat_ker_range ε₂ εHat₂ hεHat₂_lc hεHat₂_eta, MonoidHom.mem_ker, MonoidHom.mem_ker, hΦε]
  have hΦP' : ∀ y, subHat ε₁.ker (ΦP.symm y) = Φ.symm (subHat ε₂.ker y) := fun y => by
    rw [MulEquiv.eq_symm_apply, ← hΦP, ΦP.apply_symm_apply]
  let a₁ : Fin S₁.cones.length → ε₁.ker := fun i =>
    ⟨seifertBaseConeGen S₁ i, seifertBaseConeGen_mem_oriChar_ker S₁ i⟩
  let a₂ : Fin S₂.cones.length → ε₂.ker := fun j =>
    ⟨seifertBaseConeGen S₂ j, seifertBaseConeGen_mem_oriChar_ker S₂ j⟩
  have hne₁ : ∀ i, etaHom (SeifertBaseGroup S₁) (a₁ i).1 ≠ 1 := fun i h => by
    have h1 : seifertBaseConeGen S₁ i = 1 := (map_eq_one_iff _ hη₁).1 h
    have h2 := hord₁ i
    rw [h1, orderOf_one] at h2
    exact absurd (S₁.cones.get i).hp (by omega)
  have hne₂ : ∀ j, etaHom (SeifertBaseGroup S₂) (a₂ j).1 ≠ 1 := fun j h => by
    have h1 : seifertBaseConeGen S₂ j = 1 := (map_eq_one_iff _ hη₂).1 h
    have h2 := hord₂ j
    rw [h1, orderOf_one] at h2
    exact absurd (S₂.cones.get j).hp (by omega)
  have hm₁ := cone_match_of_bcr ε₁.ker ε₂.ker (etaHom _) (etaHom _) (etaHom _) (etaHom _)
    (subHat _) (subHat _) (subHat_eta _) (subHat_eta _) hj₂ Φ ΦP hΦP a₁ (seifertBaseConeGen S₂)
    hne₁ hmax₁ hexh₂ hbcr₂.1 hbcr₁.2.1
  have hm₂ := cone_match_of_bcr ε₂.ker ε₁.ker (etaHom _) (etaHom _) (etaHom _) (etaHom _)
    (subHat _) (subHat _) (subHat_eta _) (subHat_eta _) hj₁ Φ.symm ΦP.symm hΦP' a₂
    (seifertBaseConeGen S₁) hne₂ hmax₂ hexh₁ hbcr₁.1 hbcr₂.2.1
  have hinj₁ := cone_eq_of_conj_completion ε₁.ker (etaHom _) (etaHom _) (subHat _) (subHat_eta _)
    hs₁ (exists_eta_mul_inv_mem_subHat_range ε₁ εHat₁ hεHat₁_lc hεHat₁_eta) a₁ hmax₁ hdisj₁
    hbcr₁.2.2
  have hinj₂ := cone_eq_of_conj_completion ε₂.ker (etaHom _) (etaHom _) (subHat _) (subHat_eta _)
    hs₂ (exists_eta_mul_inv_mem_subHat_range ε₂ εHat₂ hεHat₂_lc hεHat₂_eta) a₂ hmax₂ hdisj₂
    hbcr₂.2.2
  choose f g hfg using hm₁
  choose f' g' hfg' using hm₂
  have hf : Function.Injective f := fun i₁ i₂ h =>
    match_injective Φ (fun i => etaHom _ (a₁ i).1) (fun j => etaHom _ (seifertBaseConeGen S₂ j))
      f g hfg hinj₁ h
  have hf' : Function.Injective f' := fun i₁ i₂ h =>
    match_injective Φ.symm (fun j => etaHom _ (a₂ j).1)
      (fun i => etaHom _ (seifertBaseConeGen S₁ i)) f' g' hfg' hinj₂ h
  have hcard : Fintype.card (Fin S₁.cones.length) = Fintype.card (Fin S₂.cones.length) :=
    le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective f' hf')
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩),
    fun i => ?_, fun i => ?_⟩
  · change (S₂.cones.get (f i)).p = _
    have h := congrArg (fun H : Subgroup _ => Nat.card H) (hfg i)
    simp only [Nat.card_zpowers] at h
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, MulEquiv.orderOf_eq,
      orderOf_injective _ hη₁, orderOf_injective _ hη₂, hord₂] at h
    exact h.symm.trans (hord₁ i)
  · change ∃ g₀ k, Φ (etaHom _ (seifertBaseConeGen S₁ i)) =
      g₀ * etaHom _ (seifertBaseConeGen S₂ (f i)) ^ k * g₀⁻¹
    have hmem : g i * Φ (etaHom _ (seifertBaseConeGen S₁ i)) * (g i)⁻¹ ∈
        Subgroup.zpowers (etaHom _ (seifertBaseConeGen S₂ (f i))) := by
      rw [← hfg i]
      exact Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    refine ⟨(g i)⁻¹, k, ?_⟩
    rw [hk]
    group

end BridsonSeifertProfinite.Proofs
