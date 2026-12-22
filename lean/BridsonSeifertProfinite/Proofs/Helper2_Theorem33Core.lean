-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Section3Main
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 2: Closing Theorem 3.3 (Stallings–Bieri Subdirect Rigidity)
Pure-Mathlib elimination of `StallingsSubdirectSystem.hcoabelian` -/

/-! ### Continuous extensions to finite groups and Hom-counting for `ℤ^m` -/

/-- A finite group regarded as a (discrete) profinite group. -/
private abbrev finProf (Q : Type) [Group Q] [Finite Q] : ProfiniteGrp.{0} :=
  ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)

/-- The continuous extension of `f : G →* Q` to the profinite completion of `G`. -/
private noncomputable abbrev finExt {G Q : Type} [Group G] [Group Q] [Finite Q] (f : G →* Q) :
    completion (GrpCat.of G) ⟶ finProf Q :=
  lift (G := GrpCat.of G) (P := finProf Q) (GrpCat.ofHom f)

private lemma finExt_etaFn {G Q : Type} [Group G] [Group Q] [Finite Q] (f : G →* Q) (x : G) :
    profHom (finExt f) (etaFn (GrpCat.of G) x) = f x :=
  ConcreteCategory.congr_hom
    (lift_eta (G := GrpCat.of G) (P := finProf Q) (GrpCat.ofHom f)) x

private lemma map_etaFn {G D : Type} [Group G] [Group D] (φ : G →* D) (x : G) :
    profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom φ)) (etaFn (GrpCat.of G) x) =
      etaFn (GrpCat.of D) (φ x) :=
  ConcreteCategory.congr_hom
    (lift_eta (G := GrpCat.of G) (P := completion (GrpCat.of D))
      (GrpCat.ofHom φ ≫ eta (GrpCat.of D))) x

private lemma profHom_continuous {A B : ProfiniteGrp.{0}} (f : A ⟶ B) :
    Continuous (profHom f) :=
  f.hom.continuous_toFun

/-- Two morphisms out of a profinite completion agreeing on `G` are pointwise equal. -/
private lemma profHom_eq_of_eta {G : Type} [Group G] {P : ProfiniteGrp.{0}}
    (f g : completion (GrpCat.of G) ⟶ P)
    (h : ∀ x : G, profHom f (etaFn (GrpCat.of G) x) = profHom g (etaFn (GrpCat.of G) x))
    (y : completion (GrpCat.of G)) : profHom f y = profHom g y :=
  congrFun ((denseRange (GrpCat.of G)).equalizer (profHom_continuous f) (profHom_continuous g)
    (funext h)) y

/-- A continuous map to a finite discrete group takes no new values on a closure. -/
private lemma exists_eq_of_mem_closure {X Q : Type} [TopologicalSpace X] [Group Q] [Finite Q]
    (ρ : X → finProf Q) (hρ : Continuous ρ) {S : Set X} {x : X} (hx : x ∈ closure S) :
    ∃ y ∈ S, ρ y = ρ x := by
  have hdisc : DiscreteTopology (finProf Q) := ⟨rfl⟩
  have hopen : IsOpen (ρ ⁻¹' {ρ x}) := (isOpen_discrete _).preimage hρ
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff.mp hx _ hopen rfl
  exact ⟨y, hyS, hy⟩

/-- The profinite completion of an abelian group is abelian. -/
private lemma completion_mul_comm {A : Type} [CommGroup A] (x y : completion (GrpCat.of A)) :
    x * y = y * x := by
  apply ProfiniteGrp.limit_ext
  intro H
  change x.val H * y.val H = y.val H * x.val H
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (x.val H)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (y.val H)
  rw [← ha, ← hb]
  change (QuotientGroup.mk (a * b) : A ⧸ H.toSubgroup) = QuotientGroup.mk (b * a)
  exact congrArg _ (mul_comm (a : A) b)

private lemma card_addHom_zpow (m p : ℕ) :
    Nat.card ((Fin m → ℤ) →+ ZMod p) = p ^ m := by
  have e1 : ((Fin m → ℤ) →+ ZMod p) ≃ (Fin m → ZMod p) :=
    (addMonoidHomLequivInt ℤ).toEquiv.trans ((Pi.basisFun ℤ (Fin m)).constr ℤ).symm.toEquiv
  rw [Nat.card_congr e1, Nat.card_fun]
  simp

private lemma card_addHom_zmodPow (m p : ℕ) :
    Nat.card ((Fin m → ZMod p) →+ ZMod p) = p ^ m := by
  have e1 : ((Fin m → ZMod p) →+ ZMod p) ≃ (Fin m → ZMod p) :=
    (AddMonoidHom.toZModLinearMapEquiv p).toEquiv.trans
      ((Pi.basisFun (ZMod p) (Fin m)).constr ℤ).symm.toEquiv
  rw [Nat.card_congr e1, Nat.card_fun]
  simp

/-- There are exactly `p ^ m` homomorphisms from `ℤ^m` to the cyclic group of order `p`. -/
private lemma card_monoidHom_zpow (m p : ℕ) :
    Nat.card ((Fin m → Multiplicative ℤ) →* Multiplicative (ZMod p)) = p ^ m := by
  rw [← card_addHom_zpow m p]
  exact Nat.card_congr
    { toFun := fun f =>
        { toFun := fun x => Multiplicative.toAdd (f (fun i => Multiplicative.ofAdd (x i)))
          map_zero' := congrArg Multiplicative.toAdd (map_one f)
          map_add' := fun x y => congrArg Multiplicative.toAdd
            (map_mul f (fun i => Multiplicative.ofAdd (x i))
              (fun i => Multiplicative.ofAdd (y i))) }
      invFun := fun g =>
        { toFun := fun x => Multiplicative.ofAdd (g (fun i => Multiplicative.toAdd (x i)))
          map_one' := congrArg Multiplicative.ofAdd (map_zero g)
          map_mul' := fun x y => congrArg Multiplicative.ofAdd
            (map_add g (fun i => Multiplicative.toAdd (x i))
              (fun i => Multiplicative.toAdd (y i))) }
      left_inv := fun f => rfl
      right_inv := fun g => rfl }

/-- **Step 1 (F.g. abelian group profinite recognition for `ℤ^m`):**
If `A` is a finitely generated additive abelian group (`Module.Finite ℤ A`) such that for every
positive integer `n > 0`, `A ⧸ (n • ⊤)` is isomorphic to `Fin m → ZMod n`, then
`Nonempty (A ≃+ (Fin m → ℤ))`. -/
theorem fg_addCommGroup_iso_zpow_of_mod_iso
    (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ)
    (hmod : ∀ n : ℕ, 0 < n →
      Nonempty ((A ⧸ AddSubgroup.map (nsmulAddMonoidHom n) ⊤) ≃+ (Fin m → ZMod n))) :
    Nonempty (A ≃+ (Fin m → ℤ)) := by
  have hFG : Group.FG (Multiplicative A) :=
    GroupFG.iff_add_fg.mpr
      (Module.Finite.iff_addGroup_fg.mp (inferInstanceAs (Module.Finite ℤ A)))
  have hcard : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Multiplicative A →* Multiplicative (ZMod p)) = p ^ m := by
    intro p hp
    obtain ⟨e⟩ := hmod p hp.out.pos
    have hkill : ∀ g : A →+ ZMod p, AddSubgroup.map (nsmulAddMonoidHom p) ⊤ ≤ g.ker := by
      rintro g _ ⟨a, _, rfl⟩
      change g (p • a) = 0
      rw [map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [← card_addHom_zmodPow m p, Nat.card_congr (AddMonoidHom.toMultiplicative (α := A)
      (β := ZMod p)).symm]
    exact Nat.card_congr
      { toFun := fun g => (QuotientAddGroup.lift _ g (hkill g)).comp e.symm.toAddMonoidHom
        invFun := fun h => (h.comp e.toAddMonoidHom).comp (QuotientAddGroup.mk' _)
        left_inv := fun g => by ext x; simp
        right_inv := fun h => by
          apply AddMonoidHom.ext
          intro x
          obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (e.symm x)
          change QuotientAddGroup.lift _ _ (hkill _) (e.symm x) = h x
          rw [← hy]
          change h (e (QuotientAddGroup.mk y)) = h x
          rw [hy, AddEquiv.apply_symm_apply] }
  obtain ⟨e⟩ := fg_commGroup_iso_zpow_of_prime_hom_card (G := Multiplicative A) m hcard
  exact ⟨{ toFun := fun a i => Multiplicative.toAdd (e (Multiplicative.ofAdd a) i)
           invFun := fun x => Multiplicative.toAdd (e.symm (fun i => Multiplicative.ofAdd (x i)))
           left_inv := fun a => congrArg Multiplicative.toAdd (e.symm_apply_apply _)
           right_inv := fun x => e.apply_symm_apply (fun i => Multiplicative.ofAdd (x i))
           map_add' := fun a b => e.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) }⟩

/-- **Step 2 (Surjectivity of homomorphisms between f.g. abelian groups from mod-`n` surjectivity):**
If `f : A →+ B` is an additive homomorphism with `B` finitely generated (`Module.Finite ℤ B`),
and `f.range ⊔ AddSubgroup.map (nsmulAddMonoidHom n) ⊤ = ⊤` for every `n > 0`, then
`Function.Surjective f`. -/
theorem surjective_of_mod_surjective_fg_ab
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ B]
    (f : A →+ B)
    (hmod : ∀ n : ℕ, 0 < n →
      f.range ⊔ AddSubgroup.map (nsmulAddMonoidHom n) ⊤ = ⊤) :
    Function.Surjective f := by
  apply surjective_of_fg_abelian_dense
  intro p hp q b
  have hb : b ∈ f.range ⊔ AddSubgroup.map (nsmulAddMonoidHom p) ⊤ := by
    rw [hmod p hp.out.pos]; trivial
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, _, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hb
  refine ⟨a, ?_⟩
  have hc : q (nsmulAddMonoidHom p c) = 0 := by
    change q (p • c) = 0
    rw [map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [map_add, hc, add_zero]

/-- Every homomorphism `θ : D →* Q` to a finite group killing `T` factors through the
continuous surjection `lamProf` out of the completion of `D`, when `T` is dense in its kernel. -/
private lemma exists_factor_through_prof {D A Q : Type} [Group D] [Group A] [Group Q] [Finite Q]
    (T : Subgroup D) (lamProf : completion (GrpCat.of D) ⟶ completion (GrpCat.of A))
    (hdense : closure (etaFn (GrpCat.of D) '' (T : Set D)) =
      ((profHom lamProf).ker : Set (completion (GrpCat.of D))))
    (hsurj : Function.Surjective (profHom lamProf))
    (θ : D →* Q) (hθ : ∀ x ∈ T, θ x = 1) :
    ∃ ψ : A →* Q, ∀ x : D,
      profHom (finExt ψ) (profHom lamProf (etaFn (GrpCat.of D) x)) = θ x := by
  have hker : (profHom lamProf).ker ≤ (profHom (finExt θ)).ker := by
    intro z hz
    have hz' : z ∈ closure (etaFn (GrpCat.of D) '' (T : Set D)) := by rw [hdense]; exact hz
    obtain ⟨_, ⟨t, ht, rfl⟩, hy⟩ :=
      exists_eq_of_mem_closure (Q := Q) _ (profHom_continuous (finExt θ)) hz'
    rw [MonoidHom.mem_ker, ← hy, finExt_etaFn]
    exact hθ t ht
  let ρ : completion (GrpCat.of A) →* finProf Q :=
    (profHom lamProf).liftOfSurjective hsurj ⟨profHom (finExt θ), hker⟩
  have hρ : ∀ z, ρ (profHom lamProf z) = profHom (finExt θ) z := fun z =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨profHom (finExt θ), hker⟩ z
  have hquot : IsQuotientMap (profHom lamProf) :=
    (profHom_continuous lamProf).isClosedMap.isQuotientMap (profHom_continuous lamProf) hsurj
  have hρcont : Continuous ρ := by
    rw [hquot.continuous_iff]
    have hcomp : ρ ∘ profHom lamProf = profHom (finExt θ) := funext hρ
    rw [hcomp]
    exact profHom_continuous _
  let ρhat : completion (GrpCat.of A) ⟶ finProf Q :=
    ConcreteCategory.ofHom (C := ProfiniteGrp) (X := completion (GrpCat.of A)) (Y := finProf Q)
      ⟨ρ, hρcont⟩
  let ψ : A →* Q := (profHom ρhat).comp (eta (GrpCat.of A)).hom
  refine ⟨ψ, fun x => ?_⟩
  have h1 : profHom (finExt ψ) (profHom lamProf (etaFn (GrpCat.of D) x)) =
      profHom ρhat (profHom lamProf (etaFn (GrpCat.of D) x)) :=
    profHom_eq_of_eta _ _ (fun a => finExt_etaFn ψ a) _
  rw [h1]
  exact (hρ _).trans (finExt_etaFn θ x)

/-- The finite group homomorphisms out of `D ⧸ T` are counted by those out of `A`. -/
private lemma card_quotient_hom_eq {D A Q : Type} [Group D] [Group A] [Group Q] [Finite Q]
    (T : Subgroup D) [T.Normal]
    (lamProf : completion (GrpCat.of D) ⟶ completion (GrpCat.of A))
    (hT : ∀ x : D, x ∈ T → profHom lamProf (etaFn (GrpCat.of D) x) = 1)
    (hdense : closure (etaFn (GrpCat.of D) '' (T : Set D)) =
      ((profHom lamProf).ker : Set (completion (GrpCat.of D))))
    (hsurj : Function.Surjective (profHom lamProf)) :
    Nat.card (D ⧸ T →* Q) = Nat.card (A →* Q) := by
  let jD : D →* completion (GrpCat.of A) := (profHom lamProf).comp (eta (GrpCat.of D)).hom
  let Φ : (A →* Q) → (D ⧸ T →* Q) := fun ψ =>
    QuotientGroup.lift T ((profHom (finExt ψ)).comp jD) (fun x hx => by
      change profHom (finExt ψ) (profHom lamProf (etaFn (GrpCat.of D) x)) = 1
      rw [hT x hx, map_one])
  have hΦ : ∀ ψ (x : D), Φ ψ (QuotientGroup.mk x) =
      profHom (finExt ψ) (profHom lamProf (etaFn (GrpCat.of D) x)) := fun _ _ => rfl
  refine (Nat.card_congr (Equiv.ofBijective Φ ⟨?_, ?_⟩)).symm
  · intro ψ₁ ψ₂ h12
    have h1 : ∀ z, profHom (lamProf ≫ finExt ψ₁) z = profHom (lamProf ≫ finExt ψ₂) z :=
      profHom_eq_of_eta _ _ (fun x => by
        have h2 := DFunLike.congr_fun h12 (QuotientGroup.mk x)
        rw [hΦ, hΦ] at h2
        exact h2)
    ext a
    obtain ⟨z, hz⟩ := hsurj (etaFn (GrpCat.of A) a)
    have h3 : profHom (finExt ψ₁) (profHom lamProf z) = profHom (finExt ψ₂) (profHom lamProf z) :=
      h1 z
    rw [hz, finExt_etaFn, finExt_etaFn] at h3
    exact h3
  · intro θ
    obtain ⟨ψ, hψ⟩ := exists_factor_through_prof T lamProf hdense hsurj
      (θ.comp (QuotientGroup.mk' T))
      (fun x hx => by
        change θ (QuotientGroup.mk x) = 1
        rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one])
    refine ⟨ψ, ?_⟩
    ext x
    exact hψ x

/-- **Step 3 (Coabelian map extraction & factorwise Nielsen isomorphism core for Theorem 3.3):**
Let `D = ∀ i : Fin s, FreeGroup (Fin (rank i))` (`s ≥ 3`, `rank i ≥ 2`), let
`χ : D →* (Fin m → Multiplicative ℤ)` restrict to a surjection on each factor, and let
`T ≤ D` be a subgroup that is:
1. profinitely closed in `D` (every `x ∉ T` is separated from `T` by a finite quotient of `D`),
2. equal to `D ∩ ker λ` for a continuous homomorphism
   `λ : completion (GrpCat.of D) ⟶ completion (GrpCat.of (Fin m → Multiplicative ℤ))`
   that is surjective on each completed factor `FreeGroup (Fin (rank i))̂`, i.e.,
   `∀ x : D, x ∈ T ↔ profHom λ (etaFn (GrpCat.of D) x) = 1` and
   `∀ i, Function.Surjective (fun y => profHom λ (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (MonoidHom.mulSingle _ i)) y))`.

Then:
- `T` is normal in `D`,
- there exists a discrete homomorphism `lam : D →* (Fin m → Multiplicative ℤ)` with
  `lam.ker = T` and `∀ i, Function.Surjective (fun x => lam (Pi.mulSingle i x))`,
- and there exists an automorphism `Ψ : D ≃* D` carrying `T` onto `χ.ker`, hence
  `Nonempty (T ≃* χ.ker)`! -/
theorem stallings_coabelian_map_and_iso
    {s m : ℕ} (rank : Fin s → ℕ)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (T : Subgroup (∀ i : Fin s, FreeGroup (Fin (rank i))))
    (lamProf : completion (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) ⟶
      completion (GrpCat.of (Fin m → Multiplicative ℤ)))
    (hT_eq : ∀ x : (∀ i : Fin s, FreeGroup (Fin (rank i))),
      x ∈ T ↔ profHom lamProf (etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) x) = 1)
    (hT_dense :
      closure (etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) '' (T : Set _)) =
        ((profHom lamProf).ker : Set (completion (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))))))
    (hlam_factor_surj : ∀ i : Fin s,
      Function.Surjective (fun y : completion (GrpCat.of (FreeGroup (Fin (rank i)))) =>
        profHom lamProf
          (profHom (ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom (MonoidHom.mulSingle (fun i => FreeGroup (Fin (rank i))) i))) y))) :
    T.Normal ∧
    (∃ lam : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ),
      lam.ker = T ∧
      ∀ i : Fin s, Function.Surjective (fun x => lam (Pi.mulSingle i x))) ∧
    Nonempty (T ≃* χ.ker) := by
  have hTker : T = ((profHom lamProf).comp
      (eta (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i))))).hom).ker := by
    ext x
    exact hT_eq x
  have hN : T.Normal := by rw [hTker]; infer_instance
  have hmain : ∃ lam : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ),
      lam.ker = T ∧ ∀ i : Fin s, Function.Surjective (fun x => lam (Pi.mulSingle i x)) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine ⟨1, ?_, fun i => i.elim0⟩
      ext x
      have hx : x = 1 := Subsingleton.elim _ _
      simp [hx, T.one_mem]
    have hsurj : Function.Surjective (profHom lamProf) := fun z => by
      obtain ⟨y, hy⟩ := hlam_factor_surj ⟨0, hs⟩ z
      exact ⟨_, hy⟩
    have hcomm : ∀ a b : (∀ i : Fin s, FreeGroup (Fin (rank i))) ⧸ T, a * b = b * a := by
      intro a b
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      refine QuotientGroup.eq.mpr ?_
      rw [hTker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
        completion_mul_comm (((profHom lamProf).comp _) x), inv_mul_cancel]
    let _ : CommGroup ((∀ i : Fin s, FreeGroup (Fin (rank i))) ⧸ T) :=
      { (inferInstance : Group ((∀ i : Fin s, FreeGroup (Fin (rank i))) ⧸ T)) with
        mul_comm := hcomm }
    have hcard : ∀ (p : ℕ) [Fact p.Prime],
        Nat.card ((∀ i : Fin s, FreeGroup (Fin (rank i))) ⧸ T →* Multiplicative (ZMod p)) =
          p ^ m := by
      intro p hp
      have : Finite (Multiplicative (ZMod p)) := inferInstanceAs (Finite (ZMod p))
      rw [← card_monoidHom_zpow m p]
      exact card_quotient_hom_eq T lamProf (fun x hx => (hT_eq x).mp hx) hT_dense hsurj
    obtain ⟨e⟩ := fg_commGroup_iso_zpow_of_prime_hom_card
      (G := (∀ i : Fin s, FreeGroup (Fin (rank i))) ⧸ T) m hcard
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' T), ?_, fun i => ?_⟩
    · ext x
      rw [MonoidHom.mem_ker]
      change e (QuotientGroup.mk x) = 1 ↔ x ∈ T
      rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
    · let lamI : FreeGroup (Fin (rank i)) →* (Fin m → Multiplicative ℤ) :=
        (e.toMonoidHom.comp (QuotientGroup.mk' T)).comp
          (MonoidHom.mulSingle (fun i => FreeGroup (Fin (rank i))) i)
      let f : Additive lamI.range →+ Additive (Fin m → Multiplicative ℤ) :=
        MonoidHom.toAdditive lamI.range.subtype
      have hfin : Module.Finite ℤ (Additive (Fin m → Multiplicative ℤ)) :=
        module_finite_additive_of_fg
      have hf : Function.Surjective f := by
        apply surjective_of_fg_abelian_dense
        intro p hp q b
        have : Finite (Multiplicative (ZMod p)) := inferInstanceAs (Finite (ZMod p))
        let qe : (∀ i : Fin s, FreeGroup (Fin (rank i))) ⧸ T →* Multiplicative (ZMod p) :=
          { toFun := fun x => Multiplicative.ofAdd (q (Additive.ofMul (e x)))
            map_one' := by rw [map_one, ofMul_one, map_zero, ofAdd_zero]
            map_mul' := fun x y => by rw [map_mul, ofMul_mul, map_add, ofAdd_add] }
        obtain ⟨ψ, hψ⟩ := exists_factor_through_prof T lamProf hT_dense hsurj
          (qe.comp (QuotientGroup.mk' T))
          (fun x hx => by
            change qe (QuotientGroup.mk x) = 1
            rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one])
        obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective (e.symm (Additive.toMul b))
        obtain ⟨y, hy⟩ := hlam_factor_surj i
          (profHom lamProf (etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) d))
        obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_eq_of_mem_closure (Q := Multiplicative (ZMod p))
          (fun z => profHom (finExt ψ) (profHom lamProf
            (profHom (ProfiniteGrp.profiniteCompletion.map
              (GrpCat.ofHom (MonoidHom.mulSingle (fun i => FreeGroup (Fin (rank i))) i))) z)))
          ((profHom_continuous _).comp ((profHom_continuous _).comp (profHom_continuous _)))
          (denseRange (GrpCat.of (FreeGroup (Fin (rank i)))) y)
        refine ⟨Additive.ofMul ⟨lamI a, a, rfl⟩, ?_⟩
        have hy' := congrArg (profHom (finExt ψ)) hy
        have h1 := ha.trans hy'
        rw [hψ] at h1
        have h2 := (congrArg (fun w => profHom (finExt ψ) (profHom lamProf w))
          (map_etaFn (MonoidHom.mulSingle (fun i => FreeGroup (Fin (rank i))) i) a)).symm.trans h1
        rw [hψ] at h2
        have h3 : q (f (Additive.ofMul ⟨lamI a, a, rfl⟩)) =
            q (Additive.ofMul (e (QuotientGroup.mk d))) :=
          congrArg Multiplicative.toAdd h2
        rw [h3, hd, MulEquiv.apply_symm_apply, ofMul_toMul]
      intro v
      obtain ⟨w, hw⟩ := hf (Additive.ofMul v)
      obtain ⟨a, ha⟩ := (Additive.toMul w).2
      exact ⟨a, ha.trans hw⟩
  refine ⟨hN, hmain, ?_⟩
  obtain ⟨lam, hker, hlam⟩ := hmain
  obtain ⟨_, _, _, hiso⟩ := factorwise_freeGroup_kernel_iso rank χ lam hχ_factor_surj hlam
  rw [← hker]
  exact hiso

/-- **Step 4 (Theorem 3.3 Core from a discrete embedding `u : G →* D` with profinitely closed
image and factorwise-surjective completed quotient `lamProf : D̂ ↠ ℤ̂^m`):**
Given `G` finitely generated and residually finite, `D = ∀ i : Fin s, FreeGroup (Fin (rank i))`,
`χ : D →* (Fin m → Multiplicative ℤ)` surjective on every factor, a discrete homomorphism
`u : G →* D` whose profinite completion identifies `Ĝ` with `ker λ_prof ⊆ D̂` for a continuous
`λ_prof : D̂ ↠ ℤ̂^m` surjective on every completed factor, and profinite closedness of `u.range`
in `D`, prove `Nonempty (G ≃* χ.ker)`. (The full printed Theorem 3.3 discharging all hypotheses
from `HasSameFiniteQuotientSet`, `IsFP2Q`, `AffineLangWeilInput`, `[BHMS]`, and `[BW]` lives in
`Section3PrintedTheorems` and `PaperMainTheorems`.) -/
theorem thm_stallings_from_embedding_and_closedness
    {s m : ℕ} (rank : Fin s → ℕ)
    (χ : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* (Fin m → Multiplicative ℤ))
    (hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x => χ (Pi.mulSingle i x)))
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (u : G →* (∀ i : Fin s, FreeGroup (Fin (rank i))))
    (lamProf : completion (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) ⟶
      completion (GrpCat.of (Fin m → Multiplicative ℤ)))
    (hlam_factor_surj : ∀ i : Fin s,
      Function.Surjective (fun y : completion (GrpCat.of (FreeGroup (Fin (rank i)))) =>
        profHom lamProf
          (profHom (ProfiniteGrp.profiniteCompletion.map
            (GrpCat.ofHom (MonoidHom.mulSingle (fun i => FreeGroup (Fin (rank i))) i))) y)))
    (hu_inj_prof : Function.Injective
      (profHom (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))))
    (hu_closure :
      closure (etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) '' (u.range : Set _)) =
        ((profHom lamProf).ker : Set (completion (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))))))
    (hu_closed : ∀ x : (∀ i : Fin s, FreeGroup (Fin (rank i))), x ∉ u.range →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
        (q : (∀ i : Fin s, FreeGroup (Fin (rank i))) →* Q),
        ∀ y ∈ u.range, q y ≠ q x) :
    Nonempty (G ≃* χ.ker) := by
  have hT_eq : ∀ x : (∀ i : Fin s, FreeGroup (Fin (rank i))),
      x ∈ u.range ↔
        profHom lamProf (etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) x) = 1 := by
    intro x
    have hiff : profHom lamProf (etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) x) = 1 ↔
        etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) x ∈
          closure (etaFn (GrpCat.of (∀ i : Fin s, FreeGroup (Fin (rank i)))) ''
            (u.range : Set _)) := by
      rw [hu_closure]; exact Iff.rfl
    rw [hiff]
    refine ⟨fun hx => subset_closure ⟨x, hx, rfl⟩, fun hx => ?_⟩
    by_contra hnot
    obtain ⟨Q, hGQ, hFinQ, q, hq⟩ := hu_closed x hnot
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ :=
      exists_eq_of_mem_closure (Q := Q) _ (profHom_continuous (finExt q)) hx
    rw [finExt_etaFn, finExt_etaFn] at hyx
    exact hq y hy hyx
  obtain ⟨_, _, ⟨eT⟩⟩ := stallings_coabelian_map_and_iso rank χ hχ_factor_surj u.range lamProf
    hT_eq hu_closure hlam_factor_surj
  have hu_inj : Function.Injective u := by
    intro g₁ g₂ hg
    apply (etaFn_injective_iff_residuallyFinite (GrpCat.of G)).mpr
      ((isResiduallyFinite_iff_mathlib G).mp hG_RF)
    apply hu_inj_prof
    rw [map_etaFn, map_etaFn, hg]
  exact ⟨(MonoidHom.ofInjective hu_inj).trans eT⟩

end BridsonSeifertProfinite.Proofs
