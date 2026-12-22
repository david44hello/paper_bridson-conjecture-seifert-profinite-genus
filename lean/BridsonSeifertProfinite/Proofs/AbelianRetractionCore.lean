-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators DirectSum

/-! ### 1. Finitely Generated Abelian Groups as Finitely Generated `ℤ`-Modules -/

/-- Any finitely generated commutative group `G` makes `Additive G` a `Module.Finite ℤ`. -/
theorem module_finite_additive_of_fg {G : Type*} [CommGroup G] [hG : Group.FG G] :
    Module.Finite ℤ (Additive G) := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_iff.mp hG
  have hfin : Set.Finite (Additive.ofMul '' S) := hS.2.image _
  refine ⟨⟨hfin.toFinset, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx : Additive.toMul x ∈ Subgroup.closure S := by rw [hS.1]; trivial
  refine Subgroup.closure_induction
    (p := fun y _ => Additive.ofMul y ∈ Submodule.span ℤ (hfin.toFinset : Set (Additive G)))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact Submodule.subset_span (hfin.mem_toFinset.mpr ⟨y, hy, rfl⟩)
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    exact Submodule.add_mem _ ha hb
  · intro a _ ha
    exact Submodule.neg_mem _ ha

/-! ### 2. Dense Image into a Finitely Generated Abelian Group is Surjective -/

private lemma natAbs_prime_of_irreducible_int {z : ℤ} (hz : Irreducible z) :
    Nat.Prime z.natAbs :=
  Nat.prime_iff_prime_int.mpr ((Int.associated_natAbs z).prime_iff.mp hz.prime)

/-- If a finitely generated `ℤ`-module `M` has no nontrivial finite quotients (`M →+ ZMod p`
is trivial for every prime `p`), then `M` is trivial (`Subsingleton M`). -/
theorem subsingleton_of_no_prime_hom {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (hzero : ∀ (p : ℕ) [Fact p.Prime] (f : M →+ ZMod p), ∀ x : M, f x = 0) :
    Subsingleton M := by
  classical
  obtain ⟨n, ι, fI, p, hp, e, ⟨eM⟩⟩ := Module.equiv_free_prod_directSum ℤ M
  let _ : Fintype ι := fI
  have hn0 : n = 0 := by
    by_contra hn
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let f : M →+ ZMod 2 :=
      { toFun := fun x => (((eM x).1 ⟨0, hpos⟩ : ℤ) : ZMod 2)
        map_zero' := by simp
        map_add' := fun a b => by simp }
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let x0 : M := eM.symm (Finsupp.single ⟨0, hpos⟩ (1 : ℤ), 0)
    have h0 := hzero 2 f x0
    simp only [f, x0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply,
      Finsupp.single_eq_same, Int.cast_one] at h0
    exact one_ne_zero h0
  have htors : ∀ i : ι, Subsingleton (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) := by
    intro i
    by_cases he0 : e i = 0
    · rw [he0, pow_zero]
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with
      | H a =>
        induction b using Submodule.Quotient.induction_on with
        | H b =>
          rw [Submodule.Quotient.eq]
          exact Submodule.mem_span_singleton.mpr ⟨a - b, by simp⟩
    · let q : ℕ := (p i).natAbs
      have hq_prime : Nat.Prime q := natAbs_prime_of_irreducible_int (hp i)
      have : Fact q.Prime := ⟨hq_prime⟩
      have hq_dvd : (q : ℤ) ∣ p i ^ e i := by
        have h1 : (q : ℤ) ∣ p i := Int.natAbs_dvd.mpr (dvd_refl _)
        exact dvd_trans h1 (dvd_pow_self (p i) he0)
      have hker : ℤ ∙ (p i ^ e i : ℤ) ≤ ((Int.castAddHom (ZMod q)).toIntLinearMap).ker := by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change ((p i ^ e i : ℤ) : ZMod q) = 0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd
      let proj_i : (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q :=
        (Submodule.liftQ (ℤ ∙ (p i ^ e i : ℤ))
          ((Int.castAddHom (ZMod q)).toIntLinearMap) hker).toAddMonoidHom
      let comp_i : (⨁ j : ι, ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) →+ ZMod q :=
        proj_i.comp (DirectSum.component ℤ ι (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i).toAddMonoidHom
      let f : M →+ ZMod q :=
        { toFun := fun x => comp_i (eM x).2
          map_zero' := by simp
          map_add' := fun a b => by simp }
      let x0 : M := eM.symm (0, DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i
        (Submodule.Quotient.mk (1 : ℤ)))
      have h0 := hzero q f x0
      have h1 : f x0 = (1 : ZMod q) := by
        change proj_i (DirectSum.component ℤ ι (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i
          (eM (eM.symm (0, DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i
            (Submodule.Quotient.mk (1 : ℤ))))).2) = 1
        rw [LinearEquiv.apply_symm_apply]
        change proj_i ((DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i
          (Submodule.Quotient.mk (1 : ℤ))) i) = 1
        rw [DirectSum.of_eq_same]
        change (Submodule.liftQ (ℤ ∙ (p i ^ e i : ℤ))
          ((Int.castAddHom (ZMod q)).toIntLinearMap) hker) (Submodule.Quotient.mk (1 : ℤ)) = 1
        rw [Submodule.liftQ_apply]
        simp
      rw [h1] at h0
      exact (one_ne_zero h0).elim
  refine ⟨fun a b => eM.injective ?_⟩
  apply Prod.ext
  · ext ⟨k, hk⟩; omega
  · apply DirectSum.ext
    intro i
    exact (htors i).elim _ _

/-- Unconditional Section 3.1 abelian density-implies-surjectivity lemma (Section 3, Theorem 3.1):
a homomorphism `u : A →+ B` into a finitely generated abelian group `B` whose image surjects
onto every prime-order cyclic quotient `B →+ ZMod p` is surjective. -/
theorem surjective_of_fg_abelian_dense {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B] (u : A →+ B)
    (hdense : ∀ (p : ℕ) [Fact p.Prime] (q : B →+ ZMod p) (b : B), ∃ a : A, q (u a) = q b) :
    Function.Surjective u := by
  let Q := B ⧸ u.toIntLinearMap.range
  have : Module.Finite ℤ Q := Module.Finite.quotient ℤ u.toIntLinearMap.range
  have hsub : Subsingleton Q := by
    apply subsingleton_of_no_prime_hom
    intro p hp f x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    let q : B →+ ZMod p := f.comp u.toIntLinearMap.range.mkQ.toAddMonoidHom
    obtain ⟨a, ha⟩ := hdense p q b
    have hua : q (u a) = 0 := by
      change f (Submodule.Quotient.mk (u a)) = 0
      have hmem : u a ∈ u.toIntLinearMap.range := ⟨a, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    change q b = 0
    rw [← ha, hua]
  intro b
  have h0 : (Submodule.Quotient.mk b : Q) = 0 := Subsingleton.elim _ _
  have hmem : b ∈ u.toIntLinearMap.range := (Submodule.Quotient.mk_eq_zero _).mp h0
  exact hmem

/-! ### 3. Unconditional Profinite Recognition of Finitely Generated Free Abelian Groups -/

/-- Unconditional discharge of `CyclicKernelSystem.hiso_Z_of_fg_inj`, `BoundarySeifertSystem.hcase_torus`,
and `ClosedSeifertSystem.hs2xR_models` (abelian case):
any finitely generated commutative group `G` that has the same number of homomorphisms into
every prime-order cyclic group `Multiplicative (ZMod p)` as `ℤ^r` is isomorphic to
`Fin r → Multiplicative ℤ`! -/
theorem fg_commGroup_iso_zpow_of_prime_hom_card {G : Type*} [CommGroup G] [Group.FG G] (r : ℕ)
    (hcard : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (G →* Multiplicative (ZMod p)) = p ^ r) :
    Nonempty (G ≃* (Fin r → Multiplicative ℤ)) := by
  classical
  have : Module.Finite ℤ (Additive G) := module_finite_additive_of_fg
  obtain ⟨n, ι, fI, p, hp, e, ⟨eM⟩⟩ := Module.equiv_free_prod_directSum ℤ (Additive G)
  let _ : Fintype ι := fI
  have hhom_equiv : ∀ (q : ℕ) [Fact q.Prime],
      Nonempty ((G →* Multiplicative (ZMod q)) ≃
        ((Fin n → ZMod q) × (∀ i : ι, (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q))) := by
    intro q _
    let eq1 : (G →* Multiplicative (ZMod q)) ≃ (Additive G →+ ZMod q) :=
      { toFun := fun f =>
          { toFun := fun x => Multiplicative.toAdd (f (Additive.toMul x))
            map_zero' := by simp
            map_add' := fun a b => by simp }
        invFun := fun g =>
          { toFun := fun x => Multiplicative.ofAdd (g (Additive.ofMul x))
            map_one' := by simp
            map_mul' := fun a b => by simp }
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp }
    let eq2 : (Additive G →+ ZMod q) ≃
        (((Fin n →₀ ℤ) × ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q) :=
      { toFun := fun g => g.comp eM.symm.toAddMonoidHom
        invFun := fun h => h.comp eM.toAddMonoidHom
        left_inv := fun g => by ext x; simp
        right_inv := fun h => by ext x; simp }
    let eq3 : (((Fin n →₀ ℤ) × ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q) ≃
        ((Fin n → ZMod q) × (∀ i : ι, (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q)) :=
      { toFun := fun h =>
          (fun k => h (Finsupp.single k 1, 0),
           fun i => h.comp ((AddMonoidHom.inr _ _).comp
             (DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i)))
        invFun := fun ⟨v, w⟩ =>
          { toFun := fun ⟨x, y⟩ =>
              (∑ k : Fin n, (x k : ZMod q) * v k) +
                (DirectSum.toAddMonoid w) y
            map_zero' := by simp
            map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
              simp only [Finsupp.coe_add, Pi.add_apply, Int.cast_add, add_mul,
                Finset.sum_add_distrib, map_add]
              abel }
        left_inv := fun h => by
          apply AddMonoidHom.ext
          rintro ⟨x, y⟩
          have hxy : (x, y) = (x, (0 : ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ)))) + (0, y) := by simp
          have hpart1 : (∑ k : Fin n, (x k : ZMod q) * h (Finsupp.single k 1, 0)) = h (x, 0) := by
            have hx : x = ∑ k : Fin n, Finsupp.single k (x k) := by
              ext k; simp
            have h1 : h (x, 0) = ∑ k : Fin n, h (Finsupp.single k (x k), 0) := by
              conv_lhs => rw [hx]
              have : (∑ k : Fin n, Finsupp.single k (x k),
                    (0 : ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ)))) =
                  ∑ k : Fin n, (Finsupp.single k (x k), 0) := by
                apply Prod.ext
                · simp [Prod.fst_sum]
                · simp [Prod.snd_sum]
              rw [this, map_sum]
            have h2 : ∀ k : Fin n, h (Finsupp.single k (x k), 0) =
                (x k : ZMod q) * h (Finsupp.single k 1, 0) := by
              intro k
              have hs : (Finsupp.single k (x k),
                    (0 : ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ)))) =
                  (x k) • (Finsupp.single k 1, 0) := by
                apply Prod.ext
                · ext j; simp [Finsupp.single_apply]
                · simp
              rw [hs, map_zsmul, zsmul_eq_mul]
            rw [h1]
            exact Finset.sum_congr rfl fun k _ => (h2 k).symm
          have hpart2 :
              DirectSum.toAddMonoid
                (fun i => h.comp ((AddMonoidHom.inr _ _).comp
                  (DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i))) y =
              h (0, y) := by
            refine DirectSum.induction_on y
              (by rw [map_zero]; exact (map_zero h).symm)
              (fun i z => by simp)
              (fun a b ha hb => by
              have hadd : ((0 : Fin n →₀ ℤ), a + b) = (0, a) + (0, b) := by
                apply Prod.ext <;> simp
              rw [hadd, map_add, map_add, ha, hb])
          change (∑ k : Fin n, (x k : ZMod q) * h (Finsupp.single k 1, 0)) +
              DirectSum.toAddMonoid
                (fun i => h.comp ((AddMonoidHom.inr _ _).comp
                  (DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i))) y = h (x, y)
          rw [hpart1, hpart2, ← map_add, ← hxy]
        right_inv := fun ⟨v, w⟩ => by
          apply Prod.ext
          · funext k
            simp [Finsupp.single_apply]
          · funext i
            ext z
            simp }
    exact ⟨(eq1.trans eq2).trans eq3⟩
  let M_bound : ℕ := (Finset.univ.sup fun i : ι => (p i).natAbs) + 2
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes M_bound
  have : Fact q.Prime := ⟨hq_prime⟩
  have htors_zero_q : ∀ i : ι, Subsingleton ((ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q) := by
    intro i
    refine ⟨fun f₁ f₂ => ?_⟩
    have hkill : ∀ (f : (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q), f = 0 := by
      intro f
      ext x
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        have hpe : (p i ^ e i : ℤ) • f (Submodule.Quotient.mk (1 : ℤ)) = 0 := by
          rw [← map_zsmul]
          have hmem : (p i ^ e i : ℤ) • (1 : ℤ) ∈ (ℤ ∙ (p i ^ e i : ℤ)) :=
            Submodule.mem_span_singleton.mpr ⟨1, by simp⟩
          change f (Submodule.Quotient.mk ((p i ^ e i : ℤ) • (1 : ℤ))) = 0
          rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
        rw [zsmul_eq_mul] at hpe
        have hne0 : ((p i ^ e i : ℤ) : ZMod q) ≠ 0 := by
          intro h0
          have hdvd : (q : ℤ) ∣ p i ^ e i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
          have hq_dvd_p : (q : ℤ) ∣ p i :=
            (Nat.prime_iff_prime_int.mp hq_prime).dvd_of_dvd_pow hdvd
          have hq_le : q ≤ (p i).natAbs := by
            have h1 : q ∣ (p i).natAbs := Int.natCast_dvd.mp hq_dvd_p
            have hpos : 0 < (p i).natAbs := Int.natAbs_pos.mpr (hp i).ne_zero
            exact Nat.le_of_dvd hpos h1
          have hsup : (p i).natAbs ≤ Finset.univ.sup (fun j : ι => (p j).natAbs) :=
            Finset.le_sup (f := fun j : ι => (p j).natAbs) (Finset.mem_univ i)
          omega
        have hf1 : f (Submodule.Quotient.mk (1 : ℤ)) = 0 :=
          (mul_eq_zero.mp hpe).resolve_left hne0
        have hz : (Submodule.Quotient.mk z : ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) =
            z • Submodule.Quotient.mk (1 : ℤ) := by
          change Submodule.Quotient.mk z = Submodule.Quotient.mk (z • (1 : ℤ))
          simp
        rw [hz, map_zsmul, hf1, smul_zero]; rfl
    rw [hkill f₁, hkill f₂]
  have hn_eq_r : n = r := by
    obtain ⟨eq_q⟩ := hhom_equiv q
    have hcard_q := hcard q
    rw [Nat.card_congr eq_q, Nat.card_prod] at hcard_q
    have hcard_free : Nat.card (Fin n → ZMod q) = q ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcard_tors : Nat.card (∀ i : ι, (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q) = 1 := by
      have : Subsingleton (∀ i : ι, (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod q) :=
        @Pi.instSubsingleton _ _ htors_zero_q
      exact Nat.card_unique
    rw [hcard_free, hcard_tors, mul_one] at hcard_q
    exact Nat.pow_right_injective hq_prime.two_le hcard_q
  subst hn_eq_r
  have he_zero : ∀ i : ι, e i = 0 := by
    intro i
    by_contra hei
    let p0 : ℕ := (p i).natAbs
    have hp0_prime : Nat.Prime p0 := natAbs_prime_of_irreducible_int (hp i)
    have : Fact p0.Prime := ⟨hp0_prime⟩
    have hp0_dvd : (p0 : ℤ) ∣ p i ^ e i :=
      dvd_trans (Int.natAbs_dvd.mpr (dvd_refl _)) (dvd_pow_self (p i) hei)
    have hker0 : ℤ ∙ (p i ^ e i : ℤ) ≤ ((Int.castAddHom (ZMod p0)).toIntLinearMap).ker := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change ((p i ^ e i : ℤ) : ZMod p0) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p0).mpr hp0_dvd
    let proj_i : (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod p0 :=
      (Submodule.liftQ (ℤ ∙ (p i ^ e i : ℤ))
        ((Int.castAddHom (ZMod p0)).toIntLinearMap) hker0).toAddMonoidHom
    have hinj_emb : Function.Injective (fun pair : (Fin n → ZMod p0) × ZMod p0 =>
        (pair.1, fun j : ι => if h : j = i then h ▸ (pair.2.val • proj_i) else 0)) := by
      intro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ heq
      have hv : v₁ = v₂ := congrArg Prod.fst heq
      have hw := congrArg (fun x => (x.2 i) (Submodule.Quotient.mk (1 : ℤ))) heq
      have hproj1 : proj_i (Submodule.Quotient.mk (1 : ℤ)) = (1 : ZMod p0) := by
        change (Submodule.liftQ (ℤ ∙ (p i ^ e i : ℤ))
          ((Int.castAddHom (ZMod p0)).toIntLinearMap) hker0) (Submodule.Quotient.mk (1 : ℤ)) = 1
        rw [Submodule.liftQ_apply]
        simp
      simp only [↓reduceDIte, AddMonoidHom.smul_apply, hproj1, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val] at hw
      exact Prod.ext hv hw
    obtain ⟨eq_p0⟩ := hhom_equiv p0
    have hcard_p0 := hcard p0
    have : Finite ((Fin n → ZMod p0) × (∀ j : ι, (ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) →+ ZMod p0)) := by
      have : Finite (G →* Multiplicative (ZMod p0)) := by
        apply Nat.finite_of_card_ne_zero
        rw [hcard_p0]
        exact pow_ne_zero n hp0_prime.ne_zero
      exact Finite.of_equiv _ eq_p0
    have hle : Nat.card ((Fin n → ZMod p0) × ZMod p0) ≤
        Nat.card ((Fin n → ZMod p0) × (∀ j : ι, (ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) →+ ZMod p0)) :=
      Nat.card_le_card_of_injective _ hinj_emb
    rw [← Nat.card_congr eq_p0, hcard_p0, Nat.card_prod] at hle
    have hcard_L : Nat.card (Fin n → ZMod p0) * Nat.card (ZMod p0) = p0 ^ n * p0 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    rw [hcard_L] at hle
    have hpos : 0 < p0 ^ n := pow_pos hp0_prime.pos n
    have hp2 : 2 ≤ p0 := hp0_prime.two_le
    nlinarith
  have htors_sub : Subsingleton (⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) := by
    refine ⟨fun a b => DirectSum.ext fun i => ?_⟩
    have hei := he_zero i
    induction a i using Submodule.Quotient.induction_on with
    | H x =>
      induction b i using Submodule.Quotient.induction_on with
      | H y =>
        rw [Submodule.Quotient.eq]
        exact Submodule.mem_span_singleton.mpr ⟨x - y, by simp [hei]⟩
  let eqZ : Additive G ≃+ (Fin n → ℤ) :=
    { toFun := fun x k => (eM x).1 k
      invFun := fun v => eM.symm (Finsupp.equivFunOnFinite.symm v, 0)
      left_inv := fun x => by
        apply eM.injective
        apply Prod.ext
        · ext k; simp
        · exact Subsingleton.elim _ _
      right_inv := fun v => by funext k; simp
      map_add' := fun x y => by funext k; simp }
  refine ⟨{
    toFun := fun x k => Multiplicative.ofAdd (eqZ (Additive.ofMul x) k)
    invFun := fun v => Additive.toMul (eqZ.symm (fun k => Multiplicative.toAdd (v k)))
    left_inv := fun x => by simp
    right_inv := fun v => by funext k; simp
    map_mul' := fun x y => by funext k; simp }⟩

/-! ### 4. Unconditional Section 3.1 Integral Abelian Retraction (Paper Lines 494–501) -/

/-- **Unconditional Section 3.1 Integral Abelian Retraction Theorem:**
Let `u : A →+ B` be a surjective homomorphism of finitely generated abelian groups whose kernel
`K = u.ker` is torsion-free (`∀ x ∈ K, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0`).
If `K ↪ A` splits modulo every positive integer `N` (i.e. a retraction exists modulo `N` for
every `N ≥ 1`, as supplied by a completed retraction over `ℤ̂`), then `K ↪ A` splits
**integrally**: there exists `r : A →+ K` with `∀ x : K, r x.1 = x`! -/
theorem integral_abelian_retraction_of_mod_retraction
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B]
    (u : A →+ B) (hu_surj : Function.Surjective u)
    (hK_tf : ∀ (x : A), u x = 0 → ∀ (n : ℕ), 0 < n → n • x = 0 → x = 0)
    (hmod_split : ∀ (N : ℕ), 0 < N →
      ∃ rN : A →+ (u.ker ⧸ (AddSubgroup.map (nsmulAddMonoidHom N) (⊤ : AddSubgroup u.ker))),
        ∀ x : u.ker, rN x.1 = QuotientAddGroup.mk x) :
    ∃ r : A →+ u.ker, ∀ x : u.ker, r x.1 = x := by
  let uL : A →ₗ[ℤ] B := u.toIntLinearMap
  let TB : Submodule ℤ B := Submodule.torsion ℤ B
  have hTB_finite : Finite TB := by
    classical
    have : Module.Finite ℤ TB := inferInstance
    obtain ⟨ι, fI, p, hp, e, ⟨eT⟩⟩ := Module.equiv_directSum_of_isTorsion (R := ℤ) (M := TB)
      Submodule.torsion_isTorsion
    let _ : Fintype ι := fI
    have hfin_each : ∀ i : ι, Finite (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) := by
      intro i
      let m : ℕ := (p i ^ e i).natAbs
      have hm_pos : 0 < m := Int.natAbs_pos.mpr (pow_ne_zero _ (hp i).ne_zero)
      have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
      let surj : ZMod m → ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ)) := fun z => Submodule.Quotient.mk (z.val : ℤ)
      refine Finite.of_surjective surj ?_
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        let r_mod : ℕ := (z % (m : ℤ)).toNat
        have hr_nn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
        have hr_lt : r_mod < m := by
          have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hm_pos)
          omega
        refine ⟨(r_mod : ZMod m), ?_⟩
        dsimp only [surj]
        rw [ZMod.val_natCast_of_lt hr_lt, Submodule.Quotient.eq]
        have hr_eq : (r_mod : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hr_nn
        have hdvd_m : (m : ℤ) ∣ (r_mod : ℤ) - z := by
          rw [hr_eq]
          exact ⟨-(z / (m : ℤ)), by linarith [Int.mul_ediv_add_emod z (m : ℤ)]⟩
        have hdvd_pe : p i ^ e i ∣ (r_mod : ℤ) - z :=
          dvd_trans (Int.dvd_natAbs.mpr (dvd_refl _)) hdvd_m
        rcases hdvd_pe with ⟨k, hk⟩
        exact Submodule.mem_span_singleton.mpr ⟨k, by rw [smul_eq_mul]; linarith⟩
    have : Finite (⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) :=
      Finite.of_injective (fun (x : ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) (i : ι) => x i)
        (fun a b h => DirectSum.ext fun i => congrFun h i)
    exact Finite.of_equiv _ eT.symm.toEquiv
  let _ : Fintype TB := Fintype.ofFinite TB
  set N : ℕ := Fintype.card TB
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_kill_TB : ∀ b ∈ TB, N • b = 0 := by
    intro b hb
    have h1 : N • (⟨b, hb⟩ : TB) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_card (x := (⟨b, hb⟩ : TB)))
    exact congrArg Subtype.val h1
  let q_free : A →ₗ[ℤ] (B ⧸ TB) := TB.mkQ.comp uL
  have hq_surj : Function.Surjective q_free := TB.mkQ_surjective.comp hu_surj
  obtain ⟨d, ⟨eFree⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := B ⧸ TB)
  have : Module.Projective ℤ (B ⧸ TB) := Module.Projective.of_equiv eFree.symm
  obtain ⟨s_free, hs_free⟩ := Module.projective_lifting_property q_free LinearMap.id hq_surj
  have haT_in_TB : ∀ a : A, uL (a - s_free (q_free a)) ∈ TB := by
    intro a
    rw [← Submodule.Quotient.mk_eq_zero]
    change q_free (a - s_free (q_free a)) = 0
    rw [map_sub]
    have h1 : q_free (s_free (q_free a)) = q_free a :=
      congrArg (fun f : (B ⧸ TB) →ₗ[ℤ] (B ⧸ TB) => f (q_free a)) hs_free
    rw [h1, sub_self]
  obtain ⟨rN, hrN⟩ := hmod_split N hN_pos
  have hN_kill_mod : ∀ z : u.ker ⧸ (AddSubgroup.map (nsmulAddMonoidHom N) (⊤ : AddSubgroup u.ker)),
      N • z = 0 := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H k =>
      change QuotientAddGroup.mk (N • k) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨k, trivial, rfl⟩
  have hex_unique_k : ∀ a : A, uL a ∈ TB → ∃! k : u.ker, N • (a - k.1) = 0 := by
    intro a ha
    have hNa_ker : N • a ∈ u.ker := by
      change u (N • a) = 0
      rw [map_nsmul]
      exact hN_kill_TB (u a) ha
    let kNa : u.ker := ⟨N • a, hNa_ker⟩
    have hrN_zero : QuotientAddGroup.mk
        (s := AddSubgroup.map (nsmulAddMonoidHom N) (⊤ : AddSubgroup u.ker)) kNa = 0 := by
      rw [← hrN kNa]
      change rN (N • a) = 0
      rw [map_nsmul]
      exact hN_kill_mod (rN a)
    have hmem : kNa ∈ AddSubgroup.map (nsmulAddMonoidHom N) (⊤ : AddSubgroup u.ker) :=
      (QuotientAddGroup.eq_zero_iff kNa).mp hrN_zero
    obtain ⟨k, _, hk⟩ := hmem
    refine ⟨k, ?_, ?_⟩
    · dsimp only
      have hkval : N • k.1 = N • a := congrArg Subtype.val hk
      rw [nsmul_sub, hkval, sub_self]
    · intro k' hk'
      apply Subtype.ext
      have hdiff : N • (k'.1 - k.1) = 0 := by
        rw [nsmul_sub]
        have h1 : N • a = N • k'.1 := sub_eq_zero.mp (by rw [← nsmul_sub]; exact hk')
        have h2 : N • k.1 = N • a := congrArg Subtype.val hk
        rw [← h1, h2, sub_self]
      have hker : u (k'.1 - k.1) = 0 := by
        rw [map_sub, k'.2, k.2, sub_self]
      exact sub_eq_zero.mp (hK_tf _ hker N hN_pos hdiff)
  let rFun : A → u.ker := fun a => Classical.choose (hex_unique_k (a - s_free (q_free a)) (haT_in_TB a))
  have hrFun_spec : ∀ a : A, N • ((a - s_free (q_free a)) - (rFun a).1) = 0 :=
    fun a => (Classical.choose_spec (hex_unique_k (a - s_free (q_free a)) (haT_in_TB a))).1
  have hrFun_uniq : ∀ (a : A) (k : u.ker), N • ((a - s_free (q_free a)) - k.1) = 0 → k = rFun a :=
    fun a k hk => (Classical.choose_spec (hex_unique_k (a - s_free (q_free a)) (haT_in_TB a))).2 k hk
  let r : A →+ u.ker :=
    { toFun := rFun
      map_zero' := by
        symm
        apply hrFun_uniq 0 0
        simp
      map_add' := fun a₁ a₂ => by
        symm
        apply hrFun_uniq (a₁ + a₂) (rFun a₁ + rFun a₂)
        have h1 := hrFun_spec a₁
        have h2 := hrFun_spec a₂
        have hsum : (a₁ + a₂ - s_free (q_free (a₁ + a₂))) - (rFun a₁ + rFun a₂).1 =
            ((a₁ - s_free (q_free a₁)) - (rFun a₁).1) +
            ((a₂ - s_free (q_free a₂)) - (rFun a₂).1) := by
          simp only [map_add, AddSubgroup.coe_add]
          abel
        rw [hsum, nsmul_add, h1, h2, add_zero] }
  refine ⟨r, fun x => ?_⟩
  symm
  apply hrFun_uniq x.1 x
  have hqx : q_free x.1 = 0 := by
    change Submodule.Quotient.mk (u x.1) = 0
    rw [x.2]; rfl
  rw [hqx, map_zero, sub_zero, sub_self, nsmul_zero]

end BridsonSeifertProfinite.Proofs
