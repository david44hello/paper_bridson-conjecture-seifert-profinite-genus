-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.ProfiniteGrothendieckCore
public import BridsonSeifertProfinite.Proofs.AbelianRetractionCore
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators DirectSum
open CategoryTheory ProfiniteGrp.ProfiniteCompletion

/-! ### 1. Exactness of `Hom(-, ZMod N)` on Finite `N`-Torsion Abelian Groups -/

private lemma card_hom_zmod_of_dvd {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N) :
    Nat.card ((ℤ ⧸ (ℤ ∙ (d : ℤ))) →+ ZMod N) = d := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let q : ℕ := N / d
  have hqd : q * d = N := Nat.div_mul_cancel hdN
  have hker_emb : ∀ k : Fin d, (ℤ ∙ (d : ℤ)) ≤
      (LinearMap.toSpanSingleton ℤ (ZMod N) ((k.1 * q : ℕ) : ZMod N)).ker := fun k => by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change (d : ℤ) • ((k.1 * q : ℕ) : ZMod N) = 0
    rw [zsmul_eq_mul]
    have hmul : ((d : ℤ) : ZMod N) * ((k.1 * q : ℕ) : ZMod N) = ((k.1 * N : ℕ) : ZMod N) := by
      have hNcast : (N : ZMod N) = (q : ZMod N) * (d : ZMod N) := by
        rw [← Nat.cast_mul, hqd]
      push_cast
      rw [hNcast]; ring
    rw [hmul]
    simp [Nat.cast_mul]
  let emb : Fin d → ((ℤ ⧸ (ℤ ∙ (d : ℤ))) →+ ZMod N) := fun k =>
    (Submodule.liftQ (ℤ ∙ (d : ℤ))
      (LinearMap.toSpanSingleton ℤ (ZMod N) ((k.1 * q : ℕ) : ZMod N)) (hker_emb k)).toAddMonoidHom
  have hemb_bij : Function.Bijective emb := by
    constructor
    · intro k₁ k₂ hEq
      have h1 := congrArg (fun f : (ℤ ⧸ (ℤ ∙ (d : ℤ))) →+ ZMod N =>
        f (Submodule.Quotient.mk (1 : ℤ))) hEq
      have heval : ∀ k : Fin d, emb k (Submodule.Quotient.mk (1 : ℤ)) = ((k.1 * q : ℕ) : ZMod N) := by
        intro k
        change (Submodule.liftQ (ℤ ∙ (d : ℤ))
          (LinearMap.toSpanSingleton ℤ (ZMod N) ((k.1 * q : ℕ) : ZMod N)) (hker_emb k))
          (Submodule.Quotient.mk (1 : ℤ)) = _
        rw [Submodule.liftQ_apply]
        simp
      rw [heval k₁, heval k₂] at h1
      have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN hdN) hd
      have hlt1 : k₁.1 * q < N := by
        calc k₁.1 * q < d * q := Nat.mul_lt_mul_of_pos_right k₁.isLt hqpos
          _ = N := by rw [mul_comm, hqd]
      have hlt2 : k₂.1 * q < N := by
        calc k₂.1 * q < d * q := Nat.mul_lt_mul_of_pos_right k₂.isLt hqpos
          _ = N := by rw [mul_comm, hqd]
      have hval1 : (((k₁.1 * q : ℕ) : ZMod N)).val = k₁.1 * q := ZMod.val_natCast_of_lt hlt1
      have hval2 : (((k₂.1 * q : ℕ) : ZMod N)).val = k₂.1 * q := ZMod.val_natCast_of_lt hlt2
      have hmul_eq : k₁.1 * q = k₂.1 * q := by rw [← hval1, ← hval2, h1]
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hqpos hmul_eq)
    · intro f
      set y : ZMod N := f (Submodule.Quotient.mk (1 : ℤ))
      have hdy : d • y = 0 := by
        change d • f (Submodule.Quotient.mk (1 : ℤ)) = 0
        rw [← map_nsmul]
        have hmem : (d : ℤ) • (1 : ℤ) ∈ (ℤ ∙ (d : ℤ)) :=
          Submodule.mem_span_singleton.mpr ⟨1, by simp⟩
        have hq0 : (d • Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ (ℤ ∙ (d : ℤ))) = 0 := by
          change Submodule.Quotient.mk ((d : ℕ) • (1 : ℤ)) = 0
          rw [natCast_zsmul] at hmem
          exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [hq0, map_zero]
      have hNdvd : N ∣ d * y.val := by
        have h0 : ((d * y.val : ℕ) : ZMod N) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
          exact hdy
        exact (ZMod.natCast_eq_zero_iff (d * y.val) N).mp h0
      have hqdvd : q ∣ y.val := by
        rcases hNdvd with ⟨t, ht⟩
        have hmul : d * y.val = d * (q * t) := by
          calc d * y.val = N * t := ht
            _ = (q * d) * t := by rw [hqd]
            _ = d * (q * t) := by ring
        exact ⟨t, Nat.eq_of_mul_eq_mul_left hd hmul⟩
      rcases hqdvd with ⟨k, hk⟩
      have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN hdN) hd
      have hklt : k < d := by
        have hylt : y.val < N := ZMod.val_lt y
        have : q * k < q * d := by rw [← hk, hqd]; exact hylt
        exact (Nat.mul_lt_mul_left hqpos).mp this
      refine ⟨⟨k, hklt⟩, ?_⟩
      ext x
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        have hz : (Submodule.Quotient.mk z : ℤ ⧸ (ℤ ∙ (d : ℤ))) =
            z • Submodule.Quotient.mk (1 : ℤ) := by
          change Submodule.Quotient.mk z = Submodule.Quotient.mk (z • (1 : ℤ)); simp
        rw [hz, map_zsmul, map_zsmul]
        congr 1
        change (Submodule.liftQ (ℤ ∙ (d : ℤ))
          (LinearMap.toSpanSingleton ℤ (ZMod N) ((k * q : ℕ) : ZMod N)) (hker_emb ⟨k, hklt⟩))
          (Submodule.Quotient.mk (1 : ℤ)) = y
        rw [Submodule.liftQ_apply]
        simp only [LinearMap.toSpanSingleton_apply, one_zsmul]
        have : k * q = y.val := by rw [mul_comm, ← hk]
        rw [this, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective emb hemb_bij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every finite `N`-torsion abelian group `E` (`N > 0`, `∀ x : E, N • x = 0`),
`Nat.card (E →+ ZMod N) = Nat.card E`. -/
theorem card_hom_zmod_eq_card {E : Type*} [AddCommGroup E] [Finite E]
    (N : ℕ) (hN : 0 < N) (hEN : ∀ x : E, N • x = 0) :
    Nat.card (E →+ ZMod N) = Nat.card E := by
  classical
  have : Module.Finite ℤ E := Module.Finite.of_finite
  have hTors : Module.IsTorsion ℤ E := fun x =>
    ⟨⟨(N : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hN))⟩,
      by change (N : ℤ) • x = 0; rw [natCast_zsmul]; exact hEN x⟩
  obtain ⟨ι, fI, p, hp, e, ⟨eE⟩⟩ := Module.equiv_directSum_of_isTorsion (R := ℤ) (M := E) hTors
  let _ : Fintype ι := fI
  have hEqHom : (E →+ ZMod N) ≃ (∀ i : ι, (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod N) :=
    { toFun := fun f i => (f.comp eE.symm.toAddMonoidHom).comp
        (DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i)
      invFun := fun w => (DirectSum.toAddMonoid w).comp eE.toAddMonoidHom
      left_inv := fun f => by
        ext x
        have h1 : ∀ y : ⨁ j : ι, ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ)),
            DirectSum.toAddMonoid
              (fun i => (f.comp eE.symm.toAddMonoidHom).comp
                (DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i)) y = f (eE.symm y) := by
          intro y
          refine DirectSum.induction_on y (by simp) (fun i z => by simp)
            (fun a b ha hb => by simp [ha, hb])
        change DirectSum.toAddMonoid _ (eE x) = f x
        rw [h1, LinearEquiv.symm_apply_apply]
      right_inv := fun w => by funext i; ext z; simp }
  have hEqE : E ≃ (∀ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) :=
    eE.toEquiv.trans
      { toFun := fun y i => y i
        invFun := fun v => ∑ i : ι, DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i (v i)
        left_inv := fun y => by apply DirectSum.ext; intro i; simp [DirectSum.of_apply]
        right_inv := fun v => by funext i; simp [DirectSum.of_apply] }
  have hfactor : ∀ i : ι,
      Nat.card ((ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod N) =
        Nat.card (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) := by
    intro i
    let d : ℕ := (p i ^ e i).natAbs
    have hd_pos : 0 < d := Int.natAbs_pos.mpr (pow_ne_zero _ (hp i).ne_zero)
    have hspan_eq : (ℤ ∙ (p i ^ e i : ℤ)) = (ℤ ∙ (d : ℤ)) := by
      rcases Int.associated_natAbs (p i ^ e i : ℤ) with ⟨u, hu⟩
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.mem_span_singleton.mpr ⟨(u⁻¹ : ℤˣ), by
          rw [smul_eq_mul, ← hu, mul_comm (p i ^ e i : ℤ), ← mul_assoc, Units.inv_mul, one_mul]⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.mem_span_singleton.mpr ⟨(u : ℤˣ), by rw [smul_eq_mul, mul_comm, hu]⟩
    let eqQ : (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) ≃+ (ℤ ⧸ (ℤ ∙ (d : ℤ))) :=
      (Submodule.quotEquivOfEq _ _ hspan_eq).toAddEquiv
    have hd_dvd_N : d ∣ N := by
      let x0 : E := eE.symm (DirectSum.of (fun j => ℤ ⧸ (ℤ ∙ (p j ^ e j : ℤ))) i
        (Submodule.Quotient.mk (1 : ℤ)))
      have h0 := congrArg (fun x : E => (eE x) i) (hEN x0)
      simp only [x0, map_nsmul, LinearEquiv.apply_symm_apply, map_zero, DirectSum.zero_apply] at h0
      rw [DirectSum.smul_apply, DirectSum.of_eq_same] at h0
      have hmem : (N : ℤ) ∈ (ℤ ∙ (d : ℤ)) := by
        rw [← hspan_eq]
        have : (Submodule.Quotient.mk (N : ℤ) : ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) = 0 := by simpa using h0
        exact (Submodule.Quotient.mk_eq_zero _).mp this
      rcases Submodule.mem_span_singleton.mp hmem with ⟨k, hk⟩
      rw [smul_eq_mul] at hk
      exact Int.natCast_dvd_natCast.mp ⟨k, by linarith⟩
    have hcard_L : Nat.card ((ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod N) = d := by
      let eqH : ((ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) →+ ZMod N) ≃ ((ℤ ⧸ (ℤ ∙ (d : ℤ))) →+ ZMod N) :=
        { toFun := fun f => f.comp eqQ.symm.toAddMonoidHom
          invFun := fun g => g.comp eqQ.toAddMonoidHom
          left_inv := fun f => by ext x; simp
          right_inv := fun g => by ext x; simp }
      rw [Nat.card_congr eqH]
      exact card_hom_zmod_of_dvd hd_pos hN hd_dvd_N
    have hcard_R : Nat.card (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) = d := by
      have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
      let castLin : ℤ →ₗ[ℤ] ZMod d := (Int.castAddHom (ZMod d)).toIntLinearMap
      have hker_d : (ℤ ∙ (d : ℤ)) ≤ castLin.ker := by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change ((d : ℤ) : ZMod d) = 0; simp
      let eqZ : ZMod d ≃ (ℤ ⧸ (ℤ ∙ (d : ℤ))) :=
        { toFun := fun z => Submodule.Quotient.mk (z.val : ℤ)
          invFun := (Submodule.liftQ (ℤ ∙ (d : ℤ)) castLin hker_d).toAddMonoidHom
          left_inv := fun z => by
            change (Submodule.liftQ (ℤ ∙ (d : ℤ)) castLin hker_d)
              (Submodule.Quotient.mk (z.val : ℤ)) = z
            rw [Submodule.liftQ_apply]; simp [castLin]
          right_inv := fun q => by
            induction q using Submodule.Quotient.induction_on with
            | H z =>
              change Submodule.Quotient.mk ((((z : ZMod d).val : ℕ) : ℤ)) =
                Submodule.Quotient.mk z
              rw [Submodule.Quotient.eq]
              have hdvd : (d : ℤ) ∣ (((z : ZMod d).val : ℕ) : ℤ) - z :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by simp)
              rcases hdvd with ⟨k, hk⟩
              exact Submodule.mem_span_singleton.mpr ⟨k, by rw [smul_eq_mul]; linarith⟩ }
      rw [Nat.card_congr eqQ.toEquiv, ← Nat.card_congr eqZ, Nat.card_eq_fintype_card, ZMod.card]
    exact hcard_L.trans hcard_R.symm
  rw [Nat.card_congr hEqHom, Nat.card_congr hEqE, Nat.card_pi, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => hfactor i

/-- Exactness of `Hom(-, ZMod N)` on finite `N`-torsion abelian groups:
restriction from `E` to any subgroup `S ≤ E` is surjective. -/
theorem surjective_res_zmod_of_nsmul_eq_zero {E : Type*} [AddCommGroup E] [Finite E]
    (N : ℕ) (hN : 0 < N) (hEN : ∀ x : E, N • x = 0) (S : AddSubgroup E) :
    Function.Surjective (fun f : E →+ ZMod N => f.comp S.subtype) := by
  classical
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let res : (E →+ ZMod N) →+ (S →+ ZMod N) :=
    { toFun := fun f => f.comp S.subtype
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hfinE : Finite (E →+ ZMod N) :=
    Finite.of_injective (fun f : E →+ ZMod N => (f : E → ZMod N))
      (fun _ _ h => AddMonoidHom.ext fun x => congrFun h x)
  have hfinS : Finite (S →+ ZMod N) :=
    Finite.of_injective (fun f : S →+ ZMod N => (f : S → ZMod N))
      (fun _ _ h => AddMonoidHom.ext fun x => congrFun h x)
  have hker_eq : Nonempty (res.ker ≃ ((E ⧸ S) →+ ZMod N)) := by
    refine ⟨{
      toFun := fun f => QuotientAddGroup.lift S f.1 (fun x hx =>
        congrArg (fun m : S →+ ZMod N => m ⟨x, hx⟩) (AddMonoidHom.mem_ker.mp f.2))
      invFun := fun g => ⟨g.comp (QuotientAddGroup.mk' S), by
        apply AddMonoidHom.ext; intro x
        change g (QuotientAddGroup.mk x.1) = 0
        rw [(QuotientAddGroup.eq_zero_iff x.1).mpr x.2, map_zero]⟩
      left_inv := fun f => by apply Subtype.ext; apply AddMonoidHom.ext; intro x; rfl
      right_inv := fun g => by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with | H x => rfl }⟩
  have hSN : ∀ x : S, N • x = 0 := fun x => Subtype.ext (hEN x.1)
  have hQN : ∀ q : E ⧸ S, N • q = 0 := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H x => change (QuotientAddGroup.mk (N • x) : E ⧸ S) = 0; rw [hEN x]; rfl
  have hcardE : Nat.card (E →+ ZMod N) = Nat.card E := card_hom_zmod_eq_card N hN hEN
  have hcardS : Nat.card (S →+ ZMod N) = Nat.card S := card_hom_zmod_eq_card N hN hSN
  have hcardQ : Nat.card ((E ⧸ S) →+ ZMod N) = Nat.card (E ⧸ S) := card_hom_zmod_eq_card N hN hQN
  rcases hker_eq with ⟨eKer⟩
  have hcardKer : Nat.card res.ker = Nat.card (E ⧸ S) := (Nat.card_congr eKer).trans hcardQ
  rcases (⟨(QuotientAddGroup.quotientKerEquivRange res).toEquiv⟩ :
    Nonempty (((E →+ ZMod N) ⧸ res.ker) ≃ res.range)) with ⟨eQR⟩
  have hmul1 : Nat.card res.range * Nat.card res.ker = Nat.card (E →+ ZMod N) := by
    rw [← Nat.card_congr eQR, mul_comm, ← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]
  have hmul2 : Nat.card S * Nat.card (E ⧸ S) = Nat.card E := by
    rw [← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]
  rw [hcardKer, hcardE, ← hmul2] at hmul1
  have hrange_card : Nat.card res.range = Nat.card (S →+ ZMod N) := by
    rw [hcardS]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul1
  have htop : res.range = ⊤ := by
    let _ : Fintype (S →+ ZMod N) := Fintype.ofFinite _
    let _ : Fintype res.range := Fintype.ofFinite _
    have hfin_eq : Fintype.card res.range = Fintype.card (S →+ ZMod N) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hrange_card]
    have hset : (res.range : Set (S →+ ZMod N)).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Set.toFinset_card]; exact hfin_eq)
    rw [eq_top_iff]
    intro f _
    have : f ∈ (res.range : Set (S →+ ZMod N)).toFinset := by rw [hset]; exact Finset.mem_univ f
    exact Set.mem_toFinset.mp this
  intro g
  have : g ∈ res.range := by rw [htop]; trivial
  exact this

/-! ### 2. Four-Line Artin–Rees Lemma & Finite Product `Group.FG` -/

/-- For a homomorphism `uA : A →+ B` into a finitely generated abelian group `B`, there exists
`T > 0` (`|Tors(B)|`) such that `uA.ker ∩ (m * T) • A ≤ m • uA.ker` for every `m > 0`. -/
theorem artin_rees_fg_abelian {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B] (uA : A →+ B) :
    ∃ T : ℕ, 0 < T ∧ ∀ (m : ℕ), 0 < m → ∀ (a : A),
      uA ((m * T) • a) = 0 → ∃ k : uA.ker, (m * T) • a = m • k.1 := by
  classical
  let TB : Submodule ℤ B := Submodule.torsion ℤ B
  have hTB_fin : Finite TB := by
    have : Module.Finite ℤ TB := inferInstance
    obtain ⟨ι, fI, p, hp, e, ⟨eT⟩⟩ := Module.equiv_directSum_of_isTorsion (R := ℤ) (M := TB)
      Submodule.torsion_isTorsion
    let _ : Fintype ι := fI
    have hfin_each : ∀ i : ι, Finite (ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) := by
      intro i
      let m : ℕ := (p i ^ e i).natAbs
      have hm_pos : 0 < m := Int.natAbs_pos.mpr (pow_ne_zero _ (hp i).ne_zero)
      have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
      refine Finite.of_surjective (fun z : ZMod m =>
        (Submodule.Quotient.mk (z.val : ℤ) : ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ)))) ?_
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        let r : ℕ := (z % (m : ℤ)).toNat
        have hr_nn : 0 ≤ z % (m : ℤ) :=
          Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
        have hr_lt : r < m := by
          have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hm_pos); omega
        refine ⟨(r : ZMod m), ?_⟩
        dsimp only
        rw [ZMod.val_natCast_of_lt hr_lt, Submodule.Quotient.eq]
        have hr_eq : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hr_nn
        have hdvd_m : (m : ℤ) ∣ (r : ℤ) - z := by
          rw [hr_eq]
          exact ⟨-(z / (m : ℤ)), by linarith [Int.mul_ediv_add_emod z (m : ℤ)]⟩
        rcases dvd_trans (Int.dvd_natAbs.mpr (dvd_refl _)) hdvd_m with ⟨k, hk⟩
        exact Submodule.mem_span_singleton.mpr ⟨k, by rw [smul_eq_mul]; linarith⟩
    have : Finite (⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) :=
      Finite.of_injective (fun (x : ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i : ℤ))) (i : ι) => x i)
        (fun a b h => DirectSum.ext fun i => congrFun h i)
    exact Finite.of_equiv _ eT.symm.toEquiv
  let _ : Fintype TB := Fintype.ofFinite TB
  let T : ℕ := Fintype.card TB
  have hT_pos : 0 < T := Fintype.card_pos
  refine ⟨T, hT_pos, fun m hm a ha => ?_⟩
  have hmT_ne : ((m * T : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hm hT_pos))
  have huB : uA a ∈ TB := by
    refine ⟨⟨((m * T : ℕ) : ℤ), mem_nonZeroDivisors_of_ne_zero hmT_ne⟩, ?_⟩
    change ((m * T : ℕ) : ℤ) • uA a = 0
    rw [natCast_zsmul, ← map_nsmul]
    exact ha
  have hTu : T • uA a = 0 := by
    have h1 : T • (⟨uA a, huB⟩ : TB) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (⟨uA a, huB⟩ : TB)))
    exact congrArg Subtype.val h1
  have hTa_ker : T • a ∈ uA.ker := by
    change uA (T • a) = 0
    rw [map_nsmul, hTu]
  refine ⟨⟨T • a, hTa_ker⟩, ?_⟩
  change (m * T) • a = m • (T • a)
  rw [mul_nsmul']

theorem group_fg_pi_of_fg {s : ℕ} {Γ : Fin s → Type} [∀ j, Group (Γ j)] [∀ j, Group.FG (Γ j)] :
    Group.FG (∀ j : Fin s, Γ j) := by
  classical
  have hgen : ∀ j : Fin s, ∃ S : Finset (Γ j), Subgroup.closure (S : Set (Γ j)) = ⊤ := fun j => by
    obtain ⟨S, hS_eq, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG (Γ j))
    exact ⟨hS_fin.toFinset, by simpa using hS_eq⟩
  let Sj : ∀ j : Fin s, Finset (Γ j) := fun j => Classical.choose (hgen j)
  have hSj : ∀ j : Fin s, Subgroup.closure (Sj j : Set (Γ j)) = ⊤ :=
    fun j => Classical.choose_spec (hgen j)
  let S : Finset (∀ j : Fin s, Γ j) :=
    Finset.univ.biUnion fun j : Fin s => (Sj j).image (Pi.mulSingle (M := Γ) j)
  refine Group.fg_iff.mpr ⟨(S : Set _), ?_, S.finite_toSet⟩
  rw [eq_top_iff]
  intro d _
  have hsingle : ∀ (j : Fin s) (x : Γ j),
      Pi.mulSingle (M := Γ) j x ∈ Subgroup.closure (S : Set (∀ i : Fin s, Γ i)) := by
    intro j x
    have hx : x ∈ Subgroup.closure (Sj j : Set (Γ j)) := by rw [hSj j]; trivial
    let emb : Γ j →* (∀ i : Fin s, Γ i) :=
      { toFun := Pi.mulSingle (M := Γ) j
        map_one' := Pi.mulSingle_one j
        map_mul' := fun a b => by
          funext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.mulSingle_eq_of_ne hij] }
    have hmem : emb x ∈ (Subgroup.closure (Sj j : Set (Γ j))).map emb := ⟨x, hx, rfl⟩
    rw [MonoidHom.map_closure] at hmem
    refine Subgroup.closure_mono ?_ hmem
    rintro _ ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩)
  have hprod_eq : (List.ofFn fun j : Fin s => Pi.mulSingle (M := Γ) j (d j)).prod = d := by
    funext i
    have heval : ∀ (n : ℕ) (f : Fin n → ∀ j : Fin s, Γ j),
        (List.ofFn f).prod i = (List.ofFn fun k : Fin n => f k i).prod := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih => intro f; rw [List.ofFn_succ, List.prod_cons, Pi.mul_apply, ih,
          List.ofFn_succ, List.prod_cons]
    rw [heval s, List.ofFn_eq_map]
    have hL : ∀ (L : List (Fin s)), L.Nodup → i ∈ L →
        (L.map fun j => (Pi.mulSingle (M := Γ) j (d j)) i).prod = d i := by
      intro L hnd hi
      induction L with
      | nil => cases hi
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hi with rfl | hit
        · have hrest : (t.map fun j => (Pi.mulSingle (M := Γ) j (d j)) i).prod = 1 := by
            apply List.prod_eq_one
            intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨j, hjt, rfl⟩
            have hne : i ≠ j := fun h => hnd.1 (h ▸ hjt)
            exact Pi.mulSingle_eq_of_ne hne (d j)
          rw [Pi.mulSingle_eq_same, hrest, mul_one]
        · have hne : i ≠ a := fun h => hnd.1 (h ▸ hit)
          rw [Pi.mulSingle_eq_of_ne hne, one_mul, ih hnd.2 hit]
    exact hL (List.finRange s) (List.nodup_finRange s) (List.mem_finRange i)
  rw [← hprod_eq]
  apply Subgroup.list_prod_mem
  intro y hy
  rw [List.mem_ofFn] at hy
  rcases hy with ⟨j, rfl⟩
  exact hsingle j (d j)

/-! ### 3. Modular Extraction of Natural Finite-Quotient & Abelian-Quotient Equivalences -/

section AbelianRetractionSetup

variable {G X : Type} [Group G] [Group X] {b : ℕ}

private noncomputable def profiniteProdHomEquiv
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (Q : Type) [Group Q] [Finite Q] :
    ((X × (Fin b → Multiplicative ℤ)) →* Q) ≃ (G →* Q) :=
  let D := X × (Fin b → Multiplicative ℤ)
  let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
  let eD := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of D) PQ
  let eG := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of G) PQ
  { toFun := fun η => (eG (Φ.hom ≫ eD.symm (GrpCat.ofHom η))).hom
    invFun := fun ξ => (eD (Φ.inv ≫ eG.symm (GrpCat.ofHom ξ))).hom
    left_inv := fun η => by
      have h1 := eG.symm_apply_apply (Φ.hom ≫ eD.symm (GrpCat.ofHom η))
      change (eD (Φ.inv ≫ eG.symm (eG (Φ.hom ≫ eD.symm (GrpCat.ofHom η))))).hom = η
      rw [h1, ← Category.assoc, Φ.inv_hom_id, Category.id_comp, eD.apply_symm_apply]; rfl
    right_inv := fun ξ => by
      have h1 := eD.symm_apply_apply (Φ.inv ≫ eG.symm (GrpCat.ofHom ξ))
      change (eG (Φ.hom ≫ eD.symm (eD (Φ.inv ≫ eG.symm (GrpCat.ofHom ξ))))).hom = ξ
      rw [h1, ← Category.assoc, Φ.hom_inv_id, Category.id_comp, eG.apply_symm_apply]; rfl }

private lemma profiniteProdHomEquiv_nat
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    {Q₁ Q₂ : Type} [Group Q₁] [Finite Q₁] [Group Q₂] [Finite Q₂]
    (θ : Q₁ →* Q₂) (η : (X × (Fin b → Multiplicative ℤ)) →* Q₁) :
    profiniteProdHomEquiv Φ Q₂ (θ.comp η) = θ.comp (profiniteProdHomEquiv Φ Q₁ η) := by
  let D := X × (Fin b → Multiplicative ℤ)
  let PQ₁ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q₁)
  let PQ₂ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q₂)
  let θP : PQ₁ ⟶ PQ₂ := ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom θ)
  let eD₁ := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of D) PQ₁
  let eD₂ := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of D) PQ₂
  let eG₁ := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of G) PQ₁
  let eG₂ := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of G) PQ₂
  have hD_nat : eD₂.symm (GrpCat.ofHom (θ.comp η)) = eD₁.symm (GrpCat.ofHom η) ≫ θP := by
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    apply GrpCat.hom_ext; ext d
    change (eD₂ (eD₂.symm (GrpCat.ofHom (θ.comp η)))).hom d =
      θ ((eD₁ (eD₁.symm (GrpCat.ofHom η))).hom d)
    rw [eD₂.apply_symm_apply, eD₁.apply_symm_apply]; rfl
  have hG_nat : ∀ f : completion (GrpCat.of G) ⟶ PQ₁,
      (eG₂ (f ≫ θP)).hom = θ.comp (eG₁ f).hom := fun _ => by ext g; rfl
  change (eG₂ (Φ.hom ≫ eD₂.symm (GrpCat.ofHom (θ.comp η)))).hom =
    θ.comp (eG₁ (Φ.hom ≫ eD₁.symm (GrpCat.ofHom η))).hom
  rw [hD_nat, ← Category.assoc, hG_nat]

private lemma profiniteProdHomEquiv_fst
    (u : G →* X)
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (hΦ_fst : Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
      (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))
    (Q : Type) [Group Q] [Finite Q] (ψ : X →* Q) :
    profiniteProdHomEquiv Φ Q (ψ.comp (MonoidHom.fst X (Fin b → Multiplicative ℤ))) = ψ.comp u := by
  let D := X × (Fin b → Multiplicative ℤ)
  let PQ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
  let eD := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of D) PQ
  let eX := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of X) PQ
  let eG := ProfiniteGrp.ProfiniteCompletion.homEquiv (GrpCat.of G) PQ
  have hliftD : eD.symm (GrpCat.ofHom (ψ.comp (MonoidHom.fst X (Fin b → Multiplicative ℤ)))) =
      ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) ≫
        eX.symm (GrpCat.ofHom ψ) := by
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    apply GrpCat.hom_ext; ext d
    have h1 : (ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))))
        (etaFn (GrpCat.of D) d) = etaFn (GrpCat.of X) d.1 :=
      ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of D)
          (P := completion (GrpCat.of X))
          (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ)) ≫ eta (GrpCat.of X))) d
    have h2 : (eX.symm (GrpCat.ofHom ψ)) (etaFn (GrpCat.of X) d.1) = ψ d.1 :=
      ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of X) (P := PQ)
          (GrpCat.ofHom ψ)) d.1
    change (eD (eD.symm (GrpCat.ofHom (ψ.comp (MonoidHom.fst X _))))).hom d =
      (eX.symm (GrpCat.ofHom ψ))
        ((ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (MonoidHom.fst X _)))
          (etaFn (GrpCat.of D) d))
    rw [eD.apply_symm_apply, h1, h2]; rfl
  have hliftG : ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u) ≫
      eX.symm (GrpCat.ofHom ψ) = eG.symm (GrpCat.ofHom (ψ.comp u)) := by
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    apply GrpCat.hom_ext; ext g
    have h1 : (ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) (etaFn (GrpCat.of G) g) =
        etaFn (GrpCat.of X) (u g) :=
      ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of G)
          (P := completion (GrpCat.of X))
          (GrpCat.ofHom u ≫ eta (GrpCat.of X))) g
    have h2 : (eX.symm (GrpCat.ofHom ψ)) (etaFn (GrpCat.of X) (u g)) = ψ (u g) :=
      ConcreteCategory.congr_hom
        (ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of X) (P := PQ)
          (GrpCat.ofHom ψ)) (u g)
    change (eX.symm (GrpCat.ofHom ψ))
        ((ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) (etaFn (GrpCat.of G) g)) =
      (eG (eG.symm (GrpCat.ofHom (ψ.comp u)))).hom g
    rw [eG.apply_symm_apply, h1, h2]; rfl
  have htotal : Φ.hom ≫ eD.symm (GrpCat.ofHom (ψ.comp (MonoidHom.fst X (Fin b → Multiplicative ℤ)))) =
      eG.symm (GrpCat.ofHom (ψ.comp u)) := by
    rw [hliftD]
    have h1 : Φ.hom ≫ (ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) ≫
        eX.symm (GrpCat.ofHom ψ)) =
        (Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ)))) ≫
        eX.symm (GrpCat.ofHom ψ) := (Category.assoc _ _ _).symm
    exact h1.trans ((congrArg (fun m => m ≫ eX.symm (GrpCat.ofHom ψ)) hΦ_fst).trans hliftG)
  change (eG (Φ.hom ≫ eD.symm (GrpCat.ofHom (ψ.comp (MonoidHom.fst X _))))).hom = ψ.comp u
  rw [htotal, eG.apply_symm_apply]; rfl

private lemma profiniteProdHomEquiv_mul
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (M : Type) [AddCommGroup M] [Finite M]
    (η₁ η₂ : (X × (Fin b → Multiplicative ℤ)) →* Multiplicative M) :
    let : Finite (Multiplicative M) := Finite.of_equiv M Multiplicative.ofAdd
    profiniteProdHomEquiv Φ (Multiplicative M) (η₁ * η₂) =
      profiniteProdHomEquiv Φ (Multiplicative M) η₁ *
        profiniteProdHomEquiv Φ (Multiplicative M) η₂ := by
  let : Finite (Multiplicative M) := Finite.of_equiv M Multiplicative.ofAdd
  have : Finite (Multiplicative M × Multiplicative M) := inferInstance
  let mulM : (Multiplicative M × Multiplicative M) →* Multiplicative M :=
    { toFun := fun p => p.1 * p.2
      map_one' := mul_one _
      map_mul' := fun p q => by simp only [Prod.fst_mul, Prod.snd_mul]; ac_rfl }
  have hprod_eq : η₁ * η₂ = mulM.comp (η₁.prod η₂) := by ext d; rfl
  have hfst_eq : (MonoidHom.fst (Multiplicative M) (Multiplicative M)).comp
      (profiniteProdHomEquiv Φ (Multiplicative M × Multiplicative M) (η₁.prod η₂)) =
      profiniteProdHomEquiv Φ (Multiplicative M) η₁ := by
    rw [← profiniteProdHomEquiv_nat Φ (MonoidHom.fst _ _) (η₁.prod η₂)]; rfl
  have hsnd_eq : (MonoidHom.snd (Multiplicative M) (Multiplicative M)).comp
      (profiniteProdHomEquiv Φ (Multiplicative M × Multiplicative M) (η₁.prod η₂)) =
      profiniteProdHomEquiv Φ (Multiplicative M) η₂ := by
    rw [← profiniteProdHomEquiv_nat Φ (MonoidHom.snd _ _) (η₁.prod η₂)]; rfl
  dsimp only
  rw [hprod_eq, profiniteProdHomEquiv_nat Φ mulM (η₁.prod η₂)]
  ext g
  change (profiniteProdHomEquiv Φ (Multiplicative M × Multiplicative M) (η₁.prod η₂) g).1 *
    (profiniteProdHomEquiv Φ (Multiplicative M × Multiplicative M) (η₁.prod η₂) g).2 =
    profiniteProdHomEquiv Φ (Multiplicative M) η₁ g *
      profiniteProdHomEquiv Φ (Multiplicative M) η₂ g
  rw [← congrArg (fun m : G →* _ => m g) hfst_eq, ← congrArg (fun m : G →* _ => m g) hsnd_eq]
  rfl

private def abHomEquiv (H M : Type) [Group H] [AddCommGroup M] :
    (H →* Multiplicative M) ≃ (Additive (Abelianization H) →+ M) where
  toFun f :=
    { toFun := fun x => Multiplicative.toAdd (Abelianization.lift f (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  invFun g :=
    { toFun := fun h => Multiplicative.ofAdd (g (Additive.ofMul (Abelianization.of h)))
      map_one' := by simp
      map_mul' := fun h₁ h₂ => by simp }
  left_inv f := by ext h; simp
  right_inv g := by
    apply AddMonoidHom.ext; intro x
    obtain ⟨h, hx⟩ := QuotientGroup.mk'_surjective (commutator H) (Additive.toMul x)
    have hx' : x = Additive.ofMul (Abelianization.of h) := by
      change x = Additive.ofMul (QuotientGroup.mk' (commutator H) h); rw [hx]; rfl
    rw [hx']; simp

private def prodAbHomEquiv (X : Type) [Group X] (b : ℕ) (M : Type) [AddCommGroup M] :
    ((Additive (Abelianization X) →+ M) × ((Fin b → ℤ) →+ M)) ≃
      ((X × (Fin b → Multiplicative ℤ)) →* Multiplicative M) where
  toFun p :=
    { toFun := fun ⟨x, z⟩ =>
        Multiplicative.ofAdd
          (p.1 (Additive.ofMul (Abelianization.of x)) +
           p.2 (fun i => Multiplicative.toAdd (z i)))
      map_one' := by
        change Multiplicative.ofAdd (p.1 0 + p.2 0) = 1
        simp
      map_mul' := fun ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ => by
        change Multiplicative.ofAdd
          (p.1 (Additive.ofMul (Abelianization.of (x₁ * x₂))) +
           p.2 (fun i => Multiplicative.toAdd (z₁ i * z₂ i))) =
          Multiplicative.ofAdd (p.1 (Additive.ofMul (Abelianization.of x₁)) +
            p.2 (fun i => Multiplicative.toAdd (z₁ i))) *
          Multiplicative.ofAdd (p.1 (Additive.ofMul (Abelianization.of x₂)) +
            p.2 (fun i => Multiplicative.toAdd (z₂ i)))
        have hadd : (fun i : Fin b => Multiplicative.toAdd (z₁ i * z₂ i)) =
            (fun i => Multiplicative.toAdd (z₁ i)) + (fun i => Multiplicative.toAdd (z₂ i)) := by
          funext i; exact toAdd_mul (z₁ i) (z₂ i)
        rw [map_mul Abelianization.of, ofMul_mul, map_add p.1, hadd, map_add p.2, ← ofAdd_add]
        congr 1; abel }
  invFun η :=
    (abHomEquiv X M (η.comp (MonoidHom.inl X (Fin b → Multiplicative ℤ))),
     { toFun := fun v => Multiplicative.toAdd (η (1, fun i => Multiplicative.ofAdd (v i)))
       map_zero' := by
         have h1 : ((1 : X), fun i : Fin b => Multiplicative.ofAdd ((0 : Fin b → ℤ) i)) = 1 := rfl
         rw [h1, map_one]; rfl
       map_add' := fun v₁ v₂ => by
         have h1 : ((1 : X), fun i : Fin b => Multiplicative.ofAdd ((v₁ + v₂) i)) =
             ((1 : X), fun i => Multiplicative.ofAdd (v₁ i)) *
             ((1 : X), fun i => Multiplicative.ofAdd (v₂ i)) := by
           apply Prod.ext
           · simp
           · funext i; exact ofAdd_add (v₁ i) (v₂ i)
         rw [h1, map_mul, toAdd_mul] })
  left_inv := fun ⟨fX, fZ⟩ => by
    apply Prod.ext
    · apply AddMonoidHom.ext; intro y
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (commutator X) (Additive.toMul y)
      have hy : y = Additive.ofMul (Abelianization.of x) := by
        change y = Additive.ofMul (QuotientGroup.mk' (commutator X) x); rw [hx]; rfl
      rw [hy]
      change Multiplicative.toAdd (Multiplicative.ofAdd (fX (Additive.ofMul (Abelianization.of x)) + fZ 0)) = _
      simp
    · apply AddMonoidHom.ext; intro v
      change Multiplicative.toAdd (Multiplicative.ofAdd (fX 0 + fZ v)) = fZ v
      simp
  right_inv η := by
    ext ⟨x, z⟩
    have hxz : (x, z) = (x, (1 : Fin b → Multiplicative ℤ)) * ((1 : X), z) := by simp
    change Multiplicative.ofAdd
      (Multiplicative.toAdd (η (x, 1)) +
       Multiplicative.toAdd (η (1, fun i => Multiplicative.ofAdd (Multiplicative.toAdd (z i))))) =
      η (x, z)
    have hz : (fun i : Fin b => Multiplicative.ofAdd (Multiplicative.toAdd (z i))) = z := by
      funext i; exact ofAdd_toAdd (z i)
    rw [hz, ← toAdd_mul, ← map_mul, ← hxz, ofAdd_toAdd]

private noncomputable def profiniteAbHomAddEquiv
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (M : Type) [AddCommGroup M] [Finite M] :
    ((Additive (Abelianization X) →+ M) × ((Fin b → ℤ) →+ M)) ≃+
      (Additive (Abelianization G) →+ M) :=
  let : Finite (Multiplicative M) := Finite.of_equiv M Multiplicative.ofAdd
  let e : ((Additive (Abelianization X) →+ M) × ((Fin b → ℤ) →+ M)) ≃
      (Additive (Abelianization G) →+ M) :=
    ((prodAbHomEquiv X b M).trans (profiniteProdHomEquiv Φ (Multiplicative M))).trans
      (abHomEquiv G M)
  { e with
    map_add' := fun p₁ p₂ => by
      have hprod_add : prodAbHomEquiv X b M (p₁ + p₂) =
          prodAbHomEquiv X b M p₁ * prodAbHomEquiv X b M p₂ := by
        ext ⟨x, z⟩
        change Multiplicative.ofAdd
            ((p₁.1 (Additive.ofMul (Abelianization.of x)) + p₂.1 (Additive.ofMul (Abelianization.of x))) +
             (p₁.2 (fun i => Multiplicative.toAdd (z i)) + p₂.2 (fun i => Multiplicative.toAdd (z i)))) =
          Multiplicative.ofAdd
            (p₁.1 (Additive.ofMul (Abelianization.of x)) + p₁.2 (fun i => Multiplicative.toAdd (z i))) *
          Multiplicative.ofAdd
            (p₂.1 (Additive.ofMul (Abelianization.of x)) + p₂.2 (fun i => Multiplicative.toAdd (z i)))
        rw [← ofAdd_add]; congr 1; abel
      have hab_mul : ∀ f₁ f₂ : G →* Multiplicative M,
          abHomEquiv G M (f₁ * f₂) = abHomEquiv G M f₁ + abHomEquiv G M f₂ := fun f₁ f₂ => by
        apply AddMonoidHom.ext; intro y
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) (Additive.toMul y)
        have hy : y = Additive.ofMul (Abelianization.of g) := by
          change y = Additive.ofMul (QuotientGroup.mk' (commutator G) g); rw [hg]; rfl
        rw [hy]; simp [abHomEquiv]
      change abHomEquiv G M (profiniteProdHomEquiv Φ (Multiplicative M) (prodAbHomEquiv X b M (p₁ + p₂))) =
        abHomEquiv G M (profiniteProdHomEquiv Φ (Multiplicative M) (prodAbHomEquiv X b M p₁)) +
        abHomEquiv G M (profiniteProdHomEquiv Φ (Multiplicative M) (prodAbHomEquiv X b M p₂))
      rw [hprod_add, profiniteProdHomEquiv_mul Φ M, hab_mul] }

private lemma profiniteAbHomAddEquiv_fst
    (u : G →* X)
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (hΦ_fst : Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
      (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))
    (M : Type) [AddCommGroup M] [Finite M] (ψ : Additive (Abelianization X) →+ M) :
    profiniteAbHomAddEquiv Φ M (ψ, 0) = ψ.comp (abMapAdd u) := by
  let : Finite (Multiplicative M) := Finite.of_equiv M Multiplicative.ofAdd
  have hprod : prodAbHomEquiv X b M (ψ, 0) =
      ((abHomEquiv X M).symm ψ).comp (MonoidHom.fst X (Fin b → Multiplicative ℤ)) := by
    ext ⟨x, z⟩; simp [prodAbHomEquiv, abHomEquiv]
  change abHomEquiv G M (profiniteProdHomEquiv Φ (Multiplicative M) (prodAbHomEquiv X b M (ψ, 0))) =
    ψ.comp (abMapAdd u)
  rw [hprod, profiniteProdHomEquiv_fst u Φ hΦ_fst (Multiplicative M) ((abHomEquiv X M).symm ψ)]
  apply AddMonoidHom.ext; intro y
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) (Additive.toMul y)
  have hy : y = Additive.ofMul (Abelianization.of g) := by
    change y = Additive.ofMul (QuotientGroup.mk' (commutator G) g); rw [hg]; rfl
  rw [hy]; simp [abHomEquiv, abMapAdd]

private lemma group_fg_abelianization {H : Type} [Group H] [hFG : Group.FG H] :
    Group.FG (Abelianization H) := by
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hFG
  refine Group.fg_iff.mpr ⟨Abelianization.of '' S, ?_, hS_fin.image _⟩
  rw [← MonoidHom.map_closure, hS_gen, eq_top_iff]
  intro y _
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) y
  exact ⟨h, trivial, rfl⟩

private lemma zmod_embed_props {m T : ℕ} (hm : 0 < m) (hT : 0 < T) :
    letI : NeZero (m * T) := ⟨Nat.ne_of_gt (Nat.mul_pos hm hT)⟩
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    ∃ ιT : ZMod m →+ ZMod (m * T),
      Function.Injective ιT ∧
      (∀ y : ZMod (m * T), m • y = 0 ↔ ∃ z : ZMod m, ιT z = y) := by
  let : NeZero (m * T) := ⟨Nat.ne_of_gt (Nat.mul_pos hm hT)⟩
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let ιT : ZMod m →+ ZMod (m * T) :=
    { toFun := fun z => ((z.val * T : ℕ) : ZMod (m * T))
      map_zero' := by simp
      map_add' := fun x y => by
        have hdiv : m * ((x.val + y.val) / m) + (x.val + y.val) % m = x.val + y.val :=
          Nat.div_add_mod (x.val + y.val) m
        rw [ZMod.val_add]
        have hmul : (((x.val + y.val) % m * T : ℕ) : ZMod (m * T)) +
            (((m * ((x.val + y.val) / m)) * T : ℕ) : ZMod (m * T)) =
            (((x.val + y.val) * T : ℕ) : ZMod (m * T)) := by
          rw [← Nat.cast_add, ← Nat.add_mul, add_comm, hdiv]
        have hzero : (((m * ((x.val + y.val) / m)) * T : ℕ) : ZMod (m * T)) = 0 := by
          have : (m * ((x.val + y.val) / m)) * T = (m * T) * ((x.val + y.val) / m) := by ring
          rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [hzero, add_zero] at hmul
        rw [hmul, Nat.add_mul, Nat.cast_add] }
  refine ⟨ιT, ?_, ?_⟩
  · intro x y hEq
    have hlt1 : x.val * T < m * T := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hT
    have hlt2 : y.val * T < m * T := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt y) hT
    have hval := congrArg ZMod.val hEq
    change ((x.val * T : ℕ) : ZMod (m * T)).val = ((y.val * T : ℕ) : ZMod (m * T)).val at hval
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_right hT hval)
  · intro y
    constructor
    · intro hmy
      have hNdvd : m * T ∣ m * y.val := by
        have h0 : ((m * y.val : ℕ) : ZMod (m * T)) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hmy
        exact (ZMod.natCast_eq_zero_iff _ (m * T)).mp h0
      rcases hNdvd with ⟨k, hk⟩
      have hT_dvd : T ∣ y.val := by
        have : m * y.val = m * (T * k) := by linarith
        exact ⟨k, Nat.eq_of_mul_eq_mul_left hm this⟩
      rcases hT_dvd with ⟨c, hc⟩
      have hclt : c < m := by
        have hylt : y.val < m * T := ZMod.val_lt y
        have hmul : T * c < T * m := by
          calc T * c = y.val := hc.symm
            _ < m * T := hylt
            _ = T * m := mul_comm m T
        exact (Nat.mul_lt_mul_left hT).mp hmul
      refine ⟨(c : ZMod m), ?_⟩
      change ((((c : ZMod m).val * T : ℕ) : ZMod (m * T))) = y
      have hval : (c : ZMod m).val * T = y.val := by
        rw [ZMod.val_natCast_of_lt hclt, mul_comm, ← hc]
      rw [hval, ZMod.natCast_zmod_val]
    · rintro ⟨z, rfl⟩
      change m • ((z.val * T : ℕ) : ZMod (m * T)) = 0
      rw [nsmul_eq_mul]
      have : ((m : ℕ) : ZMod (m * T)) * ((z.val * T : ℕ) : ZMod (m * T)) =
          (((m * T) * z.val : ℕ) : ZMod (m * T)) := by push_cast; ring
      rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma section3_mod_exact [Group.FG G] [Group.FG X]
    (u : G →* X) (huA_surj : Function.Surjective (abMapAdd u))
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (hΦ_fst : Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
      (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))
    (N : ℕ) (hN : 0 < N) :
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    let NA : AddSubgroup (Additive (Abelianization G)) :=
      AddSubgroup.map (nsmulAddMonoidHom N) ⊤
    let Kmod : AddSubgroup (Additive (Abelianization G) ⧸ NA) :=
      (abMapAdd u).ker.map (QuotientAddGroup.mk' NA)
    ∃ eRes : ((Fin b → ℤ) →+ ZMod N) ≃+ (Kmod →+ ZMod N),
      ∀ w : (Fin b → ℤ) →+ ZMod N, ∀ x : (abMapAdd u).ker,
        eRes w ⟨QuotientAddGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩ =
          profiniteAbHomAddEquiv Φ (ZMod N) (0, w) x.1 := by
  classical
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let A := Additive (Abelianization G)
  let B := Additive (Abelianization X)
  let uA : A →+ B := abMapAdd u
  have : Group.FG (Abelianization G) := group_fg_abelianization
  have : Module.Finite ℤ A := module_finite_additive_of_fg
  let NA : AddSubgroup A := AddSubgroup.map (nsmulAddMonoidHom N) ⊤
  let Kmod : AddSubgroup (A ⧸ NA) := uA.ker.map (QuotientAddGroup.mk' NA)
  have hfin_ANA : Finite (A ⧸ NA) := by
    obtain ⟨S, hS⟩ := (inferInstance : Module.Finite ℤ A).fg_top
    have hsurj : Function.Surjective (fun c : S → ZMod N =>
        ∑ s : S, (c s).val • (QuotientAddGroup.mk s.1 : A ⧸ NA)) := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        have ha : a ∈ Submodule.span ℤ (S : Set A) := by rw [hS]; trivial
        obtain ⟨c, hc⟩ := (Submodule.mem_span_finset' (R := ℤ)).mp ha
        refine ⟨fun s => (c s : ZMod N), ?_⟩
        rw [← hc]
        have hmk_sum : (QuotientAddGroup.mk (∑ s : S, c s • s.1) : A ⧸ NA) =
            ∑ s : S, c s • (QuotientAddGroup.mk s.1 : A ⧸ NA) := by
          change (QuotientAddGroup.mk' NA) (∑ s : S, c s • s.1) = _
          rw [map_sum]
          exact Finset.sum_congr rfl fun s _ => map_zsmul (QuotientAddGroup.mk' NA) (c s) s.1
        rw [hmk_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hdvd : (N : ℤ) ∣ (((c s : ZMod N).val : ℕ) : ℤ) - c s :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by simp)
        rcases hdvd with ⟨t, ht⟩
        have hsub : (((c s : ZMod N).val : ℕ) : ℤ) • s.1 - c s • s.1 ∈ NA := by
          rw [← sub_smul, ht, mul_smul]
          have h1 : (N : ℤ) • (t • s.1) = N • (t • s.1) := natCast_zsmul _ _
          rw [h1]
          exact ⟨t • s.1, trivial, rfl⟩
        have hqeq : (QuotientAddGroup.mk (((c s : ZMod N).val : ℕ) • s.1) : A ⧸ NA) =
            QuotientAddGroup.mk (c s • s.1) := by
          have h1 : (((c s : ZMod N).val : ℕ) • s.1 : A) =
              (((c s : ZMod N).val : ℕ) : ℤ) • s.1 := (natCast_zsmul _ _).symm
          rw [QuotientAddGroup.eq, h1]
          have hneg : -((((c s : ZMod N).val : ℕ) : ℤ) • s.1) + c s • s.1 =
              -((((c s : ZMod N).val : ℕ) : ℤ) • s.1 - c s • s.1) := by abel
          rw [hneg]
          exact NA.neg_mem hsub
        change ((c s : ZMod N).val : ℕ) • (QuotientAddGroup.mk' NA s.1) =
          c s • (QuotientAddGroup.mk' NA s.1)
        rw [← map_nsmul, ← map_zsmul]
        exact hqeq
    exact Finite.of_surjective _ hsurj
  have hN_kill : ∀ q : A ⧸ NA, N • q = 0 := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      change (QuotientAddGroup.mk (N • a) : A ⧸ NA) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨a, trivial, rfl⟩
  let liftA : (A →+ ZMod N) ≃+ ((A ⧸ NA) →+ ZMod N) :=
    { toFun := fun f => QuotientAddGroup.lift NA f (fun a ha => by
        rcases ha with ⟨x, _, rfl⟩
        change f (N • x) = 0
        rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      invFun := fun g => g.comp (QuotientAddGroup.mk' NA)
      left_inv := fun f => by apply AddMonoidHom.ext; intro a; rfl
      right_inv := fun g => by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with | H a => rfl
      map_add' := fun f₁ f₂ => by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with | H a => rfl }
  let Ψ := profiniteAbHomAddEquiv Φ (ZMod N)
  let eResHom : ((Fin b → ℤ) →+ ZMod N) →+ (Kmod →+ ZMod N) :=
    { toFun := fun w => (liftA (Ψ (0, w))).comp Kmod.subtype
      map_zero' := by
        apply AddMonoidHom.ext; intro ⟨q, _⟩
        change liftA (Ψ 0) q = 0
        rw [map_zero, map_zero]; rfl
      map_add' := fun w₁ w₂ => by
        apply AddMonoidHom.ext; intro ⟨q, _⟩
        have h0 : ((0 : B →+ ZMod N), w₁ + w₂) = (0, w₁) + (0, w₂) := by
          apply Prod.ext <;> simp
        change liftA (Ψ (0, w₁ + w₂)) q = liftA (Ψ (0, w₁)) q + liftA (Ψ (0, w₂)) q
        rw [h0, map_add, map_add]; rfl }
  have heRes_inj : Function.Injective eResHom := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hkillK : ∀ x : A, uA x = 0 → Ψ (0, w) x = 0 := fun x hx =>
      congrArg (fun g : Kmod →+ ZMod N => g ⟨QuotientAddGroup.mk x, ⟨x, hx, rfl⟩⟩) hw
    let ψ : B →+ ZMod N :=
      { toFun := fun y => Ψ (0, w) (Classical.choose (huA_surj y))
        map_zero' := hkillK _ (Classical.choose_spec (huA_surj 0))
        map_add' := fun y₁ y₂ => by
          have hdiff : uA (Classical.choose (huA_surj (y₁ + y₂)) -
              (Classical.choose (huA_surj y₁) + Classical.choose (huA_surj y₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (huA_surj y₁),
              Classical.choose_spec (huA_surj y₂), Classical.choose_spec (huA_surj (y₁ + y₂)),
              sub_self]
          have h0 := hkillK _ hdiff
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0 }
    have hψ_comp : ψ.comp uA = Ψ (0, w) := by
      apply AddMonoidHom.ext; intro a
      have hdiff : uA (Classical.choose (huA_surj (uA a)) - a) = 0 := by
        rw [map_sub, Classical.choose_spec (huA_surj (uA a)), sub_self]
      have h0 := hkillK _ hdiff
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    rw [← profiniteAbHomAddEquiv_fst u Φ hΦ_fst (ZMod N) ψ] at hψ_comp
    exact (congrArg Prod.snd (Ψ.injective hψ_comp)).symm
  have heRes_surj : Function.Surjective eResHom := by
    intro g
    obtain ⟨gA, hgA⟩ := surjective_res_zmod_of_nsmul_eq_zero N hN hN_kill Kmod g
    let fA : A →+ ZMod N := liftA.symm gA
    obtain ⟨⟨ψ, w⟩, hψw⟩ := Ψ.surjective fA
    refine ⟨w, ?_⟩
    apply AddMonoidHom.ext; intro ⟨q, hq⟩
    obtain ⟨x, hxK, rfl⟩ := hq
    have h1 : fA x = Ψ (ψ, 0) x + Ψ (0, w) x := by
      have hsplit : (ψ, w) = (ψ, 0) + (0, w) := by apply Prod.ext <;> simp
      rw [← hψw, hsplit, map_add]; rfl
    rw [profiniteAbHomAddEquiv_fst u Φ hΦ_fst (ZMod N) ψ] at h1
    have hψx : (ψ.comp uA) x = 0 := by change ψ (uA x) = 0; rw [hxK, map_zero]
    rw [hψx, zero_add] at h1
    have h2 : g ⟨QuotientAddGroup.mk' NA x, ⟨x, hxK, rfl⟩⟩ = fA x := by
      have := congrArg (fun m : Kmod →+ ZMod N => m ⟨QuotientAddGroup.mk' NA x, ⟨x, hxK, rfl⟩⟩) hgA
      exact this.symm
    change Ψ (0, w) x = g ⟨QuotientAddGroup.mk' NA x, ⟨x, hxK, rfl⟩⟩
    rw [h2, h1]
  exact ⟨AddEquiv.ofBijective eResHom ⟨heRes_inj, heRes_surj⟩, fun _ _ => rfl⟩

private lemma card_zpow_pTorsion_zmod {b p T : ℕ} [Fact p.Prime] (hT : 0 < T) :
    let : NeZero (p * T) := ⟨Nat.ne_of_gt (Nat.mul_pos (Fact.out : p.Prime).pos hT)⟩
    Nat.card { w : (Fin b → ℤ) →+ ZMod (p * T) // p • w = 0 } = p ^ b := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let : NeZero (p * T) := ⟨Nat.ne_of_gt (Nat.mul_pos hp_pos hT)⟩
  obtain ⟨ιT, hιT_inj, hιT_im⟩ := zmod_embed_props hp_pos hT
  let fwd : { w : (Fin b → ℤ) →+ ZMod (p * T) // p • w = 0 } → (Fin b → ZMod p) := fun w i =>
    Classical.choose ((hιT_im (w.1 (Pi.single i 1))).mp
      (congrArg (fun m : (Fin b → ℤ) →+ ZMod (p * T) => m (Pi.single i 1)) w.2))
  let bwd : (Fin b → ZMod p) → { w : (Fin b → ℤ) →+ ZMod (p * T) // p • w = 0 } := fun v =>
    ⟨{ toFun := fun x => ∑ i : Fin b, (x i) • ιT (v i)
       map_zero' := by simp
       map_add' := fun x y => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] },
     by
       apply AddMonoidHom.ext; intro x
       change p • (∑ i : Fin b, (x i) • ιT (v i)) = 0
       rw [Finset.smul_sum]
       refine Finset.sum_eq_zero fun i _ => ?_
       rw [smul_comm]
       have h0 : p • ιT (v i) = 0 := (hιT_im _).mpr ⟨v i, rfl⟩
       rw [h0, smul_zero]⟩
  have hbij : Function.Bijective fwd := by
    refine Function.bijective_iff_has_inverse.mpr ⟨bwd, ?_, ?_⟩
    · intro w
      apply Subtype.ext; apply AddMonoidHom.ext; intro x
      have hx : x = ∑ i : Fin b, (x i) • Pi.single (M := fun _ => ℤ) i (1 : ℤ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      change (∑ i : Fin b, (x i) • ιT (fwd w i)) =
        ∑ i : Fin b, w.1 ((x i) • Pi.single (M := fun _ => ℤ) i (1 : ℤ))
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp0 : p • w.1 (Pi.single i 1) = 0 :=
        congrArg (fun m : (Fin b → ℤ) →+ ZMod (p * T) => m (Pi.single i 1)) w.2
      have hspec : ιT (fwd w i) = w.1 (Pi.single i 1) :=
        Classical.choose_spec ((hιT_im (w.1 (Pi.single i 1))).mp hp0)
      rw [hspec, map_zsmul]
    · intro v
      funext i
      apply hιT_inj
      have hp0 : p • (bwd v).1 (Pi.single i 1) = 0 :=
        congrArg (fun m : (Fin b → ℤ) →+ ZMod (p * T) => m (Pi.single i 1)) (bwd v).2
      have hspec : ιT (fwd (bwd v) i) = (bwd v).1 (Pi.single i 1) :=
        Classical.choose_spec ((hιT_im ((bwd v).1 (Pi.single i 1))).mp hp0)
      rw [hspec]
      change (∑ j : Fin b, (Pi.single (M := fun _ => ℤ) i (1 : ℤ) j) • ιT (v j)) = ιT (v i)
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [Nat.card_congr (Equiv.ofBijective fwd hbij), Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

private lemma card_ker_hom_eq_pTorsion_kmod {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (uA : A →+ B) (p T : ℕ) [Fact p.Prime] (hT : 0 < T)
    (hAR : ∀ (m : ℕ), 0 < m → ∀ (a : A), uA ((m * T) • a) = 0 → ∃ k : uA.ker, (m * T) • a = m • k.1) :
    let : NeZero (p * T) := ⟨Nat.ne_of_gt (Nat.mul_pos (Fact.out : p.Prime).pos hT)⟩
    let NA : AddSubgroup A := AddSubgroup.map (nsmulAddMonoidHom (p * T)) ⊤
    let Kmod : AddSubgroup (A ⧸ NA) := uA.ker.map (QuotientAddGroup.mk' NA)
    Nat.card (Multiplicative uA.ker →* Multiplicative (ZMod p)) =
      Nat.card { g : Kmod →+ ZMod (p * T) // p • g = 0 } := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let N := p * T
  let : NeZero N := ⟨Nat.ne_of_gt (Nat.mul_pos hp_pos hT)⟩
  let NA : AddSubgroup A := AddSubgroup.map (nsmulAddMonoidHom N) ⊤
  let Kmod : AddSubgroup (A ⧸ NA) := uA.ker.map (QuotientAddGroup.mk' NA)
  obtain ⟨ιT, hιT_inj, hιT_im⟩ := zmod_embed_props hp_pos hT
  have hwell : ∀ (f : uA.ker →+ ZMod p) (k₁ k₂ : uA.ker),
      QuotientAddGroup.mk' NA k₁.1 = QuotientAddGroup.mk' NA k₂.1 → f k₁ = f k₂ := by
    intro f k₁ k₂ hq
    have hdiff_NA : k₁.1 - k₂.1 ∈ NA := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' NA (k₁.1 - k₂.1) = 0
      rw [map_sub, hq, sub_self]
    rcases hdiff_NA with ⟨a, _, ha⟩
    have ha' : (p * T) • a = k₁.1 - k₂.1 := ha
    obtain ⟨k', hk'⟩ := hAR p hp_pos a (by rw [ha']; exact uA.ker.sub_mem k₁.2 k₂.2)
    have hsub : k₁ - k₂ = p • k' := Subtype.ext (ha'.symm.trans hk')
    have h0 : f (k₁ - k₂) = 0 := by rw [hsub, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let fwd : (uA.ker →+ ZMod p) → { g : Kmod →+ ZMod N // p • g = 0 } := fun f =>
    ⟨{ toFun := fun q => ιT (f ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩)
       map_zero' := by
         let k0 : uA.ker := ⟨Classical.choose (0 : Kmod).2, (Classical.choose_spec (0 : Kmod).2).1⟩
         have hq0 : QuotientAddGroup.mk' NA k0.1 = QuotientAddGroup.mk' NA (0 : uA.ker).1 :=
           (Classical.choose_spec (0 : Kmod).2).2
         change ιT (f k0) = 0
         rw [hwell f k0 0 hq0, map_zero, map_zero]
       map_add' := fun q₁ q₂ => by
         let k₁ : uA.ker := ⟨Classical.choose q₁.2, (Classical.choose_spec q₁.2).1⟩
         let k₂ : uA.ker := ⟨Classical.choose q₂.2, (Classical.choose_spec q₂.2).1⟩
         let k₁₂ : uA.ker := ⟨Classical.choose (q₁ + q₂).2, (Classical.choose_spec (q₁ + q₂).2).1⟩
         have hq : QuotientAddGroup.mk' NA k₁₂.1 = QuotientAddGroup.mk' NA (k₁ + k₂).1 := by
           rw [(Classical.choose_spec (q₁ + q₂).2).2]
           change (q₁ + q₂).1 = QuotientAddGroup.mk' NA (k₁.1 + k₂.1)
           rw [map_add, (Classical.choose_spec q₁.2).2, (Classical.choose_spec q₂.2).2]; rfl
         change ιT (f k₁₂) = ιT (f k₁) + ιT (f k₂)
         rw [hwell f k₁₂ (k₁ + k₂) hq, map_add, map_add] },
     by
       apply AddMonoidHom.ext; intro q
       change p • ιT _ = 0
       exact (hιT_im _).mpr ⟨_, rfl⟩⟩
  let bwd : { g : Kmod →+ ZMod N // p • g = 0 } → (uA.ker →+ ZMod p) := fun g =>
    { toFun := fun k =>
        Classical.choose ((hιT_im (g.1 ⟨QuotientAddGroup.mk' NA k.1, ⟨k.1, k.2, rfl⟩⟩)).mp
          (congrArg (fun m : Kmod →+ ZMod N => m ⟨QuotientAddGroup.mk' NA k.1, ⟨k.1, k.2, rfl⟩⟩) g.2))
      map_zero' := by
        apply hιT_inj
        have h0 : p • g.1 ⟨QuotientAddGroup.mk' NA (0 : uA.ker).1, ⟨0, (0 : uA.ker).2, rfl⟩⟩ = 0 :=
          congrArg (fun m : Kmod →+ ZMod N => m _) g.2
        have hspec := Classical.choose_spec ((hιT_im _).mp h0)
        have hzero : g.1 ⟨QuotientAddGroup.mk' NA (0 : uA.ker).1, ⟨0, (0 : uA.ker).2, rfl⟩⟩ = 0 :=
          map_zero g.1
        exact hspec.trans (hzero.trans (map_zero ιT).symm)
      map_add' := fun k₁ k₂ => by
        apply hιT_inj
        have h1 : p • g.1 ⟨QuotientAddGroup.mk' NA k₁.1, ⟨k₁.1, k₁.2, rfl⟩⟩ = 0 :=
          congrArg (fun m : Kmod →+ ZMod N => m _) g.2
        have h2 : p • g.1 ⟨QuotientAddGroup.mk' NA k₂.1, ⟨k₂.1, k₂.2, rfl⟩⟩ = 0 :=
          congrArg (fun m : Kmod →+ ZMod N => m _) g.2
        have h12 : p • g.1 ⟨QuotientAddGroup.mk' NA (k₁ + k₂).1, ⟨(k₁ + k₂).1, (k₁ + k₂).2, rfl⟩⟩ = 0 :=
          congrArg (fun m : Kmod →+ ZMod N => m _) g.2
        rw [Classical.choose_spec ((hιT_im _).mp h12), map_add,
          Classical.choose_spec ((hιT_im _).mp h1),
          Classical.choose_spec ((hιT_im _).mp h2)]
        exact map_add g.1 ⟨QuotientAddGroup.mk' NA k₁.1, ⟨k₁.1, k₁.2, rfl⟩⟩
          ⟨QuotientAddGroup.mk' NA k₂.1, ⟨k₂.1, k₂.2, rfl⟩⟩ }
  have hbij : Function.Bijective fwd := by
    refine Function.bijective_iff_has_inverse.mpr ⟨bwd, ?_, ?_⟩
    · intro f
      apply AddMonoidHom.ext; intro k
      apply hιT_inj
      have hp0 : p • (fwd f).1 ⟨QuotientAddGroup.mk' NA k.1, ⟨k.1, k.2, rfl⟩⟩ = 0 :=
        congrArg (fun m : Kmod →+ ZMod N => m _) (fwd f).2
      have hspec : ιT (bwd (fwd f) k) = (fwd f).1 ⟨QuotientAddGroup.mk' NA k.1, ⟨k.1, k.2, rfl⟩⟩ :=
        Classical.choose_spec ((hιT_im _).mp hp0)
      rw [hspec]
      have hkmem : QuotientAddGroup.mk' NA k.1 ∈ Kmod := ⟨k.1, k.2, rfl⟩
      let k0 : uA.ker := ⟨Classical.choose hkmem, (Classical.choose_spec hkmem).1⟩
      change ιT (f k0) = ιT (f k)
      rw [hwell f k0 k (Classical.choose_spec hkmem).2]
    · intro g
      apply Subtype.ext; apply AddMonoidHom.ext; intro q
      let k0 : uA.ker := ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩
      have hp0 : p • g.1 ⟨QuotientAddGroup.mk' NA k0.1, ⟨k0.1, k0.2, rfl⟩⟩ = 0 :=
        congrArg (fun m : Kmod →+ ZMod N => m _) g.2
      have hspec : ιT (bwd g k0) = g.1 ⟨QuotientAddGroup.mk' NA k0.1, ⟨k0.1, k0.2, rfl⟩⟩ :=
        Classical.choose_spec ((hιT_im _).mp hp0)
      change ιT (bwd g k0) = g.1 q
      rw [hspec]
      congr 1; exact Subtype.ext (Classical.choose_spec q.2).2
  let eqMul : (Multiplicative uA.ker →* Multiplicative (ZMod p)) ≃ (uA.ker →+ ZMod p) :=
    { toFun := fun f =>
        { toFun := fun x => Multiplicative.toAdd (f (Multiplicative.ofAdd x))
          map_zero' := by simp
          map_add' := fun x y => by simp }
      invFun := fun g =>
        { toFun := fun x => Multiplicative.ofAdd (g (Multiplicative.toAdd x))
          map_one' := by simp
          map_mul' := fun x y => by simp }
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by apply AddMonoidHom.ext; intro x; simp }
  exact Nat.card_congr (eqMul.trans (Equiv.ofBijective fwd hbij))

private lemma section3_ker_iso_zpow [Group.FG G] [Group.FG X]
    (u : G →* X) (huA_surj : Function.Surjective (abMapAdd u))
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (hΦ_fst : Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
      (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) :
    Nonempty ((abMapAdd u).ker ≃+ (Fin b → ℤ)) := by
  classical
  let A := Additive (Abelianization G)
  let B := Additive (Abelianization X)
  let uA : A →+ B := abMapAdd u
  have : Group.FG (Abelianization G) := group_fg_abelianization
  have : Group.FG (Abelianization X) := group_fg_abelianization
  have : Module.Finite ℤ A := module_finite_additive_of_fg
  have : Module.Finite ℤ B := module_finite_additive_of_fg
  obtain ⟨T, hT_pos, hAR⟩ := artin_rees_fg_abelian uA
  let Ksub : Submodule ℤ A := uA.toIntLinearMap.ker
  have hK_modFin : Module.Finite ℤ Ksub := inferInstance
  have hK_FG : Group.FG (Multiplicative uA.ker) := by
    obtain ⟨S, hS⟩ := hK_modFin.fg_top
    let toKer : Ksub →+ uA.ker :=
      { toFun := fun s => ⟨s.1, s.2⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine Group.fg_iff.mpr
      ⟨(fun s : Ksub => Multiplicative.ofAdd (toKer s)) '' (S : Set Ksub), ?_,
        S.finite_toSet.image _⟩
    rw [eq_top_iff]
    intro x _
    have hx : (⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2⟩ : Ksub) ∈
        Submodule.span ℤ (S : Set Ksub) := by rw [hS]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_finset' (R := ℤ)).mp hx
    have hsum : Multiplicative.toAdd x = ∑ s : S, c s • toKer s.1 := by
      have h1 := congrArg toKer hc.symm
      rw [map_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun s _ => map_zsmul toKer (c s) s.1)
    have hprod : x = ∏ s : S, (Multiplicative.ofAdd (toKer s.1)) ^ (c s) := by
      have h1 : x = Multiplicative.ofAdd (∑ s : S, c s • toKer s.1) := by
        rw [← hsum]; exact (ofAdd_toAdd x).symm
      rw [h1, ofAdd_sum]
      exact Finset.prod_congr rfl fun s _ => ofAdd_zsmul (c s) (toKer s.1)
    rw [hprod]
    apply Subgroup.prod_mem
    intro s _
    have hmem : Multiplicative.ofAdd (toKer s.1) ∈
        (fun t : Ksub => Multiplicative.ofAdd (toKer t)) '' (S : Set Ksub) := ⟨s.1, s.2, rfl⟩
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure hmem) (c s)
  have hcard_p : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Multiplicative uA.ker →* Multiplicative (ZMod p)) = p ^ b := by
    intro p hp
    have hp_pos : 0 < p := hp.out.pos
    let N := p * T
    have hN_pos : 0 < N := Nat.mul_pos hp_pos hT_pos
    let : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
    let NA : AddSubgroup A := AddSubgroup.map (nsmulAddMonoidHom N) ⊤
    let Kmod : AddSubgroup (A ⧸ NA) := uA.ker.map (QuotientAddGroup.mk' NA)
    obtain ⟨eRes, _⟩ := section3_mod_exact u huA_surj Φ hΦ_fst N hN_pos
    let eqTors : { w : (Fin b → ℤ) →+ ZMod N // p • w = 0 } ≃
        { g : Kmod →+ ZMod N // p • g = 0 } :=
      { toFun := fun w => ⟨eRes w.1, by rw [← map_nsmul, w.2, map_zero]⟩
        invFun := fun g => ⟨eRes.symm g.1, by rw [← map_nsmul, g.2, map_zero]⟩
        left_inv := fun w => Subtype.ext (eRes.symm_apply_apply w.1)
        right_inv := fun g => Subtype.ext (eRes.apply_symm_apply g.1) }
    rw [card_ker_hom_eq_pTorsion_kmod uA p T hT_pos hAR, ← Nat.card_congr eqTors]
    exact card_zpow_pTorsion_zmod hT_pos
  obtain ⟨eMul⟩ := fg_commGroup_iso_zpow_of_prime_hom_card (G := Multiplicative uA.ker) b hcard_p
  refine ⟨{
    toFun := fun x i => Multiplicative.toAdd (eMul (Multiplicative.ofAdd x) i)
    invFun := fun v => Multiplicative.toAdd (eMul.symm (fun i => Multiplicative.ofAdd (v i)))
    left_inv := fun x => by
      dsimp only
      have h1 : (fun i => Multiplicative.ofAdd (Multiplicative.toAdd (eMul (Multiplicative.ofAdd x) i))) =
          eMul (Multiplicative.ofAdd x) := by funext i; exact ofAdd_toAdd _
      rw [h1, eMul.symm_apply_apply]; rfl
    right_inv := fun v => by funext i; simp
    map_add' := fun x y => by funext i; simp }⟩

private lemma section3_mod_retractions [Group.FG G] [Group.FG X]
    (u : G →* X) (huA_surj : Function.Surjective (abMapAdd u))
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (hΦ_fst : Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
      (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))
    (eK : (abMapAdd u).ker ≃+ (Fin b → ℤ))
    (m : ℕ) (hm : 0 < m) :
    ∃ rM : Additive (Abelianization G) →+
        ((abMapAdd u).ker ⧸ AddSubgroup.map (nsmulAddMonoidHom m) ⊤),
      ∀ x : (abMapAdd u).ker, rM x.1 = QuotientAddGroup.mk x := by
  classical
  let A := Additive (Abelianization G)
  let B := Additive (Abelianization X)
  let uA : A →+ B := abMapAdd u
  have : Group.FG (Abelianization X) := group_fg_abelianization
  have : Module.Finite ℤ B := module_finite_additive_of_fg
  obtain ⟨T, hT_pos, hAR⟩ := artin_rees_fg_abelian uA
  let N := m * T
  have hN_pos : 0 < N := Nat.mul_pos hm hT_pos
  let : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let NA : AddSubgroup A := AddSubgroup.map (nsmulAddMonoidHom N) ⊤
  let Kmod : AddSubgroup (A ⧸ NA) := uA.ker.map (QuotientAddGroup.mk' NA)
  obtain ⟨eRes, heRes⟩ := section3_mod_exact u huA_surj Φ hΦ_fst N hN_pos
  obtain ⟨ιT, hιT_inj, hιT_im⟩ := zmod_embed_props hm hT_pos
  have hcoord : ∀ i : Fin b, ∃ ri : A →+ ZMod m, ∀ k : uA.ker, ri k.1 = (eK k i : ZMod m) := by
    intro i
    let gi : Kmod →+ ZMod N :=
      { toFun := fun q =>
          ιT ((eK ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩ i : ZMod m))
        map_zero' := by
          let k0 := Classical.choose (0 : Kmod).2
          have hk0 := Classical.choose_spec (0 : Kmod).2
          rcases (QuotientAddGroup.eq_zero_iff k0).mp hk0.2 with ⟨a, _, ha⟩
          have ha' : (m * T) • a = k0 := ha
          obtain ⟨k', hk'⟩ := hAR m hm a (by rw [ha']; exact hk0.1)
          have hsub : (⟨k0, hk0.1⟩ : uA.ker) = m • k' := Subtype.ext (ha'.symm.trans hk')
          change ιT ((eK ⟨k0, hk0.1⟩ i : ZMod m)) = 0
          rw [hsub, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
            ZMod.natCast_self, zero_mul, map_zero]
        map_add' := fun q₁ q₂ => by
          let k₁ := Classical.choose q₁.2
          let k₂ := Classical.choose q₂.2
          let k₁₂ := Classical.choose (q₁ + q₂).2
          have h1 := Classical.choose_spec q₁.2
          have h2 := Classical.choose_spec q₂.2
          have h12 := Classical.choose_spec (q₁ + q₂).2
          have hdiff_NA : k₁₂ - (k₁ + k₂) ∈ NA := by
            rw [← QuotientAddGroup.eq_zero_iff]
            change QuotientAddGroup.mk' NA (k₁₂ - (k₁ + k₂)) = 0
            rw [map_sub, map_add, h1.2, h2.2, h12.2]; exact sub_self _
          rcases hdiff_NA with ⟨a, _, ha⟩
          have ha' : (m * T) • a = k₁₂ - (k₁ + k₂) := ha
          obtain ⟨k', hk'⟩ := hAR m hm a
            (by rw [ha']; exact uA.ker.sub_mem h12.1 (uA.ker.add_mem h1.1 h2.1))
          have hsub : (⟨k₁₂, h12.1⟩ - (⟨k₁, h1.1⟩ + ⟨k₂, h2.1⟩) : uA.ker) = m • k' :=
            Subtype.ext (ha'.symm.trans hk')
          have hmod : ((eK ⟨k₁₂, h12.1⟩ i : ZMod m)) =
              ((eK ⟨k₁, h1.1⟩ i : ZMod m)) + ((eK ⟨k₂, h2.1⟩ i : ZMod m)) := by
            rw [← sub_eq_zero]
            have h0 := congrArg (fun x : uA.ker => (eK x i : ZMod m)) hsub
            simp only [map_sub, map_add, map_nsmul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
              Int.cast_sub, Int.cast_add, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
              ZMod.natCast_self, zero_mul] at h0
            exact h0
          change ιT ((eK ⟨k₁₂, h12.1⟩ i : ZMod m)) =
            ιT ((eK ⟨k₁, h1.1⟩ i : ZMod m)) + ιT ((eK ⟨k₂, h2.1⟩ i : ZMod m))
          rw [hmod, map_add] }
    have hmgi : m • gi = 0 := by
      apply AddMonoidHom.ext; intro q; change m • ιT _ = 0; exact (hιT_im _).mpr ⟨_, rfl⟩
    let w : (Fin b → ℤ) →+ ZMod N := eRes.symm gi
    have hmw : m • w = 0 := by dsimp only [w]; rw [← map_nsmul, hmgi, map_zero]
    let Fi : A →+ ZMod N := profiniteAbHomAddEquiv Φ (ZMod N) (0, w)
    have hmFi : ∀ a : A, m • Fi a = 0 := fun a => by
      have h0 : m • Fi = 0 := by
        dsimp only [Fi]
        rw [← map_nsmul]
        have hpair : m • ((0 : B →+ ZMod N), w) = 0 := by
          apply Prod.ext
          · simp
          · exact hmw
        rw [hpair, map_zero]
      exact congrArg (fun f : A →+ ZMod N => f a) h0
    let ri : A →+ ZMod m :=
      { toFun := fun a => Classical.choose ((hιT_im (Fi a)).mp (hmFi a))
        map_zero' := by
          apply hιT_inj
          rw [Classical.choose_spec ((hιT_im (Fi 0)).mp (hmFi 0)), map_zero, map_zero]
        map_add' := fun a₁ a₂ => by
          apply hιT_inj
          rw [Classical.choose_spec ((hιT_im (Fi (a₁ + a₂))).mp (hmFi (a₁ + a₂))),
            map_add, map_add,
            Classical.choose_spec ((hιT_im (Fi a₁)).mp (hmFi a₁)),
            Classical.choose_spec ((hιT_im (Fi a₂)).mp (hmFi a₂))] }
    refine ⟨ri, fun k => ?_⟩
    apply hιT_inj
    change ιT (Classical.choose ((hιT_im (Fi k.1)).mp (hmFi k.1))) = _
    rw [Classical.choose_spec ((hιT_im (Fi k.1)).mp (hmFi k.1))]
    have h1 : Fi k.1 = gi ⟨QuotientAddGroup.mk k.1, ⟨k.1, k.2, rfl⟩⟩ := by
      have h2 := heRes w k
      rw [eRes.apply_symm_apply] at h2
      exact h2.symm
    rw [h1]
    let k0 := Classical.choose (⟨k.1, k.2, rfl⟩ : QuotientAddGroup.mk k.1 ∈ Kmod)
    have hk0 := Classical.choose_spec (⟨k.1, k.2, rfl⟩ : QuotientAddGroup.mk k.1 ∈ Kmod)
    have hdiff_NA : k0 - k.1 ∈ NA := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' NA (k0 - k.1) = 0
      rw [map_sub, hk0.2]; exact sub_self _
    rcases hdiff_NA with ⟨a, _, ha⟩
    have ha' : (m * T) • a = k0 - k.1 := ha
    obtain ⟨k', hk'⟩ := hAR m hm a (by rw [ha']; exact uA.ker.sub_mem hk0.1 k.2)
    have hsub : (⟨k0, hk0.1⟩ - k : uA.ker) = m • k' := Subtype.ext (ha'.symm.trans hk')
    have hmod : ((eK ⟨k0, hk0.1⟩ i : ZMod m)) = ((eK k i : ZMod m)) := by
      rw [← sub_eq_zero]
      have h0 := congrArg (fun x : uA.ker => (eK x i : ZMod m)) hsub
      simp only [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, Int.cast_sub, nsmul_eq_mul,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at h0
      exact h0
    change ιT ((eK ⟨k0, hk0.1⟩ i : ZMod m)) = ιT ((eK k i : ZMod m))
    rw [hmod]
  let ri : ∀ i : Fin b, A →+ ZMod m := fun i => Classical.choose (hcoord i)
  have hri : ∀ (i : Fin b) (k : uA.ker), ri i k.1 = (eK k i : ZMod m) :=
    fun i => Classical.choose_spec (hcoord i)
  let rM : A →+ (uA.ker ⧸ AddSubgroup.map (nsmulAddMonoidHom m) ⊤) :=
    { toFun := fun a => QuotientAddGroup.mk (eK.symm (fun i => ((ri i a).val : ℤ)))
      map_zero' := by
        change QuotientAddGroup.mk (eK.symm (fun i => ((ri i 0).val : ℤ))) = 0
        have h0 : (fun i : Fin b => ((ri i 0).val : ℤ)) = 0 := by funext i; simp
        rw [h0, map_zero]; rfl
      map_add' := fun a₁ a₂ => by
        change QuotientAddGroup.mk (eK.symm (fun i => ((ri i (a₁ + a₂)).val : ℤ))) =
          QuotientAddGroup.mk (eK.symm (fun i => ((ri i a₁).val : ℤ)) +
            eK.symm (fun i => ((ri i a₂).val : ℤ)))
        rw [QuotientAddGroup.eq, ← map_add]
        have hdvd : ∀ i : Fin b, (m : ℤ) ∣ (((ri i a₁).val : ℤ) + ((ri i a₂).val : ℤ)) -
            ((ri i (a₁ + a₂)).val : ℤ) := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by simp [map_add])
        let qv : Fin b → ℤ := fun i => Classical.choose (hdvd i)
        refine ⟨eK.symm qv, trivial, ?_⟩
        have hneg : -eK.symm (fun i => ((ri i (a₁ + a₂)).val : ℤ)) +
            eK.symm ((fun i => ((ri i a₁).val : ℤ)) + (fun i => ((ri i a₂).val : ℤ))) =
            eK.symm (fun i => (((ri i a₁).val : ℤ) + ((ri i a₂).val : ℤ)) -
              ((ri i (a₁ + a₂)).val : ℤ)) := by
          apply eK.injective; funext i; simp [sub_eq_neg_add]
        rw [hneg]
        change m • eK.symm qv = _
        rw [← map_nsmul]; congr 1; funext i
        have hspec := Classical.choose_spec (hdvd i)
        simp only [Pi.smul_apply, nsmul_eq_mul]; linarith }
  refine ⟨rM, fun k => ?_⟩
  change QuotientAddGroup.mk (eK.symm (fun i => ((ri i k.1).val : ℤ))) = QuotientAddGroup.mk k
  rw [QuotientAddGroup.eq]
  have hdvd : ∀ i : Fin b, (m : ℤ) ∣ eK k i - ((ri i k.1).val : ℤ) := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by simp [hri i k])
  let qv : Fin b → ℤ := fun i => Classical.choose (hdvd i)
  refine ⟨eK.symm qv, trivial, ?_⟩
  have hkeq : -eK.symm (fun i => ((ri i k.1).val : ℤ)) + k =
      eK.symm (fun i => eK k i - ((ri i k.1).val : ℤ)) := by
    apply eK.injective; funext i; simp [sub_eq_neg_add]
  rw [hkeq]
  change m • eK.symm qv = _
  rw [← map_nsmul]; congr 1; funext i
  have hspec := Classical.choose_spec (hdvd i)
  simp only [Pi.smul_apply, nsmul_eq_mul]; linarith

private lemma section3_grothendieck_of_retraction [Group.FG G] [Group.FG X]
    (u : G →* X)
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (hΦ_fst : Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
      (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u))
    (eK : (abMapAdd u).ker ≃+ (Fin b → ℤ))
    (r : Additive (Abelianization G) →+ (abMapAdd u).ker)
    (hr : ∀ x : (abMapAdd u).ker, r x.1 = x) :
    IsGrothendieckHom (u.prod (abRetractHom eK r)) := by
  classical
  let Z := Fin b → Multiplicative ℤ
  let D := X × Z
  let A := Additive (Abelianization G)
  let B := Additive (Abelianization X)
  let uA : A →+ B := abMapAdd u
  let v : G →* Z := abRetractHom eK r
  let φ : G →* D := u.prod v
  have hsurj_fin : ∀ (F : Type) [Group F] [Finite F] (π : D →* F),
      Function.Surjective π → Function.Surjective (π.comp φ) := by
    intro F _ _ π hπ_surj
    let H : Subgroup F := (π.comp φ).range
    let ZF : Subgroup F := (π.comp (MonoidHom.inr X Z)).range
    have hZF_cent : ∀ z ∈ ZF, ∀ f : F, z * f = f * z := by
      rintro _ ⟨z, rfl⟩ f
      obtain ⟨⟨x, z'⟩, rfl⟩ := hπ_surj f
      change π (1, z) * π (x, z') = π (x, z') * π (1, z)
      rw [← map_mul, ← map_mul]; congr 1; apply Prod.ext
      · change 1 * x = x * 1; rw [one_mul, mul_one]
      · change z * z' = z' * z; exact mul_comm z z'
    have hZF_norm : ZF.Normal := ⟨fun z hz f => by
      have : f * z * f⁻¹ = z := by rw [← hZF_cent z hz f]; group
      rw [this]; exact hz⟩
    let πbar : X →* (F ⧸ ZF) := ((QuotientGroup.mk' ZF).comp π).comp (MonoidHom.inl X Z)
    have hπbar_fst : πbar.comp (MonoidHom.fst X Z) = (QuotientGroup.mk' ZF).comp π := by
      ext ⟨x, z⟩
      change QuotientGroup.mk' ZF (π (x, 1)) = QuotientGroup.mk' ZF (π (x, z))
      have hxz : (x, z) = (x, (1 : Z)) * ((1 : X), z) := by simp
      have hz1 : QuotientGroup.mk' ZF (π (1, z)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
      rw [hxz, map_mul, map_mul, hz1, mul_one]
    have hπbar_surj : Function.Surjective πbar := by
      intro q
      obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective ZF q
      obtain ⟨⟨x, z⟩, rfl⟩ := hπ_surj f
      exact ⟨x, congrArg (fun m : D →* _ => m (x, z)) hπbar_fst⟩
    have hπbar_u_surj : Function.Surjective (πbar.comp u) := by
      rw [← MonoidHom.range_eq_top]
      by_contra hne
      have : Finite (F ⧸ ZF) := Quotient.finite _
      let Ksub : Subgroup (F ⧸ ZF) := (πbar.comp u).range
      let W := Option ((F ⧸ ZF) ⧸ Ksub)
      have : Finite W := inferInstance
      let base : (F ⧸ ZF) ⧸ Ksub := QuotientGroup.mk 1
      let ρ₁ : (F ⧸ ZF) →* Equiv.Perm W :=
        { toFun := fun g =>
            { toFun := fun o => o.map (fun q => g • q)
              invFun := fun o => o.map (fun q => g⁻¹ • q)
              left_inv := fun o => by cases o <;> simp
              right_inv := fun o => by cases o <;> simp }
          map_one' := by ext o; cases o <;> simp
          map_mul' := fun g₁ g₂ => by ext o; cases o <;> simp [mul_smul] }
      let τ : Equiv.Perm W := Equiv.swap none (some base)
      let ρ₂ : (F ⧸ ZF) →* Equiv.Perm W :=
        { toFun := fun g => τ * ρ₁ g * τ⁻¹
          map_one' := by simp
          map_mul' := fun g₁ g₂ => by simp [mul_assoc] }
      have hsmul_base : ∀ g : F ⧸ ZF, g • base = base ↔ g ∈ Ksub := fun g => by
        change QuotientGroup.mk (g * (1 : F ⧸ ZF)) = QuotientGroup.mk 1 ↔ g ∈ Ksub
        rw [mul_one, QuotientGroup.eq]; simp
      have hagree : (ρ₁.comp πbar).comp u = (ρ₂.comp πbar).comp u := by
        apply MonoidHom.ext; intro g
        have hk : πbar (u g) ∈ Ksub := ⟨g, rfl⟩
        have hk_fix : (πbar (u g)) • base = base := (hsmul_base _).mpr hk
        have hcomm : τ * ρ₁ (πbar (u g)) = ρ₁ (πbar (u g)) * τ := by
          ext o
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases h1 : o = none
          · subst h1; simp [τ, ρ₁, hk_fix]
          · by_cases h2 : o = some base
            · subst h2; simp [τ, ρ₁, hk_fix]
            · have hne1 : ρ₁ (πbar (u g)) o ≠ none := by
                cases o with | none => exact (h1 rfl).elim | some q => simp [ρ₁]
              have hne2 : ρ₁ (πbar (u g)) o ≠ some base := by
                cases o with
                | none => exact (h1 rfl).elim
                | some q =>
                  intro heq
                  have hq : (πbar (u g)) • q = base := Option.some.inj heq
                  apply h2; congr 1
                  calc q = (πbar (u g))⁻¹ • ((πbar (u g)) • q) := by simp
                    _ = (πbar (u g))⁻¹ • base := by rw [hq]
                    _ = base := (hsmul_base _).mpr (Ksub.inv_mem hk)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        change ρ₁ (πbar (u g)) = τ * ρ₁ (πbar (u g)) * τ⁻¹
        rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
      have hΦ_eq : profiniteProdHomEquiv Φ (Equiv.Perm W)
          ((ρ₁.comp πbar).comp (MonoidHom.fst X Z)) =
          profiniteProdHomEquiv Φ (Equiv.Perm W)
            ((ρ₂.comp πbar).comp (MonoidHom.fst X Z)) := by
        rw [profiniteProdHomEquiv_fst u Φ hΦ_fst, profiniteProdHomEquiv_fst u Φ hΦ_fst]
        exact hagree
      have hcomp_eq := (profiniteProdHomEquiv Φ (Equiv.Perm W)).injective hΦ_eq
      have hρ_eq : ρ₁ = ρ₂ := by
        apply MonoidHom.ext; intro q
        obtain ⟨x, rfl⟩ := hπbar_surj q
        exact congrArg (fun m : D →* Equiv.Perm W => m (x, 1)) hcomp_eq
      have hex : ∃ q : F ⧸ ZF, q ∉ Ksub := by
        by_contra hall; push Not at hall
        exact hne (eq_top_iff.mpr fun q _ => hall q)
      obtain ⟨q, hq⟩ := hex
      have hq_ne : q • base ≠ base := fun h => hq ((hsmul_base q).mp h)
      have hval := congrArg (fun f : (F ⧸ ZF) →* Equiv.Perm W => (f q) none) hρ_eq
      have hL : (ρ₁ q) none = none := rfl
      have hR : (ρ₂ q) none = some (q • base) := by
        have hτinv : τ⁻¹ none = some base := by
          change (Equiv.swap none (some base)).symm none = some base
          rw [Equiv.symm_swap, Equiv.swap_apply_left]
        have hne_none : some (q • base) ≠ none := Option.some_ne_none _
        have hne_base : some (q • base) ≠ some base := fun h => hq_ne (Option.some.inj h)
        change τ (ρ₁ q (τ⁻¹ none)) = some (q • base)
        rw [hτinv]
        exact Equiv.swap_apply_of_ne_of_ne hne_none hne_base
      rw [hL, hR] at hval; cases hval
    have hH_mul_ZF : ∀ f : F, ∃ h ∈ H, ∃ z ∈ ZF, f = h * z := by
      intro f
      obtain ⟨g, hg⟩ := hπbar_u_surj (QuotientGroup.mk' ZF f)
      have hg' : πbar (u g) = QuotientGroup.mk' ZF f := hg
      have hφ_eq : QuotientGroup.mk' ZF (π (φ g)) = QuotientGroup.mk' ZF f := by
        have h1 : πbar (u g) = QuotientGroup.mk' ZF (π (φ g)) :=
          congrArg (fun m : D →* _ => m (φ g)) hπbar_fst
        rw [← h1, hg']
      have hmemZ : (π (φ g))⁻¹ * f ∈ ZF := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' ZF ((π (φ g))⁻¹ * f) = 1
        rw [map_mul, map_inv, hφ_eq, inv_mul_cancel]
      exact ⟨π (φ g), ⟨g, rfl⟩, (π (φ g))⁻¹ * f, hmemZ, by group⟩
    have hH_norm : H.Normal := by
      constructor
      intro h hh f
      obtain ⟨h₀, hh₀, z, hz, rfl⟩ := hH_mul_ZF f
      have hconj : (h₀ * z) * h * (h₀ * z)⁻¹ = h₀ * h * h₀⁻¹ := by
        calc (h₀ * z) * h * (h₀ * z)⁻¹ = h₀ * (z * h) * z⁻¹ * h₀⁻¹ := by group
          _ = h₀ * (h * z) * z⁻¹ * h₀⁻¹ := by rw [hZF_cent z hz h]
          _ = h₀ * h * h₀⁻¹ := by group
      rw [hconj]
      exact H.mul_mem (H.mul_mem hh₀ hh) (H.inv_mem hh₀)
    let instCommFH : CommGroup (F ⧸ H) :=
      { (inferInstance : Group (F ⧸ H)) with
        mul_comm := fun q₁ q₂ => by
          obtain ⟨f₁, rfl⟩ := QuotientGroup.mk'_surjective H q₁
          obtain ⟨f₂, rfl⟩ := QuotientGroup.mk'_surjective H q₂
          obtain ⟨h₁, hh₁, z₁, hz₁, rfl⟩ := hH_mul_ZF f₁
          obtain ⟨h₂, hh₂, z₂, hz₂, rfl⟩ := hH_mul_ZF f₂
          have hq1 : QuotientGroup.mk' H (h₁ * z₁) = QuotientGroup.mk' H z₁ := by
            have h1 : QuotientGroup.mk' H h₁ = 1 := (QuotientGroup.eq_one_iff h₁).mpr hh₁
            rw [map_mul, h1, one_mul]
          have hq2 : QuotientGroup.mk' H (h₂ * z₂) = QuotientGroup.mk' H z₂ := by
            have h2 : QuotientGroup.mk' H h₂ = 1 := (QuotientGroup.eq_one_iff h₂).mpr hh₂
            rw [map_mul, h2, one_mul]
          rw [hq1, hq2, ← map_mul, ← map_mul, hZF_cent z₁ hz₁ z₂] }
    let qH : F →* F ⧸ H := QuotientGroup.mk' H
    let ηX : X →* F ⧸ H := (qH.comp π).comp (MonoidHom.inl X Z)
    let ηZ : Z →* F ⧸ H := (qH.comp π).comp (MonoidHom.inr X Z)
    let ηX_ab : B →+ Additive (F ⧸ H) :=
      { toFun := fun y => Additive.ofMul (Abelianization.lift ηX (Additive.toMul y))
        map_zero' := by simp
        map_add' := fun y₁ y₂ => by
          change Additive.ofMul (Abelianization.lift ηX (Additive.toMul y₁ * Additive.toMul y₂)) = _
          rw [map_mul]; rfl }
    let ηZ_add : (Fin b → ℤ) →+ Additive (F ⧸ H) :=
      { toFun := fun w => Additive.ofMul (ηZ (fun i => Multiplicative.ofAdd (w i)))
        map_zero' := by
          have h1 : (fun i : Fin b => Multiplicative.ofAdd ((0 : Fin b → ℤ) i)) = (1 : Z) := rfl
          rw [h1, map_one]; rfl
        map_add' := fun w₁ w₂ => by
          have h1 : (fun i : Fin b => Multiplicative.ofAdd ((w₁ + w₂) i)) =
              (fun i => Multiplicative.ofAdd (w₁ i)) * (fun i => Multiplicative.ofAdd (w₂ i)) := by
            funext i; exact ofAdd_add (w₁ i) (w₂ i)
          rw [h1, map_mul]; rfl }
    have hvanish : ηX_ab.comp uA + (ηZ_add.comp eK.toAddMonoidHom).comp r = 0 := by
      apply AddMonoidHom.ext; intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) (Additive.toMul y)
      have hy : y = Additive.ofMul (Abelianization.of g) := by
        change y = Additive.ofMul (QuotientGroup.mk' (commutator G) g); rw [hg]; rfl
      rw [hy]
      have hqφ : qH (π (φ g)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
      have hsplit : φ g = (u g, (1 : Z)) * ((1 : X), v g) := by
        apply Prod.ext
        · change u g = u g * 1; exact (mul_one _).symm
        · change v g = 1 * v g; exact (one_mul _).symm
      rw [hsplit, map_mul, map_mul] at hqφ
      have hηX : Abelianization.lift ηX (Abelianization.of (u g)) = ηX (u g) := by simp
      change Additive.ofMul (Abelianization.lift ηX (Abelianization.of (u g))) +
        Additive.ofMul (ηZ (v g)) = 0
      rw [hηX, ← ofMul_mul]
      exact congrArg Additive.ofMul hqφ
    have hηZ_zero : ηZ_add = 0 := by
      apply AddMonoidHom.ext; intro w
      let k : uA.ker := eK.symm w
      have h0 := congrArg (fun f : A →+ Additive (F ⧸ H) => f k.1) hvanish
      change ηX_ab (uA k.1) + ηZ_add (eK (r k.1)) = 0 at h0
      rw [k.2, map_zero, zero_add, hr k, eK.apply_symm_apply] at h0
      exact h0
    have hZF_le_H : ZF ≤ H := by
      rintro _ ⟨z, rfl⟩
      rw [← QuotientGroup.eq_one_iff]
      have h0 := congrArg (fun f : (Fin b → ℤ) →+ Additive (F ⧸ H) =>
        f (fun i => Multiplicative.toAdd (z i))) hηZ_zero
      have hz : (fun i : Fin b => Multiplicative.ofAdd (Multiplicative.toAdd (z i))) = z := by
        funext i; exact ofAdd_toAdd (z i)
      change Additive.ofMul (ηZ (fun i => Multiplicative.ofAdd (Multiplicative.toAdd (z i)))) = 0 at h0
      rw [hz] at h0
      exact congrArg Additive.toMul h0
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    intro f _
    obtain ⟨h, hh, z, hz, rfl⟩ := hH_mul_ZF f
    exact H.mul_mem hh (hZF_le_H hz)
  intro Q _ _
  have hZ_FG : Group.FG Z := by
    have : Group.FG (Multiplicative ℤ) :=
      Group.fg_iff.mpr ⟨{Multiplicative.ofAdd (1 : ℤ)}, by
        rw [eq_top_iff]; intro z _
        have hz : z = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z) := by
          change z = Multiplicative.ofAdd ((Multiplicative.toAdd z) • (1 : ℤ)); simp
        rw [hz]
        exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _,
        Set.finite_singleton _⟩
    exact group_fg_pi_of_fg
  have : Group.FG D := inferInstance
  have : Finite (D →* Q) := finite_hom_of_fg_finite D Q
  have : Finite (G →* Q) := finite_hom_of_fg_finite G Q
  let _ : Fintype (D →* Q) := Fintype.ofFinite _
  let _ : Fintype (G →* Q) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (D →* Q) = Fintype.card (G →* Q) :=
    Fintype.card_congr (profiniteProdHomEquiv Φ Q)
  refine (Fintype.bijective_iff_injective_and_card (fun ψ : D →* Q => ψ.comp φ)).mpr ⟨?_, hcard_eq⟩
  intro ψ₁ ψ₂ hEq
  let π : D →* (ψ₁.prod ψ₂).range := (ψ₁.prod ψ₂).rangeRestrict
  have hcomp_surj : Function.Surjective (π.comp φ) :=
    hsurj_fin (ψ₁.prod ψ₂).range π (ψ₁.prod ψ₂).rangeRestrict_surjective
  ext d
  obtain ⟨g, hg⟩ := hcomp_surj (π d)
  have hpair : (ψ₁ (φ g), ψ₂ (φ g)) = (ψ₁ d, ψ₂ d) := congrArg Subtype.val hg
  have h1 : ψ₁ (φ g) = ψ₁ d := congrArg Prod.fst hpair
  have h2 : ψ₂ (φ g) = ψ₂ d := congrArg Prod.snd hpair
  have h12 : ψ₁ (φ g) = ψ₂ (φ g) := congrArg (fun m : G →* Q => m g) hEq
  rw [← h1, ← h2, h12]

end AbelianRetractionSetup

/-- **Complete Unconditional Section 3.1 Abelian Retraction & Profinite Five-Lemma Theorem
(Discharging `ProductProfiniteSystem.habelian_retraction`, Paper Lines 482–506):**
Given finitely generated groups `G` and `X`, a homomorphism `u : G →* X`, and an isomorphism of
profinite completions `Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of (X × (Fin b → Multiplicative ℤ)))`
whose projection onto `completion (GrpCat.of X)` equals `profiniteCompletion.map (GrpCat.ofHom u)`:
1. `abMapAdd u : Additive (Abelianization G) →+ Additive (Abelianization X)` is surjective;
2. `(abMapAdd u).ker ≃+ (Fin b → ℤ)` (`∃ eK : (abMapAdd u).ker ≃+ (Fin b → ℤ)`);
3. `(abMapAdd u).ker ↪ Additive (Abelianization G)` splits modulo every `N > 0` AND splits
   integrally (`∃ r : Additive (Abelianization G) →+ (abMapAdd u).ker, ∀ x, r x.1 = x`);
4. For EVERY integral retraction `r`, `u.prod (abRetractHom eK r)` is a concrete Grothendieck
   homomorphism (`IsGrothendieckHom`)! -/
theorem section3_abelian_retraction_full {G X : Type} [Group G] [Group.FG G]
    [Group X] [Group.FG X] {b : ℕ}
    (u : G →* X)
    (Φ : completion (GrpCat.of G) ≅
      completion (GrpCat.of (X × (Fin b → Multiplicative ℤ))))
    (hΦ_fst : Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map
      (GrpCat.ofHom (MonoidHom.fst X (Fin b → Multiplicative ℤ))) =
      ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom u)) :
    Function.Surjective (abMapAdd u) ∧
    ∃ eK : (abMapAdd u).ker ≃+ (Fin b → ℤ),
      (∀ N : ℕ, 0 < N →
        ∃ rN : Additive (Abelianization G) →+
            ((abMapAdd u).ker ⧸ AddSubgroup.map (nsmulAddMonoidHom N) ⊤),
          ∀ x : (abMapAdd u).ker, rN x.1 = QuotientAddGroup.mk x) ∧
      (∃ r : Additive (Abelianization G) →+ (abMapAdd u).ker,
        ∀ x : (abMapAdd u).ker, r x.1 = x) ∧
      (∀ r : Additive (Abelianization G) →+ (abMapAdd u).ker,
        (∀ x : (abMapAdd u).ker, r x.1 = x) →
        IsGrothendieckHom (u.prod (abRetractHom eK r))) := by
  have : Group.FG (Abelianization G) := group_fg_abelianization
  have : Group.FG (Abelianization X) := group_fg_abelianization
  have : Module.Finite ℤ (Additive (Abelianization G)) := module_finite_additive_of_fg
  have : Module.Finite ℤ (Additive (Abelianization X)) := module_finite_additive_of_fg
  have huA_surj : Function.Surjective (abMapAdd u) := by
    apply surjective_of_fg_abelian_dense (abMapAdd u)
    intro p hp q y
    by_cases hq0 : q = 0
    · refine ⟨0, ?_⟩; simp [hq0]
    · have hqu_ne0 : q.comp (abMapAdd u) ≠ 0 := by
        intro h0
        have h1 : profiniteAbHomAddEquiv Φ (ZMod p) (q, 0) =
            profiniteAbHomAddEquiv Φ (ZMod p) 0 := by
          rw [profiniteAbHomAddEquiv_fst u Φ hΦ_fst (ZMod p) q, h0, map_zero]
        exact hq0 (congrArg Prod.fst ((profiniteAbHomAddEquiv Φ (ZMod p)).injective h1))
      have hex : ∃ a0 : Additive (Abelianization G), q (abMapAdd u a0) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hqu_ne0 (AddMonoidHom.ext hall)
      obtain ⟨a0, ha0⟩ := hex
      let _ : Field (ZMod p) := ZMod.instField p
      let c : ZMod p := q y * (q (abMapAdd u a0))⁻¹
      refine ⟨c.val • a0, ?_⟩
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
  obtain ⟨eK⟩ := section3_ker_iso_zpow u huA_surj Φ hΦ_fst
  have hmod : ∀ N : ℕ, 0 < N →
      ∃ rN : Additive (Abelianization G) →+
          ((abMapAdd u).ker ⧸ AddSubgroup.map (nsmulAddMonoidHom N) ⊤),
        ∀ x : (abMapAdd u).ker, rN x.1 = QuotientAddGroup.mk x :=
    fun N hN => section3_mod_retractions u huA_surj Φ hΦ_fst eK N hN
  have hK_tf : ∀ (x : Additive (Abelianization G)), abMapAdd u x = 0 →
      ∀ (n : ℕ), 0 < n → n • x = 0 → x = 0 := by
    intro x hx n hn hnx
    have hkx : n • (⟨x, hx⟩ : (abMapAdd u).ker) = 0 := Subtype.ext hnx
    have he : n • eK ⟨x, hx⟩ = 0 := by rw [← map_nsmul, hkx, map_zero]
    have he0 : eK ⟨x, hx⟩ = 0 := by
      funext i
      have hi : (n : ℤ) * (eK ⟨x, hx⟩ i) = 0 := by
        have h1 := congrFun he i; simpa [nsmul_eq_mul] using h1
      exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))
    exact congrArg Subtype.val (eK.injective (by simpa using he0))
  obtain ⟨r0, hr0⟩ := integral_abelian_retraction_of_mod_retraction (abMapAdd u) huA_surj hK_tf hmod
  exact ⟨huA_surj, eK, hmod, ⟨r0, hr0⟩,
    fun r hr => section3_grothendieck_of_retraction u Φ hΦ_fst eK r hr⟩

end BridsonSeifertProfinite.Proofs
