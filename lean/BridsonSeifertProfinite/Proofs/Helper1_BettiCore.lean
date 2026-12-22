-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### Rational and mod-`p` first Betti numbers of finitely generated groups -/

/-- Structure theorem for the abelianization of a finitely generated group. -/
theorem exists_abelianization_decomposition (X : Type) [Group X] [Group.FG X] :
    ∃ (n : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      Nonempty (Additive (Abelianization X) ≃+ (Fin n →₀ ℤ) × T) := by
  have : Group.FG (Abelianization X) := QuotientGroup.fg _
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (Additive (Abelianization X))
  have hne : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hfin : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) := by
    classical
    exact Finite.of_equiv _ (DirectSum.addEquivProd fun i => ZMod (p i ^ e i)).toEquiv.symm
  exact ⟨n, _, inferInstance, hfin, ⟨f⟩⟩

/-- Homomorphisms into an additive commutative group `K`, computed on a splitting of the
abelianization. -/
noncomputable def homSplitEquiv {X T : Type} [Group X] [AddCommGroup T] {n : ℕ}
    (f : Additive (Abelianization X) ≃+ (Fin n →₀ ℤ) × T) (K : Type) [AddCommGroup K] :
    Additive (X →* Multiplicative K) ≃+ (Fin n → K) × (T →+ K) where
  toFun φ :=
    let φab : Additive (Abelianization X) →+ K :=
      MonoidHom.toAdditiveLeft (Abelianization.lift (Additive.toMul φ))
    (fun i => φab (f.symm (Finsupp.single i 1, 0)),
      φab.comp (f.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))
  invFun u := Additive.ofMul
    ((AddMonoidHom.toMultiplicativeRight
      (((Finsupp.liftAddHom fun i => zmultiplesHom K (u.1 i)).coprod u.2).comp
        f.toAddMonoidHom)).comp Abelianization.of)
  left_inv φ := by
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro x
    set φab : Additive (Abelianization X) →+ K :=
      MonoidHom.toAdditiveLeft (Abelianization.lift (Additive.toMul φ)) with hφab
    have key : ((Finsupp.liftAddHom fun i =>
        zmultiplesHom K (φab (f.symm (Finsupp.single i 1, 0)))).coprod
          (φab.comp (f.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))) =
        φab.comp f.symm.toAddMonoidHom := by
      apply AddMonoidHom.ext
      rintro ⟨v, t⟩
      have hsplit : ((v, t) : (Fin n →₀ ℤ) × T) = (v, 0) + (0, t) := by simp
      rw [hsplit, map_add, map_add]
      congr 1
      · have : (Finsupp.liftAddHom fun i =>
            zmultiplesHom K (φab (f.symm (Finsupp.single i 1, 0)))) =
            (φab.comp f.symm.toAddMonoidHom).comp (AddMonoidHom.inl _ _) := by
          ext i
          simp
        simpa [Prod.mk_zero_zero] using congrArg (fun m => m v) this
      · simp
    change Multiplicative.ofAdd ((((Finsupp.liftAddHom fun i =>
        zmultiplesHom K (φab (f.symm (Finsupp.single i 1, 0)))).coprod
          (φab.comp (f.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))))
        (f (Additive.ofMul (Abelianization.of x)))) = Additive.toMul φ x
    rw [key]
    change Multiplicative.ofAdd (φab (f.symm (f (Additive.ofMul (Abelianization.of x))))) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  right_inv u := by
    have hab : (MonoidHom.toAdditiveLeft (Abelianization.lift
        ((AddMonoidHom.toMultiplicativeRight
          (((Finsupp.liftAddHom fun i => zmultiplesHom K (u.1 i)).coprod u.2).comp
            f.toAddMonoidHom)).comp Abelianization.of))) =
        ((Finsupp.liftAddHom fun i => zmultiplesHom K (u.1 i)).coprod u.2).comp
            f.toAddMonoidHom := by
      apply AddMonoidHom.ext
      intro x
      induction x using Additive.rec with
      | ofMul x =>
        induction x using QuotientGroup.induction_on with
        | H x => rfl
    apply Prod.ext
    · funext i
      change (MonoidHom.toAdditiveLeft (Abelianization.lift
        ((AddMonoidHom.toMultiplicativeRight
          (((Finsupp.liftAddHom fun i => zmultiplesHom K (u.1 i)).coprod u.2).comp
            f.toAddMonoidHom)).comp Abelianization.of))) (f.symm (Finsupp.single i 1, 0)) = u.1 i
      rw [hab]
      simp
    · apply AddMonoidHom.ext
      intro t
      change (MonoidHom.toAdditiveLeft (Abelianization.lift
        ((AddMonoidHom.toMultiplicativeRight
          (((Finsupp.liftAddHom fun i => zmultiplesHom K (u.1 i)).coprod u.2).comp
            f.toAddMonoidHom)).comp Abelianization.of))) (f.symm (0, t)) = u.2 t
      rw [hab]
      simp
  map_add' φ ψ := by
    have hadd : ∀ a : Additive (Abelianization X),
        MonoidHom.toAdditiveLeft (Abelianization.lift (Additive.toMul (φ + ψ))) a =
          MonoidHom.toAdditiveLeft (Abelianization.lift (Additive.toMul φ)) a +
          MonoidHom.toAdditiveLeft (Abelianization.lift (Additive.toMul ψ)) a := by
      intro a
      induction a using Additive.rec with
      | ofMul a =>
        induction a using QuotientGroup.induction_on with
        | H a => rfl
    exact Prod.ext (funext fun i => hadd _) (AddMonoidHom.ext fun t => hadd _)

/-- `rationalB1` and all mod-`p` counts read off from one splitting of the abelianization. -/
theorem exists_betti_count (X : Type) [Group X] [Group.FG X] :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      FiniteDimensional ℚ (HomToRat X) ∧
      ∀ p : ℕ, 0 < p → Nat.card (X →* Multiplicative (ZMod p)) =
        p ^ rationalB1 X * Nat.card (T →+ ZMod p) := by
  obtain ⟨n, T, instT, hT, ⟨f⟩⟩ := exists_abelianization_decomposition X
  have hsub : Subsingleton (T →+ ℚ) := by
    refine ⟨fun a b => AddMonoidHom.ext fun t => ?_⟩
    have hz : ∀ c : T →+ ℚ, c t = 0 := fun c => by
      have h1 : Nat.card T • c t = 0 := by rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
      exact (smul_eq_zero.mp h1).resolve_left Nat.card_pos.ne'
    rw [hz a, hz b]
  let e₀ : HomToRat X ≃+ (Fin n → ℚ) :=
    (homSplitEquiv f ℚ).trans
      { toFun := Prod.fst
        invFun := fun v => (v, 0)
        left_inv := fun v => Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  let e₁ : HomToRat X ≃ₗ[ℚ] (Fin n → ℚ) :=
    { e₀ with map_smul' := (AddMonoidHom.toRatLinearMap e₀.toAddMonoidHom).map_smul' }
  have hrank : rationalB1 X = n := by
    unfold rationalB1
    rw [e₁.finrank_eq, Module.finrank_fin_fun]
  refine ⟨T, instT, hT, Module.Finite.equiv e₁.symm, fun p hp => ?_⟩
  have : NeZero p := ⟨hp.ne'⟩
  rw [hrank, Nat.card_congr (Additive.ofMul.trans (homSplitEquiv f (ZMod p)).toEquiv), Nat.card_prod,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem finite_hom_zmod (X : Type) [Group X] [Group.FG X] (p : ℕ) (hp : 0 < p) :
    Finite (X →* Multiplicative (ZMod p)) := by
  obtain ⟨T, _, _, _, hcard⟩ := exists_betti_count X
  have : NeZero p := ⟨hp.ne'⟩
  have : Finite (T →+ ZMod p) := Finite.of_injective (fun g => (g : T → ZMod p)) DFunLike.coe_injective
  exact Nat.finite_of_card_ne_zero
    (by rw [hcard p hp]; exact mul_ne_zero (pow_ne_zero _ hp.ne') Nat.card_pos.ne')

theorem rationalB1_le_of_hom_zmod_two_card (X : Type) [Group X] [Group.FG X]
    (b2 : ℕ) (hb2 : Nat.card (X →* Multiplicative (ZMod 2)) = 2 ^ b2) :
    rationalB1 X ≤ b2 := by
  obtain ⟨T, _, _, _, hcard⟩ := exists_betti_count X
  have : Finite (T →+ ZMod 2) := Finite.of_injective (fun g => (g : T → ZMod 2)) DFunLike.coe_injective
  have h1 := hcard 2 (by omega)
  rw [hb2] at h1
  refine (Nat.pow_le_pow_iff_right (a := 2) (by omega)).mp ?_
  rw [h1]
  exact Nat.le_mul_of_pos_right _ Nat.card_pos

/-- If every mod-`p` count for `Y` is at most that for `X`, then `b₁(Y; ℚ) ≤ b₁(X; ℚ)`. -/
theorem rationalB1_le_of_hom_zmod_card_le (X Y : Type) [Group X] [Group.FG X]
    [Group Y] [Group.FG Y]
    (h : ∀ p : ℕ, p.Prime →
      Nat.card (Y →* Multiplicative (ZMod p)) ≤ Nat.card (X →* Multiplicative (ZMod p))) :
    rationalB1 Y ≤ rationalB1 X := by
  obtain ⟨S, _, _, _, hS⟩ := exists_betti_count X
  obtain ⟨T, _, _, _, hT⟩ := exists_betti_count Y
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (Nat.card S + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hsub : Subsingleton (S →+ ZMod p) := by
    refine ⟨fun a b => AddMonoidHom.ext fun t => ?_⟩
    have hz : ∀ c : S →+ ZMod p, c t = 0 := fun c => by
      have h1 : Nat.card S • c t = 0 := by rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
      rw [nsmul_eq_mul] at h1
      refine (mul_eq_zero.mp h1).resolve_left fun h0 => ?_
      have := Nat.le_of_dvd Nat.card_pos ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      omega
    rw [hz a, hz b]
  have : Finite (T →+ ZMod p) := Finite.of_injective (fun g => (g : T → ZMod p)) DFunLike.coe_injective
  have hle := h p hp
  have hS1 : Nat.card (S →+ ZMod p) = 1 := Nat.card_unique
  rw [hS p hp.pos, hT p hp.pos, hS1, mul_one] at hle
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (le_trans (Nat.le_mul_of_pos_right _ Nat.card_pos) hle)

theorem rationalB1_le_of_surjective {X Y : Type} [Group X] [Group.FG X] [Group Y]
    (φ : X →* Y) (hφ : Function.Surjective φ) : rationalB1 Y ≤ rationalB1 X := by
  have : Group.FG Y := Group.fg_of_surjective hφ
  refine rationalB1_le_of_hom_zmod_card_le X Y fun p hp => ?_
  have := finite_hom_zmod X p hp.pos
  refine Nat.card_le_card_of_injective (fun g : Y →* Multiplicative (ZMod p) => g.comp φ) ?_
  intro a b hab
  exact (MonoidHom.cancel_right hφ).mp hab

theorem exists_hom_zmod_two_card (X : Type) [Group X] [Group.FG X] :
    ∃ b : ℕ, Nat.card (X →* Multiplicative (ZMod 2)) = 2 ^ b := by
  have := finite_hom_zmod X 2 (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPGroup.iff_card.mp fun g => ⟨1, ?_⟩
  apply MonoidHom.ext
  intro x
  rw [pow_one, MonoidHom.pow_apply, MonoidHom.one_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, two_nsmul]
  exact CharTwo.add_self_eq_zero _

end BridsonSeifertProfinite.Proofs
