-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Section5
public import BridsonSeifertProfinite.Proofs.BoundaryPresentedCore
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import BridsonSeifertProfinite.Proofs.Section4Main
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Closing Section 5 (Theorem 5.1 — Boundary Seifert Rigidity) &
Section 4.2 `S² × ℝ` Infinite Dihedral Rigidity -/

/-! #### Matching a homomorphism to a finite group through all finite quotients -/

/-- The pairs `(χ, f)` and `(χK, ψ)` have the same joint image in `C × Q`. -/
private def SameJointImage {G K C Q : Type} [Group G] [Group K] [Group C] [Group Q]
    (χ : G →* C) (χK : K →* C) (f : G →* Q) (ψ : K →* Q) : Prop :=
  ∀ (q : Q) (c : C), (∃ g, f g = q ∧ χ g = c) ↔ (∃ k, ψ k = q ∧ χK k = c)

private lemma SameJointImage.comp {G K C Q R : Type} [Group G] [Group K] [Group C] [Group Q]
    [Group R] {χ : G →* C} {χK : K →* C} {f : G →* Q} {ψ : K →* Q}
    (h : SameJointImage χ χK f ψ) (r : Q →* R) :
    SameJointImage χ χK (r.comp f) (r.comp ψ) := by
  intro q c
  constructor
  · rintro ⟨g, rfl, hc⟩
    obtain ⟨k, hk, hkc⟩ := (h (f g) c).mp ⟨g, rfl, hc⟩
    exact ⟨k, congrArg r hk, hkc⟩
  · rintro ⟨k, rfl, hc⟩
    obtain ⟨g, hg, hgc⟩ := (h (ψ k) c).mpr ⟨k, rfl, hc⟩
    exact ⟨g, congrArg r hg, hgc⟩

/-- Groups with the same finite quotients have a common finite quotient through which all
homomorphisms to a given finite group factor, on both sides. -/
private lemma exists_common_finite_quotient {G K : Type} [Group G] [Group K]
    [Group.FG G] [Group.FG K] (hsame : HasSameFiniteQuotientSet G K)
    (P : Type) [Group P] [Finite P] :
    ∃ (R : Type) (_ : Group R) (F : G →* R) (Ψ : K →* R),
      Function.Surjective F ∧ Function.Surjective Ψ ∧
      (∀ f : G →* P, ∃ c : R →* P, f = c.comp F) ∧
      (∀ ψ : K →* P, ∃ c : R →* P, ψ = c.comp Ψ) := by
  have : Finite (G →* P) := finite_hom_of_fg_finite G P
  have : Finite (K →* P) := finite_hom_of_fg_finite K P
  let ev : G →* ((G →* P) → P) :=
    { toFun := fun a φ => φ a
      map_one' := by funext φ; simp
      map_mul' := fun a₁ a₂ => by funext φ; simp }
  have : Finite ev.range := inferInstance
  obtain ⟨Ψ, hΨ⟩ := (hsame ev.range).mp ⟨ev.rangeRestrict, ev.rangeRestrict_surjective⟩
  have h1 : ∀ f : G →* P, ∃ c : ev.range →* P, f = c.comp ev.rangeRestrict := fun f =>
    ⟨(Pi.evalMonoidHom (fun _ : G →* P => P) f).comp ev.range.subtype, by ext g; rfl⟩
  have : Finite (ev.range →* P) := Finite.of_injective _ DFunLike.coe_injective
  refine ⟨ev.range, inferInstance, ev.rangeRestrict, Ψ, ev.rangeRestrict_surjective, hΨ, h1, ?_⟩
  have hinj : Function.Injective (fun c : ev.range →* P => c.comp Ψ) :=
    fun c₁ c₂ h => (MonoidHom.cancel_right hΨ).mp h
  have hcard : Nat.card (K →* P) ≤ Nat.card (ev.range →* P) := by
    rw [← hom_card_eq_of_same_finite_quotient_set hsame P]
    exact Nat.card_le_card_of_surjective (fun c : ev.range →* P => c.comp ev.rangeRestrict)
      (fun f => let ⟨c, hc⟩ := h1 f; ⟨c, hc.symm⟩)
  intro ψ
  obtain ⟨c, hc⟩ := (hinj.bijective_of_nat_card_le hcard).2 ψ
  exact ⟨c, hc.symm⟩

private lemma exists_match_at {G K C : Type} [Group G] [Group K] [Group C] [Finite C]
    [Group.FG G] [Group.FG K] (hsame : HasSameFiniteQuotientSet G K) (χK : K →* C)
    (Q : Type) [Group Q] [Finite Q] :
    ∃ χ : G →* C, (∀ f : G →* Q, ∃ ψ : K →* Q, SameJointImage χ χK f ψ) ∧
      (∀ ψ : K →* Q, ∃ f : G →* Q, SameJointImage χ χK f ψ) := by
  obtain ⟨R, _, F, Ψ, hF, hΨ, hG, hK⟩ := exists_common_finite_quotient hsame (Q × C)
  obtain ⟨c, hc⟩ := hK ((1 : K →* Q).prod χK)
  let c' : R →* C := (MonoidHom.snd Q C).comp c
  have hχK : χK = c'.comp Ψ := by
    ext k; exact congrArg Prod.snd (DFunLike.congr_fun hc k)
  have key : ∀ d : R →* Q, SameJointImage (c'.comp F) χK (d.comp F) (d.comp Ψ) := by
    intro d q e
    rw [hχK]
    constructor
    · rintro ⟨g, rfl, rfl⟩
      obtain ⟨k, hk⟩ := hΨ (F g)
      exact ⟨k, by simp [hk], by simp [hk]⟩
    · rintro ⟨k, rfl, rfl⟩
      obtain ⟨g, hg⟩ := hF (Ψ k)
      exact ⟨g, by simp [hg], by simp [hg]⟩
  refine ⟨c'.comp F, fun f => ?_, fun ψ => ?_⟩
  · obtain ⟨d, hd⟩ := hG (f.prod 1)
    have hf : f = ((MonoidHom.fst Q C).comp d).comp F := by
      ext g; exact congrArg Prod.fst (DFunLike.congr_fun hd g)
    exact ⟨((MonoidHom.fst Q C).comp d).comp Ψ, by rw [hf]; exact key _⟩
  · obtain ⟨d, hd⟩ := hK (ψ.prod 1)
    have hf : ψ = ((MonoidHom.fst Q C).comp d).comp Ψ := by
      ext g; exact congrArg Prod.fst (DFunLike.congr_fun hd g)
    exact ⟨((MonoidHom.fst Q C).comp d).comp F, by rw [hf]; exact key _⟩

/-- Compactness: a homomorphism `χK : K →* C` to a finite group is matched by a single
`χ : G →* C` compatibly with every finite quotient, in both directions. -/
private lemma exists_match {G K C : Type} [Group G] [Group K] [Group C] [Finite C]
    [Group.FG G] [Group.FG K] (hsame : HasSameFiniteQuotientSet G K) (χK : K →* C) :
    ∃ χ : G →* C, ∀ (Q : Type) [Group Q] [Finite Q],
      (∀ f : G →* Q, ∃ ψ : K →* Q, SameJointImage χ χK f ψ) ∧
      (∀ ψ : K →* Q, ∃ f : G →* Q, SameJointImage χ χK f ψ) := by
  by_contra hno
  have hbad : ∀ χ : G →* C, ∃ (Q : Type) (_ : Group Q) (_ : Finite Q),
      ¬ ((∀ f : G →* Q, ∃ ψ : K →* Q, SameJointImage χ χK f ψ) ∧
        (∀ ψ : K →* Q, ∃ f : G →* Q, SameJointImage χ χK f ψ)) := by
    intro χ
    by_contra h
    refine hno ⟨χ, fun Q _ _ => ?_⟩
    by_contra h'
    exact h ⟨Q, _, ‹_›, h'⟩
  choose Qb iG iF hQ using hbad
  have : Finite (G →* C) := finite_hom_of_fg_finite G C
  obtain ⟨χ, h1, h2⟩ := exists_match_at hsame χK (∀ χ, Qb χ)
  have hret : ∀ {H : Type} [Group H] (f : H →* Qb χ),
      (Pi.evalMonoidHom Qb χ).comp ((MonoidHom.mulSingle Qb χ).comp f) = f := by
    intro H _ f; ext x; simp
  refine hQ χ ⟨fun f => ?_, fun ψ => ?_⟩
  · obtain ⟨ψ, hψ⟩ := h1 ((MonoidHom.mulSingle Qb χ).comp f)
    have := hψ.comp (Pi.evalMonoidHom Qb χ)
    rw [hret] at this
    exact ⟨_, this⟩
  · obtain ⟨f, hf⟩ := h2 ((MonoidHom.mulSingle Qb χ).comp ψ)
    have := hf.comp (Pi.evalMonoidHom Qb χ)
    rw [hret] at this
    exact ⟨_, this⟩

private lemma SameJointImage.symm {G K C Q : Type} [Group G] [Group K] [Group C] [Group Q]
    {χ : G →* C} {χK : K →* C} {f : G →* Q} {ψ : K →* Q}
    (h : SameJointImage χ χK f ψ) : SameJointImage χK χ ψ f := fun q c => (h q c).symm

/-- Finite quotients of `χ.ker` are finite quotients of the matched kernel `χK.ker`. -/
private lemma ker_quotient_transfer {G K C : Type} [Group G] [Group K] [Group C] [Finite C]
    (χ : G →* C) (χK : K →* C)
    (h : ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q), ∃ ψ : K →* Q, SameJointImage χ χK f ψ)
    (Q : Type) [Group Q] [Finite Q] (q : χ.ker →* Q) (hq : Function.Surjective q) :
    ∃ q' : χK.ker →* Q, Function.Surjective q' := by
  let M : Subgroup G := q.ker.map χ.ker.subtype
  have hM : M.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  have : Finite (G ⧸ M.normalCore) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨ψ, hψ⟩ := h (G ⧸ M.normalCore) (QuotientGroup.mk' M.normalCore)
  have hex : ∀ k : χK.ker, ∃ g : χ.ker, QuotientGroup.mk' M.normalCore g.1 = ψ k.1 := by
    intro k
    obtain ⟨g, hg, hgc⟩ := (hψ (ψ k.1) 1).mpr ⟨k.1, rfl, k.2⟩
    exact ⟨⟨g, hgc⟩, hg⟩
  choose s hs using hex
  have hwell : ∀ g₁ g₂ : χ.ker, QuotientGroup.mk' M.normalCore g₁.1 =
      QuotientGroup.mk' M.normalCore g₂.1 → q g₁ = q g₂ := by
    intro g₁ g₂ hg
    have h1 : (g₁.1)⁻¹ * g₂.1 ∈ M := M.normalCore_le (QuotientGroup.eq.mp hg)
    obtain ⟨x, hx, hxe⟩ := h1
    have h2 : x = g₁⁻¹ * g₂ := Subtype.ext hxe
    have h3 : q (g₁⁻¹ * g₂) = 1 := h2 ▸ hx
    rw [map_mul, map_inv, inv_mul_eq_one] at h3
    exact h3
  refine ⟨MonoidHom.mk' (fun k => q (s k)) (fun a b => ?_), fun x => ?_⟩
  · rw [← map_mul]
    apply hwell
    rw [hs, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hs, hs]
  · obtain ⟨g, rfl⟩ := hq x
    obtain ⟨k, hk, hkc⟩ := (hψ (QuotientGroup.mk' M.normalCore g.1) 1).mp ⟨g.1, rfl, g.2⟩
    exact ⟨⟨k, hkc⟩, hwell _ _ ((hs ⟨k, hkc⟩).trans hk)⟩

private lemma isResiduallyFinite_subgroup {G : Type} [Group G] (hG : IsResiduallyFinite G)
    (L : Subgroup G) : IsResiduallyFinite L := by
  intro g hg
  obtain ⟨Q, iQ, fQ, φ, hφ⟩ := hG g.1 (fun h => hg (Subtype.ext h))
  exact ⟨Q, iQ, fQ, φ.comp L.subtype, hφ⟩

/-- The matched kernel is free abelian of rank `r` when the model kernel is. -/
private lemma ker_iso_zpow {G K C : Type} [Group G] [Group K] [Group C] [Finite C] [Group.FG G]
    (hG_RF : IsResiduallyFinite G) (χ : G →* C) (χK : K →* C)
    (h : ∀ (Q : Type) [Group Q] [Finite Q],
      (∀ f : G →* Q, ∃ ψ : K →* Q, SameJointImage χ χK f ψ) ∧
      (∀ ψ : K →* Q, ∃ f : G →* Q, SameJointImage χ χK f ψ))
    (r : ℕ) (e : (Fin r → Multiplicative ℤ) ≃* χK.ker) :
    Nonempty (χ.ker ≃* (Fin r → Multiplicative ℤ)) := by
  have : Group.FG χ.ker := Subgroup.fg_of_index_ne_zero χ.ker
  apply iso_zpow_of_sameFiniteQuotientSet_zpow χ.ker (isResiduallyFinite_subgroup hG_RF _) r
  intro Q _ _
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨q', hq'⟩ := ker_quotient_transfer χ χK (fun Q _ _ => (h Q).1) Q q hq
    exact ⟨q'.comp e.toMonoidHom, hq'.comp e.surjective⟩
  · rintro ⟨q, hq⟩
    refine ker_quotient_transfer χK χ (fun Q _ _ ψ => ?_) Q
      (q.comp e.symm.toMonoidHom) (hq.comp e.symm.surjective)
    obtain ⟨f, hf⟩ := (h Q).2 ψ
    exact ⟨f, hf.symm⟩

/-! #### Normal forms under an inversion relation -/

private lemma inversion_conj {H : Type*} [Group H] {α β : H} (h : β * α * β⁻¹ = α⁻¹) (m : ℤ) :
    β * α ^ m = α ^ (-m) * β := by
  have h1 : β * α ^ m * β⁻¹ = (β * α * β⁻¹) ^ m := by simp
  rw [h, inv_zpow, ← zpow_neg] at h1
  rw [← h1]; group

private lemma inversion_sq_comm {H : Type*} [Group H] {α β : H} (h : β * α * β⁻¹ = α⁻¹) (m n : ℤ) :
    β ^ (2 * n) * α ^ m = α ^ m * β ^ (2 * n) := by
  have h2 : Commute (β ^ (2 : ℤ)) α := by
    have h3 := inversion_conj h 1
    have h4 := inversion_conj h (-1)
    simp only [zpow_one, zpow_neg, inv_inv] at h3 h4
    change β ^ (2 : ℤ) * α = α * β ^ (2 : ℤ)
    rw [zpow_two, mul_assoc, h3, ← mul_assoc, h4, mul_assoc]
  rw [zpow_mul]
  exact (h2.zpow_zpow n m).eq

private lemma inversion_mul_even {H : Type*} [Group H] {α β : H} (h : β * α * β⁻¹ = α⁻¹)
    (m n m' n' : ℤ) :
    α ^ m * β ^ (2 * n) * (α ^ m' * β ^ n') = α ^ (m + m') * β ^ (2 * n + n') := by
  calc α ^ m * β ^ (2 * n) * (α ^ m' * β ^ n')
      = α ^ m * (β ^ (2 * n) * α ^ m') * β ^ n' := by group
    _ = α ^ (m + m') * β ^ (2 * n + n') := by rw [inversion_sq_comm h]; group

private lemma inversion_mul_odd {H : Type*} [Group H] {α β : H} (h : β * α * β⁻¹ = α⁻¹)
    (m n m' n' : ℤ) :
    α ^ m * β ^ (2 * n + 1) * (α ^ m' * β ^ n') = α ^ (m - m') * β ^ (2 * n + 1 + n') := by
  calc α ^ m * β ^ (2 * n + 1) * (α ^ m' * β ^ n')
      = α ^ m * (β ^ (2 * n) * (β * α ^ m')) * β ^ n' := by group
    _ = α ^ m * (β ^ (2 * n) * α ^ (-m')) * β * β ^ n' := by rw [inversion_conj h]; group
    _ = α ^ (m - m') * β ^ (2 * n + 1 + n') := by rw [inversion_sq_comm h]; group

private lemma inversion_mul {H : Type*} [Group H] {α β : H} (h : β * α * β⁻¹ = α⁻¹)
    (m n m' n' : ℤ) :
    α ^ m * β ^ n * (α ^ m' * β ^ n') = α ^ (m + if Even n then m' else -m') * β ^ (n + n') := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [inversion_mul_even h, ite_eq_left (even_two_mul k)]
  · rw [inversion_mul_odd h, ite_eq_right (by simp), sub_eq_add_neg]

/-- Universal property of `ℤ ⋉_{-1} ℤ`. -/
private lemma splitInversion_lift {K H : Type*} [Group K] [Group H] (S : IsSplitInversionZByZ K)
    (α β : H) (h : β * α * β⁻¹ = α⁻¹) :
    ∃ φ : K →* H, ∀ m n : ℤ, φ (S.a ^ m * S.b ^ n) = α ^ m * β ^ n := by
  let e : ℤ × ℤ ≃ K := Equiv.ofBijective (fun p : ℤ × ℤ => S.a ^ p.1 * S.b ^ p.2) S.hbij
  have he : ∀ m n : ℤ, S.a ^ m * S.b ^ n = e (m, n) := fun m n => rfl
  refine ⟨MonoidHom.mk' (fun k => α ^ (e.symm k).1 * β ^ (e.symm k).2) ?_, ?_⟩
  · intro x y
    obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨m', n'⟩, rfl⟩ := e.surjective y
    rw [← he, ← he, inversion_mul S.hconj, he, he, he]
    simp only [Equiv.symm_apply_apply]
    rw [inversion_mul h]
  · intro m n
    simp [he]

private lemma dihedral_mul {H : Type*} [Group H] {α β : H} (hs : β ^ 2 = 1)
    (h : β * α * β⁻¹ = α⁻¹) (m m' : ℤ) (j j' : Bool) :
    (α ^ m * if j then β else 1) * (α ^ m' * if j' then β else 1) =
      α ^ (m + if j then -m' else m') * if xor j j' then β else 1 := by
  have hc := inversion_conj h m'
  have hbb : β * β = 1 := by rw [← sq, hs]
  cases j <;> cases j' <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    ite_true, ite_false, mul_one, Bool.false_eq_true, zpow_add, mul_assoc]
  · rw [hc]
  · rw [← mul_assoc β, hc, mul_assoc, hbb, mul_one]

/-- Universal property of the infinite dihedral group. -/
private lemma dihedral_lift {K H : Type*} [Group K] [Group H] (S : IsInfiniteDihedral K)
    (α β : H) (hs : β ^ 2 = 1) (h : β * α * β⁻¹ = α⁻¹) :
    ∃ φ : K →* H, ∀ (m : ℤ) (j : Bool),
      φ (S.t ^ m * if j then S.s else 1) = α ^ m * if j then β else 1 := by
  let e : ℤ × Bool ≃ K :=
    Equiv.ofBijective (fun p : ℤ × Bool => S.t ^ p.1 * if p.2 then S.s else 1) S.hbij
  have he : ∀ (m : ℤ) (j : Bool), (S.t ^ m * if j then S.s else 1) = e (m, j) := fun m n => rfl
  refine ⟨MonoidHom.mk' (fun k => α ^ (e.symm k).1 * if (e.symm k).2 then β else 1) ?_, ?_⟩
  · intro x y
    obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨m', n'⟩, rfl⟩ := e.surjective y
    rw [← he, ← he, dihedral_mul S.hs_sq S.hconj, he, he, he]
    simp only [Equiv.symm_apply_apply]
    rw [dihedral_mul hs h]
  · intro m n
    rw [he]
    simp only [MonoidHom.mk'_apply, Equiv.symm_apply_apply]

/-! #### Involutions of `ℤ²` that are trivial modulo two -/

/-- A nontrivial involution of `ℤ²` that is trivial modulo two and has a nonzero fixed vector is
diagonalizable with eigenvalues `-1` and `1`. -/
private lemma involution_split (σ : (Fin 2 → ℤ) →+ (Fin 2 → ℤ)) (hσ : ∀ v, σ (σ v) = v)
    (hmod : ∀ v, ∃ w, σ v = v + w + w) (hne : ∃ v, σ v ≠ v) (hfix : ∃ v, v ≠ 0 ∧ σ v = v) :
    ∃ u w, u ≠ 0 ∧ σ u = -u ∧ σ w = w ∧ (∀ v, σ v = v → ∃ j : ℤ, v = j • w) ∧
      (∀ v, ∃ i j : ℤ, v = i • u + j • w) := by
  let P : Submodule ℤ (Fin 2 → ℤ) := LinearMap.ker (σ.toIntLinearMap + LinearMap.id)
  let Q : Submodule ℤ (Fin 2 → ℤ) := LinearMap.ker (σ.toIntLinearMap - LinearMap.id)
  have hP : ∀ v, v ∈ P ↔ σ v = -v := fun v => by
    change σ v + v = 0 ↔ _
    exact add_eq_zero_iff_eq_neg
  have hQ : ∀ v, v ∈ Q ↔ σ v = v := fun v => by
    change σ v - v = 0 ↔ _
    exact sub_eq_zero
  have hself : ∀ v : Fin 2 → ℤ, v = -v → v = 0 := fun v hv => by
    funext i
    have := congrFun hv i
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    omega
  have hsplit : ∀ v, ∃ x ∈ P, ∃ y ∈ Q, x + y = v := by
    intro v
    obtain ⟨w, hw⟩ := hmod v
    have h1 : σ w = -w := by
      have h2 := hσ v
      rw [hw, map_add, map_add, hw] at h2
      funext i
      have := congrFun h2 i
      simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
      omega
    refine ⟨-w, (hP _).mpr (by rw [map_neg, h1]), v + w, (hQ _).mpr ?_, by abel⟩
    rw [map_add, h1, hw]; abel
  have hcompl : IsCompl P Q := by
    refine ⟨Submodule.disjoint_def.mpr fun x hx hx' => ?_, ?_⟩
    · exact hself x (((hQ x).mp hx').symm.trans ((hP x).mp hx))
    · exact Submodule.codisjoint_iff_exists_add_eq.mpr fun v => by
        obtain ⟨x, hx, y, hy, hxy⟩ := hsplit v
        exact ⟨x, y, hx, hy, hxy⟩
  have hrank : Module.finrank ℤ P + Module.finrank ℤ Q = 2 := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl P Q hcompl).finrank_eq]
    simp
  have hPpos : 0 < Module.finrank ℤ P := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨x, hx, y, hy, hxy⟩ := hsplit v
    have : Nontrivial P := ⟨⟨x, hx⟩, 0, fun h => hv (by
      have h0 : x = 0 := congrArg Subtype.val h
      rw [← hxy, h0, zero_add]; exact (hQ y).mp hy)⟩
    exact Module.finrank_pos
  have hQpos : 0 < Module.finrank ℤ Q := by
    obtain ⟨v, hv, hv'⟩ := hfix
    have : Nontrivial Q := ⟨⟨v, (hQ v).mpr hv'⟩, 0, fun h => hv (congrArg Subtype.val h)⟩
    exact Module.finrank_pos
  obtain ⟨bP⟩ := (finrank_eq_one_iff (K := ℤ) (V := P) Unit).mp (by omega)
  obtain ⟨bQ⟩ := (finrank_eq_one_iff (K := ℤ) (V := Q) Unit).mp (by omega)
  have hgP : ∀ x ∈ P, ∃ i : ℤ, x = i • (bP ()).1 := fun x hx =>
    ⟨bP.repr ⟨x, hx⟩ (), by
      have := bP.sum_repr ⟨x, hx⟩
      simpa using (congrArg Subtype.val this).symm⟩
  have hgQ : ∀ x ∈ Q, ∃ i : ℤ, x = i • (bQ ()).1 := fun x hx =>
    ⟨bQ.repr ⟨x, hx⟩ (), by
      have := bQ.sum_repr ⟨x, hx⟩
      simpa using (congrArg Subtype.val this).symm⟩
  refine ⟨(bP ()).1, (bQ ()).1, fun h => bP.ne_zero () (Subtype.ext h), (hP _).mp (bP ()).2,
    (hQ _).mp (bQ ()).2, fun v hv => hgQ v ((hQ v).mpr hv), fun v => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hsplit v
  obtain ⟨i, hi⟩ := hgP x hx
  obtain ⟨j, hj⟩ := hgQ y hy
  exact ⟨i, j, by rw [← hxy, ← hi, ← hj]⟩

private lemma c2_eq_of_ne_one {x y : Multiplicative (ZMod 2)} (hx : x ≠ 1) (hy : y ≠ 1) :
    x = y := by
  revert x y; decide

/-- Recognition of `ℤ ⋉_{-1} ℤ` from an index-two subgroup isomorphic to `ℤ²` on which the outer
elements act trivially modulo two and nontrivially, with no outer element of order two. -/
private lemma splitInversion_of_index_two {G : Type} [Group G]
    (χ : G →* Multiplicative (ZMod 2)) (e : χ.ker ≃* (Fin 2 → Multiplicative ℤ))
    (g : G) (hg : χ g ≠ 1)
    (hsq : ∀ x : G, χ x ≠ 1 → x ^ 2 ≠ 1)
    (hne : ∃ x : G, χ x = 1 ∧ g * x ≠ x * g)
    (hmod : ∀ x : G, χ x = 1 → ∃ y : G, χ y = 1 ∧ g * x * g⁻¹ = x * y * y) :
    Nonempty (IsSplitInversionZByZ G) := by
  let ι : Multiplicative (Fin 2 → ℤ) →* G :=
    χ.ker.subtype.comp (e.symm.toMonoidHom.comp
      { toFun := fun v i => Multiplicative.ofAdd (Multiplicative.toAdd v i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl })
  let j : (Fin 2 → ℤ) → G := fun v => ι (Multiplicative.ofAdd v)
  have jadd : ∀ v w, j (v + w) = j v * j w := fun v w => map_mul ι _ _
  have jzero : j 0 = 1 := map_one ι
  have jneg : ∀ v, j (-v) = (j v)⁻¹ := fun v => map_inv ι _
  have jzsmul : ∀ (n : ℤ) v, j (n • v) = j v ^ n := fun n v => map_zpow ι _ n
  have jinj : Function.Injective j := by
    intro v w h
    have h1 := e.symm.injective (Subtype.ext h)
    funext i
    exact congrArg Multiplicative.toAdd (congrFun h1 i)
  have jker : ∀ v, χ (j v) = 1 := fun v => (e.symm _).2
  have jsurj : ∀ x, χ x = 1 → ∃ v, j v = x := by
    intro x hx
    refine ⟨fun i => Multiplicative.toAdd (e ⟨x, hx⟩ i), ?_⟩
    change (e.symm (e ⟨x, hx⟩)).1 = x
    rw [e.symm_apply_apply]
  have hconjker : ∀ v, χ (g * j v * g⁻¹) = 1 := fun v => by
    rw [map_mul, map_mul, jker, mul_one, ← map_mul, mul_inv_cancel, map_one]
  choose s hs using fun v => jsurj _ (hconjker v)
  let σ : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) := AddMonoidHom.mk' s fun v w => jinj (by
    rw [hs, jadd, jadd, hs, hs]; group)
  have hσ : ∀ v, j (σ v) = g * j v * g⁻¹ := hs
  have hg2 : χ (g ^ 2) = 1 := by
    rw [map_pow]; revert hg; generalize χ g = c; revert c; decide
  obtain ⟨v₀, hv₀⟩ := jsurj _ hg2
  have hcommL : ∀ v w, j v * j w = j w * j v := fun v w => by rw [← jadd, ← jadd, add_comm]
  obtain ⟨u, w, hu0, hu, hw, hwgen, hspan⟩ := involution_split σ
    (fun v => jinj (by
      rw [hσ, hσ]
      calc g * (g * j v * g⁻¹) * g⁻¹ = g ^ 2 * j v * (g ^ 2)⁻¹ := by
            simp only [sq, mul_inv_rev, mul_assoc]
        _ = j v := by rw [← hv₀, hcommL]; group))
    (fun v => by
      obtain ⟨y, hy, hxy⟩ := hmod (j v) (jker v)
      obtain ⟨w, rfl⟩ := jsurj y hy
      exact ⟨w, jinj (by rw [hσ, hxy, jadd, jadd])⟩)
    (by
      obtain ⟨x, hx, hxg⟩ := hne
      obtain ⟨v, rfl⟩ := jsurj x hx
      refine ⟨v, fun h => hxg ?_⟩
      have h1 := hσ v
      rw [h] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1.symm)
    ⟨v₀, fun h => hsq g hg (by rw [← hv₀, h, jzero]), jinj (by rw [hσ, hv₀]; group)⟩
  -- adjust `g` so that its square generates the fixed subgroup
  have hv₀fix : σ v₀ = v₀ := jinj (by rw [hσ, hv₀]; group)
  obtain ⟨k, hk⟩ := hwgen v₀ hv₀fix
  have hgw : g * j w = j w * g := by
    have h1 := hσ w
    rw [hw] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1.symm
  have hadj : ∀ n : ℤ, (g * j w ^ n) ^ 2 = j w ^ (k + 2 * n) := by
    intro n
    have hc : j w ^ n * g = g * j w ^ n := (((show Commute g (j w) from hgw).zpow_right n).eq).symm
    calc (g * j w ^ n) ^ 2 = g * (j w ^ n * g) * j w ^ n := by rw [sq]; group
      _ = g ^ 2 * j w ^ n * j w ^ n := by rw [hc]; simp only [sq, mul_assoc]
      _ = j w ^ (k + 2 * n) := by rw [← hv₀, hk, jzsmul, ← zpow_add, ← zpow_add]; congr 1; ring
  have hχadj : ∀ n : ℤ, χ (g * j w ^ n) = χ g := fun n => by
    rw [map_mul, map_zpow, jker, one_zpow, mul_one]
  have hkodd : ∃ n : ℤ, k = 2 * n + 1 := by
    rcases Int.even_or_odd' k with ⟨n, h | h⟩
    · refine absurd (hadj (-n)) ?_
      rw [h, show 2 * n + 2 * -n = 0 by ring, zpow_zero]
      exact hsq _ (by rw [hχadj]; exact hg)
    · exact ⟨n, h⟩
  obtain ⟨n, rfl⟩ := hkodd
  let b : G := g * j w ^ (-n)
  have hb2 : b ^ (2 : ℤ) = j w := by
    have h1 := hadj (-n)
    rw [show 2 * n + 1 + 2 * -n = 1 by ring, zpow_one] at h1
    exact_mod_cast h1
  have hχb : χ b ≠ 1 := by rw [hχadj]; exact hg
  have hconj : b * j u * b⁻¹ = (j u)⁻¹ := by
    have h1 := hσ u
    rw [hu, jneg] at h1
    have h2 : j w ^ (-n) * j u = j u * j w ^ (-n) :=
      ((show Commute (j w) (j u) from hcommL w u).zpow_left (-n)).eq
    calc b * j u * b⁻¹ = g * (j w ^ (-n) * j u) * (j w ^ (-n))⁻¹ * g⁻¹ := by
          simp only [b, mul_inv_rev, mul_assoc]
      _ = g * j u * g⁻¹ := by rw [h2]; group
      _ = (j u)⁻¹ := h1.symm
  have hχpow : ∀ m n : ℤ, χ (j u ^ m * b ^ (2 * n)) = 1 := fun m n => by
    rw [zpow_mul, hb2, ← jzsmul, ← jzsmul, ← jadd, jker]
  refine ⟨⟨j u, b, hconj, ?_, ?_⟩⟩
  · -- injectivity
    have hw0 : w ≠ 0 := fun h => hsq b hχb (by
      have := hb2
      rw [h, jzero] at this
      exact_mod_cast this)
    have hker : ∀ m n : ℤ, j u ^ m * b ^ n = 1 → m = 0 ∧ n = 0 := by
      intro m n h
      rcases Int.even_or_odd' n with ⟨l, rfl | rfl⟩
      · rw [zpow_mul, hb2, ← jzsmul, ← jzsmul, ← jadd, ← jzero] at h
        have h1 := jinj h
        have h2 := congrArg σ h1
        rw [map_add, map_zsmul, map_zsmul, hu, hw, map_zero] at h2
        have h3 : m • u = 0 := by
          funext i
          have h4 := congrFun h1 i
          have h5 := congrFun h2 i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_neg] at h4 h5 ⊢
          omega
        have h4 : l • w = 0 := by rw [h3, zero_add] at h1; exact h1
        have hm := (smul_eq_zero.mp h3).resolve_right hu0
        have hl := (smul_eq_zero.mp h4).resolve_right hw0
        exact ⟨hm, by rw [hl, mul_zero]⟩
      · exfalso
        apply hχb
        have h1 := congrArg χ h
        rwa [zpow_add_one, ← mul_assoc, map_mul, hχpow, one_mul, map_one] at h1
    rintro ⟨m, n⟩ ⟨m', n'⟩ h
    have h1 : j u ^ m * b ^ n = j u ^ m' * b ^ n' := h
    have h2 : j u ^ (-m' + m) * b ^ (n + -n') = 1 := by
      calc j u ^ (-m' + m) * b ^ (n + -n')
          = (j u ^ m')⁻¹ * (j u ^ m * b ^ n) * (b ^ n')⁻¹ := by group
        _ = 1 := by rw [h1]; group
    obtain ⟨h3, h4⟩ := hker _ _ h2
    exact Prod.ext (by change m = m'; omega) (by change n = n'; omega)
  · -- surjectivity
    have heven : ∀ x, χ x = 1 → ∃ m l : ℤ, j u ^ m * b ^ (2 * l) = x := by
      intro x hx
      obtain ⟨v, rfl⟩ := jsurj x hx
      obtain ⟨m, l, rfl⟩ := hspan v
      exact ⟨m, l, by rw [zpow_mul, hb2, ← jzsmul, ← jzsmul, ← jadd]⟩
    intro x
    by_cases hx : χ x = 1
    · obtain ⟨m, l, h⟩ := heven x hx
      exact ⟨(m, 2 * l), h⟩
    · obtain ⟨m, l, h⟩ := heven (x * b⁻¹) (by
        rw [map_mul, map_inv, c2_eq_of_ne_one hx hχb, mul_inv_cancel])
      refine ⟨(m, 2 * l + 1), ?_⟩
      change j u ^ m * b ^ (2 * l + 1) = x
      rw [zpow_add_one, ← mul_assoc, h]; group

/-- **Step 1 (100% Unconditional Klein Bottle Profinite Rigidity, Section 5, Theorem 5.1):**
Every finitely generated residually finite group `G` having the same finite quotients as a
group `K` satisfying `IsSplitInversionZByZ K` (`ℤ ⋉_{-1} ℤ`) is isomorphic to `K`! -/
theorem kleinBottleGroup_profinite_rigid
    (G K : Type) [Group G] [Group.FG G] [Group K]
    (hG_RF : IsResiduallyFinite G)
    (hK : IsSplitInversionZByZ K)
    (hprof : HasSameFiniteQuotientSet G K) :
    Nonempty (G ≃* K) := by
  have : Group.FG K := Group.fg_iff.mpr ⟨{hK.a, hK.b}, by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨m, n⟩, rfl⟩ := hK.hbij.2 x
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
      (zpow_mem (Subgroup.subset_closure (by simp)) _), by simp⟩
  -- the parity homomorphism on the model group
  obtain ⟨χK, hχK⟩ := splitInversion_lift hK (1 : Multiplicative (ZMod 2))
    (Multiplicative.ofAdd 1) (by decide)
  have hparity : ∀ n : ℤ, (Multiplicative.ofAdd (1 : ZMod 2)) ^ n = 1 ↔ Even n := by
    intro n
    rw [← ofAdd_zsmul, zsmul_one, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (even_iff_two_dvd).symm
  have hker : ∀ m n : ℤ, χK (hK.a ^ m * hK.b ^ n) = 1 ↔ Even n := fun m n => by
    rw [hχK, one_zpow, one_mul, hparity]
  have hkerK : ∀ x, χK x = 1 → ∃ m n : ℤ, x = hK.a ^ m * hK.b ^ (2 * n) := by
    intro x hx
    obtain ⟨⟨m, n⟩, rfl⟩ := hK.hbij.2 x
    obtain ⟨l, rfl⟩ := even_iff_two_dvd.mp ((hker m n).mp hx)
    exact ⟨m, l, rfl⟩
  have hoddK : ∀ x, χK x ≠ 1 → ∃ m n : ℤ, x = hK.a ^ m * hK.b ^ (2 * n + 1) := by
    intro x hx
    obtain ⟨⟨m, n⟩, rfl⟩ := hK.hbij.2 x
    obtain ⟨l, rfl⟩ := Int.not_even_iff_odd.mp (fun h => hx ((hker m n).mpr h))
    exact ⟨m, l, rfl⟩
  have hbK : χK hK.b ≠ 1 := by
    have h1 := (hker 0 1).not.mpr (by decide)
    simpa using h1
  -- the model kernel is `ℤ²`
  let eK₀ : (Fin 2 → Multiplicative ℤ) →* χK.ker := MonoidHom.mk'
    (fun v => ⟨hK.a ^ (Multiplicative.toAdd (v 0)) * hK.b ^ (2 * Multiplicative.toAdd (v 1)),
      (hker _ _).mpr (even_two_mul _)⟩)
    (fun v w => Subtype.ext (by
      change _ = _ * _
      rw [inversion_mul_even hK.hconj, ← mul_add]; rfl))
  have heK₀ : Function.Bijective eK₀ := by
    constructor
    · intro v w h
      have h1 := hK.hbij.1 (a₁ := (Multiplicative.toAdd (v 0), 2 * Multiplicative.toAdd (v 1)))
        (a₂ := (Multiplicative.toAdd (w 0), 2 * Multiplicative.toAdd (w 1)))
        (congrArg Subtype.val h)
      simp only [Prod.mk.injEq] at h1
      funext i
      apply Multiplicative.toAdd.injective
      fin_cases i
      · exact h1.1
      · have := h1.2
        simp only [Fin.mk_one, Fin.isValue]
        omega
    · rintro ⟨x, hx⟩
      obtain ⟨m, n, rfl⟩ := hkerK x hx
      exact ⟨![Multiplicative.ofAdd m, Multiplicative.ofAdd n], Subtype.ext rfl⟩
  obtain ⟨χ, hχ⟩ := exists_match hprof χK
  obtain ⟨e⟩ := ker_iso_zpow hG_RF χ χK hχ 2 (MulEquiv.ofBijective eK₀ heK₀)
  -- the inversion action seen in the symmetric group on three letters
  obtain ⟨φ₃, hφ₃⟩ := splitInversion_lift hK (finRotate 3 : Equiv.Perm (Fin 3))
    (Equiv.swap 0 1) (by decide)
  obtain ⟨f₃, hf₃⟩ := (hχ (Equiv.Perm (Fin 3))).2 φ₃
  obtain ⟨g, hgf, hgχ⟩ := (hf₃ _ _).mpr ⟨hK.b, rfl, rfl⟩
  obtain ⟨x₀, hx₀f, hx₀χ⟩ := (hf₃ _ _).mpr ⟨hK.a, rfl, rfl⟩
  have hφa : φ₃ hK.a = finRotate 3 := by simpa using hφ₃ 1 0
  have hφb : φ₃ hK.b = Equiv.swap 0 1 := by simpa using hφ₃ 0 1
  have hχa : χK hK.a = 1 := by simpa using hχK 1 0
  have hg : χ g ≠ 1 := by rw [hgχ]; exact hbK
  obtain ⟨S⟩ := splitInversion_of_index_two χ e g hg
    (by
      -- outer elements have nontrivial square, seen in the cyclic group of order four
      intro x hx hx2
      obtain ⟨φ₄, hφ₄⟩ := splitInversion_lift hK (1 : Multiplicative (ZMod 4))
        (Multiplicative.ofAdd 1) (by decide)
      obtain ⟨f₄, hf₄⟩ := (hχ (Multiplicative (ZMod 4))).2 φ₄
      obtain ⟨y, hy, hyχ⟩ := (hf₄ _ _).mp ⟨x, rfl, rfl⟩
      obtain ⟨m, n, rfl⟩ := hoddK y (by rw [hyχ]; exact hx)
      have h1 : f₄ x ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
      rw [← hy, hφ₄, one_zpow, one_mul, ← ofAdd_zsmul, zsmul_one, ← ofAdd_nsmul, ← ofAdd_zero,
        Multiplicative.ofAdd.injective.eq_iff, nsmul_eq_mul] at h1
      have h2 : (((2 * (2 * n + 1) : ℤ)) : ZMod 4) = 0 := by push_cast at h1 ⊢; exact h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      omega)
    ⟨x₀, by rw [hx₀χ, hχa], fun h => by
      have h1 := congrArg f₃ h
      rw [map_mul, map_mul, hgf, hx₀f, hφa, hφb] at h1
      exact absurd h1 (by decide)⟩
    (by
      -- outer elements act trivially modulo squares
      intro x hx
      let L₂ : Subgroup χ.ker := (powMonoidHom 2 : (Fin 2 → Multiplicative ℤ) →* _).range.comap
        e.toMonoidHom
      let M : Subgroup G := L₂.map χ.ker.subtype
      have hL₂ : L₂.FiniteIndex := by
        let red : (Fin 2 → Multiplicative ℤ) →* (Fin 2 → Multiplicative (ZMod 2)) :=
          { toFun := fun v i => Multiplicative.ofAdd ((Multiplicative.toAdd (v i) : ℤ) : ZMod 2)
            map_one' := by funext i; simp
            map_mul' := fun v w => by funext i; simp }
        refine Subgroup.finiteIndex_of_le (H := (red.comp e.toMonoidHom).ker) fun y hy => ?_
        have h1 : ∀ i, ∃ n : ℤ, Multiplicative.toAdd (e y i) = 2 * n := fun i => by
          have h2 := congrFun (MonoidHom.mem_ker.mp hy) i
          have h3 : ((Multiplicative.toAdd (e y i) : ℤ) : ZMod 2) = 0 := h2
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
          exact h3
        choose n hn using h1
        refine ⟨fun i => Multiplicative.ofAdd (n i), ?_⟩
        funext i
        apply Multiplicative.toAdd.injective
        change 2 • n i = Multiplicative.toAdd (e y i)
        rw [hn, two_nsmul, two_mul]
      have hM : M.FiniteIndex := ⟨by
        rw [Subgroup.index_map_subtype]
        exact mul_ne_zero hL₂.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
      have : Finite (G ⧸ M.normalCore) := Subgroup.finite_quotient_of_finiteIndex
      obtain ⟨ψ, hψ⟩ := (hχ (G ⧸ M.normalCore)).1 (QuotientGroup.mk' M.normalCore)
      obtain ⟨k, hk, hkχ⟩ := (hψ _ _).mp ⟨x, rfl, rfl⟩
      obtain ⟨l, hl, hlχ⟩ := (hψ _ _).mp ⟨g, rfl, rfl⟩
      obtain ⟨m, n, rfl⟩ := hkerK k (hkχ.trans hx)
      obtain ⟨m', n', rfl⟩ := hoddK l (by rw [hlχ]; exact hg)
      obtain ⟨y, hy, hyχ⟩ := (hψ (ψ (hK.a ^ (-m))) 1).mpr
        ⟨_, rfl, by rw [map_zpow, hχa, one_zpow]⟩
      have hrel : hK.a ^ m' * hK.b ^ (2 * n' + 1) * (hK.a ^ m * hK.b ^ (2 * n)) =
          hK.a ^ m * hK.b ^ (2 * n) * (hK.a ^ (-m) * hK.a ^ (-m) *
            (hK.a ^ m' * hK.b ^ (2 * n' + 1))) := by
        have h0 : hK.a ^ (-m) * hK.a ^ (-m) * (hK.a ^ m' * hK.b ^ (2 * n' + 1)) =
            hK.a ^ (-m + -m + m') * hK.b ^ (2 * n' + 1) := by
          simp only [zpow_add, mul_assoc]
        rw [h0, inversion_mul_odd hK.hconj, inversion_mul_even hK.hconj]
        congr 2 <;> ring
      have h1 : QuotientGroup.mk' M.normalCore g * QuotientGroup.mk' M.normalCore x =
          QuotientGroup.mk' M.normalCore x * (QuotientGroup.mk' M.normalCore y *
            QuotientGroup.mk' M.normalCore y * QuotientGroup.mk' M.normalCore g) := by
        rw [← hk, ← hl, hy]
        simpa only [map_mul] using congrArg ψ hrel
      have h2 : QuotientGroup.mk' M.normalCore (x * y * y) =
          QuotientGroup.mk' M.normalCore (g * x * g⁻¹) := by
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, h1]; group
      obtain ⟨z, ⟨w, hw⟩, hz⟩ := M.normalCore_le (QuotientGroup.eq.mp h2)
      let z' : χ.ker := e.symm w
      have hz' : z = z' * z' := e.injective (by
        rw [map_mul, e.apply_symm_apply]; exact hw.symm.trans (sq w))
      have hc : z'.1 * y = y * z'.1 := congrArg Subtype.val
        (show z' * ⟨y, hyχ⟩ = ⟨y, hyχ⟩ * z' from e.injective (by
          rw [map_mul, map_mul, mul_comm]))
      have h3 : (x * y * y)⁻¹ * (g * x * g⁻¹) = z'.1 * z'.1 :=
        hz.symm.trans (congrArg Subtype.val hz')
      refine ⟨y * z'.1, by rw [map_mul, hyχ, one_mul]; exact z'.2, ?_⟩
      calc g * x * g⁻¹ = x * y * y * (z'.1 * z'.1) := by rw [← h3]; group
        _ = x * y * (y * z'.1) * z'.1 := by simp only [mul_assoc]
        _ = x * (y * z'.1) * (y * z'.1) := by
          simp only [mul_assoc]; rw [← mul_assoc z'.1 y, hc, mul_assoc])
  exact iso_of_split_inversion_z_by_z G K S hK

/-- **Step 2 (100% Unconditional Infinite Dihedral Profinite Rigidity, Subsection 4.2, S² × ℝ):**
Every finitely generated residually finite group `G` having the same finite quotients as a
group `D` satisfying `IsInfiniteDihedral D` satisfies `IsInfiniteDihedral G`, hence `G ≃* D`! -/
theorem infiniteDihedral_profinite_rigid
    (G D : Type) [Group G] [Group.FG G] [Group D]
    (hG_RF : IsResiduallyFinite G)
    (hD : IsInfiniteDihedral D)
    (hprof : HasSameFiniteQuotientSet G D) :
    Nonempty (G ≃* D) := by
  have : Group.FG D := Group.fg_iff.mpr ⟨{hD.t, hD.s}, by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨m, j⟩, rfl⟩ := hD.hbij.2 x
    refine mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _) ?_
    cases j
    · exact one_mem _
    · exact Subgroup.subset_closure (by simp), by simp⟩
  obtain ⟨χD, hχD⟩ := dihedral_lift hD (1 : Multiplicative (ZMod 2))
    (Multiplicative.ofAdd 1) (by decide) (by decide)
  have hkerD : ∀ x, χD x = 1 → ∃ m : ℤ, x = hD.t ^ m := by
    intro x hx
    obtain ⟨⟨m, j⟩, rfl⟩ := hD.hbij.2 x
    cases j
    · exact ⟨m, by simp⟩
    · have h1 := (hχD m true).symm.trans hx
      rw [one_zpow] at h1
      exact absurd h1 (by decide)
  have hoddD : ∀ x, χD x ≠ 1 → ∃ m : ℤ, x = hD.t ^ m * hD.s := by
    intro x hx
    obtain ⟨⟨m, j⟩, rfl⟩ := hD.hbij.2 x
    cases j
    · exact absurd ((hχD m false).trans (by simp)) hx
    · exact ⟨m, by simp⟩
  have hts : ∀ m : ℤ, χD (hD.t ^ m) = 1 := fun m => by simpa using hχD m false
  have hsD : χD hD.s ≠ 1 := by
    have h1 := hχD 0 true
    simp only [zpow_zero, one_mul, ite_true] at h1
    rw [h1]; decide
  have htinj : ∀ m n : ℤ, hD.t ^ m = hD.t ^ n → m = n := fun m n h =>
    congrArg Prod.fst (hD.hbij.1 (a₁ := (m, false)) (a₂ := (n, false)) (by simpa using h))
  let eD₀ : (Fin 1 → Multiplicative ℤ) →* χD.ker := MonoidHom.mk'
    (fun v => ⟨hD.t ^ (Multiplicative.toAdd (v 0)), hts _⟩)
    (fun v w => Subtype.ext (zpow_add hD.t _ _))
  have heD₀ : Function.Bijective eD₀ := by
    constructor
    · intro v w h
      funext i
      rw [Subsingleton.elim i 0]
      exact Multiplicative.toAdd.injective (htinj _ _ (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := hkerD x hx
      exact ⟨fun _ => Multiplicative.ofAdd m, rfl⟩
  obtain ⟨χ, hχ⟩ := exists_match hprof χD
  obtain ⟨e⟩ := ker_iso_zpow hG_RF χ χD hχ 1 (MulEquiv.ofBijective eD₀ heD₀)
  -- transfer of the dihedral laws
  have hsq : ∀ g, χ g ≠ 1 → g ^ 2 = 1 := by
    intro g hg
    by_contra hne
    obtain ⟨Q, _, _, f, hf⟩ := hG_RF _ hne
    obtain ⟨ψ, hψ⟩ := (hχ Q).1 f
    obtain ⟨k, hk, hkχ⟩ := (hψ _ _).mp ⟨g, rfl, rfl⟩
    obtain ⟨m, rfl⟩ := hoddD k (by rw [hkχ]; exact hg)
    apply hf
    have h1 := dihedral_mul hD.hs_sq hD.hconj m m true true
    simp only [ite_true, Bool.xor_self, Bool.false_eq_true, ite_false, mul_one, add_neg_cancel,
      zpow_zero] at h1
    rw [map_pow, ← hk, ← map_pow, sq, h1, map_one]
  have hinv : ∀ g x, χ g ≠ 1 → χ x = 1 → g * x * g⁻¹ = x⁻¹ := by
    intro g x hg hx
    by_contra hne
    have hne' : g * x * g⁻¹ * x ≠ 1 := fun h => hne (mul_eq_one_iff_eq_inv.mp h)
    obtain ⟨Q, _, _, f, hf⟩ := hG_RF _ hne'
    obtain ⟨ψ, hψ⟩ := (hχ Q).1 f
    obtain ⟨k, hk, hkχ⟩ := (hψ _ _).mp ⟨g, rfl, rfl⟩
    obtain ⟨l, hl, hlχ⟩ := (hψ _ _).mp ⟨x, rfl, rfl⟩
    obtain ⟨m, rfl⟩ := hoddD k (by rw [hkχ]; exact hg)
    obtain ⟨n, rfl⟩ := hkerD l (hlχ.trans hx)
    apply hf
    have h1 : hD.t ^ m * hD.s * hD.t ^ n * (hD.t ^ m * hD.s)⁻¹ * hD.t ^ n = 1 := by
      rw [mul_assoc (hD.t ^ m), inversion_conj hD.hconj]; group
    rw [map_mul, map_mul, map_mul, map_inv, ← hk, ← hl, ← map_inv, ← map_mul, ← map_mul,
      ← map_mul, h1, map_one]
  obtain ⟨f₀, hf₀⟩ := (hχ (Multiplicative (ZMod 2))).2 1
  obtain ⟨s, -, hs⟩ := (hf₀ 1 (χD hD.s)).mpr ⟨hD.s, rfl, rfl⟩
  have hsχ : χ s ≠ 1 := by rw [hs]; exact hsD
  let t : χ.ker := e.symm (fun _ => Multiplicative.ofAdd 1)
  have ht : ∀ m : ℤ, e (t ^ m) = fun _ => Multiplicative.ofAdd m := fun m => by
    rw [map_zpow, e.apply_symm_apply]
    funext i
    rw [Pi.pow_apply, ← ofAdd_zsmul, zsmul_one]; rfl
  have htz : ∀ m n : ℤ, (t.1 : G) ^ m = t.1 ^ n → m = n := by
    intro m n h
    have h1 : t ^ m = t ^ n := Subtype.ext (by simpa using h)
    have h2 := congrArg e h1
    rw [ht, ht] at h2
    exact Multiplicative.ofAdd.injective (congrFun h2 0)
  have htgen : ∀ x, χ x = 1 → ∃ m : ℤ, (t.1 : G) ^ m = x := by
    intro x hx
    refine ⟨Multiplicative.toAdd (e ⟨x, hx⟩ 0), ?_⟩
    have h1 : t ^ (Multiplicative.toAdd (e ⟨x, hx⟩ 0)) = ⟨x, hx⟩ := e.injective (by
      rw [ht]; funext i; rw [Subsingleton.elim i 0]; rfl)
    simpa using congrArg Subtype.val h1
  refine iso_of_infinite_dihedral ⟨t.1, s, hsq s hsχ, hinv s t.1 hsχ t.2, ?_, ?_⟩ hD
  · rintro ⟨m, j⟩ ⟨n, j'⟩ h
    have hχt : ∀ m : ℤ, χ (t.1 ^ m) = 1 := fun m => by
      rw [map_zpow, MonoidHom.mem_ker.mp t.2, one_zpow]
    have h1 := congrArg χ h
    simp only [map_mul, hχt, one_mul] at h1
    cases j <;> cases j' <;> simp only [ite_true, ite_false, Bool.false_eq_true, map_one] at h1
    · simp only [Bool.false_eq_true, ite_false, mul_one] at h
      rw [htz _ _ h]
    · exact absurd h1.symm hsχ
    · exact absurd h1 hsχ
    · simp only [ite_true] at h
      rw [htz _ _ (mul_right_cancel h)]
  · intro x
    by_cases hx : χ x = 1
    · obtain ⟨m, rfl⟩ := htgen x hx
      exact ⟨(m, false), by simp⟩
    · obtain ⟨m, hm⟩ := htgen (x * s⁻¹) (by
        rw [map_mul, map_inv, c2_eq_of_ne_one hx hsχ, mul_inv_cancel])
      exact ⟨(m, true), by simp [hm]⟩

/-- Concrete free-product base orbifold group `B = F_ℓ * C_{p_1} * ⋯ * C_{p_a}`
(the statements take `p_i ≥ 2`): `⟨c_1, ..., c_a, x_1, ..., x_ℓ | c_i^{p_i} = 1⟩`. -/
inductive BoundaryBaseGen (a ℓ : ℕ) where
  | c (i : Fin a)
  | x (j : Fin ℓ)
  deriving DecidableEq

inductive BoundaryBaseRel {a ℓ : ℕ} (p : Fin a → ℕ) :
    FreeGroup (BoundaryBaseGen a ℓ) → Prop
  | conePow (i : Fin a) : BoundaryBaseRel p ((FreeGroup.of (.c i)) ^ (p i))

abbrev BoundaryBaseGroup {a : ℕ} (ℓ : ℕ) (p : Fin a → ℕ) : Type :=
  PresentedGroup { r : FreeGroup (BoundaryBaseGen a ℓ) | BoundaryBaseRel p r }

/-- **Step 3 (Exact order of free-product cyclic generators in `BoundaryBaseGroup ℓ p`):**
In `B = F_ℓ * C_{p_1} * ⋯ * C_{p_a}` with `∀ i, 2 ≤ p i`, each cone generator
`PresentedGroup.of (.c i)` has exact order `p i`!
(Proof: map `BoundaryBaseGroup ℓ p →* Multiplicative (ZMod (p i))` sending `c i ↦ 1` and all
other generators `↦ 0`!) -/
theorem boundaryBaseGroup_cone_orderOf
    {a ℓ : ℕ} (p : Fin a → ℕ) (hp : ∀ i, 2 ≤ p i) (i : Fin a) :
    orderOf (PresentedGroup.of (.c i) : BoundaryBaseGroup ℓ p) = p i := by
  have _ := hp i
  have hrel : ∀ r ∈ { r : FreeGroup (BoundaryBaseGen a ℓ) | BoundaryBaseRel p r },
      FreeGroup.lift (fun g : BoundaryBaseGen a ℓ => match g with
        | .c k => if k = i then Multiplicative.ofAdd (1 : ZMod (p i)) else 1
        | .x _ => 1) r = 1 := by
    rintro r ⟨k⟩
    rw [map_pow, FreeGroup.lift_apply_of]
    by_cases hk : k = i
    · subst hk
      simp only [ite_true]
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
    · simp [hk]
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one (PresentedGroup.one_of_mem (BoundaryBaseRel.conePow i))
  · have h1 := orderOf_map_dvd (PresentedGroup.toGroup hrel)
      (PresentedGroup.of (.c i) : BoundaryBaseGroup ℓ p)
    rw [PresentedGroup.toGroup.of] at h1
    simpa only [ite_true, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] using h1

/-- A lift of an element of finite order `p ≥ 2` generates, together with the infinite cyclic
kernel, an infinite cyclic group in which the kernel has index `p`. -/
private lemma exists_cone_root {G B : Type*} [Group G] [Group B]
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) (π : G →* B) (h : G)
    (hh_ker : h ∈ π.ker) (hh_gen : ∀ x ∈ π.ker, ∃ k : ℤ, x = h ^ k)
    (hsign : ∀ g : G, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹)
    (y : G) (p : ℕ) (hp : 2 ≤ p) (hord : orderOf (π y) = p) :
    ∃ (z : G) (d v b : ℤ), z ^ p = h ∧ z ^ d = y ∧ π z = π y ^ v ∧ d * v + b * p = 1 := by
  obtain ⟨e, he⟩ := hh_gen (y ^ p) (by
    rw [MonoidHom.mem_ker, map_pow, ← hord, pow_orderOf_eq_one])
  have hcomm : Commute y h := by
    rcases hsign y with h1 | h1
    · exact mul_inv_eq_iff_eq_mul.mp h1
    · have h2 := torsion_free_cone_no_inversion G htf h y p e hp he (hsign y) h1
      have h3 := htf y p (by omega) (he.trans h2)
      rw [h3, map_one, orderOf_one] at hord
      omega
  have hcop : IsCoprime e (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨e', he'⟩ := Int.gcd_dvd_left e (p : ℤ)
    obtain ⟨p', hp'⟩ : e.gcd (p : ℤ) ∣ p := by exact_mod_cast Int.gcd_dvd_right e (p : ℤ)
    set g := e.gcd (p : ℤ) with hg
    have hg0 : 0 < g := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hp'; omega
    have h1 : (y ^ p' * (h ^ e')⁻¹) ^ g = 1 := by
      have hc : Commute (y ^ p') (h ^ e')⁻¹ := ((hcomm.pow_left p').zpow_right e').inv_right
      rw [hc.mul_pow, ← pow_mul, mul_comm p' g, ← hp', he, inv_pow, ← zpow_natCast, ← zpow_mul,
        mul_comm e', ← he', mul_inv_cancel]
    have h2 : y ^ p' = h ^ e' := mul_inv_eq_one.mp (htf _ g hg0 h1)
    have h3 : π y ^ p' = 1 := by
      rw [← map_pow, h2, map_zpow, MonoidHom.mem_ker.mp hh_ker, one_zpow]
    have h4 : p ∣ p' := hord ▸ orderOf_dvd_of_pow_eq_one h3
    have hp'0 : 0 < p' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp'; omega
    have h5 := Nat.le_of_dvd hp'0 h4
    rw [hp'] at h5
    have h6 : g * p' ≤ 1 * p' := by rwa [one_mul]
    have := Nat.le_of_mul_le_mul_right h6 hp'0
    omega
  obtain ⟨v, b, hvb⟩ := hcop
  have hc : ∀ m n : ℤ, Commute (h ^ m) (y ^ n) := fun m n => hcomm.symm.zpow_zpow m n
  have he' : y ^ (p : ℤ) = h ^ e := by rw [zpow_natCast]; exact he
  refine ⟨h ^ b * y ^ v, e, v, b, ?_, ?_, ?_, by rw [mul_comm e v]; exact hvb⟩
  · rw [← zpow_natCast, (hc b v).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm v, zpow_mul y, he',
      ← zpow_mul, ← zpow_add, show b * p + e * v = 1 by rw [← hvb]; ring, zpow_one]
  · rw [(hc b v).mul_zpow, ← zpow_mul, ← zpow_mul, show v * e = 1 + p * (-b) by
      linear_combination hvb, zpow_add, zpow_mul y (p : ℤ), he', ← zpow_mul, zpow_one, ← mul_assoc,
      show h ^ (b * e) * y = y * h ^ (b * e) from by simpa using (hc (b * e) 1).eq, mul_assoc,
      ← zpow_add, show b * e + e * -b = 0 by ring, zpow_zero, mul_one]
  · rw [map_mul, map_zpow, map_zpow, MonoidHom.mem_ker.mp hh_ker, one_zpow, one_mul]

/-- The subgroup of elements conjugating `h` to `h` or `h⁻¹`. -/
private def signSubgroup {G : Type*} [Group G] (h : G) : Subgroup G where
  carrier := { g | g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹ }
  one_mem' := Or.inl (by simp)
  mul_mem' := by
    intro a b ha hb
    have h1 : a * b * h * (a * b)⁻¹ = a * (b * h * b⁻¹) * a⁻¹ := by group
    have h2 : a * h⁻¹ * a⁻¹ = (a * h * a⁻¹)⁻¹ := by group
    change a * b * h * (a * b)⁻¹ = h ∨ a * b * h * (a * b)⁻¹ = h⁻¹
    rw [h1]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [h2, ha, hb]
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha
    · left
      calc a⁻¹ * h * a⁻¹⁻¹ = a⁻¹ * (a * h * a⁻¹) * a⁻¹⁻¹ := by rw [ha]
        _ = h := by group
    · right
      calc a⁻¹ * h * a⁻¹⁻¹ = (a⁻¹ * h⁻¹ * a)⁻¹ := by group
        _ = (a⁻¹ * (a * h * a⁻¹) * a)⁻¹ := by rw [ha]
        _ = h⁻¹ := by group

private lemma boundarySeifert_cone_pow {a ℓ : ℕ} (p : Fin a → ℕ) (ε : SignVector ℓ) (i : Fin a) :
    (PresentedGroup.of (.z i) : BoundarySeifertGroup p ε) ^ p i = PresentedGroup.of .h :=
  mul_inv_eq_one.mp (PresentedGroup.one_of_mem (BoundarySeifertRel.coneRoot (ε := ε) i))

/-- The fibre subgroup of a boundary Seifert group is normal. -/
private lemma boundarySeifert_fibre_normal {a ℓ : ℕ} (p : Fin a → ℕ) (ε : SignVector ℓ) :
    (Subgroup.zpowers (PresentedGroup.of .h : BoundarySeifertGroup p ε)).Normal := by
  have hall : ∀ g : BoundarySeifertGroup p ε, g ∈ signSubgroup (PresentedGroup.of .h) := by
    refine PresentedGroup.generated_by _ _ fun s => ?_
    cases s with
    | h => exact Or.inl (by group)
    | z i =>
      refine Or.inl ?_
      rw [← boundarySeifert_cone_pow p ε i, (Commute.self_pow _ _).eq, mul_inv_cancel_right]
    | x j =>
      have h1 : (PresentedGroup.of (.x j) : BoundarySeifertGroup p ε) * PresentedGroup.of .h *
          (PresentedGroup.of (.x j))⁻¹ *
            (PresentedGroup.of .h) ^ (if ε j then (-1 : ℤ) else 1) = 1 :=
        PresentedGroup.one_of_mem (BoundarySeifertRel.freeSign (p := p) (ε := ε) j)
      cases hj : ε j
      · right
        rw [hj] at h1
        simpa using mul_eq_one_iff_eq_inv.mp h1
      · left
        rw [hj] at h1
        simpa using mul_eq_one_iff_eq_inv.mp h1
  constructor
  rintro _ ⟨k, rfl⟩ g
  have h1 : g * (PresentedGroup.of .h) ^ k * g⁻¹ = (g * PresentedGroup.of .h * g⁻¹) ^ k := by simp
  change g * (PresentedGroup.of .h) ^ k * g⁻¹ ∈ _
  rw [h1]
  refine zpow_mem ?_ k
  rcases hall g with h2 | h2
  · rw [h2]; exact Subgroup.mem_zpowers _
  · rw [h2]; exact inv_mem (Subgroup.mem_zpowers _)

/-- **Step 4 (100% Unconditional Torsion-Free Boundary Seifert Realization,
Section 5, Theorem 5.1):**
Let `G` be a torsion-free group (`∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1`), let
`π : G →* BoundaryBaseGroup ℓ p` (`∀ i, 2 ≤ p i`) be a surjection whose kernel `π.ker` is
infinite cyclic generated by `h` (`∀ x ∈ π.ker, ∃ k : ℤ, x = h ^ k`, `∀ k : ℤ, h ^ k = 1 → k = 0`),
with every element of `G` acting on `h` by `±1` (`∀ g : G, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹`).
Then there exists a sign vector `ε : SignVector ℓ` such that:
1. `Nonempty (G ≃* BoundarySeifertGroup p ε)`, AND
2. `h` is central in `G` (`∀ g : G, g * h = h * g`) iff `∀ j : Fin ℓ, ε j = true`! -/
theorem realize_boundary_seifert_of_torsion_free
    {a ℓ : ℕ} (p : Fin a → ℕ) (hp : ∀ i, 2 ≤ p i)
    (G : Type) [Group G]
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (π : G →* BoundaryBaseGroup ℓ p) (hπ_surj : Function.Surjective π)
    (h : G) (hh_ker : h ∈ π.ker)
    (hh_gen : ∀ x ∈ π.ker, ∃ k : ℤ, x = h ^ k)
    (hh_inf : ∀ k : ℤ, h ^ k = 1 → k = 0)
    (hsign : ∀ g : G, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹) :
    ∃ ε : SignVector ℓ,
      Nonempty (G ≃* BoundarySeifertGroup p ε) ∧
      ((∀ g : G, g * h = h * g) ↔ ∀ j : Fin ℓ, ε j = true) := by
  choose y hy using fun i : Fin a => hπ_surj (PresentedGroup.of (.c i))
  choose x hx using fun j : Fin ℓ => hπ_surj (PresentedGroup.of (.x j))
  choose z d v b hzp hzd hπz hdv using fun i : Fin a =>
    exists_cone_root htf π h hh_ker hh_gen hsign (y i) (p i) (hp i)
      (by rw [hy]; exact boundaryBaseGroup_cone_orderOf p hp i)
  let ε : SignVector ℓ := fun j => decide (x j * h * (x j)⁻¹ = h)
  let gen : BoundarySeifertGen a ℓ → G := fun s => match s with
    | .h => h
    | .z i => z i
    | .x j => x j
  have hΨrel : ∀ r ∈ { r : FreeGroup (BoundarySeifertGen a ℓ) | BoundarySeifertRel p ε r },
      FreeGroup.lift gen r = 1 := by
    rintro r (⟨i⟩ | ⟨j⟩)
    · simp [gen, hzp]
    · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
      change x j * h * (x j)⁻¹ * h ^ (if ε j then (-1 : ℤ) else 1) = 1
      by_cases hj : x j * h * (x j)⁻¹ = h
      · rw [show ε j = true from decide_eq_true hj, hj]; simp
      · rw [show ε j = false from decide_eq_false hj, (hsign (x j)).resolve_left hj]; simp
  let Ψ : BoundarySeifertGroup p ε →* G := PresentedGroup.toGroup hΨrel
  have hΨh : Ψ (PresentedGroup.of .h) = h := PresentedGroup.toGroup.of _
  have hΨz : ∀ i, Ψ (PresentedGroup.of (.z i)) = z i := fun i => PresentedGroup.toGroup.of _
  have hΨx : ∀ j, Ψ (PresentedGroup.of (.x j)) = x j := fun j => PresentedGroup.toGroup.of _
  let N : Subgroup (BoundarySeifertGroup p ε) := Subgroup.zpowers (PresentedGroup.of .h)
  have hN : N.Normal := boundarySeifert_fibre_normal p ε
  let q : BoundarySeifertGroup p ε →* BoundarySeifertGroup p ε ⧸ N := QuotientGroup.mk' N
  have hqh : q (PresentedGroup.of .h) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have hqz : ∀ i, q (PresentedGroup.of (.z i)) ^ p i = 1 := fun i => by
    rw [← map_pow, boundarySeifert_cone_pow, hqh]
  -- a homomorphism back from the base detecting the kernel of `Ψ`
  have hθrel : ∀ r ∈ { r : FreeGroup (BoundaryBaseGen a ℓ) | BoundaryBaseRel p r },
      FreeGroup.lift (fun s : BoundaryBaseGen a ℓ => match s with
        | .c i => q (PresentedGroup.of (.z i)) ^ d i
        | .x j => q (PresentedGroup.of (.x j))) r = 1 := by
    rintro r ⟨i⟩
    rw [map_pow, FreeGroup.lift_apply_of]
    change (q (PresentedGroup.of (.z i)) ^ d i) ^ p i = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hqz, one_zpow]
  let θ : BoundaryBaseGroup ℓ p →* BoundarySeifertGroup p ε ⧸ N := PresentedGroup.toGroup hθrel
  have hθc : ∀ i, θ (PresentedGroup.of (.c i)) = q (PresentedGroup.of (.z i)) ^ d i :=
    fun i => PresentedGroup.toGroup.of _
  have hθx : ∀ j, θ (PresentedGroup.of (.x j)) = q (PresentedGroup.of (.x j)) :=
    fun j => PresentedGroup.toGroup.of _
  have hcomp : (θ.comp π).comp Ψ = q := by
    apply PresentedGroup.ext
    intro s
    cases s with
    | h =>
      change θ (π (Ψ (PresentedGroup.of .h))) = _
      rw [hΨh, MonoidHom.mem_ker.mp hh_ker, map_one, hqh]
    | z i =>
      change θ (π (Ψ (PresentedGroup.of (.z i)))) = _
      rw [hΨz, hπz, hy, map_zpow, hθc, ← zpow_mul, show d i * v i = 1 + p i * (-b i) by
        linear_combination hdv i, zpow_add, zpow_mul _ (p i : ℤ), zpow_natCast, hqz, one_zpow,
        zpow_one, mul_one]
    | x j =>
      change θ (π (Ψ (PresentedGroup.of (.x j)))) = _
      rw [hΨx, hx, hθx]
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_one]
    intro w hw
    have h1 : q w = 1 := by
      rw [← hcomp]
      change θ (π (Ψ w)) = 1
      rw [hw, map_one, map_one]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff w).mp h1)
    rw [← hk, map_zpow, hΨh] at hw
    rw [← hk, hh_inf k hw, zpow_zero]
  have hbase : ∀ u : BoundaryBaseGroup ℓ p, u ∈ (π.comp Ψ).range := by
    refine PresentedGroup.generated_by _ _ fun s => ?_
    cases s with
    | c i =>
      exact ⟨PresentedGroup.of (.z i) ^ d i, by
        change π (Ψ _) = _
        rw [map_zpow, hΨz, hzd, hy]⟩
    | x j =>
      exact ⟨PresentedGroup.of (.x j), by
        change π (Ψ _) = _
        rw [hΨx, hx]⟩
  have hsurj : Function.Surjective Ψ := by
    intro g
    obtain ⟨w, hw⟩ := hbase (π g)
    have hw' : π (Ψ w) = π g := hw
    obtain ⟨k, hk⟩ := hh_gen ((Ψ w)⁻¹ * g) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hw', inv_mul_cancel])
    exact ⟨w * PresentedGroup.of .h ^ k, by rw [map_mul, map_zpow, hΨh, ← hk]; group⟩
  refine ⟨ε, ⟨(MulEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm⟩, fun hc j => ?_, fun hε => ?_⟩
  · exact decide_eq_true (mul_inv_eq_iff_eq_mul.mpr (hc (x j)))
  · have hall : ∀ w : BoundarySeifertGroup p ε, w ∈ (Subgroup.centralizer {h}).comap Ψ := by
      refine PresentedGroup.generated_by _ _ fun s => ?_
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      cases s with
      | h => rw [hΨh]
      | z i =>
        rw [hΨz, ← hzp i]
        exact (Commute.self_pow _ _).eq
      | x j =>
        rw [hΨx]
        exact mul_inv_eq_iff_eq_mul.mp (of_decide_eq_true (hε j))
    intro g
    obtain ⟨w, rfl⟩ := hsurj g
    exact Subgroup.mem_centralizer_singleton_iff.mp (hall w)

/-- **Step 5 (Full Boundary Seifert Comparison Given Two Realizations & Centrality Match):**
If `G` and `Pi` are both torsion-free extensions of `BoundaryBaseGroup ℓ p` (`∀ i, 2 ≤ p i`)
by infinite cyclic sign-acted kernels `⟨hG⟩`, `⟨hPi⟩` whose centrality matches
(`(∀ g : G, g * hG = hG * g) ↔ (∀ x : Pi, x * hPi = hPi * x)`), then
`Nonempty (G ≃* Pi)`! -/
theorem boundary_seifert_iso_of_torsion_free_extensions
    {a ℓ : ℕ} (p : Fin a → ℕ) (hp : ∀ i, 2 ≤ p i)
    (G Pi : Type) [Group G] [Group Pi]
    (htfG : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (htfPi : ∀ (x : Pi) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (πG : G →* BoundaryBaseGroup ℓ p) (hπG : Function.Surjective πG)
    (πPi : Pi →* BoundaryBaseGroup ℓ p) (hπPi : Function.Surjective πPi)
    (hG : G) (hhG_ker : hG ∈ πG.ker)
    (hhG_gen : ∀ y ∈ πG.ker, ∃ k : ℤ, y = hG ^ k)
    (hhG_inf : ∀ k : ℤ, hG ^ k = 1 → k = 0)
    (hsignG : ∀ g : G, g * hG * g⁻¹ = hG ∨ g * hG * g⁻¹ = hG⁻¹)
    (hPi : Pi) (hhPi_ker : hPi ∈ πPi.ker)
    (hhPi_gen : ∀ y ∈ πPi.ker, ∃ k : ℤ, y = hPi ^ k)
    (hhPi_inf : ∀ k : ℤ, hPi ^ k = 1 → k = 0)
    (hsignPi : ∀ x : Pi, x * hPi * x⁻¹ = hPi ∨ x * hPi * x⁻¹ = hPi⁻¹)
    (hcent_iff : (∀ g : G, g * hG = hG * g) ↔ (∀ x : Pi, x * hPi = hPi * x)) :
    Nonempty (G ≃* Pi) := by
  obtain ⟨εG, ⟨eG⟩, hεG⟩ := realize_boundary_seifert_of_torsion_free p hp G htfG πG hπG hG
    hhG_ker hhG_gen hhG_inf hsignG
  obtain ⟨εPi, ⟨ePi⟩, hεPi⟩ := realize_boundary_seifert_of_torsion_free p hp Pi htfPi πPi hπPi hPi
    hhPi_ker hhPi_gen hhPi_inf hsignPi
  obtain ⟨eMid⟩ := boundarySeifertGroup_iso_of_signNielsenEquiv p
    (sign_nielsen_equiv_of_iff_all_true ℓ εG εPi (hεG.symm.trans (hcent_iff.trans hεPi)))
  exact ⟨eG.trans (eMid.trans ePi.symm)⟩

end BridsonSeifertProfinite.Proofs
