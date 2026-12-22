-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### Lemma 4.2 Unconditional Finite-Quotient Separation of `K / mK` Over Surface Extensions -/

/-- Closed orientable surface group of genus `g ≥ 1` (`PresentedGroup` on `2g` generators with
single commutator-product relator `∏_{k=1}^g [x_k, y_k] = 1`). -/
abbrev SurfaceRelWord (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun k : Fin g =>
    FreeGroup.of (Sum.inl k) * FreeGroup.of (Sum.inr k) *
      (FreeGroup.of (Sum.inl k))⁻¹ * (FreeGroup.of (Sum.inr k))⁻¹).prod

abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup ({SurfaceRelWord g} : Set (FreeGroup (Fin g ⊕ Fin g)))

/-- Explicit isomorphism between `OrientableSurfaceGroup g` (from `Defs/Core.lean`) and
`SurfaceGroup g`. -/
def orientableSurfaceGroupEquivSurfaceGroup (g : ℕ) :
    OrientableSurfaceGroup g ≃* SurfaceGroup g :=
  let fwdGen : OrientableSurfaceGen g → SurfaceGroup g := fun
    | .a j => PresentedGroup.of (Sum.inl j)
    | .b j => PresentedGroup.of (Sum.inr j)
  let bwdGen : Fin g ⊕ Fin g → OrientableSurfaceGroup g := fun
    | .inl j => PresentedGroup.of (.a j)
    | .inr j => PresentedGroup.of (.b j)
  have hfwd : ∀ w ∈ ({ orientableSurfaceRelator g } : Set (FreeGroup (OrientableSurfaceGen g))),
      FreeGroup.lift fwdGen w = 1 := by
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    have hEq : FreeGroup.lift fwdGen (orientableSurfaceRelator g) =
        PresentedGroup.mk ({SurfaceRelWord g} : Set (FreeGroup (Fin g ⊕ Fin g))) (SurfaceRelWord g) := by
      unfold orientableSurfaceRelator SurfaceRelWord
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      congr 1
    rw [hEq]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hbwd : ∀ w ∈ ({ SurfaceRelWord g } : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift bwdGen w = 1 := by
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    have hEq : FreeGroup.lift bwdGen (SurfaceRelWord g) =
        PresentedGroup.mk ({ orientableSurfaceRelator g } : Set (FreeGroup (OrientableSurfaceGen g)))
          (orientableSurfaceRelator g) := by
      unfold orientableSurfaceRelator SurfaceRelWord
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      congr 1
    rw [hEq]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  let fwd := PresentedGroup.toGroup hfwd
  let bwd := PresentedGroup.toGroup hbwd
  { toFun := fwd
    invFun := bwd
    left_inv := by
      have hc : bwd.comp fwd = MonoidHom.id _ := by
        apply PresentedGroup.ext; intro s
        cases s <;> simp [fwd, bwd, fwdGen, bwdGen]
      intro x; exact congrArg (fun m : _ →* _ => m x) hc
    right_inv := by
      have hc : fwd.comp bwd = MonoidHom.id _ := by
        apply PresentedGroup.ext; intro s
        cases s <;> simp [fwd, bwd, fwdGen, bwdGen]
      intro x; exact congrArg (fun m : _ →* _ => m x) hc
    map_mul' := fwd.map_mul }

/-- **Unconditional Lemma 4.2 Finite-Quotient Separation over a Closed Orientable Surface Base
(avoiding surface cohomology, via `HeisMod`):**
Let `E` be a group with a central subgroup `K ≤ E` and a surjection `π : E →* SurfaceGroup g`
(`g ≥ 1`) with `π.ker = K`. For EVERY `m ≥ 1` such that `A = Additive K ⧸ m•⊤` is finite
(automatic when `K` is finitely generated!), there exists a homomorphism `Φ : E →* Q` to a
**finite group** `Q` such that `∀ k ∈ K, Φ k = 1 ↔ k ∈ m•K` (so `ker Φ ∩ K = m•K`, giving the
full induced profinite topology on `K` after taking the normal core in the ambient group `G`)! -/
theorem surface_central_ext_finite_sep {E : Type} [Group E] {g : ℕ} (hg : 1 ≤ g)
    (K : Subgroup E) (hK_cent : ∀ k ∈ K, ∀ e : E, e * k = k * e)
    (π : E →* SurfaceGroup g) (hπ_surj : Function.Surjective π) (hπ_ker : π.ker = K)
    (m : ℕ) (hm : 0 < m)
    (A : Type) [AddCommGroup A] [Finite A]
    (hAm : ∀ a : A, m • a = 0)
    (qK : K →* Multiplicative A) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (Φ : E →* Q),
      ∀ k : K, Φ k.1 = 1 ↔ qK k = 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  -- Lift the 2g generators of SurfaceGroup g to E
  have hlift_ex : ∀ s : Fin g ⊕ Fin g, ∃ e : E, π e = PresentedGroup.of s :=
    fun s => hπ_surj (PresentedGroup.of s)
  let liftGen : Fin g ⊕ Fin g → E := fun s => Classical.choose (hlift_ex s)
  have hlift_spec : ∀ s : Fin g ⊕ Fin g, π (liftGen s) = PresentedGroup.of s :=
    fun s => Classical.choose_spec (hlift_ex s)
  let liftF : FreeGroup (Fin g ⊕ Fin g) →* E := FreeGroup.lift liftGen
  -- Evaluate the surface relator in E: it lies in ker π = K!
  have hπ_lift : π.comp liftF = PresentedGroup.mk {SurfaceRelWord g} := by
    apply FreeGroup.ext_hom; intro s
    simp only [MonoidHom.comp_apply, liftF, FreeGroup.lift_apply_of]
    exact hlift_spec s
  have hrel_in_K : liftF (SurfaceRelWord g) ∈ K := by
    rw [← hπ_ker, MonoidHom.mem_ker]
    have h1 := congrArg (fun f : FreeGroup (Fin g ⊕ Fin g) →* _ => f (SurfaceRelWord g)) hπ_lift
    change π (liftF (SurfaceRelWord g)) = PresentedGroup.mk {SurfaceRelWord g} (SurfaceRelWord g) at h1
    rw [h1]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  let a0 : A := Multiplicative.toAdd (qK ⟨liftF (SurfaceRelWord g), hrel_in_K⟩)
  -- Build Q = HeisMod A m and send handle 0 to (0,1,0), (0,0,a0) and other handles to 1
  let _ : Group (HeisMod A m) := heisModGroup hAm
  have : Finite (HeisMod A m) := heisMod_finite A m
  let g0 : Fin g := ⟨0, hg⟩
  let psiGen : Fin g ⊕ Fin g → HeisMod A m := fun
    | .inl k => if k = g0 then ⟨0, (1 : ZMod m), 0⟩ else 1
    | .inr k => if k = g0 then ⟨0, 0, a0⟩ else 1
  let psiF : FreeGroup (Fin g ⊕ Fin g) →* HeisMod A m := FreeGroup.lift psiGen
  -- Check psiF (SurfaceRelWord g) = (a0, 0, 0)!
  have hpsi_rel : psiF (SurfaceRelWord g) = ⟨a0, 0, 0⟩ := by
    unfold SurfaceRelWord
    rw [map_list_prod, List.map_ofFn]
    have hhead : ∀ (n : ℕ) (f : Fin (n + 1) → HeisMod A m),
        (∀ k : Fin n, f k.succ = 1) → (List.ofFn f).prod = f 0 := by
      intro n f hf
      rw [List.ofFn_succ, List.prod_cons]
      have hrest : (List.ofFn fun k : Fin n => f k.succ).prod = 1 := by
        apply List.prod_eq_one
        intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨k, rfl⟩; exact hf k
      rw [hrest, mul_one]
    cases g with
    | zero => omega
    | succ n =>
      have h1 := hhead n
        (fun k : Fin (n + 1) => psiF (FreeGroup.of (Sum.inl k) * FreeGroup.of (Sum.inr k) *
          (FreeGroup.of (Sum.inl k))⁻¹ * (FreeGroup.of (Sum.inr k))⁻¹))
        (fun k => by
          have hne : k.succ ≠ g0 := Fin.succ_ne_zero k
          simp [psiF, psiGen, hne])
      change (List.ofFn fun k : Fin (n + 1) =>
          psiF (FreeGroup.of (Sum.inl k) * FreeGroup.of (Sum.inr k) *
            (FreeGroup.of (Sum.inl k))⁻¹ * (FreeGroup.of (Sum.inr k))⁻¹)).prod = ⟨a0, 0, 0⟩
      rw [h1]
      simp only [map_mul, map_inv, psiF, FreeGroup.lift_apply_of, psiGen]
      change (if (0 : Fin (n + 1)) = g0 then _ else _) * (if (0 : Fin (n + 1)) = g0 then _ else _) *
          (if (0 : Fin (n + 1)) = g0 then _ else _)⁻¹ * (if (0 : Fin (n + 1)) = g0 then _ else _)⁻¹ =
        (⟨a0, 0, 0⟩ : HeisMod A m)
      have h0g : (0 : Fin (n + 1)) = g0 := rfl
      simp only [h0g, ↓reduceIte]
      exact (heisMod_central_commutator hAm a0).2
  -- Central embedding ι : K →* HeisMod A m sending k ↦ (toAdd (qK k), 0, 0)
  let ιK : K →* HeisMod A m :=
    { toFun := fun k => ⟨Multiplicative.toAdd (qK k), 0, 0⟩
      map_one' := by simp; rfl
      map_mul' := fun x y => by
        apply HeisMod.ext
        · change Multiplicative.toAdd (qK (x * y)) =
            Multiplicative.toAdd (qK x) + Multiplicative.toAdd (qK y) + (0 : ZMod m).val • _
          simp
        · change (0 : ZMod m) = 0 + 0; simp
        · change (0 : A) = 0 + 0; simp }
  -- Key consistency: for EVERY w ∈ FreeGroup with PresentedGroup.mk w = 1, liftF w ∈ K and psiF w = ιK ⟨liftF w, _⟩!
  have hagree_rel : ∀ w : FreeGroup (Fin g ⊕ Fin g),
      w ∈ Subgroup.normalClosure ({SurfaceRelWord g} : Set (FreeGroup (Fin g ⊕ Fin g))) →
      ∃ hwK : liftF w ∈ K, psiF w = ιK ⟨liftF w, hwK⟩ := by
    let Ngood : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
      { carrier := {w | ∃ hwK : liftF w ∈ K, psiF w = ιK ⟨liftF w, hwK⟩}
        one_mem' := ⟨by rw [map_one]; exact K.one_mem, by
          have h1 : (⟨liftF 1, by rw [map_one]; exact K.one_mem⟩ : K) = 1 := Subtype.ext (map_one liftF)
          rw [h1, map_one, map_one]⟩
        mul_mem' := fun {x y} ⟨hxK, hx⟩ ⟨hyK, hy⟩ => by
          have hxyK : liftF (x * y) ∈ K := by rw [map_mul]; exact K.mul_mem hxK hyK
          refine ⟨hxyK, ?_⟩
          have hmul : (⟨liftF (x * y), hxyK⟩ : K) = ⟨liftF x, hxK⟩ * ⟨liftF y, hyK⟩ :=
            Subtype.ext (map_mul liftF x y)
          rw [map_mul, hx, hy, hmul, map_mul]
        inv_mem' := fun {x} ⟨hxK, hx⟩ => by
          have hxinvK : liftF x⁻¹ ∈ K := by rw [map_inv]; exact K.inv_mem hxK
          refine ⟨hxinvK, ?_⟩
          have hinv : (⟨liftF x⁻¹, hxinvK⟩ : K) = (⟨liftF x, hxK⟩ : K)⁻¹ :=
            Subtype.ext (map_inv liftF x)
          rw [map_inv, hx, hinv, map_inv] }
    have : Ngood.Normal := by
      constructor
      intro x ⟨hxK, hx⟩ u
      have hconjE : liftF (u * x * u⁻¹) = liftF x := by
        rw [map_mul, map_mul, map_inv, hK_cent (liftF x) hxK (liftF u)]
        group
      have huxK : liftF (u * x * u⁻¹) ∈ K := hconjE ▸ hxK
      refine ⟨huxK, ?_⟩
      have hcent : ιK ⟨liftF x, hxK⟩ * psiF u = psiF u * ιK ⟨liftF x, hxK⟩ :=
        (heisMod_central_commutator hAm
          (Multiplicative.toAdd (qK ⟨liftF x, hxK⟩))).1 (psiF u)
      rw [map_mul, map_mul, map_inv, hx]
      have hmul : psiF u * ιK ⟨liftF x, hxK⟩ * (psiF u)⁻¹ = ιK ⟨liftF x, hxK⟩ := by
        rw [← hcent]; group
      rw [hmul]
      congr 1
      exact Subtype.ext hconjE.symm
    have hle : Subgroup.normalClosure ({SurfaceRelWord g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≤ Ngood :=
      Subgroup.normalClosure_le_normal fun r hr => by
        rcases Set.mem_singleton_iff.mp hr with rfl
        exact ⟨hrel_in_K, hpsi_rel⟩
    intro w hw
    exact hle hw
  -- Now define Φ : E →* HeisMod A m: write e = liftF w * k with k ∈ K, set Φ e = psiF w * ιK k!
  have hdecomp : ∀ e : E, ∃ (w : FreeGroup (Fin g ⊕ Fin g)) (k : K), e = liftF w * k.1 := by
    intro e
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective {SurfaceRelWord g} (π e)
    have hk : (liftF w)⁻¹ * e ∈ K := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv]
      have h1 := congrArg (fun f : FreeGroup (Fin g ⊕ Fin g) →* _ => f w) hπ_lift
      change π (liftF w) = PresentedGroup.mk {SurfaceRelWord g} w at h1
      rw [h1, hw, inv_mul_cancel]
    exact ⟨w, ⟨(liftF w)⁻¹ * e, hk⟩, by group⟩
  have hwell : ∀ (w₁ w₂ : FreeGroup (Fin g ⊕ Fin g)) (k₁ k₂ : K),
      liftF w₁ * k₁.1 = liftF w₂ * k₂.1 →
      psiF w₁ * ιK k₁ = psiF w₂ * ιK k₂ := by
    intro w₁ w₂ k₁ k₂ heq
    have hw_ker : w₂⁻¹ * w₁ ∈ Subgroup.normalClosure ({SurfaceRelWord g} : Set (FreeGroup (Fin g ⊕ Fin g))) := by
      rw [← PresentedGroup.mk_eq_one_iff]
      have hπ1 : π (liftF w₁) = π (liftF w₂) := by
        have hk1 : π k₁.1 = 1 := MonoidHom.mem_ker.mp (by rw [hπ_ker]; exact k₁.2)
        have hk2 : π k₂.1 = 1 := MonoidHom.mem_ker.mp (by rw [hπ_ker]; exact k₂.2)
        have h1 := congrArg π heq
        rw [map_mul, map_mul, hk1, hk2, mul_one, mul_one] at h1
        exact h1
      have hm1 := congrArg (fun f : FreeGroup (Fin g ⊕ Fin g) →* _ => f w₁) hπ_lift
      have hm2 := congrArg (fun f : FreeGroup (Fin g ⊕ Fin g) →* _ => f w₂) hπ_lift
      change π (liftF w₁) = PresentedGroup.mk {SurfaceRelWord g} w₁ at hm1
      change π (liftF w₂) = PresentedGroup.mk {SurfaceRelWord g} w₂ at hm2
      rw [map_mul, map_inv, ← hm1, ← hm2, hπ1, inv_mul_cancel]
    obtain ⟨hdiffK, hpsi_diff⟩ := hagree_rel (w₂⁻¹ * w₁) hw_ker
    have hk_rel : (⟨liftF (w₂⁻¹ * w₁), hdiffK⟩ : K) * k₁ = k₂ := by
      apply Subtype.ext
      change liftF (w₂⁻¹ * w₁) * k₁.1 = k₂.1
      rw [map_mul, map_inv]
      calc (liftF w₂)⁻¹ * liftF w₁ * k₁.1 = (liftF w₂)⁻¹ * (liftF w₁ * k₁.1) := by group
        _ = (liftF w₂)⁻¹ * (liftF w₂ * k₂.1) := by rw [heq]
        _ = k₂.1 := by group
    have hpsi_rel' : (psiF w₂)⁻¹ * psiF w₁ * ιK k₁ = ιK k₂ := by
      rw [← map_inv, ← map_mul, hpsi_diff, ← map_mul, hk_rel]
    calc psiF w₁ * ιK k₁ = psiF w₂ * ((psiF w₂)⁻¹ * psiF w₁ * ιK k₁) := by group
      _ = psiF w₂ * ιK k₂ := by rw [hpsi_rel']
  let ΦFun : E → HeisMod A m := fun e =>
    let w := Classical.choose (hdecomp e)
    let k := Classical.choose (Classical.choose_spec (hdecomp e))
    psiF w * ιK k
  have hΦ_eq : ∀ (e : E) (w : FreeGroup (Fin g ⊕ Fin g)) (k : K),
      e = liftF w * k.1 → ΦFun e = psiF w * ιK k := by
    intro e w k heq
    let w0 := Classical.choose (hdecomp e)
    let k0 := Classical.choose (Classical.choose_spec (hdecomp e))
    have heq0 : e = liftF w0 * k0.1 := Classical.choose_spec (Classical.choose_spec (hdecomp e))
    exact hwell w0 w k0 k (heq0.symm.trans heq)
  let Φ : E →* HeisMod A m :=
    { toFun := ΦFun
      map_one' := by
        rw [hΦ_eq 1 1 1 (by simp)]
        simp
      map_mul' := fun e₁ e₂ => by
        obtain ⟨w₁, k₁, he₁⟩ := hdecomp e₁
        obtain ⟨w₂, k₂, he₂⟩ := hdecomp e₂
        have hmul_eq : e₁ * e₂ = liftF (w₁ * w₂) * (k₁ * k₂).1 := by
          rw [he₁, he₂, map_mul, Subgroup.coe_mul]
          have hc := hK_cent k₁.1 k₁.2 (liftF w₂)
          calc liftF w₁ * k₁.1 * (liftF w₂ * k₂.1)
              = liftF w₁ * (k₁.1 * liftF w₂) * k₂.1 := by group
            _ = liftF w₁ * (liftF w₂ * k₁.1) * k₂.1 := by rw [hc.symm]
            _ = liftF w₁ * liftF w₂ * (k₁.1 * k₂.1) := by group
        rw [hΦ_eq e₁ w₁ k₁ he₁, hΦ_eq e₂ w₂ k₂ he₂, hΦ_eq (e₁ * e₂) (w₁ * w₂) (k₁ * k₂) hmul_eq,
          map_mul, map_mul]
        have hc : ιK k₁ * psiF w₂ = psiF w₂ * ιK k₁ :=
          (heisMod_central_commutator hAm (Multiplicative.toAdd (qK k₁))).1 (psiF w₂)
        calc psiF w₁ * psiF w₂ * (ιK k₁ * ιK k₂)
            = psiF w₁ * (psiF w₂ * ιK k₁) * ιK k₂ := by group
          _ = psiF w₁ * (ιK k₁ * psiF w₂) * ιK k₂ := by rw [hc.symm]
          _ = psiF w₁ * ιK k₁ * (psiF w₂ * ιK k₂) := by group }
  refine ⟨HeisMod A m, heisModGroup hAm, heisMod_finite A m, Φ, fun k => ?_⟩
  have hΦk : Φ k.1 = ιK k := by
    change ΦFun k.1 = ιK k
    have := hΦ_eq k.1 1 k (by simp)
    simpa using this
  rw [hΦk]
  constructor
  · intro h1
    have hz : Multiplicative.toAdd (qK k) = 0 := congrArg HeisMod.z h1
    simpa using congrArg Multiplicative.ofAdd hz
  · intro h1
    change (⟨Multiplicative.toAdd (qK k), 0, 0⟩ : HeisMod A m) = ⟨0, 0, 0⟩
    rw [h1]; simp

end BridsonSeifertProfinite.Proofs
