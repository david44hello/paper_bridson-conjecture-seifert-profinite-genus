-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper3_Section4RealizeAndScale

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical

/-! ### Nonorientable Orbifold First Betti Number (`b₁ = g - 1`)

Completes the base-surface genus recovery for nonorientable bases (matching `Helper13_Section4AssemblyCore`'s
orientable `b₁ = 2g`): for `g ≥ 1` crosscaps and any cone orders `orders` with `∀ p ∈ orders, 1 ≤ p`,
`rationalB1 (OrbifoldGroup (.nonorientable g hg) orders) = g - 1`. -/

/-- **Unconditional Nonorientable Orbifold First Betti Number (`b₁ = g - 1`):**
Every cone generator is killed over `ℚ` (`p_i • x = 0`), and the single surface relation
`∏ a_i * ∏ c_j^2 = 1` imposes `2 • ∑ c_j = 0`, i.e., `∑ c_j = 0`, leaving a `(g - 1)`-dimensional
`ℚ`-vector space of homomorphisms to `ℚ`. -/
theorem orbifoldGroup_nonorientable_rationalB1
    (g : ℕ) (hg : 1 ≤ g) (orders : List ℕ) (hord : ∀ p ∈ orders, 1 ≤ p) :
    rationalB1 (OrbifoldGroup (.nonorientable g hg) orders) = g - 1 := by
  let B := OrbifoldGroup (.nonorientable g hg) orders
  let lastIdx : Fin g := ⟨g - 1, by omega⟩
  let toFun : HomToRat B → (Fin (g - 1) → ℚ) := fun φ j =>
    Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.crosscap ⟨j.1, by
      show j.1 < g; omega⟩)))
  let invVal (v : Fin (g - 1) → ℚ) : OrbifoldGen (.nonorientable g hg) orders.length → Multiplicative ℚ
    | .a _ => 1
    | .surfU j => Fin.elim0 j
    | .surfV j => Fin.elim0 j
    | .crosscap k =>
        if hk : k.1 < g - 1 then Multiplicative.ofAdd (v ⟨k.1, hk⟩)
        else Multiplicative.ofAdd (-(∑ j : Fin (g - 1), v j))
  have hinvRel : ∀ (v : Fin (g - 1) → ℚ) (r : FreeGroup (OrbifoldGen (.nonorientable g hg) orders.length)),
      OrbifoldRel (.nonorientable g hg) orders r → FreeGroup.lift (invVal v) r = 1 := by
    intro v r hr
    cases hr with
    | conePow i =>
      simp only [map_pow, FreeGroup.lift_apply_of, invVal, one_pow]
    | surfRel =>
      simp only [map_mul, orbifoldSurfaceWord, map_list_prod, List.map_ofFn, Function.comp_def,
        FreeGroup.lift_apply_of, map_inv, map_pow]
      have hprod1 : (List.ofFn fun _ : Fin orders.length => (1 : Multiplicative ℚ)).prod = 1 := by
        have h : ∀ l : List (Multiplicative ℚ), (∀ x ∈ l, x = 1) → l.prod = 1 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [List.prod_cons, hl a (by simp), one_mul]
            exact ih fun x hx => hl x (by simp [hx])
        exact h _ (by intro x hx; rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; rfl)
      have hprod0 : (List.ofFn fun j : Fin (BaseSurface.nonorientable g hg).orientGenus =>
          invVal v (.surfU j) * invVal v (.surfV j) * (invVal v (.surfU j))⁻¹ *
            (invVal v (.surfV j))⁻¹).prod = 1 := by
        simp [BaseSurface.orientGenus]
      simp only [invVal] at hprod1 ⊢
      rw [hprod1, one_mul, hprod0, one_mul]
      apply Multiplicative.toAdd.injective
      rw [toAdd_one, List.prod_ofFn]
      simp only [toAdd_prod, toAdd_pow]
      have hsum : ∑ k : Fin g, (2 : ℚ) * Multiplicative.toAdd (invVal v (.crosscap k)) = 0 := by
        rw [← Finset.mul_sum]
        have hsum0 : ∑ k : Fin g, Multiplicative.toAdd (invVal v (.crosscap k)) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
          have hlast : Multiplicative.toAdd (invVal v (.crosscap lastIdx)) =
              -(∑ j : Fin (g - 1), v j) := by
            simp [invVal, lastIdx]
          have hrest : ∑ k ∈ Finset.univ.erase lastIdx,
              Multiplicative.toAdd (invVal v (.crosscap k)) = ∑ j : Fin (g - 1), v j := by
            refine Finset.sum_bij (fun (k : Fin g) (hk : k ∈ Finset.univ.erase lastIdx) =>
              (⟨k.1, by
                have hne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
                have hval : k.1 ≠ g - 1 := fun h => hne (Fin.ext h)
                omega⟩ : Fin (g - 1))) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j _
              refine ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, rfl⟩
              have := congrArg Fin.val h
              change j.1 = g - 1 at this
              omega
            · intro k hk
              have hne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
              have hlt : k.1 < g - 1 := by
                have hval : k.1 ≠ g - 1 := fun h => hne (Fin.ext h)
                omega
              simp [invVal, hlt]
          rw [hlast, hrest, neg_add_cancel]
        rw [hsum0, mul_zero]
      have hcast : ∀ k : Fin g, (2 : ℕ) • Multiplicative.toAdd (invVal v (.crosscap k)) =
          (2 : ℚ) * Multiplicative.toAdd (invVal v (.crosscap k)) := fun k => by
        rw [nsmul_eq_mul]; norm_num
      show ∑ k : Fin g, (2 : ℕ) • Multiplicative.toAdd (invVal v (.crosscap k)) = 0
      simp_rw [hcast]
      exact hsum
  let invFun : (Fin (g - 1) → ℚ) → HomToRat B := fun v =>
    Additive.ofMul (PresentedGroup.toGroup (f := invVal v) (fun r hr => hinvRel v r hr))
  have hphi_a : ∀ (φ : HomToRat B) (i : Fin orders.length),
      Additive.toMul φ (PresentedGroup.of (.a i)) = 1 := by
    intro φ i
    have hrel := PresentedGroup.one_of_mem
      (rels := { r : FreeGroup (OrbifoldGen (.nonorientable g hg) orders.length) |
        OrbifoldRel (.nonorientable g hg) orders r })
      (OrbifoldRel.conePow i)
    have h1 : Additive.toMul φ ((PresentedGroup.of (.a i)) ^ (orders.get i)) = 1 := by
      change Additive.toMul φ (PresentedGroup.mk _ ((FreeGroup.of (.a i)) ^ (orders.get i))) = 1
      rw [hrel, map_one]
    rw [map_pow] at h1
    have h2 : ((orders.get i : ℕ) : ℚ) *
        Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.a i))) = 0 := by
      have h3 := congrArg Multiplicative.toAdd h1
      simpa [toAdd_pow, nsmul_eq_mul] using h3
    have hp_ne : ((orders.get i : ℕ) : ℚ) ≠ 0 := by
      have hp1 : 1 ≤ orders.get i := hord _ (List.get_mem _ _)
      exact Nat.cast_ne_zero.mpr (by omega)
    have h0 := (mul_eq_zero.mp h2).resolve_left hp_ne
    exact Multiplicative.toAdd.injective (by simpa using h0)
  have hphi_last : ∀ (φ : HomToRat B),
      Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.crosscap lastIdx))) =
        -(∑ j : Fin (g - 1), toFun φ j) := by
    intro φ
    have hrel := PresentedGroup.one_of_mem
      (rels := { r : FreeGroup (OrbifoldGen (.nonorientable g hg) orders.length) |
        OrbifoldRel (.nonorientable g hg) orders r })
      (OrbifoldRel.surfRel (base := .nonorientable g hg) (orders := orders))
    have h1 : Additive.toMul φ (PresentedGroup.mk _
        ((List.ofFn fun i : Fin orders.length => FreeGroup.of (.a i)).prod *
          orbifoldSurfaceWord (.nonorientable g hg) orders.length)) = 1 := by
      rw [hrel, map_one]
    simp only [map_mul, orbifoldSurfaceWord, map_list_prod, List.map_ofFn, Function.comp_def,
      map_inv, map_pow] at h1
    have hpa : (List.ofFn fun i : Fin orders.length =>
        Additive.toMul φ (PresentedGroup.mk _ (FreeGroup.of (.a i)))).prod = 1 := by
      have h : ∀ l : List (Multiplicative ℚ), (∀ x ∈ l, x = 1) → l.prod = 1 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.prod_cons, hl a (by simp), one_mul]
          exact ih fun x hx => hl x (by simp [hx])
      exact h _ (by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hphi_a φ i)
    have hp0 : (List.ofFn fun j : Fin (BaseSurface.nonorientable g hg).orientGenus =>
        Additive.toMul φ (PresentedGroup.mk _ (FreeGroup.of (.surfU j))) *
        Additive.toMul φ (PresentedGroup.mk _ (FreeGroup.of (.surfV j))) *
        (Additive.toMul φ (PresentedGroup.mk _ (FreeGroup.of (.surfU j))))⁻¹ *
        (Additive.toMul φ (PresentedGroup.mk _ (FreeGroup.of (.surfV j))))⁻¹).prod = 1 := by
      simp [BaseSurface.orientGenus]
    rw [hpa, one_mul, hp0, one_mul] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_one, List.prod_ofFn, toAdd_prod] at h2
    have hsum0 : ∑ k : Fin g,
        Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.crosscap k))) = 0 := by
      have h3 : (2 : ℚ) * ∑ k : Fin g,
          Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.crosscap k))) = 0 := by
        rw [Finset.mul_sum]
        have hterm : ∀ k : Fin g,
            (2 : ℚ) * Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.crosscap k))) =
            Multiplicative.toAdd ((Additive.toMul φ (PresentedGroup.of (.crosscap k))) ^ 2) := fun k => by
          rw [toAdd_pow, nsmul_eq_mul]; norm_num
        simp_rw [hterm]
        exact h2
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)] at hsum0
    have hrest : ∑ k ∈ Finset.univ.erase lastIdx,
        Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.crosscap k))) =
        ∑ j : Fin (g - 1), toFun φ j := by
      refine Finset.sum_bij (fun (k : Fin g) (hk : k ∈ Finset.univ.erase lastIdx) =>
        (⟨k.1, by
          have hne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
          have hval : k.1 ≠ g - 1 := fun h => hne (Fin.ext h)
          omega⟩ : Fin (g - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        refine ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, rfl⟩
        have := congrArg Fin.val h
        change j.1 = g - 1 at this
        omega
      · intro k _; rfl
    rw [hrest] at hsum0
    linarith
  let e : HomToRat B ≃ₗ[ℚ] (Fin (g - 1) → ℚ) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun φ₁ φ₂ => by
        funext j
        change Multiplicative.toAdd ((Additive.toMul φ₁) _ * (Additive.toMul φ₂) _) = _
        rw [toAdd_mul]; rfl
      map_smul' := fun c φ => by
        funext j
        change Multiplicative.toAdd (Multiplicative.ofAdd (c * _)) = _
        simp [toFun]
      left_inv := fun φ => by
        apply Additive.toMul.injective
        apply PresentedGroup.ext
        intro gen
        cases gen with
        | a i =>
          simp only [invFun, toMul_ofMul, PresentedGroup.toGroup.of]
          exact (hphi_a φ i).symm
        | surfU j => exact Fin.elim0 j
        | surfV j => exact Fin.elim0 j
        | crosscap k =>
          simp only [invFun, toMul_ofMul, PresentedGroup.toGroup.of]
          by_cases hk : k.1 < g - 1
          · simp only [invVal, hk, ↓reduceDIte, toFun]
            exact ofAdd_toAdd _
          · simp only [invVal, hk, ↓reduceDIte]
            have hkl : k = lastIdx := Fin.ext (by
              have hlt : k.1 < g := k.isLt
              change k.1 = g - 1
              omega)
            rw [hkl, ← hphi_last φ]
            exact ofAdd_toAdd _
      right_inv := fun v => by
        funext j
        have hstep : (PresentedGroup.toGroup (f := invVal v) (fun r hr => hinvRel v r hr))
            (PresentedGroup.of (.crosscap ⟨j.1, by show j.1 < g; omega⟩)) =
            invVal v (.crosscap ⟨j.1, by show j.1 < g; omega⟩) :=
          PresentedGroup.toGroup.of _
        change Multiplicative.toAdd ((PresentedGroup.toGroup (f := invVal v)
          (fun r hr => hinvRel v r hr))
          (PresentedGroup.of (.crosscap ⟨j.1, by show j.1 < g; omega⟩))) = v j
        rw [hstep]
        simp [invVal, j.isLt] }
  change Module.finrank ℚ (HomToRat B) = g - 1
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

end BridsonSeifertProfinite.Proofs
