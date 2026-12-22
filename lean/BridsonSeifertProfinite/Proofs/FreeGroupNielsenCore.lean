-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### Elementary Nielsen Automorphisms of `FreeGroup (Fin r)` -/

/-- Elementary Nielsen swap automorphism swapping generators `i` and `j`. -/
def freeGroupSwap {r : ℕ} (i j : Fin r) : FreeGroup (Fin r) ≃* FreeGroup (Fin r) :=
  FreeGroup.freeGroupCongr (Equiv.swap i j)

/-- Elementary Nielsen sign-flip automorphism sending generator `i` to `i⁻¹` and fixing all others. -/
def freeGroupFlip {r : ℕ} (i : Fin r) : FreeGroup (Fin r) ≃* FreeGroup (Fin r) :=
  let f : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun k => if k = i then (FreeGroup.of k)⁻¹ else FreeGroup.of k
  { toFun := f
    invFun := f
    left_inv := by
      have h : f.comp f = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro k
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, FreeGroup.lift_apply_of]
        by_cases hk : k = i
        · subst hk; simp [FreeGroup.lift_apply_of]
        · simp [hk, FreeGroup.lift_apply_of]
      intro x; exact congrArg (fun m : FreeGroup (Fin r) →* _ => m x) h
    right_inv := by
      have h : f.comp f = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro k
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, FreeGroup.lift_apply_of]
        by_cases hk : k = i
        · subst hk; simp [FreeGroup.lift_apply_of]
        · simp [hk, FreeGroup.lift_apply_of]
      intro x; exact congrArg (fun m : FreeGroup (Fin r) →* _ => m x) h
    map_mul' := f.map_mul }

/-- Elementary Nielsen transvection automorphism (`i ≠ j`, `q : ℤ`):
sends generator `j` to `of j * (of i)^q` and fixes all other generators. -/
def freeGroupTransvec {r : ℕ} (i j : Fin r) (hij : i ≠ j) (q : ℤ) :
    FreeGroup (Fin r) ≃* FreeGroup (Fin r) :=
  let fwd : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun k => if k = j then FreeGroup.of j * (FreeGroup.of i) ^ q else FreeGroup.of k
  let bwd : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun k => if k = j then FreeGroup.of j * (FreeGroup.of i) ^ (-q) else FreeGroup.of k
  { toFun := fwd
    invFun := bwd
    left_inv := by
      have h : bwd.comp fwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro k
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, FreeGroup.lift_apply_of]
        by_cases hk : k = j
        · subst hk
          simp [hij, mul_assoc]
        · simp [hk]
      intro x; exact congrArg (fun m : FreeGroup (Fin r) →* _ => m x) h
    right_inv := by
      have h : fwd.comp bwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro k
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, FreeGroup.lift_apply_of]
        by_cases hk : k = j
        · subst hk
          simp [hij, mul_assoc]
        · simp [hk]
      intro x; exact congrArg (fun m : FreeGroup (Fin r) →* _ => m x) h
    map_mul' := fwd.map_mul }

/-- Lift an automorphism of `FreeGroup (Fin r)` to `FreeGroup (Fin (r + 1))` fixing generator `0`
and acting on generators `1, ..., r` via `Fin.succ`. -/
def freeGroupLiftSucc {r : ℕ} (α : FreeGroup (Fin r) ≃* FreeGroup (Fin r)) :
    FreeGroup (Fin (r + 1)) ≃* FreeGroup (Fin (r + 1)) :=
  let emb : FreeGroup (Fin r) →* FreeGroup (Fin (r + 1)) :=
    FreeGroup.lift fun k => FreeGroup.of k.succ
  let fwd : FreeGroup (Fin (r + 1)) →* FreeGroup (Fin (r + 1)) :=
    FreeGroup.lift (Fin.cases (FreeGroup.of 0) (fun k => emb (α (FreeGroup.of k))))
  let bwd : FreeGroup (Fin (r + 1)) →* FreeGroup (Fin (r + 1)) :=
    FreeGroup.lift (Fin.cases (FreeGroup.of 0) (fun k => emb (α.symm (FreeGroup.of k))))
  have hfwd_emb : fwd.comp emb = emb.comp α.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro k
    simp [fwd, emb]
  have hbwd_emb : bwd.comp emb = emb.comp α.symm.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro k
    simp [bwd, emb]
  { toFun := fwd
    invFun := bwd
    left_inv := by
      have h : bwd.comp fwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp [fwd, bwd]
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, FreeGroup.lift_apply_of, Fin.cases_succ]
          have h1 := congrArg (fun m : FreeGroup (Fin r) →* _ => m (α (FreeGroup.of j))) hbwd_emb
          simpa [emb] using h1
      intro x; exact congrArg (fun m : FreeGroup (Fin (r + 1)) →* _ => m x) h
    right_inv := by
      have h : fwd.comp bwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp [fwd, bwd]
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, FreeGroup.lift_apply_of, Fin.cases_succ]
          have h1 := congrArg (fun m : FreeGroup (Fin r) →* _ => m (α.symm (FreeGroup.of j))) hfwd_emb
          simpa [emb] using h1
      intro x; exact congrArg (fun m : FreeGroup (Fin (r + 1)) →* _ => m x) h
    map_mul' := fwd.map_mul }

/-! ### Euclidean Descent on a Single `ℤ`-Coordinate via Nielsen Automorphisms -/

private lemma exists_nielsen_single_nonzero {r : ℕ} (c : FreeGroup (Fin r) →* Multiplicative ℤ) :
    ∃ (α : FreeGroup (Fin r) ≃* FreeGroup (Fin r)),
      ∃ (i₀ : Option (Fin r)),
        (∀ j : Fin r, some j ≠ i₀ → Multiplicative.toAdd (c (α (FreeGroup.of j))) = 0) := by
  suffices h : ∀ (N : ℕ) (c : FreeGroup (Fin r) →* Multiplicative ℤ),
      (∑ j : Fin r, (Multiplicative.toAdd (c (FreeGroup.of j))).natAbs) = N →
      ∃ (α : FreeGroup (Fin r) ≃* FreeGroup (Fin r)) (i₀ : Option (Fin r)),
        ∀ j : Fin r, some j ≠ i₀ → Multiplicative.toAdd (c (α (FreeGroup.of j))) = 0 by
    exact h _ c rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c hN
    let v : Fin r → ℤ := fun j => Multiplicative.toAdd (c (FreeGroup.of j))
    by_cases htwo : ∃ i j : Fin r, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0
    · obtain ⟨i, j, hij, hvi, hvj⟩ := htwo
      have hex : ∃ a b : Fin r, a ≠ b ∧ v a ≠ 0 ∧ (v a).natAbs ≤ (v b).natAbs := by
        by_cases hle : (v i).natAbs ≤ (v j).natAbs
        · exact ⟨i, j, hij, hvi, hle⟩
        · exact ⟨j, i, hij.symm, hvj, le_of_not_ge hle⟩
      obtain ⟨a, b, hab, hva, hle⟩ := hex
      let q : ℤ := v b / v a
      let rem : ℤ := v b % v a
      have hdiv : v b + (-q) * v a = rem := by
        have h := Int.mul_ediv_add_emod (v b) (v a)
        dsimp only [q, rem]
        linarith
      have hrem_lt : rem.natAbs < (v a).natAbs := by
        have hnn : 0 ≤ rem := Int.emod_nonneg (v b) hva
        have hlt : rem < ((v a).natAbs : ℤ) := Int.emod_lt (v b) hva
        have habs : (rem.natAbs : ℤ) = rem := Int.natAbs_of_nonneg hnn
        omega
      let τ := freeGroupTransvec a b hab (-q)
      let c' := c.comp τ.toMonoidHom
      have hc'_val : ∀ k : Fin r,
          Multiplicative.toAdd (c' (FreeGroup.of k)) = if k = b then rem else v k := by
        intro k
        by_cases hkb : k = b
        · subst hkb
          simp only [c', τ, freeGroupTransvec, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.coe_mk, Equiv.coe_fn_mk, FreeGroup.lift_apply_of, ite_true, map_mul, map_zpow,
            toAdd_mul, toAdd_zpow, zsmul_eq_mul]
          exact hdiv
        · simp only [c', τ, freeGroupTransvec, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.coe_mk, Equiv.coe_fn_mk, FreeGroup.lift_apply_of, hkb, ite_false]
          rfl
      have hsum_lt : (∑ k : Fin r, (Multiplicative.toAdd (c' (FreeGroup.of k))).natAbs) < N := by
        rw [← hN]
        have hsum_eq :
            (∑ k : Fin r, (Multiplicative.toAdd (c' (FreeGroup.of k))).natAbs) + (v b).natAbs =
              (∑ k : Fin r, (v k).natAbs) + rem.natAbs := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
            (fun k => (Multiplicative.toAdd (c' (FreeGroup.of k))).natAbs) (Finset.mem_univ b)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
            (fun k => (v k).natAbs) (Finset.mem_univ b)
          have herase :
              ∑ k ∈ Finset.univ.erase b, (Multiplicative.toAdd (c' (FreeGroup.of k))).natAbs =
                ∑ k ∈ Finset.univ.erase b, (v k).natAbs := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkb : k ≠ b := Finset.ne_of_mem_erase hk
            rw [hc'_val k, ite_eq_right (fun h => (hkb h).elim)]
          rw [hc'_val b] at h1
          simp only [↓reduceIte] at h1
          omega
        have hlt_vb : rem.natAbs < (v b).natAbs := lt_of_lt_of_le hrem_lt hle
        have hN_v : (∑ k : Fin r, (v k).natAbs) = N := hN
        omega
      obtain ⟨α', i₀, hi₀⟩ := ih _ hsum_lt c' rfl
      refine ⟨α'.trans τ, i₀, ?_⟩
      intro j hj
      exact hi₀ j hj
    · push Not at htwo
      by_cases hex : ∃ i : Fin r, v i ≠ 0
      · obtain ⟨i, hi⟩ := hex
        refine ⟨MulEquiv.refl _, some i, ?_⟩
        intro j hj
        have hji : i ≠ j := fun h => hj (by subst h; rfl)
        exact htwo i j hji hi
      · push Not at hex
        exact ⟨MulEquiv.refl _, none, fun j _ => hex j⟩

/-! ### Standard Surjection & Reduction of Any Surjection `FreeGroup (Fin r) →* (Fin m → Multiplicative ℤ)` -/

/-- Standard surjection `FreeGroup (Fin r) →* (Fin m → Multiplicative ℤ)` (`m ≤ r`):
sends generator `j < m` to the `j`-th standard basis vector and `j ≥ m` to `1`. -/
def stdFreeToZPow (r m : ℕ) : FreeGroup (Fin r) →* (Fin m → Multiplicative ℤ) :=
  FreeGroup.lift fun j k => Multiplicative.ofAdd (if j.1 = k.1 then (1 : ℤ) else 0)

private lemma surj_to_z_forces_one {r : ℕ} (c : FreeGroup (Fin r) →* Multiplicative ℤ)
    (hsurj : Function.Surjective c) (i₀ : Option (Fin r))
    (hzero : ∀ j : Fin r, some j ≠ i₀ → Multiplicative.toAdd (c (FreeGroup.of j)) = 0) :
    ∃ i : Fin r, i₀ = some i ∧
      (Multiplicative.toAdd (c (FreeGroup.of i)) = 1 ∨
       Multiplicative.toAdd (c (FreeGroup.of i)) = -1) := by
  cases i₀ with
  | none =>
    have htriv : ∀ x : FreeGroup (Fin r), c x = 1 := by
      have h : c = 1 := by
        apply FreeGroup.ext_hom
        intro j
        have h0 := hzero j (by simp)
        simpa using congrArg Multiplicative.ofAdd h0
      intro x; rw [h]; rfl
    obtain ⟨x, hx⟩ := hsurj (Multiplicative.ofAdd (1 : ℤ))
    rw [htriv x] at hx
    have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd hx
    omega
  | some i =>
    refine ⟨i, rfl, ?_⟩
    set d : ℤ := Multiplicative.toAdd (c (FreeGroup.of i))
    have hdvd : ∀ x : FreeGroup (Fin r), d ∣ Multiplicative.toAdd (c x) := by
      let H : Subgroup (FreeGroup (Fin r)) :=
        { carrier := {x | d ∣ Multiplicative.toAdd (c x)}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq, map_mul, toAdd_mul] at ha hb ⊢
            exact dvd_add ha hb
          inv_mem' := fun {a} ha => by
            simp only [Set.mem_ofPred_eq, map_inv, toAdd_inv] at ha ⊢
            exact dvd_neg.mpr ha }
      have htop : H = ⊤ := by
        rw [eq_top_iff]
        have hsub : Subgroup.closure (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r))) ≤ H := by
          rw [Subgroup.closure_le]
          rintro _ ⟨j, rfl⟩
          show d ∣ Multiplicative.toAdd (c (FreeGroup.of j))
          by_cases hji : j = i
          · subst hji; exact dvd_refl d
          · rw [hzero j (by intro h; exact hji (Option.some.inj h))]
            exact dvd_zero d
        intro x _
        apply hsub
        exact FreeGroup.induction_on x (Subgroup.one_mem _)
          (fun j => Subgroup.subset_closure ⟨j, rfl⟩)
          (fun j _ => Subgroup.inv_mem _ (Subgroup.subset_closure ⟨j, rfl⟩))
          (fun _ _ ha hb => Subgroup.mul_mem _ ha hb)
      intro x
      have hx : x ∈ H := by rw [htop]; trivial
      exact hx
    obtain ⟨x, hx⟩ := hsurj (Multiplicative.ofAdd (1 : ℤ))
    have h1 : d ∣ (1 : ℤ) := by
      have := hdvd x
      rw [hx] at this
      simpa using this
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one h1)

/-- Main Nielsen reduction theorem: for every surjection
`φ : FreeGroup (Fin r) →* (Fin m → Multiplicative ℤ)`, we have `m ≤ r` and there exists an
explicit automorphism `α : FreeGroup (Fin r) ≃* FreeGroup (Fin r)` such that
`φ.comp α.toMonoidHom = stdFreeToZPow r m`. -/
theorem exists_freeGroup_aut_eq_std {m : ℕ} :
    ∀ {r : ℕ} (φ : FreeGroup (Fin r) →* (Fin m → Multiplicative ℤ)),
      Function.Surjective φ →
      m ≤ r ∧ ∃ α : FreeGroup (Fin r) ≃* FreeGroup (Fin r),
        φ.comp α.toMonoidHom = stdFreeToZPow r m := by
  induction m with
  | zero =>
    intro r φ _
    refine ⟨Nat.zero_le r, MulEquiv.refl _, ?_⟩
    apply FreeGroup.ext_hom
    intro j
    funext k
    exact Fin.elim0 k
  | succ m ih =>
    intro r φ hsurj
    let proj0 : (Fin (m + 1) → Multiplicative ℤ) →* Multiplicative ℤ :=
      Pi.evalMonoidHom (fun _ => Multiplicative ℤ) 0
    let c0 : FreeGroup (Fin r) →* Multiplicative ℤ := proj0.comp φ
    have hc0_surj : Function.Surjective c0 := by
      intro z
      obtain ⟨x, hx⟩ := hsurj (fun k => if k = 0 then z else 1)
      refine ⟨x, ?_⟩
      change φ x 0 = z
      rw [hx]; simp
    obtain ⟨α₁, i₀, hi₀⟩ := exists_nielsen_single_nonzero c0
    have hc0'_surj : Function.Surjective (c0.comp α₁.toMonoidHom) :=
      hc0_surj.comp α₁.surjective
    obtain ⟨i, rfl, hpm⟩ := surj_to_z_forces_one (c0.comp α₁.toMonoidHom) hc0'_surj i₀ hi₀
    cases r with
    | zero => exact Fin.elim0 i
    | succ r' =>
      let α₂ : FreeGroup (Fin (r' + 1)) ≃* FreeGroup (Fin (r' + 1)) :=
        (freeGroupSwap 0 i).trans α₁
      let φ₂ := φ.comp α₂.toMonoidHom
      have hφ₂_zero : ∀ j : Fin (r' + 1), j ≠ 0 →
          Multiplicative.toAdd (φ₂ (FreeGroup.of j) 0) = 0 := by
        intro j hj
        have hswap : Equiv.swap (0 : Fin (r' + 1)) i j ≠ i := by
          intro heq
          apply hj
          exact (Equiv.swap (0 : Fin (r' + 1)) i).injective
            (heq.trans (Equiv.swap_apply_left 0 i).symm)
        have h := hi₀ (Equiv.swap 0 i j) (by intro he; exact hswap (Option.some.inj he))
        simpa [φ₂, α₂, freeGroupSwap, c0, proj0] using h
      have hφ₂_0_pm : Multiplicative.toAdd (φ₂ (FreeGroup.of 0) 0) = 1 ∨
          Multiplicative.toAdd (φ₂ (FreeGroup.of 0) 0) = -1 := by
        simpa [φ₂, α₂, freeGroupSwap, c0, proj0] using hpm
      let α₃ : FreeGroup (Fin (r' + 1)) ≃* FreeGroup (Fin (r' + 1)) :=
        if Multiplicative.toAdd (φ₂ (FreeGroup.of 0) 0) = 1 then α₂
        else (freeGroupFlip 0).trans α₂
      let φ₃ := φ.comp α₃.toMonoidHom
      have hφ₃_0 : Multiplicative.toAdd (φ₃ (FreeGroup.of 0) 0) = 1 := by
        dsimp only [φ₃, α₃]
        split_ifs with h1
        · exact h1
        · have hm1 : Multiplicative.toAdd (φ₂ (FreeGroup.of 0) 0) = -1 :=
            hφ₂_0_pm.resolve_left h1
          change Multiplicative.toAdd (φ₂ ((freeGroupFlip 0) (FreeGroup.of 0)) 0) = 1
          simp [freeGroupFlip, hm1]
      have hφ₃_succ0 : ∀ j : Fin r', Multiplicative.toAdd (φ₃ (FreeGroup.of j.succ) 0) = 0 := by
        intro j
        have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
        dsimp only [φ₃, α₃]
        split_ifs
        · exact hφ₂_zero j.succ hj0
        · change Multiplicative.toAdd (φ₂ ((freeGroupFlip 0) (FreeGroup.of j.succ)) 0) = 0
          simp [freeGroupFlip, hj0, hφ₂_zero j.succ hj0]
      have hφ₃_surj : Function.Surjective φ₃ := hsurj.comp α₃.surjective
      let emb : FreeGroup (Fin r') →* FreeGroup (Fin (r' + 1)) :=
        FreeGroup.lift fun k => FreeGroup.of k.succ
      let tailProj : (Fin (m + 1) → Multiplicative ℤ) →* (Fin m → Multiplicative ℤ) :=
        { toFun := fun v k => v k.succ
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let φ_tail : FreeGroup (Fin r') →* (Fin m → Multiplicative ℤ) := tailProj.comp (φ₃.comp emb)
      have hφ_tail_surj : Function.Surjective φ_tail := by
        intro w
        let wExt : Fin (m + 1) → Multiplicative ℤ := Fin.cases 1 w
        obtain ⟨x, hx⟩ := hφ₃_surj wExt
        let p_tail : FreeGroup (Fin (r' + 1)) →* FreeGroup (Fin r') :=
          FreeGroup.lift (Fin.cases 1 (fun k => FreeGroup.of k))
        let exp0 : FreeGroup (Fin (r' + 1)) →* Multiplicative ℤ :=
          FreeGroup.lift (Fin.cases (Multiplicative.ofAdd (1 : ℤ)) (fun _ => 1))
        have hproj0_eq : proj0.comp φ₃ = exp0 := by
          apply FreeGroup.ext_hom
          intro k
          refine Fin.cases ?_ (fun j => ?_) k
          · change φ₃ (FreeGroup.of 0) 0 = Multiplicative.ofAdd (1 : ℤ)
            simpa using congrArg Multiplicative.ofAdd hφ₃_0
          · change φ₃ (FreeGroup.of j.succ) 0 = 1
            simpa using congrArg Multiplicative.ofAdd (hφ₃_succ0 j)
        have hdecomp : ∀ y : FreeGroup (Fin (r' + 1)),
            φ₃ y = φ₃ (FreeGroup.of 0) ^ (Multiplicative.toAdd (exp0 y)) * φ₃ (emb (p_tail y)) := by
          let rhs : FreeGroup (Fin (r' + 1)) →* (Fin (m + 1) → Multiplicative ℤ) :=
            { toFun := fun y =>
                φ₃ (FreeGroup.of 0) ^ (Multiplicative.toAdd (exp0 y)) * φ₃ (emb (p_tail y))
              map_one' := by simp
              map_mul' := fun a b => by
                simp only [map_mul, toAdd_mul, zpow_add]
                ac_rfl }
          have heq : φ₃ = rhs := by
            apply FreeGroup.ext_hom
            intro k
            refine Fin.cases ?_ (fun j => ?_) k
            · simp [rhs, exp0, p_tail, emb]
            · simp [rhs, exp0, p_tail, emb]
          intro y; exact congrArg (fun f : FreeGroup (Fin (r' + 1)) →* _ => f y) heq
        have hexp0_x : exp0 x = 1 := by
          have := congrArg (fun f : FreeGroup (Fin (r' + 1)) →* _ => f x) hproj0_eq
          change φ₃ x 0 = exp0 x at this
          rw [← this, hx]
          rfl
        refine ⟨p_tail x, ?_⟩
        funext k
        change φ₃ (emb (p_tail x)) k.succ = w k
        have hdx := hdecomp x
        rw [hexp0_x, toAdd_one, zpow_zero, one_mul] at hdx
        rw [← hdx, hx]
        rfl
      obtain ⟨hm_le, α_tail, hα_tail⟩ := ih φ_tail hφ_tail_surj
      refine ⟨Nat.succ_le_succ hm_le, ?_⟩
      let α₄ : FreeGroup (Fin (r' + 1)) ≃* FreeGroup (Fin (r' + 1)) :=
        (freeGroupLiftSucc α_tail).trans α₃
      let φ₄ := φ.comp α₄.toMonoidHom
      have hφ₄_0_0 : Multiplicative.toAdd (φ₄ (FreeGroup.of 0) 0) = 1 := by
        change Multiplicative.toAdd (φ₃ ((freeGroupLiftSucc α_tail) (FreeGroup.of 0)) 0) = 1
        simpa [freeGroupLiftSucc] using hφ₃_0
      have hφ₄_succ : ∀ j : Fin r',
          φ₄ (FreeGroup.of j.succ) = fun k : Fin (m + 1) =>
            Multiplicative.ofAdd (if j.succ.1 = k.1 then (1 : ℤ) else 0) := by
        intro j
        funext k
        refine Fin.cases ?_ (fun l => ?_) k
        · have h0 : proj0.comp (φ₃.comp emb) = 1 := by
            apply FreeGroup.ext_hom
            intro t
            change φ₃ (FreeGroup.of t.succ) 0 = 1
            simpa using congrArg Multiplicative.ofAdd (hφ₃_succ0 t)
          have hlift : (freeGroupLiftSucc α_tail) (FreeGroup.of j.succ) =
              emb (α_tail (FreeGroup.of j)) := by
            simp [freeGroupLiftSucc, emb]
          have hval : φ₄ (FreeGroup.of j.succ) 0 = 1 := by
            change φ₃ ((freeGroupLiftSucc α_tail) (FreeGroup.of j.succ)) 0 = 1
            rw [hlift]
            change (proj0.comp (φ₃.comp emb)) (α_tail (FreeGroup.of j)) = 1
            rw [h0]; rfl
          simpa using hval
        · have hlift : (freeGroupLiftSucc α_tail) (FreeGroup.of j.succ) =
              emb (α_tail (FreeGroup.of j)) := by
            simp [freeGroupLiftSucc, emb]
          have hval : φ₄ (FreeGroup.of j.succ) l.succ =
              (φ_tail.comp α_tail.toMonoidHom) (FreeGroup.of j) l := by
            change φ₃ ((freeGroupLiftSucc α_tail) (FreeGroup.of j.succ)) l.succ =
              φ₃ (emb (α_tail (FreeGroup.of j))) l.succ
            rw [hlift]
          rw [hval, hα_tail]
          simp [stdFreeToZPow]
      have hclear_aut : ∀ (t : ℕ) (ht : t ≤ m),
          ∃ β : FreeGroup (Fin (r' + 1)) ≃* FreeGroup (Fin (r' + 1)),
            (∀ j : Fin r', β (FreeGroup.of j.succ) = FreeGroup.of j.succ) ∧
            Multiplicative.toAdd (φ₄ (β (FreeGroup.of 0)) 0) = 1 ∧
            (∀ k : Fin m, k.1 < t → Multiplicative.toAdd (φ₄ (β (FreeGroup.of 0)) k.succ) = 0) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨MulEquiv.refl _, fun _ => rfl, hφ₄_0_0, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
        | succ t iht =>
          intro ht
          obtain ⟨β, hβ_succ, hβ_0, hβ_lt⟩ := iht (Nat.le_of_succ_le ht)
          let kt : Fin m := ⟨t, ht⟩
          let jt : Fin r' := ⟨t, by omega⟩
          let q : ℤ := Multiplicative.toAdd (φ₄ (β (FreeGroup.of 0)) kt.succ)
          let τ := freeGroupTransvec jt.succ 0 (Fin.succ_ne_zero jt) (-q)
          refine ⟨τ.trans β, ?_, ?_, ?_⟩
          · intro j
            have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
            change β (τ (FreeGroup.of j.succ)) = FreeGroup.of j.succ
            have hτj : τ (FreeGroup.of j.succ) = FreeGroup.of j.succ := by
              simp [τ, freeGroupTransvec, hne]
            rw [hτj]
            exact hβ_succ j
          · change Multiplicative.toAdd (φ₄ (β (τ (FreeGroup.of 0))) 0) = 1
            have hτ0 : τ (FreeGroup.of 0) = FreeGroup.of 0 * (FreeGroup.of jt.succ) ^ (-q) := by
              simp [τ, freeGroupTransvec]
            rw [hτ0, map_mul, map_zpow, hβ_succ jt, map_mul, map_zpow]
            simp [hβ_0, hφ₄_succ jt]
          · intro k hk
            change Multiplicative.toAdd (φ₄ (β (τ (FreeGroup.of 0))) k.succ) = 0
            have hτ0 : τ (FreeGroup.of 0) = FreeGroup.of 0 * (FreeGroup.of jt.succ) ^ (-q) := by
              simp [τ, freeGroupTransvec]
            rw [hτ0, map_mul, map_zpow, hβ_succ jt, map_mul, map_zpow]
            change Multiplicative.toAdd (φ₄ (β (FreeGroup.of 0)) k.succ *
                (φ₄ (FreeGroup.of jt.succ) k.succ) ^ (-q)) = 0
            rw [toAdd_mul, toAdd_zpow, zsmul_eq_mul, hφ₄_succ jt]
            simp only [toAdd_ofAdd]
            by_cases hkt : k.1 = t
            · have hk_eq : k = kt := Fin.ext hkt
              subst hk_eq
              simp [jt, kt, q]
            · have hlt : k.1 < t := by omega
              have hne : jt.succ.1 ≠ k.succ.1 := by simp [jt]; omega
              rw [ite_eq_right (fun h => (hne h).elim), mul_zero, add_zero]
              exact hβ_lt k hlt
      obtain ⟨β, hβ_succ, hβ_0, hβ_all⟩ := hclear_aut m (le_refl m)
      refine ⟨β.trans α₄, ?_⟩
      apply FreeGroup.ext_hom
      intro j
      funext k
      refine Fin.cases ?_ (fun j' => ?_) j
      · refine Fin.cases ?_ (fun k' => ?_) k
        · change φ₄ (β (FreeGroup.of 0)) 0 = Multiplicative.ofAdd (1 : ℤ)
          simpa using congrArg Multiplicative.ofAdd hβ_0
        · change φ₄ (β (FreeGroup.of 0)) k'.succ = Multiplicative.ofAdd (0 : ℤ)
          simpa using congrArg Multiplicative.ofAdd (hβ_all k' k'.isLt)
      · change φ₄ (β (FreeGroup.of j'.succ)) k = stdFreeToZPow (r' + 1) (m + 1) (FreeGroup.of j'.succ) k
        rw [hβ_succ j', hφ₄_succ j']
        simp [stdFreeToZPow]

/-- Unconditional Section 3.3 Nielsen Equivalence Theorem (Subsection 3.3, Nielsen equivalence):
any two surjections `φ, ψ : FreeGroup (Fin r) →* (Fin m → Multiplicative ℤ)` differ by
precomposition by an explicit automorphism `α : FreeGroup (Fin r) ≃* FreeGroup (Fin r)`. -/
theorem freeGroup_surj_zpow_equiv {r m : ℕ}
    (φ ψ : FreeGroup (Fin r) →* (Fin m → Multiplicative ℤ))
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    ∃ α : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ.comp α.toMonoidHom = ψ := by
  obtain ⟨_, α₁, hα₁⟩ := exists_freeGroup_aut_eq_std φ hφ
  obtain ⟨_, α₂, hα₂⟩ := exists_freeGroup_aut_eq_std ψ hψ
  refine ⟨α₂.symm.trans α₁, ?_⟩
  apply MonoidHom.ext
  intro x
  have h1 := congrArg (fun f : FreeGroup (Fin r) →* _ => f (α₂.symm x)) hα₁
  have h2 := congrArg (fun f : FreeGroup (Fin r) →* _ => f (α₂.symm x)) hα₂
  simpa using h1.trans h2.symm

/-- Decomposition of any tuple `d : ∀ i : Fin s, G i` as the ordered list product of its
coordinate `Pi.mulSingle` entries (valid for non-commutative groups `G i`). -/
private lemma pi_eq_list_prod_mulSingle {s : ℕ} {G : Fin s → Type*} [∀ i, Group (G i)]
    (d : ∀ i : Fin s, G i) :
    (List.ofFn fun i : Fin s => Pi.mulSingle i (d i)).prod = d := by
  funext j
  have heval : ∀ (n : ℕ) (f : Fin n → ∀ i : Fin s, G i),
      (List.ofFn f).prod j = (List.ofFn fun k : Fin n => f k j).prod := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons, Pi.mul_apply, ih, List.ofFn_succ, List.prod_cons]
  rw [heval s (fun i => Pi.mulSingle i (d i))]
  have hprod : ∀ (L : List (Fin s)), L.Nodup → j ∈ L →
      (L.map fun i => (Pi.mulSingle (M := G) i (d i)) j).prod = d j := by
    intro L hnd hj
    induction L with
    | nil => cases hj
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hj with rfl | hjt
      · have hrest : (t.map fun i => (Pi.mulSingle (M := G) i (d i)) j).prod = 1 := by
          have : ∀ x ∈ t.map (fun i => (Pi.mulSingle (M := G) i (d i)) j), x = 1 := by
            intro x hx
            rw [List.mem_map] at hx
            rcases hx with ⟨i, hit, rfl⟩
            have hij : i ≠ j := fun h => hnd.1 (h ▸ hit)
            exact Pi.mulSingle_eq_of_ne (Ne.symm hij) (d i)
          exact List.prod_eq_one this
        rw [Pi.mulSingle_eq_same, hrest, mul_one]
      · have haj : a ≠ j := fun h => hnd.1 (h ▸ hjt)
        rw [Pi.mulSingle_eq_of_ne (Ne.symm haj), one_mul, ih hnd.2 hjt]
  have hmap : (List.ofFn fun k : Fin s => (Pi.mulSingle (M := G) k (d k)) j) =
      (List.finRange s).map (fun i => (Pi.mulSingle (M := G) i (d i)) j) := by
    rw [List.ofFn_eq_map]
  rw [hmap]
  exact hprod (List.finRange s) (List.nodup_finRange s) (List.mem_finRange j)

/-- Factorwise Nielsen Automorphism Theorem for Section 3.3 (`D = ∏_{i=1}^s F_{r_i}`):
any two homomorphisms `χ₁, χ₂ : (∀ i : Fin s, FreeGroup (Fin (r i))) →* (Fin m → Multiplicative ℤ)`
that are surjective on every coordinate factor differ by a factorwise automorphism `Ψ : D ≃* D`,
which carries `ker χ₂` isomorphically onto `ker χ₁`. -/
theorem factorwise_freeGroup_kernel_iso {s m : ℕ} (r : Fin s → ℕ)
    (χ₁ χ₂ : (∀ i : Fin s, FreeGroup (Fin (r i))) →* (Fin m → Multiplicative ℤ))
    (h₁ : ∀ i : Fin s, Function.Surjective (fun x => χ₁ (Pi.mulSingle i x)))
    (h₂ : ∀ i : Fin s, Function.Surjective (fun x => χ₂ (Pi.mulSingle i x))) :
    ∃ Ψ : (∀ i : Fin s, FreeGroup (Fin (r i))) ≃* (∀ i : Fin s, FreeGroup (Fin (r i))),
      χ₁.comp Ψ.toMonoidHom = χ₂ ∧
      (∀ d, Ψ d ∈ χ₁.ker ↔ d ∈ χ₂.ker) ∧
      Nonempty (χ₂.ker ≃* χ₁.ker) := by
  let incl : ∀ i : Fin s, FreeGroup (Fin (r i)) →* (∀ j : Fin s, FreeGroup (Fin (r j))) :=
    fun i =>
      { toFun := Pi.mulSingle (M := fun j => FreeGroup (Fin (r j))) i
        map_one' := Pi.mulSingle_one i
        map_mul' := fun x y => by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.mulSingle_eq_of_ne hji] }
  have hex : ∀ i : Fin s, ∃ α : FreeGroup (Fin (r i)) ≃* FreeGroup (Fin (r i)),
      (χ₁.comp (incl i)).comp α.toMonoidHom = χ₂.comp (incl i) :=
    fun i => freeGroup_surj_zpow_equiv (χ₁.comp (incl i)) (χ₂.comp (incl i)) (h₁ i) (h₂ i)
  let α : ∀ i : Fin s, FreeGroup (Fin (r i)) ≃* FreeGroup (Fin (r i)) :=
    fun i => Classical.choose (hex i)
  have hα : ∀ i : Fin s,
      (χ₁.comp (incl i)).comp (α i).toMonoidHom = χ₂.comp (incl i) :=
    fun i => Classical.choose_spec (hex i)
  let Ψ : (∀ i : Fin s, FreeGroup (Fin (r i))) ≃* (∀ i : Fin s, FreeGroup (Fin (r i))) :=
    MulEquiv.piCongrRight α
  have hcomp : χ₁.comp Ψ.toMonoidHom = χ₂ := by
    apply MonoidHom.ext
    intro d
    change χ₁ (Ψ d) = χ₂ d
    have hL : χ₁ (Ψ d) = (List.ofFn fun i : Fin s => χ₁ (Pi.mulSingle i (α i (d i)))).prod := by
      have h1 := pi_eq_list_prod_mulSingle (Ψ d)
      rw [← h1, map_list_prod, List.map_ofFn]
      rfl
    have hR : χ₂ d = (List.ofFn fun i : Fin s => χ₂ (Pi.mulSingle i (d i))).prod := by
      have h1 := pi_eq_list_prod_mulSingle d
      conv_lhs => rw [← h1]
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [hL, hR]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    exact congrArg (fun f : FreeGroup (Fin (r i)) →* _ => f (d i)) (hα i)
  have hiff : ∀ d, Ψ d ∈ χ₁.ker ↔ d ∈ χ₂.ker := by
    intro d
    simp only [MonoidHom.mem_ker]
    have hval := congrArg (fun f : (∀ i : Fin s, FreeGroup (Fin (r i))) →* _ => f d) hcomp
    change χ₁ (Ψ d) = χ₂ d at hval
    rw [hval]
  let eker : χ₂.ker ≃* χ₁.ker :=
    { toFun := fun ⟨d, hd⟩ => ⟨Ψ d, (hiff d).mpr hd⟩
      invFun := fun ⟨d, hd⟩ => ⟨Ψ.symm d, (hiff (Ψ.symm d)).mp (by simpa using hd)⟩
      left_inv := fun ⟨d, _⟩ => Subtype.ext (Ψ.symm_apply_apply d)
      right_inv := fun ⟨d, _⟩ => Subtype.ext (Ψ.apply_symm_apply d)
      map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (Ψ.map_mul a b) }
  exact ⟨Ψ, hcomp, hiff, ⟨eker⟩⟩

end BridsonSeifertProfinite.Proofs
