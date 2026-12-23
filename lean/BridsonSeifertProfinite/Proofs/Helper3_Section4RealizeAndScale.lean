-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import BridsonSeifertProfinite.Proofs.Section4Presentations
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical

/-! ### Section 4 Pure-Algebraic Cores (Bieberbach Cocycle Averaging,
Torsion-Free Seifert Extension Realization, and Completed-Abelianization Scaling Equations) -/

/-- **Step 1 (Bieberbach Cocycle Averaging, Subsection 4.1, crystallographic lattice):**
Given a finite group `F` acting linearly by automorphisms `ρ : F →* (Fin j → ℤ) ≃+ (Fin j → ℤ)`
and a 2-cocycle `c : F → F → (Fin j → ℤ)` (`c x y + c (x * y) z = c x (y * z) + ρ x (c y z)`),
the averaged rational vector `t x := (Fintype.card F : ℚ)⁻¹ • ∑ z : F, ((c x z · : ℚ))`
satisfies `t x + ρ_ℚ x (t y) - t (x * y) = c x y` in `Fin j → ℚ`! -/
theorem bieberbach_cocycle_averaging
    {F : Type*} [Group F] [Fintype F] {j : ℕ}
    (ρ : F → ((Fin j → ℤ) ≃+ (Fin j → ℤ)))
    (hρ_one : ∀ v, ρ 1 v = v)
    (hρ_mul : ∀ x y v, ρ (x * y) v = ρ x (ρ y v))
    (c : F → F → (Fin j → ℤ))
    (hcocyc : ∀ x y z : F, c x y + c (x * y) z = c x (y * z) + ρ x (c y z)) :
    ∃ (ρQ : F → ((Fin j → ℚ) ≃ₗ[ℚ] (Fin j → ℚ))) (t : F → (Fin j → ℚ)),
      (∀ w, ρQ 1 w = w) ∧
      (∀ x y w, ρQ (x * y) w = ρQ x (ρQ y w)) ∧
      (∀ (x : F) (v : Fin j → ℤ) (i : Fin j), ρQ x (fun k => (v k : ℚ)) i = ((ρ x v i : ℤ) : ℚ)) ∧
      (∀ (x y : F) (i : Fin j), t x i + ρQ x (t y) i - t (x * y) i = (c x y i : ℚ)) := by
  -- The rational extension of `ρ x`, as the matrix whose `k`-th column is `ρ x (Pi.single k 1)`.
  let M : F → ((Fin j → ℚ) →ₗ[ℚ] (Fin j → ℚ)) := fun x =>
    Matrix.toLin' (Matrix.of fun i k => ((ρ x (Pi.single k 1) i : ℤ) : ℚ))
  have hM_int : ∀ (x : F) (v : Fin j → ℤ),
      M x (fun k => (v k : ℚ)) = fun i => ((ρ x v i : ℤ) : ℚ) := by
    intro x v
    funext i
    have hv : ρ x v = ∑ k, v k • ρ x (Pi.single k 1) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_zsmul]
      congr 1
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl]
    rw [hv, Finset.sum_apply]
    simp only [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hsingle : ∀ k : Fin j,
      (Pi.single k (1 : ℚ) : Fin j → ℚ) = fun l => (((Pi.single k 1 : Fin j → ℤ) l : ℤ) : ℚ) := by
    intro k
    funext l
    by_cases hl : l = k
    · subst hl; simp
    · simp [Pi.single_eq_of_ne hl]
  have hM_one : M 1 = LinearMap.id := by
    refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.id_apply]
    rw [hsingle k, hM_int, hρ_one]
  have hM_mul : ∀ x y : F, M (x * y) = (M x).comp (M y) := by
    intro x y
    refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    rw [hsingle k, hM_int, hM_int, hM_int, hρ_mul]
  let ρQ : F → ((Fin j → ℚ) ≃ₗ[ℚ] (Fin j → ℚ)) := fun x =>
    LinearEquiv.ofLinearMap (M x) (M x⁻¹)
      (by rw [← hM_mul, mul_inv_cancel, hM_one]) (by rw [← hM_mul, inv_mul_cancel, hM_one])
  have hρQ : ∀ x w, ρQ x w = M x w := fun _ _ => rfl
  let t : F → (Fin j → ℚ) := fun x => (Fintype.card F : ℚ)⁻¹ • ∑ z : F, fun i => (c x z i : ℚ)
  refine ⟨ρQ, t, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [hρQ, hM_one, LinearMap.id_apply]
  · intro x y w
    rw [hρQ, hρQ, hρQ, hM_mul, LinearMap.comp_apply]
  · intro x v i
    rw [hρQ, hM_int]
  · intro x y i
    have hcard : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have ht : ∀ u : F, t u i = (Fintype.card F : ℚ)⁻¹ * ∑ z : F, (c u z i : ℚ) := by
      intro u
      simp only [t, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hρt : ρQ x (t y) i =
        (Fintype.card F : ℚ)⁻¹ * ∑ z : F, ((ρ x (c y z) i : ℤ) : ℚ) := by
      rw [hρQ, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by rw [hM_int]
    have hsum : (Fintype.card F : ℚ) * (c x y i : ℚ) + ∑ z : F, (c (x * y) z i : ℚ) =
        ∑ z : F, (c x z i : ℚ) + ∑ z : F, ((ρ x (c y z) i : ℤ) : ℚ) := by
      have hshift : ∑ z : F, (c x (y * z) i : ℚ) = ∑ z : F, (c x z i : ℚ) :=
        Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun _ => rfl
      rw [← hshift, ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.card_univ,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      exact_mod_cast congrFun (hcocyc x y z) i
    rw [ht, ht, hρt]
    field_simp
    linear_combination -hsum

/-- Concrete standard 2-orbifold group (no mirror boundary) for a base surface `base` and cone
orders `orders : List ℕ` (the statements take each `> 1`):
`⟨a_i, surfU_j, surfV_j, crosscap_j | a_i^{p_i} = 1, (∏ a_i) * orbifoldSurfaceWord = 1⟩`. -/
inductive OrbifoldGen (base : BaseSurface) (k : ℕ) where
  | a (i : Fin k)
  | surfU (j : Fin base.orientGenus)
  | surfV (j : Fin base.orientGenus)
  | crosscap (j : Fin base.crosscapCount)
  deriving DecidableEq

def orbifoldSurfaceWord (base : BaseSurface) (k : ℕ) : FreeGroup (OrbifoldGen base k) :=
  (List.ofFn fun j : Fin base.orientGenus =>
    FreeGroup.of (.surfU j) * FreeGroup.of (.surfV j) *
      (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of (.surfV j))⁻¹).prod *
  (List.ofFn fun j : Fin base.crosscapCount => (FreeGroup.of (.crosscap j)) ^ 2).prod

inductive OrbifoldRel (base : BaseSurface) (orders : List ℕ) :
    FreeGroup (OrbifoldGen base orders.length) → Prop
  | conePow (i : Fin orders.length) :
      OrbifoldRel base orders ((FreeGroup.of (.a i)) ^ (orders.get i))
  | surfRel :
      OrbifoldRel base orders
        ((List.ofFn fun i : Fin orders.length => FreeGroup.of (.a i)).prod *
          orbifoldSurfaceWord base orders.length)

abbrev OrbifoldGroup (base : BaseSurface) (orders : List ℕ) : Type :=
  PresentedGroup { r : FreeGroup (OrbifoldGen base orders.length) | OrbifoldRel base orders r }

/-- Normalizing one cone lift: if `g` commutes with `z`, some power relation `g ^ p = z ^ (-q₀)`
holds, and no smaller positive power of `g` lies in `⟨z⟩`, then torsion-freeness forces
`gcd(p, q) = 1` for the residue `q` of `q₀` modulo `p`, and `g` can be shifted by a power of `z`
to satisfy `g ^ p = z ^ (-q)`. -/
private theorem exists_normalized_cone_lift {G : Type*} [Group G]
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (z g : G) (p : ℕ) (hp : 1 < p) (hcomm : g * z = z * g) (q₀ : ℤ) (hpow : g ^ p = z ^ (-q₀))
    (hmin : ∀ (m : ℕ) (s : ℤ), g ^ m * z ^ s = 1 → p ∣ m) :
    ∃ (cd : ConeData) (s : ℤ), cd.p = p ∧ (g * z ^ s) ^ p = z ^ (-(cd.q : ℤ)) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hp
  have hmod_nonneg : 0 ≤ q₀ % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have hmod_lt : q₀ % (p : ℤ) < p := Int.emod_lt_of_pos _ hpZ
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hmod_nonneg
  have hq_lt : q < p := by omega
  have hdecomp : q₀ = (p : ℤ) * (q₀ / p) + q := by
    rw [← hq]; exact (Int.mul_ediv_add_emod q₀ p).symm
  have hcommute : Commute g z := hcomm
  have hrel : (g * z ^ (q₀ / (p : ℤ))) ^ p = z ^ (-(q : ℤ)) := by
    rw [(hcommute.zpow_right _).mul_pow, hpow, ← zpow_natCast (z ^ (q₀ / (p : ℤ))) p,
      ← zpow_mul, ← zpow_add]
    congr 1
    linear_combination -hdecomp
  have hcomm' : (g * z ^ (q₀ / (p : ℤ))) * z = z * (g * z ^ (q₀ / (p : ℤ))) :=
    (hcommute.mul_left ((Commute.refl z).zpow_left _))
  have hgcd_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left _ (by omega)
  have hone := (torsion_free_seifert_extension_constraints_proof G htf z).2
    (g * z ^ (q₀ / (p : ℤ))) p q (Nat.gcd p q) hcomm' hrel
    (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q) hgcd_pos
  have hdvd : p ∣ p / Nat.gcd p q := by
    refine hmin _ ((q₀ / (p : ℤ)) * ((p / Nat.gcd p q : ℕ) : ℤ) + ((q / Nat.gcd p q : ℕ) : ℤ)) ?_
    rw [(hcommute.zpow_right _).mul_pow, mul_assoc, ← zpow_natCast (z ^ (q₀ / (p : ℤ))),
      ← zpow_mul, ← zpow_natCast z, ← zpow_add] at hone
    exact hone
  have hcop : Nat.Coprime p q := by
    have hdiv_pos : 0 < p / Nat.gcd p q :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p q)) hgcd_pos
    have hle : p ≤ p / Nat.gcd p q := Nat.le_of_dvd hdiv_pos hdvd
    by_contra hne
    have hlt : p / Nat.gcd p q < p :=
      Nat.div_lt_self (by omega) (by
        have : Nat.gcd p q ≠ 1 := hne
        omega)
    omega
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, Nat.coprime_zero_right] at hcop
      omega
    · exact h0
  exact ⟨⟨p, q, hp, hq_pos, hq_lt, hcop⟩, q₀ / (p : ℤ), rfl, hrel⟩

/-- The cyclic subgroup generated by the fibre `h` is normal in every `SeifertGroup S`. -/
private theorem seifertGroup_zpowers_h_normal (S : SeifertSymbol) :
    (Subgroup.zpowers (SeifertGroup.h S)).Normal := by
  have hsign : ∀ g : SeifertGroup S,
      g * SeifertGroup.h S * g⁻¹ = SeifertGroup.h S ∨
        g * SeifertGroup.h S * g⁻¹ = (SeifertGroup.h S)⁻¹ := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range
        (PresentedGroup.of : SeifertGen S → SeifertGroup S)) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      cases y with
      | h => exact Or.inl (mul_inv_cancel_right _ _)
      | a i => exact Or.inl (mul_inv_eq_of_eq_mul (SeifertGroup.coneComm S i))
      | surfU j => exact Or.inl (mul_inv_eq_of_eq_mul (SeifertGroup.surfUComm S j))
      | surfV j => exact Or.inl (mul_inv_eq_of_eq_mul (SeifertGroup.surfVComm S j))
      | crosscap j => exact Or.inr (SeifertGroup.crosscapInv S j)
    | one => left; simp
    | mul x y _ _ hx hy =>
      have hxy : x * y * SeifertGroup.h S * (x * y)⁻¹ =
          x * (y * SeifertGroup.h S * y⁻¹) * x⁻¹ := by group
      have hinv : x * (SeifertGroup.h S)⁻¹ * x⁻¹ = (x * SeifertGroup.h S * x⁻¹)⁻¹ := by group
      rw [hxy]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hy]
      · exact Or.inl hx
      · right; rw [hinv, hx]
      · exact Or.inr hx
      · left; rw [hinv, hx, inv_inv]
    | inv x _ hx =>
      rcases hx with hx | hx
      · left
        calc x⁻¹ * SeifertGroup.h S * x⁻¹⁻¹
            = x⁻¹ * (x * SeifertGroup.h S * x⁻¹) * x⁻¹⁻¹ := by rw [hx]
          _ = SeifertGroup.h S := by group
      · right
        calc x⁻¹ * SeifertGroup.h S * x⁻¹⁻¹
            = (x⁻¹ * (SeifertGroup.h S)⁻¹ * x)⁻¹ := by group
          _ = (x⁻¹ * (x * SeifertGroup.h S * x⁻¹) * x)⁻¹ := by rw [hx]
          _ = (SeifertGroup.h S)⁻¹ := by group
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  rw [← conj_zpow]
  rcases hsign g with h1 | h1 <;> rw [h1]
  · exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
  · exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) k

/-- **Step 2 (Realizing a Torsion-Free Seifert Extension, Subsection 4.2, Realizing the extension):**
Let `G` be a torsion-free group (`∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1`), let
`π : G →* OrbifoldGroup base orders` be a surjection (`∀ p ∈ orders, 1 < p`) whose kernel
`π.ker` is infinite cyclic (`eK : π.ker ≃* Multiplicative ℤ`, generator `z`), and suppose
every lift of `a_i, surfU_j, surfV_j` centralizes `z` while every lift of `crosscap_j`
inverts `z`. Then there exists a normalized `SeifertSymbol S'` with `S'.base = base` and
`S'.cones.map ConeData.p = orders` such that **`Nonempty (G ≃* SeifertGroup S')`**! -/
theorem realize_seifert_presentation_of_torsion_free
    (base : BaseSurface) (orders : List ℕ) (horders : ∀ p ∈ orders, 1 < p)
    (hcone_exact_order : ∀ i : Fin orders.length,
      orderOf (PresentedGroup.of (.a i) : OrbifoldGroup base orders) = orders.get i)
    (G : Type) [Group G]
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (π : G →* OrbifoldGroup base orders) (hπ_surj : Function.Surjective π)
    (z : G) (hz_ker : z ∈ π.ker)
    (hz_gen : ∀ x ∈ π.ker, ∃ k : ℤ, x = z ^ k)
    (hz_inf : ∀ k : ℤ, z ^ k = 1 → k = 0)
    (hact_a : ∀ i : Fin orders.length, ∀ g : G, π g = PresentedGroup.of (.a i) → g * z * g⁻¹ = z)
    (hact_u : ∀ j : Fin base.orientGenus, ∀ g : G, π g = PresentedGroup.of (.surfU j) → g * z * g⁻¹ = z)
    (hact_v : ∀ j : Fin base.orientGenus, ∀ g : G, π g = PresentedGroup.of (.surfV j) → g * z * g⁻¹ = z)
    (hact_c : ∀ j : Fin base.crosscapCount, ∀ g : G, π g = PresentedGroup.of (.crosscap j) → g * z * g⁻¹ = z⁻¹) :
    ∃ S' : SeifertSymbol,
      S'.base = base ∧
      S'.cones.map ConeData.p = orders ∧
      ∃ e : G ≃* SeifertGroup S', e z = PresentedGroup.of (.h : SeifertGen S') := by
  have hker : ∀ g : G, π g = 1 → ∃ k : ℤ, g = z ^ k := fun g hg => hz_gen g hg
  have hπz : ∀ k : ℤ, π (z ^ k) = 1 := fun k => by
    rw [map_zpow, MonoidHom.mem_ker.mp hz_ker, one_zpow]
  -- Lifts of the generators, with the cone lifts normalized.
  have hcone : ∀ i : Fin orders.length, ∃ (cd : ConeData) (g : G),
      cd.p = orders.get i ∧ π g = PresentedGroup.of (.a i) ∧ g ^ cd.p = z ^ (-(cd.q : ℤ)) := by
    intro i
    obtain ⟨g₀, hg₀⟩ := hπ_surj (PresentedGroup.of (.a i))
    have hrel : (PresentedGroup.of (.a i) : OrbifoldGroup base orders) ^ orders.get i = 1 := by
      rw [← hcone_exact_order i]; exact pow_orderOf_eq_one _
    obtain ⟨k, hk⟩ := hker (g₀ ^ orders.get i) (by rw [map_pow, hg₀, hrel])
    obtain ⟨cd, s, hcd, hpow⟩ := exists_normalized_cone_lift htf z g₀ (orders.get i)
      (horders _ (List.get_mem _ _)) (mul_inv_eq_iff_eq_mul.mp (hact_a i g₀ hg₀)) (-k)
      (by rw [neg_neg]; exact hk)
      (by
        intro m s hms
        have h1 := congrArg π hms
        rw [map_mul, hπz, mul_one, map_pow, hg₀, map_one] at h1
        rw [← hcone_exact_order i]
        exact orderOf_dvd_of_pow_eq_one h1)
    refine ⟨cd, g₀ * z ^ s, hcd, by rw [map_mul, hπz, mul_one, hg₀], ?_⟩
    rw [hcd]; exact hpow
  choose cd aG hcd_p haG_π haG_pow using hcone
  choose uG huG using fun j => hπ_surj (PresentedGroup.of (.surfU j))
  choose vG hvG using fun j => hπ_surj (PresentedGroup.of (.surfV j))
  choose cG hcG using fun j => hπ_surj (PresentedGroup.of (.crosscap j))
  -- The surface relator lies in the kernel, hence is a power of `z`.
  have hsurf_ker : π ((List.ofFn aG).prod *
      ((List.ofFn fun j => uG j * vG j * (uG j)⁻¹ * (vG j)⁻¹).prod *
       (List.ofFn fun j => (cG j) ^ 2).prod)) = 1 := by
    have h1 : PresentedGroup.mk { r | OrbifoldRel base orders r }
        ((List.ofFn fun i : Fin orders.length => FreeGroup.of (.a i)).prod *
          orbifoldSurfaceWord base orders.length) = 1 :=
      PresentedGroup.one_of_mem OrbifoldRel.surfRel
    simp only [orbifoldSurfaceWord, map_mul, map_list_prod, List.map_ofFn,
      Function.comp_def, map_inv, map_pow] at h1
    simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, map_pow,
      haG_π, huG, hvG, hcG]
    exact h1
  obtain ⟨b, hb⟩ := hker _ hsurf_ker
  let S : SeifertSymbol := ⟨b, base, List.ofFn cd⟩
  have hlen : S.cones.length = orders.length := List.length_ofFn
  have hget : ∀ i : Fin S.cones.length, S.cones.get i = cd (Fin.cast hlen i) :=
    fun i => List.get_ofFn cd i
  have hmap : S.cones.map ConeData.p = orders := by
    change (List.ofFn cd).map ConeData.p = orders
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get orders]
    exact congrArg List.ofFn (funext hcd_p)
  -- The comparison homomorphism.
  let Ψ : SeifertGroup S →* G := SeifertGroup.lift z (fun i => aG (Fin.cast hlen i)) uG vG cG
    (fun i => mul_inv_eq_iff_eq_mul.mp (hact_a _ _ (haG_π _)))
    (fun i => by rw [hget i]; exact haG_pow _)
    (fun j => mul_inv_eq_iff_eq_mul.mp (hact_u j _ (huG j)))
    (fun j => mul_inv_eq_iff_eq_mul.mp (hact_v j _ (hvG j)))
    (fun j => hact_c j _ (hcG j))
    (by rw [← List.ofFn_congr hlen.symm aG]; exact hb)
  have hΨh : Ψ (SeifertGroup.h S) = z := PresentedGroup.toGroup.of _
  have hΨa : ∀ i, Ψ (SeifertGroup.a S i) = aG (Fin.cast hlen i) :=
    fun i => PresentedGroup.toGroup.of _
  have hΨu : ∀ j, Ψ (SeifertGroup.surfU S j) = uG j := fun j => PresentedGroup.toGroup.of _
  have hΨv : ∀ j, Ψ (SeifertGroup.surfV S j) = vG j := fun j => PresentedGroup.toGroup.of _
  have hΨc : ∀ j, Ψ (SeifertGroup.crosscap S j) = cG j := fun j => PresentedGroup.toGroup.of _
  -- Surjectivity.
  have hΨ_surj : Function.Surjective Ψ := by
    have hcomp : ∀ y : OrbifoldGroup base orders, y ∈ (π.comp Ψ).range := by
      refine PresentedGroup.generated_by _ _ fun x => ?_
      cases x with
      | a i =>
        exact ⟨SeifertGroup.a S (Fin.cast hlen.symm i), by
          rw [MonoidHom.comp_apply, hΨa]; exact haG_π i⟩
      | surfU j => exact ⟨SeifertGroup.surfU S j, by rw [MonoidHom.comp_apply, hΨu, huG]⟩
      | surfV j => exact ⟨SeifertGroup.surfV S j, by rw [MonoidHom.comp_apply, hΨv, hvG]⟩
      | crosscap j => exact ⟨SeifertGroup.crosscap S j, by rw [MonoidHom.comp_apply, hΨc, hcG]⟩
    intro g
    obtain ⟨w, hw⟩ := hcomp (π g)
    obtain ⟨k, hk⟩ := hker (g * (Ψ w)⁻¹) (by
      rw [map_mul, map_inv, ← hw, MonoidHom.comp_apply, mul_inv_cancel])
    refine ⟨SeifertGroup.h S ^ k * w, ?_⟩
    rw [map_mul, map_zpow, hΨh, ← hk, inv_mul_cancel_right]
  -- Injectivity, through the comparison map from the orbifold group to `SeifertGroup S ⧸ ⟨h⟩`.
  have hΨ_inj : Function.Injective Ψ := by
    have hnormal := seifertGroup_zpowers_h_normal S
    let mkQ : SeifertGroup S →* SeifertGroup S ⧸ Subgroup.zpowers (SeifertGroup.h S) :=
      QuotientGroup.mk' _
    have hmk_h : mkQ (SeifertGroup.h S) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    let f : OrbifoldGen base orders.length →
        SeifertGroup S ⧸ Subgroup.zpowers (SeifertGroup.h S) := fun
      | .a i => mkQ (SeifertGroup.a S (Fin.cast hlen.symm i))
      | .surfU j => mkQ (SeifertGroup.surfU S j)
      | .surfV j => mkQ (SeifertGroup.surfV S j)
      | .crosscap j => mkQ (SeifertGroup.crosscap S j)
    have hf : ∀ r ∈ { r | OrbifoldRel base orders r }, FreeGroup.lift f r = 1 := by
      intro r hr
      cases hr with
      | conePow i =>
        have h1 := congrArg mkQ (SeifertGroup.conePow S (Fin.cast hlen.symm i))
        rw [hget, map_pow, map_zpow, hmk_h, one_zpow] at h1
        rw [map_pow, FreeGroup.lift_apply_of, ← hcd_p i]
        exact h1
      | surfRel =>
        have h1 := congrArg mkQ (SeifertGroup.surfRel S)
        rw [map_zpow, hmk_h, one_zpow] at h1
        rw [List.ofFn_congr hlen (SeifertGroup.a S)] at h1
        simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv,
          map_pow] at h1
        simp only [orbifoldSurfaceWord, map_mul, map_list_prod, List.map_ofFn,
          Function.comp_def, map_inv, map_pow, FreeGroup.lift_apply_of]
        exact h1
    let θ : OrbifoldGroup base orders →* SeifertGroup S ⧸ Subgroup.zpowers (SeifertGroup.h S) :=
      PresentedGroup.toGroup hf
    have hθ : ∀ x, θ (PresentedGroup.of x) = f x := fun x => PresentedGroup.toGroup.of hf
    have hfactor : (θ.comp π).comp Ψ = mkQ := by
      refine PresentedGroup.ext fun x => ?_
      cases x with
      | h =>
        change θ (π (Ψ (SeifertGroup.h S))) = mkQ (SeifertGroup.h S)
        rw [hΨh, MonoidHom.mem_ker.mp hz_ker, map_one, hmk_h]
      | a i =>
        change θ (π (Ψ (SeifertGroup.a S i))) = mkQ (SeifertGroup.a S i)
        rw [hΨa, haG_π, hθ]; rfl
      | surfU j =>
        change θ (π (Ψ (SeifertGroup.surfU S j))) = mkQ (SeifertGroup.surfU S j)
        rw [hΨu, huG, hθ]
      | surfV j =>
        change θ (π (Ψ (SeifertGroup.surfV S j))) = mkQ (SeifertGroup.surfV S j)
        rw [hΨv, hvG, hθ]
      | crosscap j =>
        change θ (π (Ψ (SeifertGroup.crosscap S j))) = mkQ (SeifertGroup.crosscap S j)
        rw [hΨc, hcG, hθ]
    rw [injective_iff_map_eq_one]
    intro w hw
    have h1 : mkQ w = 1 := by
      rw [← hfactor, MonoidHom.comp_apply, hw, map_one]
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff w).mp h1)
    rw [map_zpow, hΨh] at hw
    rw [hz_inf k hw, zpow_zero]
  let eS : SeifertGroup S ≃* G := MulEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  exact ⟨S, rfl, hmap, eS.symm, eS.symm_apply_eq.mpr hΨh.symm⟩

/-- Free-module relator subgroup for the abelianization of an orientable `SeifertGroup O`:
spanned in `(Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) × (Fin O.cones.length → ℤ) × ℤ`
by the cone relators `p_i • e_{a_i} + q_i • e_h` and the surface relator `(∑ e_{a_i}) - b • e_h`. -/
def orientableSeifertAbRelSubgroup (O : SeifertSymbol) :
    AddSubgroup ((Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) ×
      (Fin O.cones.length → ℤ) × ℤ) :=
  AddSubgroup.closure
    (Set.range (fun i : Fin O.cones.length =>
      ((0, 0, Pi.single i ((O.cones.get i).p : ℤ), ((O.cones.get i).q : ℤ)) :
        (Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) ×
        (Fin O.cones.length → ℤ) × ℤ)) ∪
    {((0, 0, fun _ => (1 : ℤ), -O.b) :
      (Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) ×
      (Fin O.cones.length → ℤ) × ℤ)})

/-- **Step 3a (Explicit Abelianization Presentation of Orientable `SeifertGroup O`):**
For any orientable `SeifertSymbol O` (`O.base.isOrientable = true`), `Additive (Abelianization (SeifertGroup O))`
is canonically isomorphic to the quotient of `ℤ^g × ℤ^g × ℤ^k × ℤ` by `orientableSeifertAbRelSubgroup O`,
carrying `h` to `(0, 0, 0, 1)` and `a i` to `(0, 0, Pi.single i 1, 0)`. -/
theorem orientable_seifertGroup_abelianization_equiv
    (O : SeifertSymbol) (hO_or : O.base.isOrientable = true) :
    ∃ e : Additive (Abelianization (SeifertGroup O)) ≃+
      (((Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) ×
        (Fin O.cones.length → ℤ) × ℤ) ⧸ orientableSeifertAbRelSubgroup O),
      e (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O)))) =
        QuotientAddGroup.mk (0, 0, 0, 1) ∧
      ∀ i : Fin O.cones.length,
        e (Additive.ofMul (Abelianization.of (PresentedGroup.of (.a i : SeifertGen O)))) =
          QuotientAddGroup.mk (0, 0, Pi.single i 1, 0) := by
  have hcc : IsEmpty (Fin O.base.crosscapCount) := by
    cases hbase : O.base with
    | orientable g => exact Fin.isEmpty
    | nonorientable g hpos => rw [hbase] at hO_or; exact absurd hO_or Bool.false_ne_true
  let mkA := QuotientAddGroup.mk' (orientableSeifertAbRelSubgroup O)
  have hrel_cone : ∀ i : Fin O.cones.length, mkA (0, 0, Pi.single i ((O.cones.get i).p : ℤ),
      ((O.cones.get i).q : ℤ)) = 0 := fun i =>
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩))
  have hrel_surf : mkA (0, 0, fun _ => (1 : ℤ), -O.b) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr rfl))
  -- Forward map: defined on generators by the universal property.
  let F₀ : SeifertGroup O →* Multiplicative (_ ⧸ orientableSeifertAbRelSubgroup O) :=
    SeifertGroup.lift (Multiplicative.ofAdd (mkA (0, 0, 0, 1)))
      (fun i => Multiplicative.ofAdd (mkA (0, 0, Pi.single i 1, 0)))
      (fun j => Multiplicative.ofAdd (mkA (Pi.single j 1, 0, 0, 0)))
      (fun j => Multiplicative.ofAdd (mkA (0, Pi.single j 1, 0, 0)))
      (fun j => hcc.elim j)
      (fun _ => mul_comm _ _)
      (fun i => by
        rw [← ofAdd_nsmul, ← ofAdd_zsmul, ← map_nsmul, ← map_zsmul]
        refine congrArg Multiplicative.ofAdd (sub_eq_zero.mp ?_)
        rw [← map_sub, ← hrel_cone i]
        congr 1
        ext l <;> simp [Pi.single_apply, -nsmul_eq_mul, -zsmul_eq_mul])
      (fun _ => mul_comm _ _)
      (fun _ => mul_comm _ _)
      (fun j => hcc.elim j)
      (by
        have h1 : (List.ofFn fun j : Fin O.base.orientGenus =>
            Multiplicative.ofAdd (mkA (Pi.single j 1, 0, 0, 0)) *
              Multiplicative.ofAdd (mkA (0, Pi.single j 1, 0, 0)) *
              (Multiplicative.ofAdd (mkA (Pi.single j 1, 0, 0, 0)))⁻¹ *
              (Multiplicative.ofAdd (mkA (0, Pi.single j 1, 0, 0)))⁻¹).prod = 1 := by
          rw [List.prod_ofFn]
          exact Finset.prod_eq_one fun j _ => by rw [mul_right_comm, mul_inv_cancel_right,
            mul_inv_cancel]
        have h2 : (List.ofFn fun j : Fin O.base.crosscapCount =>
            (hcc.elim j : Multiplicative (_ ⧸ orientableSeifertAbRelSubgroup O)) ^ 2).prod = 1 :=
          List.prod_eq_one fun x hx => by
            obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
            exact hcc.elim j
        rw [h1, h2, mul_one, mul_one, List.prod_ofFn, ← ofAdd_sum, ← ofAdd_zsmul, ← map_sum, ← map_zsmul]
        refine congrArg Multiplicative.ofAdd (sub_eq_zero.mp ?_)
        rw [← map_sub, ← hrel_surf]
        congr 1
        ext l <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -nsmul_eq_mul,
          -zsmul_eq_mul])
  let toA : Additive (Abelianization (SeifertGroup O)) →+
      _ ⧸ orientableSeifertAbRelSubgroup O :=
    MonoidHom.toAdditiveLeft (Abelianization.lift F₀)
  let ab : SeifertGroup O → Additive (Abelianization (SeifertGroup O)) :=
    fun x => Additive.ofMul (Abelianization.of x)
  have hab_mul : ∀ x y, ab (x * y) = ab x + ab y := fun x y => by simp [ab]
  have hab_pow : ∀ (x : SeifertGroup O) (n : ℕ), ab (x ^ n) = n • ab x := fun x n => by simp [ab]
  have hab_zpow : ∀ (x : SeifertGroup O) (n : ℤ), ab (x ^ n) = n • ab x := fun x n => by simp [ab]
  have htoA : ∀ x, toA (ab x) = Multiplicative.toAdd (F₀ x) := fun x => rfl
  have hF_h : toA (ab (SeifertGroup.h O)) = mkA (0, 0, 0, 1) := by
    rw [htoA]; exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of _)
  have hF_a : ∀ i, toA (ab (SeifertGroup.a O i)) = mkA (0, 0, Pi.single i 1, 0) := fun i => by
    rw [htoA]; exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of _)
  have hF_u : ∀ j, toA (ab (SeifertGroup.surfU O j)) = mkA (Pi.single j 1, 0, 0, 0) := fun j => by
    rw [htoA]; exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of _)
  have hF_v : ∀ j, toA (ab (SeifertGroup.surfV O j)) = mkA (0, Pi.single j 1, 0, 0) := fun j => by
    rw [htoA]; exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of _)
  -- Backward map: integral combinations of generators, killing the relators.
  let B₀ : (Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) ×
      (Fin O.cones.length → ℤ) × ℤ →+ Additive (Abelianization (SeifertGroup O)) :=
    { toFun := fun x => ∑ j, x.1 j • ab (SeifertGroup.surfU O j) +
        (∑ j, x.2.1 j • ab (SeifertGroup.surfV O j) +
          (∑ i, x.2.2.1 i • ab (SeifertGroup.a O i) + x.2.2.2 • ab (SeifertGroup.h O)))
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel }
  have hB₀ : ∀ x, B₀ x = ∑ j, x.1 j • ab (SeifertGroup.surfU O j) +
        (∑ j, x.2.1 j • ab (SeifertGroup.surfV O j) +
          (∑ i, x.2.2.1 i • ab (SeifertGroup.a O i) + x.2.2.2 • ab (SeifertGroup.h O))) :=
    fun _ => rfl
  have hab_surf : ∑ i, ab (SeifertGroup.a O i) = O.b • ab (SeifertGroup.h O) := by
    have h1 := congrArg (Abelianization.of : SeifertGroup O →* _) (SeifertGroup.surfRel O)
    have h2 : (List.ofFn fun j : Fin O.base.crosscapCount =>
        (SeifertGroup.crosscap O j) ^ 2).prod = 1 :=
      List.prod_eq_one fun x hx => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact hcc.elim j
    have h3 : Abelianization.of (List.ofFn fun j : Fin O.base.orientGenus =>
        SeifertGroup.surfU O j * SeifertGroup.surfV O j * (SeifertGroup.surfU O j)⁻¹ *
          (SeifertGroup.surfV O j)⁻¹).prod = 1 := by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_eq_one fun j _ => ?_
      simp only [Function.comp_apply, map_mul, map_inv]
      rw [mul_right_comm (Abelianization.of (SeifertGroup.surfU O j)), mul_inv_cancel_right,
        mul_inv_cancel]
    rw [h2, mul_one, map_mul, h3, mul_one, map_list_prod, List.map_ofFn, List.prod_ofFn,
      map_zpow] at h1
    exact congrArg Additive.ofMul h1
  have hker : orientableSeifertAbRelSubgroup O ≤ B₀.ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x (⟨i, rfl⟩ | rfl)
    · change B₀ _ = 0
      rw [hB₀]
      have h1 : ab ((SeifertGroup.a O i) ^ (O.cones.get i).p) =
          ab ((SeifertGroup.h O) ^ (-((O.cones.get i).q : ℤ))) :=
        congrArg ab (SeifertGroup.conePow O i)
      rw [hab_pow, hab_zpow, neg_smul] at h1
      have h2 : ∑ l, (Pi.single i ((O.cones.get i).p : ℤ) : Fin O.cones.length → ℤ) l •
          ab (SeifertGroup.a O l) = (O.cones.get i).p • ab (SeifertGroup.a O i) := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, natCast_zsmul]
        · intro l _ hl; rw [Pi.single_eq_of_ne hl, zero_smul]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      rw [h2, h1, neg_add_cancel]
    · change B₀ _ = 0
      rw [hB₀]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, neg_smul]
      rw [hab_surf, add_neg_cancel]
  let ofA : _ ⧸ orientableSeifertAbRelSubgroup O →+ Additive (Abelianization (SeifertGroup O)) :=
    QuotientAddGroup.lift _ B₀ hker
  have hofA : ∀ x, ofA (mkA x) = B₀ x := fun _ => rfl
  have hB_h : B₀ (0, 0, 0, 1) = ab (SeifertGroup.h O) := by
    rw [hB₀]; simp
  have hB_a : ∀ i, B₀ (0, 0, Pi.single i 1, 0) = ab (SeifertGroup.a O i) := fun i => by
    rw [hB₀]; simp [Pi.single_apply, ite_smul]
  have hB_u : ∀ j, B₀ (Pi.single j 1, 0, 0, 0) = ab (SeifertGroup.surfU O j) := fun j => by
    rw [hB₀]; simp [Pi.single_apply, ite_smul]
  have hB_v : ∀ j, B₀ (0, Pi.single j 1, 0, 0) = ab (SeifertGroup.surfV O j) := fun j => by
    rw [hB₀]; simp [Pi.single_apply, ite_smul]
  have hleft : ∀ x, ofA (toA x) = x := by
    intro x
    obtain ⟨y, rfl⟩ : ∃ y : SeifertGroup O, ab y = x := QuotientGroup.mk_surjective x
    have hy : y ∈ Subgroup.closure (Set.range
        (PresentedGroup.of : SeifertGen O → SeifertGroup O)) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hy using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      cases y with
      | h => exact (congrArg ofA hF_h).trans hB_h
      | a i => exact (congrArg ofA (hF_a i)).trans (hB_a i)
      | surfU j => exact (congrArg ofA (hF_u j)).trans (hB_u j)
      | surfV j => exact (congrArg ofA (hF_v j)).trans (hB_v j)
      | crosscap j => exact hcc.elim j
    | one => simp [ab]
    | mul x y _ _ hx hy => rw [hab_mul, map_add, map_add, hx, hy]
    | inv x _ hx =>
      have h1 : ab x⁻¹ = -ab x := by simp [ab]
      rw [h1, map_neg, map_neg, hx]
  have hright : ∀ x, toA (ofA x) = x := by
    intro x
    obtain ⟨y, rfl⟩ : ∃ y, mkA y = x := QuotientAddGroup.mk_surjective x
    rw [hofA, hB₀]
    simp only [map_add, map_sum, map_zsmul, hF_h, hF_a, hF_u, hF_v]
    simp only [← map_zsmul, ← map_sum, ← map_add]
    congr 1
    ext l <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -nsmul_eq_mul,
      -zsmul_eq_mul]
  exact ⟨{ toA with invFun := ofA, left_inv := hleft, right_inv := hright }, hF_h, hF_a⟩

/-- Elements of `orientableSeifertAbRelSubgroup O` are the integral combinations
`κ • (surface relator) + ∑ i, t i • (cone relator i)`, read off in the last two coordinates. -/
private theorem exists_coeffs_of_mem_orientableSeifertAbRelSubgroup (O : SeifertSymbol)
    {x : (Fin O.base.orientGenus → ℤ) × (Fin O.base.orientGenus → ℤ) ×
      (Fin O.cones.length → ℤ) × ℤ} (hx : x ∈ orientableSeifertAbRelSubgroup O) :
    ∃ (κ : ℤ) (t : Fin O.cones.length → ℤ),
      (∀ i, x.2.2.1 i = κ + ((O.cones.get i).p : ℤ) * t i) ∧
      x.2.2.2 = -κ * O.b + ∑ i, t i * ((O.cones.get i).q : ℤ) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | rfl
    · refine ⟨0, Pi.single i 1, fun l => ?_, ?_⟩
      · by_cases hl : l = i
        · subst hl; simp
        · simp [Pi.single_eq_of_ne hl]
      · simp [Pi.single_apply]
    · exact ⟨1, 0, fun l => by simp, by simp⟩
  | zero => exact ⟨0, 0, fun l => by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨κ, t, h1, h2⟩ := hx
    obtain ⟨κ', t', h1', h2'⟩ := hy
    refine ⟨κ + κ', t + t', fun l => ?_, ?_⟩
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, h1 l, h1' l]; ring
    · simp only [Prod.snd_add, Pi.add_apply, h2, h2', add_mul, Finset.sum_add_distrib]; ring
  | neg x _ hx =>
    obtain ⟨κ, t, h1, h2⟩ := hx
    refine ⟨-κ, -t, fun l => ?_, ?_⟩
    · simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, h1 l]; ring
    · simp only [Prod.snd_neg, Pi.neg_apply, h2, neg_mul, Finset.sum_neg_distrib]; ring

/-- The surface relation of an orientable `SeifertGroup O` in the additive abelianization. -/
private theorem orientable_ab_surface_relation (O : SeifertSymbol)
    (hO_or : O.base.isOrientable = true) :
    ∑ i, Additive.ofMul (Abelianization.of (PresentedGroup.of (.a i) : SeifertGroup O)) =
      O.b • Additive.ofMul (Abelianization.of (PresentedGroup.of .h : SeifertGroup O)) := by
  obtain ⟨e, he_h, he_a⟩ := orientable_seifertGroup_abelianization_equiv O hO_or
  apply e.injective
  have hrel : (QuotientAddGroup.mk' (orientableSeifertAbRelSubgroup O))
      (0, 0, fun _ => (1 : ℤ), -O.b) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr rfl))
  rw [map_sum, map_zsmul, he_h, Finset.sum_congr rfl fun i _ => he_a i]
  change ∑ i, (QuotientAddGroup.mk' (orientableSeifertAbRelSubgroup O)) _ =
    O.b • (QuotientAddGroup.mk' (orientableSeifertAbRelSubgroup O)) _
  rw [← map_sum, ← map_zsmul, ← sub_eq_zero, ← map_sub, ← hrel]
  congr 1
  ext l <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Pushing a relation `∑ i, a₁ i = b • h₁` through a homomorphism into a quotient `B₂ ⧸ N`. -/
private theorem combination_mem_of_quotient_hom {B₁ B₂ ι : Type*} [AddCommGroup B₁]
    [AddCommGroup B₂] [Fintype ι] (N : AddSubgroup B₂) (φ : B₁ →+ B₂ ⧸ N)
    (a₁ : ι → B₁) (h₁ : B₁) (a₂ : ι → B₂) (h₂ : B₂) (k m : ι → ℤ) (lam b : ℤ)
    (hφ_h : φ h₁ = lam • QuotientAddGroup.mk h₂)
    (hφ_a : ∀ i, φ (a₁ i) = k i • QuotientAddGroup.mk (a₂ i) + m i • QuotientAddGroup.mk h₂)
    (hrel : ∑ i, a₁ i = b • h₁) :
    ∑ i, (k i • a₂ i + m i • h₂) - b • lam • h₂ ∈ N := by
  have h1 := congrArg φ hrel
  rw [map_sum, map_zsmul, hφ_h, Finset.sum_congr rfl fun i _ => hφ_a i] at h1
  have h2 : QuotientAddGroup.mk' N (∑ i, (k i • a₂ i + m i • h₂) - b • lam • h₂) = 0 := by
    simp only [map_sub, map_sum, map_add, map_zsmul]
    exact sub_eq_zero.mpr h1
  exact (QuotientAddGroup.eq_zero_iff _).mp h2

/-- Transporting a combination divisible by `n` through a presentation `B ≃+ A ⧸ R`. -/
private theorem exists_combination_sub_nsmul_mem {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype ι] (R : AddSubgroup A) (e : B ≃+ A ⧸ R) (a : ι → B) (h : B) (α : ι → A) (η : A)
    (he_h : e h = QuotientAddGroup.mk η) (he_a : ∀ i, e (a i) = QuotientAddGroup.mk (α i))
    (n : ℕ) (k m : ι → ℤ) (c : ℤ)
    (hmem : ∑ i, (k i • a i + m i • h) - c • h ∈ AddSubgroup.map (nsmulAddMonoidHom n) ⊤) :
    ∃ w : A, ∑ i, (k i • α i + m i • η) - c • η - n • w ∈ R := by
  obtain ⟨y, -, hy⟩ := hmem
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (e y)
  refine ⟨w, (QuotientAddGroup.eq_zero_iff _).mp ?_⟩
  have h1 : n • e y = ∑ i, (k i • e (a i) + m i • e h) - c • e h := by
    rw [← map_nsmul]
    refine (congrArg e hy).trans ?_
    simp only [map_sub, map_sum, map_add, map_zsmul]
  rw [← hw, he_h, Finset.sum_congr rfl fun i _ => by rw [he_a i]] at h1
  change QuotientAddGroup.mk' R _ = 0
  simp only [map_sub, map_sum, map_add, map_zsmul, map_nsmul]
  exact sub_eq_zero.mpr h1.symm

/-- **Step 3b (Modular Euler Scaling Directly from `SeifertGroup` Abelianizations,
Subsection 4.3, Comparison over the base):**
Let `O₁, O₂` be orientable `SeifertSymbol`s with matching cone order lists (up to permutation
`permCones` with `σ : Fin O₁.cones.length ≃ Fin O₂.cones.length`, `(O₂.cones.get (σ i)).p = (O₁.cones.get i).p`).
For ANY `n > 0` and ANY additive homomorphism
`φ : Additive (Abelianization (SeifertGroup O₁)) →+ (Additive (Abelianization (SeifertGroup O₂)) ⧸ n • ⊤)`
sending the fiber generator `h₁` to `(lam : ZMod n).val • h₂` and each cone generator `a₁ i`
to `k_i • a₂ (σ i) + m_i • h₂` with `p_i * m_i ≡ k_i * q₂(σ i) - lam * q₁(i) (mod n)` (coming
from the cone relation `a₁ i ^ p_i = h₁ ^ (-q_i)`), prove that there exists `κ : ZMod n` such that
`(lam : ZMod n) * (E₁ : ZMod n) = κ * (E₂ : ZMod n)` where
`E₁ = d * O₁.b + ∑ (d / p_i) * q₁(i)` and `E₂ = d * O₂.b + ∑ (d / p_i) * q₂(σ i)` (`d = O₁.lcmOrders`)! -/
theorem seifert_mod_euler_scaling_of_ab_hom
    (O₁ O₂ : SeifertSymbol)
    (hO₁_or : O₁.base.isOrientable = true)
    (hO₂_or : O₂.base.isOrientable = true)
    (σ : Fin O₁.cones.length ≃ Fin O₂.cones.length)
    (horders : ∀ i : Fin O₁.cones.length, (O₂.cones.get (σ i)).p = (O₁.cones.get i).p)
    (n : ℕ) (hn : 0 < n)
    (φ : Additive (Abelianization (SeifertGroup O₁)) →+
      (Additive (Abelianization (SeifertGroup O₂)) ⧸ AddSubgroup.map (nsmulAddMonoidHom n) ⊤))
    (lam : ℤ) (k m : Fin O₁.cones.length → ℤ)
    (hφ_h : φ (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₁)))) =
      lam • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₂)))))
    (hφ_a : ∀ i : Fin O₁.cones.length,
      φ (Additive.ofMul (Abelianization.of (PresentedGroup.of (.a i : SeifertGen O₁)))) =
      k i • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.a (σ i) : SeifertGen O₂)))) +
      m i • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₂)))))
    (hcone_mod : ∀ i : Fin O₁.cones.length,
      (((O₁.cones.get i).p : ℤ) * m i : ZMod n) =
        (k i : ZMod n) * ((O₂.cones.get (σ i)).q : ZMod n) -
          (lam : ZMod n) * ((O₁.cones.get i).q : ZMod n)) :
    let d : ℤ := (O₁.lcmOrders : ℤ)
    let E₁ : ℤ := d * O₁.b + ∑ i : Fin O₁.cones.length,
      ((O₁.lcmOrders / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₁.cones.get i).q : ℤ)
    let E₂ : ℤ := d * O₂.b + ∑ i : Fin O₁.cones.length,
      ((O₁.lcmOrders / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₂.cones.get (σ i)).q : ℤ)
    ∃ κ : ZMod n, (lam : ZMod n) * (E₁ : ZMod n) = κ * (E₂ : ZMod n) := by
  intro d E₁ E₂
  have _ := hn
  obtain ⟨e, he_h, he_a⟩ := orientable_seifertGroup_abelianization_equiv O₂ hO₂_or
  -- Push the surface relation of `O₁` through `φ`, then transport it to the free-module model.
  have hmem := combination_mem_of_quotient_hom _ φ _ _ _ _ k m lam O₁.b hφ_h hφ_a
    (orientable_ab_surface_relation O₁ hO₁_or)
  rw [smul_smul] at hmem
  obtain ⟨w, hrel⟩ := exists_combination_sub_nsmul_mem _ e _ _ _ _ he_h (fun i => he_a (σ i))
    n k m (O₁.b * lam) hmem
  obtain ⟨κ, t, hk, hb⟩ := exists_coeffs_of_mem_orientableSeifertAbRelSubgroup O₂ hrel
  have hk' : ∀ i, (k i : ZMod n) = (κ : ZMod n) +
      ((O₁.cones.get i).p : ZMod n) * (t (σ i) : ZMod n) := by
    intro i
    have h1 := congrArg (Int.cast : ℤ → ZMod n) (hk (σ i))
    rw [horders i] at h1
    simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply] using h1
  have hb' : (∑ i, (m i : ZMod n)) - (lam : ZMod n) * (O₁.b : ZMod n) =
      -(κ : ZMod n) * (O₂.b : ZMod n) +
        ∑ i, (t (σ i) : ZMod n) * ((O₂.cones.get (σ i)).q : ZMod n) := by
    have h1 := congrArg (Int.cast : ℤ → ZMod n) hb
    rw [← Equiv.sum_comp σ] at h1
    simp [Prod.snd_sum] at h1
    linear_combination h1
  have hfinal := (seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.1
    (fun i => (O₁.cones.get i).p) (fun i => (O₁.cones.get i).q)
    (fun i => (O₂.cones.get (σ i)).q) (fun i => (m i : ZMod n)) (fun i => (k i : ZMod n))
    (fun i => (t (σ i) : ZMod n)) (O₁.b : ZMod n) (O₂.b : ZMod n) (lam : ZMod n) (κ : ZMod n)
    O₁.lcmOrders (fun i => dvd_lcmOrders_of_mem (List.get_mem _ _))
    (fun i => by simpa using hcone_mod i) hk' hb').2
  refine ⟨(κ : ZMod n), ?_⟩
  simp only [E₁, E₂, d, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  exact hfinal

end BridsonSeifertProfinite.Proofs
