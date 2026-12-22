-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper3_Section4RealizeAndScale
public import BridsonSeifertProfinite.Proofs.Helper14_Section4PieceD_Distinctness
public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion
open Equiv (Perm)

/-! ### Helper 27: No orientation-reversing involutions over a nonorientable base

Let `B` be the group of a closed 2-orbifold with nonorientable underlying surface and orientation
character `ε`. A transitive action of `B` on a finite set `X` with an even number of points lifts
to an action on `X × ℤ/4` in which every orientation-reversing element changes the second
coordinate by an odd number. If such an element `b` fixes a point of `X`, then `b ^ 2` moves the
points above it by `2`. Applied to `X = B / V` for the subgroups `V` that contain a given normal
subgroup `N` with index `2`, this gives a finite quotient of `B` in which no
orientation-reversing element becomes an involution, and hence the same statement for the
profinite completion. -/

/-! ### Permutations of `X × ℤ/4` over a permutation of `X` -/

section Lift

variable {X : Type*}

/-- The permutation `(x, s) ↦ (σ x, s + u x)` of `X × ℤ/4`. -/
private def shear (σ : Perm X) (u : X → ZMod 4) : Perm (X × ZMod 4) :=
  Equiv.prodShear σ fun x => Equiv.addRight (u x)

private lemma shear_apply (σ : Perm X) (u : X → ZMod 4) (x : X) (s : ZMod 4) :
    shear σ u (x, s) = (σ x, s + u x) := rfl

private lemma shear_mul (σ τ : Perm X) (u v : X → ZMod 4) :
    shear σ u * shear τ v = shear (σ * τ) (fun x => v x + u (τ x)) :=
  Equiv.ext fun ⟨x, s⟩ => Prod.ext rfl (add_assoc s (v x) (u (τ x)))

private lemma shear_one_zero : shear (1 : Perm X) 0 = 1 :=
  Equiv.ext fun ⟨_, s⟩ => Prod.ext rfl (add_zero s)

private lemma shear_one_mul (u v : X → ZMod 4) :
    shear (1 : Perm X) u * shear 1 v = shear 1 (u + v) := by
  rw [shear_mul, one_mul]
  congr 1
  funext x
  exact add_comm _ _

private lemma shear_inv (σ : Perm X) (u : X → ZMod 4) :
    (shear σ u)⁻¹ = shear σ⁻¹ (fun x => -u (σ⁻¹ x)) := by
  rw [inv_eq_iff_mul_eq_one, shear_mul, mul_inv_cancel, ← shear_one_zero]
  congr 1
  funext x
  exact neg_add_cancel _

private lemma shear_zero_pow (σ : Perm X) (n : ℕ) : shear σ 0 ^ n = shear (σ ^ n) 0 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, shear_one_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, shear_mul]
    congr 1

/-- The involution that adds `2` above the point `x` and fixes all other points. -/
private def flip [DecidableEq X] (x : X) : Perm (X × ZMod 4) := shear 1 (Pi.single x 2)

private lemma flip_mul_self [DecidableEq X] (x : X) : flip x * flip x = 1 := by
  rw [flip, shear_one_mul, ← Pi.single_add, show (2 + 2 : ZMod 4) = 0 from rfl, Pi.single_zero,
    shear_one_zero]

private lemma flip_comm [DecidableEq X] (x y : X) : flip x * flip y = flip y * flip x := by
  rw [flip, flip, shear_one_mul, shear_one_mul, add_comm]

/-! ### Lifts of group elements with the parity prescribed by a character -/

variable {B : Type*} [Group B] [MulAction B X] (ε : B →* ℤˣ)

/-- `w` lies over the action of `b` on `X`, and it changes the second coordinate by odd numbers if
`ε b = -1` and by even numbers if `ε b = 1`. -/
private def Covers (b : B) (w : Perm (X × ZMod 4)) : Prop :=
  ∃ u : X → ZMod 4, (∀ x, 2 * u x = 1 - (((ε b : ℤˣ) : ℤ) : ZMod 4)) ∧
    w = shear (MulAction.toPermHom B X b) u

private lemma covers_one : Covers (X := X) ε 1 1 :=
  ⟨0, fun _ => by rw [map_one]; rfl, by rw [map_one, shear_one_zero]⟩

private lemma covers_mul {b b' : B} {w w' : Perm (X × ZMod 4)} (hw : Covers ε b w)
    (hw' : Covers ε b' w') : Covers ε (b * b') (w * w') := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨u', hu', rfl⟩ := hw'
  refine ⟨_, fun x => ?_, by rw [shear_mul, map_mul]⟩
  rw [mul_add, hu, hu', map_mul]
  rcases Int.units_eq_one_or (ε b) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε b') with h2 | h2 <;> rw [h1, h2] <;> rfl

private lemma covers_inv {b : B} {w : Perm (X × ZMod 4)} (hw : Covers ε b w) :
    Covers ε b⁻¹ w⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := hw
  refine ⟨_, fun x => ?_, by rw [shear_inv, map_inv]⟩
  rw [mul_neg, hu, map_inv]
  rcases Int.units_eq_one_or (ε b) with h1 | h1 <;> rw [h1] <;> rfl

private lemma covers_flip [DecidableEq X] (x : X) : Covers (B := B) ε 1 (flip x) := by
  refine ⟨Pi.single x 2, fun y => ?_, by rw [map_one]; rfl⟩
  rw [map_one]
  rcases eq_or_ne y x with rfl | hne
  · rw [Pi.single_eq_same]; rfl
  · rw [Pi.single_eq_of_ne hne]; rfl

/-- Moving a flip past a lift of `b`. -/
private lemma flip_mul_of_covers [DecidableEq X] {b : B} {w : Perm (X × ZMod 4)}
    (hw : Covers ε b w) (x : X) : flip (b • x) * w = w * flip x := by
  obtain ⟨u, -, rfl⟩ := hw
  rw [flip, flip, shear_mul, shear_mul, one_mul, mul_one]
  congr 1
  funext y
  change u y + (Pi.single (b • x) 2 : X → ZMod 4) (b • y) = (Pi.single x 2 : X → ZMod 4) y + u y
  rw [add_comm]
  congr 1
  rcases eq_or_ne y x with rfl | hne
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ((MulAction.injective b).ne hne)]

/-! ### The long relator and its possible values -/

variable {ι : Type*}

/-- The factor of the long relator that belongs to the generator `i`: the generator itself, or its
square if it is a crosscap generator. -/
private def block {G : Type*} [Group G] (cr : ι → Bool) (f : ι → G) (i : ι) : G :=
  if cr i = true then f i ^ 2 else f i

private lemma covers_block (cr : ι → Bool) {γ : ι → B} {f : ι → Perm (X × ZMod 4)}
    (hf : ∀ i, Covers ε (γ i) (f i)) (i : ι) : Covers ε (block cr γ i) (block cr f i) := by
  unfold block
  split_ifs
  · rw [pow_two, pow_two]
    exact covers_mul ε (hf i) (hf i)
  · exact hf i

private lemma covers_prod (cr : ι → Bool) {γ : ι → B} {f : ι → Perm (X × ZMod 4)}
    (hf : ∀ i, Covers ε (γ i) (f i)) (l : List ι) :
    Covers ε (l.map (block cr γ)).prod (l.map (block cr f)).prod := by
  induction l with
  | nil => exact covers_one ε
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact covers_mul ε (covers_block ε cr hf i) ih

/-- `e` is the value of the long relator for some lifts of the generators that satisfy the cone
relators. -/
private def Attains (cr : ι → Bool) (p : ι → ℕ) (L : List ι) (γ : ι → B)
    (e : Perm (X × ZMod 4)) : Prop :=
  ∃ f : ι → Perm (X × ZMod 4), (∀ i, Covers ε (γ i) (f i)) ∧
    (∀ i, cr i = false → f i ^ p i = 1) ∧ (L.map (block cr f)).prod = e

variable {cr : ι → Bool} {p : ι → ℕ} {L : List ι} {γ : ι → B}

/-- Changing the lift of one generator multiplies the long relator by two flips. -/
private lemma attains_step [DecidableEq X] (hL : L.Nodup) {l₁ l₂ : List ι} {i : ι}
    (hsplit : L = l₁ ++ i :: l₂) {e : Perm (X × ZMod 4)} (he : Attains ε cr p L γ e) (x : X) :
    Attains ε cr p L γ (e * flip x *
      flip (((l₂.map (block cr γ)).prod⁻¹ * γ i * (l₂.map (block cr γ)).prod) • x)) := by
  classical
  obtain ⟨f, hf, hcone, rfl⟩ := he
  set t : B := (l₂.map (block cr γ)).prod with ht
  let z : X := t • x
  let w : Perm (X × ZMod 4) :=
    if cr i = true then f i * flip (γ i • z) else flip (γ i • z) * f i * flip (γ i • z)
  let f' : ι → Perm (X × ZMod 4) := Function.update f i w
  have hself : f' i = w := Function.update_self ..
  have hother : ∀ j, j ≠ i → f' j = f j := fun j hj => Function.update_of_ne hj ..
  have hmove : flip (γ i • z) * f i = f i * flip z := flip_mul_of_covers ε (hf i) z
  have hblock : block cr f' i = block cr f i * (flip z * flip (γ i • z)) := by
    unfold block
    rw [hself]
    by_cases hc : cr i = true
    · simp only [w, ite_eq_left hc]
      rw [pow_two, pow_two, mul_assoc (f i), ← mul_assoc (flip _) (f i), hmove]
      simp only [mul_assoc]
    · simp only [w, ite_eq_right hc]
      rw [hmove, mul_assoc]
  refine ⟨f', fun j => ?_, fun j hj => ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hne
    · rw [hself]
      by_cases hc : cr j = true
      · simp only [w, ite_eq_left hc]
        simpa only [mul_one] using covers_mul ε (hf j) (covers_flip ε (γ j • z))
      · simp only [w, ite_eq_right hc]
        simpa only [mul_one, one_mul] using
          covers_mul ε (covers_mul ε (covers_flip ε (γ j • z)) (hf j)) (covers_flip ε (γ j • z))
    · rw [hother j hne]
      exact hf j
  · rcases eq_or_ne j i with rfl | hne
    · have hinv : flip (γ j • z) = (flip (γ j • z))⁻¹ :=
        eq_inv_of_mul_eq_one_left (flip_mul_self _)
      have hw : w = flip (γ j • z) * f j * (flip (γ j • z))⁻¹ := by
        simp only [w, ite_eq_right (Bool.eq_false_iff.mp hj)]
        rw [← hinv]
      rw [hself, hw, conj_pow, hcone j hj, mul_one, mul_inv_cancel]
    · rw [hother j hne]
      exact hcone j hj
  · have hnodup := hL
    rw [hsplit, List.nodup_append] at hnodup
    obtain ⟨-, h2, h3⟩ := hnodup
    have hl₁ : l₁.map (block cr f') = l₁.map (block cr f) :=
      List.map_congr_left fun j hj => by
        unfold block
        rw [hother j (h3 j hj i List.mem_cons_self)]
    have hl₂ : l₂.map (block cr f') = l₂.map (block cr f) :=
      List.map_congr_left fun j hj => by
        unfold block
        rw [hother j fun hji => (List.nodup_cons.mp h2).1 (hji ▸ hj)]
    have hcov := covers_prod ε cr hf l₂
    have hm1 := flip_mul_of_covers ε hcov x
    have hm2 := flip_mul_of_covers ε hcov ((t⁻¹ * γ i * t) • x)
    rw [← ht] at hm1 hm2
    have hz : t • (t⁻¹ * γ i * t) • x = γ i • z := by
      simp only [z, smul_smul]
      congr 1
      group
    rw [hz] at hm2
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [hl₁, hl₂, hblock]
    simp only [mul_assoc]
    rw [hm2, ← mul_assoc (flip z), hm1]
    simp only [mul_assoc]

/-- If the generators generate a transitive group, any two flips can be put on the long relator. -/
private lemma attains_flip_flip [DecidableEq X] [MulAction.IsPretransitive B X] (hL : L.Nodup)
    (hmem : ∀ i, i ∈ L) (hgen : Subgroup.closure (Set.range γ) = ⊤) (x y : X)
    {e : Perm (X × ZMod 4)} (he : Attains ε cr p L γ e) :
    Attains ε cr p L γ (e * flip x * flip y) := by
  let H : Subgroup B :=
    { carrier := {g | ∀ (x : X) (e : Perm (X × ZMod 4)), Attains ε cr p L γ e →
        Attains ε cr p L γ (e * flip x * flip (g • x))}
      one_mem' := fun x e he => by
        rw [one_smul, mul_assoc, flip_mul_self, mul_one]
        exact he
      mul_mem' := fun {g g'} hg hg' x e he => by
        have h1 := hg (g' • x) _ (hg' x e he)
        rwa [mul_assoc _ (flip (g' • x)) (flip (g' • x)), flip_mul_self, mul_one, smul_smul] at h1
      inv_mem' := fun {g} hg x e he => by
        have h1 := hg (g⁻¹ • x) e he
        rwa [smul_inv_smul, mul_assoc, flip_comm, ← mul_assoc] at h1 }
  have hsuffix : ∀ (l₂ l₁ : List ι), L = l₁ ++ l₂ → ∀ i ∈ l₂, γ i ∈ H := by
    intro l₂
    induction l₂ with
    | nil => intro _ _ i hi; exact absurd hi List.not_mem_nil
    | cons j l₂ ih =>
      intro l₁ hsplit
      have htail : ∀ i ∈ l₂, γ i ∈ H := ih (l₁ ++ [j]) (by rw [hsplit]; simp)
      have ht : (l₂.map (block cr γ)).prod ∈ H := by
        refine Subgroup.list_prod_mem _ fun g hg => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        unfold block
        split_ifs
        · exact H.pow_mem (htail i hi) 2
        · exact htail i hi
      have hconj : (l₂.map (block cr γ)).prod⁻¹ * γ j * (l₂.map (block cr γ)).prod ∈ H :=
        fun x e he => attains_step ε hL hsplit he x
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · have h1 := H.mul_mem (H.mul_mem ht hconj) (H.inv_mem ht)
        rwa [show ∀ t g : B, t * (t⁻¹ * g * t) * t⁻¹ = g from fun t g => by group] at h1
      · exact htail i hi
  have htop : H = ⊤ := by
    refine top_le_iff.mp (hgen ▸ (Subgroup.closure_le H).mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact hsuffix L [] rfl i (hmem i)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq B x y
  have hg : g ∈ H := htop ▸ Subgroup.mem_top g
  exact hg x e he

/-- **Solvability of the lifting equation:** if `X` is transitive with an even number of points,
the generators have lifts for which the cone relators and the long relator act trivially. -/
private lemma attains_one [Finite X] [Nonempty X] [MulAction.IsPretransitive B X]
    (hX : Even (Nat.card X)) (hL : L.Nodup) (hmem : ∀ i, i ∈ L)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hε : ∀ i, ε (γ i) = if cr i = true then -1 else 1)
    (hcone : ∀ i, cr i = false → γ i ^ p i = 1) (hlong : (L.map (block cr γ)).prod = 1) :
    Attains (X := X) ε cr p L γ 1 := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let f₀ : ι → Perm (X × ZMod 4) := fun i =>
    shear (MulAction.toPermHom B X (γ i)) fun _ => if cr i = true then 1 else 0
  have hprod : ∀ l : List ι, ∃ m : ZMod 4, (l.map (block cr f₀)).prod =
      shear (MulAction.toPermHom B X (l.map (block cr γ)).prod) fun _ => 2 * m := by
    intro l
    induction l with
    | nil => exact ⟨0, by
        rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, map_one, mul_zero]
        exact shear_one_zero.symm⟩
    | cons i l ih =>
      obtain ⟨m, hm⟩ := ih
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hm]
      by_cases hc : cr i = true
      · refine ⟨m + 1, ?_⟩
        simp only [block, f₀, ite_eq_left hc]
        rw [pow_two, pow_two, shear_mul, shear_mul, map_mul, map_mul]
        congr 1
        funext _
        ring
      · refine ⟨m, ?_⟩
        simp only [block, f₀, ite_eq_right hc]
        rw [shear_mul, map_mul]
        congr 1
        funext _
        ring
  obtain ⟨m, hm⟩ := hprod L
  rw [hlong, map_one] at hm
  have hstart : Attains (X := X) ε cr p L γ (shear 1 fun _ => 2 * m) := by
    refine ⟨f₀, fun i => ⟨_, fun _ => ?_, rfl⟩, fun i hi => ?_, hm⟩
    · rw [hε i]
      split_ifs <;> rfl
    · have h0 : f₀ i = shear (MulAction.toPermHom B X (γ i)) 0 := by
        simp only [f₀, ite_eq_right (Bool.eq_false_iff.mp hi)]
        rfl
      rw [h0, shear_zero_pow, ← map_pow, hcone i hi, map_one, shear_one_zero]
  have hsum : ∀ S : Finset X, Attains (X := X) ε cr p L γ
      (shear 1 ((fun _ => 2 * m) + ∑ x ∈ S, (Pi.single x 2 + Pi.single x₀ 2))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]; exact hstart
    | insert x S hx ih =>
      have h1 := attains_flip_flip ε hL hmem hgen x x₀ ih
      rw [flip, flip, shear_one_mul, shear_one_mul] at h1
      rw [Finset.sum_insert hx, add_comm (Pi.single x 2 + Pi.single x₀ 2), ← add_assoc,
        ← add_assoc]
      exact h1
  have htwo : ∀ a : ZMod 4, 2 * a = 0 ∨ 2 * a = 2 := by decide
  rcases htwo m with h0 | h2
  · rw [h0] at hstart
    rwa [← shear_one_zero (X := X)]
  · have h1 := hsum Finset.univ
    have hcard : (Fintype.card X) • (Pi.single x₀ 2 : X → ZMod 4) = 0 := by
      obtain ⟨r, hr⟩ := hX
      rw [← Nat.card_eq_fintype_card, hr, add_nsmul, ← nsmul_add, ← Pi.single_add,
        show (2 + 2 : ZMod 4) = 0 from rfl, Pi.single_zero, nsmul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, add_zero,
      Finset.univ_sum_single (fun _ : X => (2 : ZMod 4)), h2] at h1
    rw [← shear_one_zero (X := X)]
    exact h1

end Lift

/-! ### The lifted action for the group of a nonorientable orbifold -/

section Orbifold

variable (k : ℕ) (hk : 1 ≤ k) (orders : List ℕ)

private def isCrosscap {base : BaseSurface} {n : ℕ} : OrbifoldGen base n → Bool
  | .crosscap _ => true
  | _ => false

private def coneExponent {base : BaseSurface} : OrbifoldGen base orders.length → ℕ
  | .a i => orders.get i
  | _ => 0

/-- The generators in the order in which they occur in the long relator. -/
private def relatorOrder (n : ℕ) : List (OrbifoldGen (.nonorientable k hk) n) :=
  List.ofFn (fun i : Fin n => .a i) ++ List.ofFn (fun j : Fin k => .crosscap j)

private lemma relatorOrder_nodup (n : ℕ) : (relatorOrder k hk n).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr fun i j h => by injection h,
    List.nodup_ofFn.mpr fun i j h => by injection h, ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  exact absurd hxy (by simp)

private lemma mem_relatorOrder (n : ℕ) (g : OrbifoldGen (.nonorientable k hk) n) :
    g ∈ relatorOrder k hk n := by
  refine List.mem_append.mpr ?_
  cases g with
  | a i => exact Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)
  | surfU j => exact j.elim0
  | surfV j => exact j.elim0
  | crosscap j => exact Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩)

private lemma map_long_relator {G : Type*} [Group G] (n : ℕ)
    (φ : FreeGroup (OrbifoldGen (.nonorientable k hk) n) →* G) :
    φ ((List.ofFn fun i : Fin n => FreeGroup.of (.a i)).prod *
        orbifoldSurfaceWord (.nonorientable k hk) n) =
      ((relatorOrder k hk n).map (block isCrosscap fun g => φ (FreeGroup.of g))).prod := by
  have hword : orbifoldSurfaceWord (.nonorientable k hk) n =
      (List.ofFn fun j : Fin k => (FreeGroup.of
        (.crosscap j : OrbifoldGen (.nonorientable k hk) n)) ^ 2).prod := one_mul _
  rw [hword, map_mul, map_list_prod, map_list_prod, relatorOrder, List.map_append,
    List.prod_append, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.map_ofFn]
  congr 2
  congr 1
  funext j
  exact map_pow φ _ 2

private lemma exists_lifted_action {X : Type*} [Finite X] [Nonempty X]
    [MulAction (OrbifoldGroup (.nonorientable k hk) orders) X]
    [MulAction.IsPretransitive (OrbifoldGroup (.nonorientable k hk) orders) X]
    (hX : Even (Nat.card X)) :
    ∃ q : OrbifoldGroup (.nonorientable k hk) orders →* Perm (X × ZMod 4),
      ∀ b, Covers (orbifoldOrientationChar (.nonorientable k hk) orders) b (q b) := by
  let ε := orbifoldOrientationChar (.nonorientable k hk) orders
  let γ : OrbifoldGen (.nonorientable k hk) orders.length →
      OrbifoldGroup (.nonorientable k hk) orders := PresentedGroup.of
  have hlong : ((relatorOrder k hk orders.length).map (block isCrosscap γ)).prod = 1 :=
    (map_long_relator k hk orders.length (PresentedGroup.mk _)).symm.trans
      (PresentedGroup.one_of_mem OrbifoldRel.surfRel)
  obtain ⟨f, hf, hcone, hrel⟩ := attains_one (X := X) (p := coneExponent orders) ε hX
    (relatorOrder_nodup k hk orders.length) (mem_relatorOrder k hk orders.length)
    (PresentedGroup.closure_range_of _)
    (fun g => by
      cases g with
      | a i => rfl
      | surfU j => exact j.elim0
      | surfV j => exact j.elim0
      | crosscap j => rfl)
    (fun g hg => by
      cases g with
      | a i => exact PresentedGroup.one_of_mem (OrbifoldRel.conePow i)
      | surfU j => exact j.elim0
      | surfV j => exact j.elim0
      | crosscap j => exact absurd hg (by simp [isCrosscap]))
    hlong
  let q : OrbifoldGroup (.nonorientable k hk) orders →* Perm (X × ZMod 4) :=
    PresentedGroup.toGroup (f := f) (by
      rintro r hr
      cases hr with
      | conePow i =>
        rw [map_pow, FreeGroup.lift_apply_of]
        exact hcone (.a i) rfl
      | surfRel =>
        rw [map_long_relator]
        simpa only [FreeGroup.lift_apply_of] using hrel)
  refine ⟨q, fun b => ?_⟩
  have hb : b ∈ Subgroup.closure (Set.range γ) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hb using Subgroup.closure_induction with
  | mem b hb =>
    obtain ⟨g, rfl⟩ := hb
    have hq : q (γ g) = f g := PresentedGroup.toGroup.of _
    rw [hq]
    exact hf g
  | one => rw [map_one]; exact covers_one ε
  | mul b b' _ _ hb hb' => rw [map_mul]; exact covers_mul ε hb hb'
  | inv b _ hb => rw [map_inv]; exact covers_inv ε hb

/-- One coset of `N`: a finite quotient in which no orientation-reversing element of this coset
becomes an involution. -/
private lemma exists_quotient_for_coset
    (N : Subgroup (OrbifoldGroup (.nonorientable k hk) orders)) [N.Normal] [N.FiniteIndex]
    (hNε : N ≤ (orbifoldOrientationChar (.nonorientable k hk) orders).ker)
    (h4 : 4 ∣ N.index) (β : OrbifoldGroup (.nonorientable k hk) orders ⧸ N) :
    ∃ K : Subgroup (OrbifoldGroup (.nonorientable k hk) orders), K.Normal ∧ K.FiniteIndex ∧
      ∀ b : OrbifoldGroup (.nonorientable k hk) orders, (QuotientGroup.mk b : _ ⧸ N) = β →
        orbifoldOrientationChar (.nonorientable k hk) orders b = -1 → b ^ 2 ∈ N → b ^ 2 ∉ K := by
  by_cases hβ : β ^ 2 = 1 ∧ β ≠ 1
  swap
  · refine ⟨⊤, inferInstance, inferInstance, fun b hb hεb hb2 => absurd ⟨?_, ?_⟩ hβ⟩
    · rw [← hb, ← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hb2
    · intro h1
      have h2 : b ∈ N := (QuotientGroup.eq_one_iff b).mp (hb.trans h1)
      have h3 : orbifoldOrientationChar (.nonorientable k hk) orders b = 1 := hNε h2
      rw [hεb] at h3
      exact absurd h3 (by decide)
  obtain ⟨hβ2, hβ1⟩ := hβ
  let V : Subgroup (OrbifoldGroup (.nonorientable k hk) orders) :=
    (Subgroup.zpowers β).comap (QuotientGroup.mk' N)
  have hNV : N ≤ V := fun n hn => by
    change (QuotientGroup.mk n : _ ⧸ N) ∈ Subgroup.zpowers β
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact Subgroup.one_mem _
  have hVfin : V.FiniteIndex := Subgroup.finiteIndex_of_le hNV
  have hVeven : Even (Nat.card (OrbifoldGroup (.nonorientable k hk) orders ⧸ V)) := by
    have h1 : V.index = (Subgroup.zpowers β).index :=
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
    have h2 : Nat.card (Subgroup.zpowers β) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime hβ2 hβ1
    have h3 := (Subgroup.zpowers β).card_mul_index
    rw [h2, ← h1] at h3
    change Even V.index
    rw [Subgroup.index_eq_card N, ← h3] at h4
    rw [even_iff_two_dvd]
    omega
  obtain ⟨q, hq⟩ := exists_lifted_action k hk orders
    (X := OrbifoldGroup (.nonorientable k hk) orders ⧸ V) hVeven
  refine ⟨q.ker, inferInstance, inferInstance, fun b hb hεb _ hbK => ?_⟩
  have hbV : b ∈ V := by
    change (QuotientGroup.mk b : _ ⧸ N) ∈ Subgroup.zpowers β
    rw [hb]
    exact Subgroup.mem_zpowers β
  let x : OrbifoldGroup (.nonorientable k hk) orders ⧸ V := QuotientGroup.mk 1
  have hfix : MulAction.toPermHom (OrbifoldGroup (.nonorientable k hk) orders)
      (OrbifoldGroup (.nonorientable k hk) orders ⧸ V) b x = x := by
    change (QuotientGroup.mk (b * 1) : _ ⧸ V) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq, mul_one]
    exact V.inv_mem hbV
  obtain ⟨u, hu, hqb⟩ := hq b
  have h1 : q b (q b (x, 0)) = (x, 0) := by
    have h2 : q (b ^ 2) = 1 := hbK
    rw [map_pow, pow_two] at h2
    exact congrArg (fun w : Perm (_ × ZMod 4) => w (x, 0)) h2
  rw [hqb, shear_apply _ _ x, hfix, shear_apply, hfix] at h1
  have h3 : 0 + u x + u x = 0 := congrArg Prod.snd h1
  have h4' := hu x
  rw [hεb, two_mul] at h4'
  rw [zero_add, h4'] at h3
  exact absurd h3 (by decide)

/-- For a nonorientable base, some finite quotient `B / K` has no involution that comes from an
orientation-reversing element of `B`. -/
theorem exists_quotient_without_reversing_involution
    (k : ℕ) (hk : 1 ≤ k) (orders : List ℕ)
    (N : Subgroup (OrbifoldGroup (.nonorientable k hk) orders)) [N.Normal] [N.FiniteIndex]
    (hNε : N ≤ (orbifoldOrientationChar (.nonorientable k hk) orders).ker)
    (h4 : 4 ∣ N.index) :
    ∃ K : Subgroup (OrbifoldGroup (.nonorientable k hk) orders), K.Normal ∧ K.FiniteIndex ∧
      ∀ b, orbifoldOrientationChar (.nonorientable k hk) orders b = -1 → b ^ 2 ∉ K := by
  choose K hKn hKf hK using exists_quotient_for_coset k hk orders N hNε h4
  have hfin : Finite (OrbifoldGroup (.nonorientable k hk) orders ⧸ N) :=
    Subgroup.finite_quotient_of_finiteIndex
  have h1 : (⨅ β, K β).Normal := Subgroup.normal_iInf_normal hKn
  have h2 : (⨅ β, K β).FiniteIndex := Subgroup.finiteIndex_iInf hKf
  refine ⟨N ⊓ ⨅ β, K β, inferInstance, inferInstance, fun b hb hbK => ?_⟩
  exact hK (QuotientGroup.mk b) b rfl hb hbK.1 (Subgroup.mem_iInf.mp hbK.2 _)

/-- For a nonorientable base, no element of order `2` in the profinite completion is
orientation-reversing. -/
theorem completion_no_reversing_involution
    (k : ℕ) (hk : 1 ≤ k) (orders : List ℕ)
    (N : Subgroup (OrbifoldGroup (.nonorientable k hk) orders)) [N.Normal] [N.FiniteIndex]
    (hNε : N ≤ (orbifoldOrientationChar (.nonorientable k hk) orders).ker)
    (h4 : 4 ∣ N.index)
    (y : completion (GrpCat.of (OrbifoldGroup (.nonorientable k hk) orders))) (hy : y ^ 2 = 1) :
    orbifoldProfOriChar (.nonorientable k hk) orders y ≠ -1 := by
  intro hεy
  obtain ⟨K, hKn, hKf, hK⟩ := exists_quotient_without_reversing_involution k hk orders N hNε h4
  obtain ⟨W, hWn, hWo, hW⟩ := exists_open_normal_comap_eta K
  obtain ⟨hε_eta, hε_lc⟩ := orbifoldProfOriChar_spec (.nonorientable k hk) orders
  have hopen : IsOpen ({z | y⁻¹ * z ∈ W} ∩
      orbifoldProfOriChar (.nonorientable k hk) orders ⁻¹' {-1}) :=
    (hWo.preimage (continuous_const_mul y⁻¹)).inter (hε_lc _)
  obtain ⟨b, hbW, hbε⟩ := (denseRange_etaHom _).exists_mem_open hopen
    ⟨y, by change y⁻¹ * y ∈ W; rw [inv_mul_cancel]; exact W.one_mem, hεy⟩
  refine hK b ((hε_eta b).symm.trans hbε) ?_
  rw [← hW]
  change etaHom _ (b ^ 2) ∈ W
  have h1 : (QuotientGroup.mk y : _ ⧸ W) = QuotientGroup.mk (etaHom _ b) :=
    QuotientGroup.eq.mpr hbW
  rw [← QuotientGroup.eq_one_iff, map_pow, QuotientGroup.mk_pow, ← h1, ← QuotientGroup.mk_pow, hy,
    QuotientGroup.mk_one]

end Orbifold

/-! ### A normal subgroup of index divisible by `4` inside the kernel of the orientation character -/

/-- The homomorphism from the group of a closed orientable surface to `(ℤ/2)²` that sends every
`a_j` to the first generator and every `b_j` to the second. -/
private def surfaceToKlein (g : ℕ) :
    OrientableSurfaceGroup g →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun x : OrientableSurfaceGen g =>
    match x with
    | .a _ => (Multiplicative.ofAdd 1, 1)
    | .b _ => (1, Multiplicative.ofAdd 1)) (by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr, orientableSurfaceRelator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Function.comp_apply, map_mul, map_inv]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel])

private lemma surfaceToKlein_surjective {g : ℕ} (hg : 1 ≤ g) :
    Function.Surjective (surfaceToKlein g) := by
  have hall : ∀ z : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), ∃ i j : Fin 2,
      ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ^ i.1 *
        (1, Multiplicative.ofAdd 1) ^ j.1 = z := by decide
  intro z
  obtain ⟨i, j, hz⟩ := hall z
  refine ⟨PresentedGroup.of (.a ⟨0, hg⟩) ^ i.1 * PresentedGroup.of (.b ⟨0, hg⟩) ^ j.1, ?_⟩
  rw [map_mul, map_pow, map_pow, ← hz]
  congr 2

/-- Every closed 2-orbifold group with `orbChi ≤ 0` has a normal subgroup of finite index that
consists of orientation-preserving elements and has index divisible by `4`. -/
theorem exists_normal_le_oriChar_ker_four_dvd_index (hOrb : OrbifoldBaseFactsInput)
    (base : BaseSurface) (orders : List ℕ) (horders : ∀ p ∈ orders, 1 < p)
    (hχ : orbChi base orders ≤ 0) :
    ∃ N : Subgroup (OrbifoldGroup base orders), N.Normal ∧ N.FiniteIndex ∧
      N ≤ (orbifoldOrientationChar base orders).ker ∧ 4 ∣ N.index := by
  obtain ⟨-, -, ⟨U, hU, g, hg, -, ⟨e⟩⟩, -⟩ := hOrb base orders horders hχ
  let φ : U →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    (surfaceToKlein g).comp e.toMonoidHom
  have hφ : Function.Surjective φ := (surfaceToKlein_surjective hg).comp e.surjective
  have hφ4 : φ.ker.index = 4 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let W : Subgroup (OrbifoldGroup base orders) := φ.ker.map U.subtype
  have hW : W.index = 4 * U.index := by rw [← hφ4]; exact Subgroup.index_map_subtype _
  have hWfin : W.FiniteIndex := ⟨by rw [hW]; exact mul_ne_zero (by decide) hU.index_ne_zero⟩
  have hle : (W ⊓ (orbifoldOrientationChar base orders).ker).normalCore ≤
      W ⊓ (orbifoldOrientationChar base orders).ker := Subgroup.normalCore_le _
  refine ⟨(W ⊓ (orbifoldOrientationChar base orders).ker).normalCore, inferInstance,
    inferInstance, hle.trans inf_le_right, ?_⟩
  exact (hW ▸ Dvd.intro _ rfl : 4 ∣ W.index).trans
    (Subgroup.index_dvd_of_le (hle.trans inf_le_left))

end BridsonSeifertProfinite.Proofs
