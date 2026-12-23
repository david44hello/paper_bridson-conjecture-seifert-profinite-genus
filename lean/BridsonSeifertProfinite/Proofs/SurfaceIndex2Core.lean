-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators

/-! ### 1. List Product Splitting & Elementary Handle Automorphisms of `OrientableSurfaceGroup g` -/

private abbrev surfComm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

private lemma list_ofFn_split_adj {α : Type*} [Monoid α] {g : ℕ}
    (f : Fin g → α) (j : ℕ) (hj : j + 1 < g) :
    (List.ofFn f).prod =
      (List.ofFn fun i : Fin j => f ⟨i.1, by omega⟩).prod *
      (f ⟨j, by omega⟩ * f ⟨j + 1, hj⟩) *
      (List.ofFn fun i : Fin (g - (j + 2)) => f ⟨i.1 + j + 2, by omega⟩).prod := by
  have hlen : j + (2 + (g - (j + 2))) = g := by omega
  have h1 : ∀ {n : ℕ} (h : n = g) (F : Fin n → α),
      (List.ofFn F).prod = (List.ofFn fun i : Fin g => F (i.cast h.symm)).prod := by
    rintro n rfl F; rfl
  have hprod : (List.ofFn fun i : Fin (j + (2 + (g - (j + 2)))) => f (i.cast hlen)).prod =
      (List.ofFn f).prod := by
    rw [h1 hlen]; rfl
  rw [← hprod, List.ofFn_add, List.prod_append, List.ofFn_add, List.prod_append, ← mul_assoc]
  have hA : (List.ofFn fun i : Fin j => f (Fin.cast hlen (Fin.castLE (by omega) i))).prod =
      (List.ofFn fun i : Fin j => f ⟨i.1, by omega⟩).prod := rfl
  have hB : (List.ofFn fun i : Fin 2 =>
      f (Fin.cast hlen (Fin.natAdd j (Fin.castLE (by omega) i)))).prod =
      f ⟨j, by omega⟩ * f ⟨j + 1, hj⟩ := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]; rfl
  have hC : (List.ofFn fun i : Fin (g - (j + 2)) =>
      f (Fin.cast hlen (Fin.natAdd j (Fin.natAdd 2 i)))).prod =
      (List.ofFn fun i : Fin (g - (j + 2)) => f ⟨i.1 + j + 2, by omega⟩).prod := by
    congr 1; apply congrArg List.ofFn; funext i; congr 1; exact Fin.ext (by dsimp; omega)
  rw [hA, hB, hC]

private lemma list_ofFn_two_mul_add_one {α : Type*} [Monoid α] (m : ℕ)
    (f : Fin (2 * m + 1) → α) :
    (List.ofFn f).prod =
      f ⟨0, by omega⟩ *
      (List.ofFn fun k : Fin m => f ⟨k.1 + 1, by omega⟩).prod *
      (List.ofFn fun k : Fin m => f ⟨k.1 + 1 + m, by omega⟩).prod := by
  have hlen : 1 + (m + m) = 2 * m + 1 := by omega
  have h1 : ∀ {n : ℕ} (h : n = 2 * m + 1) (F : Fin n → α),
      (List.ofFn F).prod = (List.ofFn fun i : Fin (2 * m + 1) => F (i.cast h.symm)).prod := by
    rintro n rfl F; rfl
  have hprod : (List.ofFn fun i : Fin (1 + (m + m)) => f (i.cast hlen)).prod =
      (List.ofFn f).prod := by
    rw [h1 hlen]; rfl
  rw [← hprod, List.ofFn_add, List.prod_append, List.ofFn_add, List.prod_append, ← mul_assoc]
  congr 1
  · congr 1
    · rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]; rfl
    · congr 1; apply congrArg List.ofFn; funext k; congr 1; exact Fin.ext (by dsimp; omega)
  · congr 1; apply congrArg List.ofFn; funext k; congr 1; exact Fin.ext (by dsimp; omega)

private lemma freeGroup_lift_orientableSurfaceRelator {g : ℕ} {G : Type*} [Group G]
    (f : OrientableSurfaceGen g → G) :
    FreeGroup.lift f (orientableSurfaceRelator g) =
      (List.ofFn fun j : Fin g => surfComm (f (.a j)) (f (.b j))).prod := by
  unfold orientableSurfaceRelator
  rw [map_list_prod, List.map_ofFn]
  congr 1; apply congrArg List.ofFn; funext j
  simp [surfComm]

private lemma surface_rel_eq_one (g : ℕ) :
    (List.ofFn fun j : Fin g =>
      surfComm (PresentedGroup.of (rels := {orientableSurfaceRelator g}) (.a j))
        (PresentedGroup.of (.b j))).prod = 1 := by
  have h := PresentedGroup.one_of_mem (rels := {orientableSurfaceRelator g})
    (Set.mem_singleton (orientableSurfaceRelator g))
  have h2 : FreeGroup.lift (PresentedGroup.of (rels := {orientableSurfaceRelator g}))
      (orientableSurfaceRelator g) =
      PresentedGroup.mk {orientableSurfaceRelator g} (orientableSurfaceRelator g) := by
    have hcomp : FreeGroup.lift (PresentedGroup.of (rels := {orientableSurfaceRelator g})) =
        PresentedGroup.mk {orientableSurfaceRelator g} := by
      apply FreeGroup.ext_hom; intro s; rfl
    exact congrArg (fun m : FreeGroup (OrientableSurfaceGen g) →* _ => m _) hcomp
  rw [← freeGroup_lift_orientableSurfaceRelator, h2]
  exact h

/-- Helper: build an automorphism of `OrientableSurfaceGroup g` from inverse generator maps. -/
private def mkSurfaceAut {g : ℕ}
    (fwdGen bwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g)
    (hfwd : FreeGroup.lift fwdGen (orientableSurfaceRelator g) = 1)
    (hbwd : FreeGroup.lift bwdGen (orientableSurfaceRelator g) = 1)
    (hbf : ∀ s : OrientableSurfaceGen g,
      PresentedGroup.toGroup (rels := {orientableSurfaceRelator g})
        (fun w hw => by rcases Set.mem_singleton_iff.mp hw with rfl; exact hbwd) (fwdGen s) =
        PresentedGroup.of s)
    (hfb : ∀ s : OrientableSurfaceGen g,
      PresentedGroup.toGroup (rels := {orientableSurfaceRelator g})
        (fun w hw => by rcases Set.mem_singleton_iff.mp hw with rfl; exact hfwd) (bwdGen s) =
        PresentedGroup.of s) :
    OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g :=
  let fwd := PresentedGroup.toGroup (rels := {orientableSurfaceRelator g})
    (fun w hw => by rcases Set.mem_singleton_iff.mp hw with rfl; exact hfwd)
  let bwd := PresentedGroup.toGroup (rels := {orientableSurfaceRelator g})
    (fun w hw => by rcases Set.mem_singleton_iff.mp hw with rfl; exact hbwd)
  { toFun := fwd
    invFun := bwd
    left_inv := by
      have hc : bwd.comp fwd = MonoidHom.id _ := by
        apply PresentedGroup.ext; intro s
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, PresentedGroup.toGroup.of]
        exact hbf s
      intro x; exact congrArg (fun m : _ →* _ => m x) hc
    right_inv := by
      have hc : fwd.comp bwd = MonoidHom.id _ := by
        apply PresentedGroup.ext; intro s
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, PresentedGroup.toGroup.of]
        exact hfb s
      intro x; exact congrArg (fun m : _ →* _ => m x) hc
    map_mul' := fwd.map_mul }

/-- Elementary Dehn twist on handle `k`: `a_k ↦ a_k * b_k`. -/
private def surfTwistA {g : ℕ} (k : Fin g) :
    OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g :=
  let fwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a j => if j = k then PresentedGroup.of (.a k) * PresentedGroup.of (.b k)
              else PresentedGroup.of (.a j)
    | .b j => PresentedGroup.of (.b j)
  let bwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a j => if j = k then PresentedGroup.of (.a k) * (PresentedGroup.of (.b k))⁻¹
              else PresentedGroup.of (.a j)
    | .b j => PresentedGroup.of (.b j)
  have hfwd : FreeGroup.lift fwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g]
    congr 1; apply congrArg List.ofFn; funext j
    by_cases hjk : j = k
    · subst hjk; simp only [fwdGen, ↓reduceIte, surfComm]; group
    · simp only [fwdGen, hjk, ↓reduceIte, surfComm]
  have hbwd : FreeGroup.lift bwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g]
    congr 1; apply congrArg List.ofFn; funext j
    by_cases hjk : j = k
    · subst hjk; simp only [bwdGen, ↓reduceIte, surfComm]; group
    · simp only [bwdGen, hjk, ↓reduceIte, surfComm]
  mkSurfaceAut fwdGen bwdGen hfwd hbwd
    (fun s => by
      cases s with
      | a j =>
        by_cases hjk : j = k
        · subst hjk; simp [fwdGen, bwdGen]
        · simp [fwdGen, bwdGen, hjk]
      | b j => simp [fwdGen, bwdGen])
    (fun s => by
      cases s with
      | a j =>
        by_cases hjk : j = k
        · subst hjk; simp [fwdGen, bwdGen]
        · simp [fwdGen, bwdGen, hjk]
      | b j => simp [fwdGen, bwdGen])

/-- Elementary Dehn twist on handle `k`: `b_k ↦ b_k * a_k`. -/
private def surfTwistB {g : ℕ} (k : Fin g) :
    OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g :=
  let fwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a j => PresentedGroup.of (.a j)
    | .b j => if j = k then PresentedGroup.of (.b k) * PresentedGroup.of (.a k)
              else PresentedGroup.of (.b j)
  let bwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a j => PresentedGroup.of (.a j)
    | .b j => if j = k then PresentedGroup.of (.b k) * (PresentedGroup.of (.a k))⁻¹
              else PresentedGroup.of (.b j)
  have hfwd : FreeGroup.lift fwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g]
    congr 1; apply congrArg List.ofFn; funext j
    by_cases hjk : j = k
    · subst hjk; simp only [fwdGen, ↓reduceIte, surfComm]; group
    · simp only [fwdGen, hjk, ↓reduceIte, surfComm]
  have hbwd : FreeGroup.lift bwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g]
    congr 1; apply congrArg List.ofFn; funext j
    by_cases hjk : j = k
    · subst hjk; simp only [bwdGen, ↓reduceIte, surfComm]; group
    · simp only [bwdGen, hjk, ↓reduceIte, surfComm]
  mkSurfaceAut fwdGen bwdGen hfwd hbwd
    (fun s => by
      cases s with
      | a j => simp [fwdGen, bwdGen]
      | b j =>
        by_cases hjk : j = k
        · subst hjk; simp [fwdGen, bwdGen]
        · simp [fwdGen, bwdGen, hjk])
    (fun s => by
      cases s with
      | a j => simp [fwdGen, bwdGen]
      | b j =>
        by_cases hjk : j = k
        · subst hjk; simp [fwdGen, bwdGen]
        · simp [fwdGen, bwdGen, hjk])

/-- Adjacent-handle Hurwitz braid swap on handles `(j, j + 1)`. -/
private def surfSwapAdj {g : ℕ} (j : ℕ) (hj : j + 1 < g) :
    OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g :=
  let j0 : Fin g := ⟨j, by omega⟩
  let j1 : Fin g := ⟨j + 1, hj⟩
  let cj : OrientableSurfaceGroup g := surfComm (PresentedGroup.of (.a j0)) (PresentedGroup.of (.b j0))
  let cj1 : OrientableSurfaceGroup g := surfComm (PresentedGroup.of (.a j1)) (PresentedGroup.of (.b j1))
  let fwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a i =>
      if i = j0 then cj * PresentedGroup.of (.a j1) * cj⁻¹
      else if i = j1 then PresentedGroup.of (.a j0)
      else PresentedGroup.of (.a i)
    | .b i =>
      if i = j0 then cj * PresentedGroup.of (.b j1) * cj⁻¹
      else if i = j1 then PresentedGroup.of (.b j0)
      else PresentedGroup.of (.b i)
  let bwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a i =>
      if i = j0 then PresentedGroup.of (.a j1)
      else if i = j1 then cj1⁻¹ * PresentedGroup.of (.a j0) * cj1
      else PresentedGroup.of (.a i)
    | .b i =>
      if i = j0 then PresentedGroup.of (.b j1)
      else if i = j1 then cj1⁻¹ * PresentedGroup.of (.b j0) * cj1
      else PresentedGroup.of (.b i)
  have hjne : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hfwd : FreeGroup.lift fwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g,
      list_ofFn_split_adj _ j hj, list_ofFn_split_adj _ j hj]
    congr 1
    · congr 1
      · congr 1; apply congrArg List.ofFn; funext i
        have hne0 : (⟨i.1, by omega⟩ : Fin g) ≠ j0 := fun h => by
          have := congrArg Fin.val h; dsimp [j0] at this; omega
        have hne1 : (⟨i.1, by omega⟩ : Fin g) ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j1] at this; omega
        simp only [fwdGen, hne0, hne1, ↓reduceIte, surfComm]
      · simp only [fwdGen, ↓reduceIte, hjne.symm, surfComm, cj, j0, j1]
        group
    · congr 1; apply congrArg List.ofFn; funext i
      have hne0 : (⟨i.1 + j + 2, by omega⟩ : Fin g) ≠ j0 := fun h => by
        have := congrArg Fin.val h; dsimp [j0] at this; omega
      have hne1 : (⟨i.1 + j + 2, by omega⟩ : Fin g) ≠ j1 := fun h => by
        have := congrArg Fin.val h; dsimp [j1] at this; omega
      simp only [fwdGen, hne0, hne1, ↓reduceIte, surfComm]
  have hbwd : FreeGroup.lift bwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g,
      list_ofFn_split_adj _ j hj, list_ofFn_split_adj _ j hj]
    congr 1
    · congr 1
      · congr 1; apply congrArg List.ofFn; funext i
        have hne0 : (⟨i.1, by omega⟩ : Fin g) ≠ j0 := fun h => by
          have := congrArg Fin.val h; dsimp [j0] at this; omega
        have hne1 : (⟨i.1, by omega⟩ : Fin g) ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j1] at this; omega
        simp only [bwdGen, hne0, hne1, ↓reduceIte, surfComm]
      · simp only [bwdGen, ↓reduceIte, hjne.symm, surfComm, cj1, j0, j1]
        group
    · congr 1; apply congrArg List.ofFn; funext i
      have hne0 : (⟨i.1 + j + 2, by omega⟩ : Fin g) ≠ j0 := fun h => by
        have := congrArg Fin.val h; dsimp [j0] at this; omega
      have hne1 : (⟨i.1 + j + 2, by omega⟩ : Fin g) ≠ j1 := fun h => by
        have := congrArg Fin.val h; dsimp [j1] at this; omega
      simp only [bwdGen, hne0, hne1, ↓reduceIte, surfComm]
  mkSurfaceAut fwdGen bwdGen hfwd hbwd
    (fun s => by
      cases s with
      | a i =>
        by_cases h0 : i = j0
        · subst h0
          simp only [fwdGen, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
            bwdGen, hjne.symm, cj, cj1, surfComm]
          group
        · by_cases h1 : i = j1
          · subst h1; simp [fwdGen, bwdGen, h0]
          · simp [fwdGen, bwdGen, h0, h1]
      | b i =>
        by_cases h0 : i = j0
        · subst h0
          simp only [fwdGen, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
            bwdGen, hjne.symm, cj, cj1, surfComm]
          group
        · by_cases h1 : i = j1
          · subst h1; simp [fwdGen, bwdGen, h0]
          · simp [fwdGen, bwdGen, h0, h1])
    (fun s => by
      cases s with
      | a i =>
        by_cases h0 : i = j0
        · subst h0; simp [fwdGen, bwdGen, hjne.symm]
        · by_cases h1 : i = j1
          · subst h1
            simp only [bwdGen, h0, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
              fwdGen, cj, cj1, surfComm]
            group
          · simp [fwdGen, bwdGen, h0, h1]
      | b i =>
        by_cases h0 : i = j0
        · subst h0; simp [fwdGen, bwdGen, hjne.symm]
        · by_cases h1 : i = j1
          · subst h1
            simp only [bwdGen, h0, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
              fwdGen, cj, cj1, surfComm]
            group
          · simp [fwdGen, bwdGen, h0, h1])

/-- Adjacent-handle slide automorphism on handles `(0, 1)` (`1 < g`). -/
private def surfHandleSlide01 {g : ℕ} (hg : 1 < g) :
    OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g :=
  let j0 : Fin g := ⟨0, by omega⟩
  let j1 : Fin g := ⟨1, hg⟩
  let u : OrientableSurfaceGroup g := PresentedGroup.of (.a j0)
  let v : OrientableSurfaceGroup g := PresentedGroup.of (.b j0)
  let x : OrientableSurfaceGroup g := PresentedGroup.of (.a j1)
  let y : OrientableSurfaceGroup g := PresentedGroup.of (.b j1)
  let k : OrientableSurfaceGroup g := u⁻¹ * v⁻¹ * x
  let vInv : OrientableSurfaceGroup g := x * y⁻¹ * x⁻¹ * v
  let fwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a i =>
      if i = j0 then u
      else if i = j1 then v * k
      else PresentedGroup.of (.a i)
    | .b i =>
      if i = j0 then v * k * y * k⁻¹
      else if i = j1 then y
      else PresentedGroup.of (.b i)
  let bwdGen : OrientableSurfaceGen g → OrientableSurfaceGroup g := fun
    | .a i =>
      if i = j0 then u
      else if i = j1 then vInv * u * vInv⁻¹ * x
      else PresentedGroup.of (.a i)
    | .b i =>
      if i = j0 then vInv
      else if i = j1 then y
      else PresentedGroup.of (.b i)
  have hjne : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hfwd : FreeGroup.lift fwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g,
      list_ofFn_split_adj _ 0 hg, list_ofFn_split_adj _ 0 hg,
      List.ofFn_zero, List.ofFn_zero, List.prod_nil, one_mul, one_mul]
    congr 1
    simp only [fwdGen, ↓reduceIte, hjne.symm, surfComm, k, u, v, x, y, j0, j1]
    group
  have hbwd : FreeGroup.lift bwdGen (orientableSurfaceRelator g) = 1 := by
    rw [freeGroup_lift_orientableSurfaceRelator, ← surface_rel_eq_one g,
      list_ofFn_split_adj _ 0 hg, list_ofFn_split_adj _ 0 hg,
      List.ofFn_zero, List.ofFn_zero, List.prod_nil, one_mul, one_mul]
    congr 1
    simp only [bwdGen, ↓reduceIte, hjne.symm, surfComm, vInv, u, v, x, y, j0, j1]
    group
  mkSurfaceAut fwdGen bwdGen hfwd hbwd
    (fun s => by
      cases s with
      | a i =>
        by_cases h0 : i = j0
        · subst h0; simp [fwdGen, bwdGen, u]
        · by_cases h1 : i = j1
          · subst h1
            simp only [fwdGen, h0, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
              bwdGen, k, vInv, u, v, x, y]
            group
          · simp [fwdGen, bwdGen, h0, h1]
      | b i =>
        by_cases h0 : i = j0
        · subst h0
          simp only [fwdGen, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
            bwdGen, hjne.symm, k, vInv, u, v, x, y]
          group
        · by_cases h1 : i = j1
          · subst h1; simp [fwdGen, bwdGen, h0, y]
          · simp [fwdGen, bwdGen, h0, h1])
    (fun s => by
      cases s with
      | a i =>
        by_cases h0 : i = j0
        · subst h0; simp [fwdGen, bwdGen, u]
        · by_cases h1 : i = j1
          · subst h1
            simp only [bwdGen, h0, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
              fwdGen, k, vInv, u, v, x, y]
            group
          · simp [fwdGen, bwdGen, h0, h1]
      | b i =>
        by_cases h0 : i = j0
        · subst h0
          simp only [bwdGen, ↓reduceIte, map_mul, map_inv, PresentedGroup.toGroup.of,
            fwdGen, hjne.symm, k, vInv, u, v, x, y]
          group
        · by_cases h1 : i = j1
          · subst h1; simp [fwdGen, bwdGen, h0, y]
          · simp [fwdGen, bwdGen, h0, h1])

/-! ### 2. Reduction of Any Surjection `OrientableSurfaceGroup g →* Multiplicative (ZMod 2)` to Standard Form -/

/-- Standard surjection `OrientableSurfaceGroup g →* Multiplicative (ZMod 2)` (`g ≥ 1`) sending
`a_0 ↦ 1` and all other generators to `0`. -/
def stdSurfaceZMod2 (g : ℕ) (hg : 1 ≤ g) :
    OrientableSurfaceGroup g →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun
    | .a j => if j = ⟨0, hg⟩ then Multiplicative.ofAdd (1 : ZMod 2) else 1
    | .b _ => 1) (by
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    unfold orientableSurfaceRelator
    rw [map_list_prod, List.map_ofFn]
    apply List.prod_eq_one
    intro z hz
    rw [List.mem_ofFn] at hz
    rcases hz with ⟨j, rfl⟩
    simp [mul_assoc])

private lemma zmod2_mul_self (z : Multiplicative (ZMod 2)) : z * z = 1 := by
  change Multiplicative.ofAdd (Multiplicative.toAdd z + Multiplicative.toAdd z) =
    Multiplicative.ofAdd (0 : ZMod 2)
  congr 1
  exact (by decide : ∀ t : ZMod 2, t + t = 0) (Multiplicative.toAdd z)

private lemma zmod2_eq_one_or_gen (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (Multiplicative.toAdd z)
  rcases h with h0 | h1
  · left; simpa using congrArg Multiplicative.ofAdd h0
  · right; simpa using congrArg Multiplicative.ofAdd h1

private lemma zmod2_gen_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  intro h; exact one_ne_zero (congrArg Multiplicative.toAdd h)

/-- Every surjective homomorphism `χ : OrientableSurfaceGroup g →* Multiplicative (ZMod 2)` (`g ≥ 1`)
reduces by an explicit automorphism `α` to `stdSurfaceZMod2 g hg`. -/
theorem exists_aut_surface_eq_std_zmod2 (g : ℕ) (hg : 1 ≤ g)
    (χ : OrientableSurfaceGroup g →* Multiplicative (ZMod 2))
    (hsurj : Function.Surjective χ) :
    ∃ α : OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g,
      χ.comp α.toMonoidHom = stdSurfaceZMod2 g hg := by
  -- Step 1: Make χ(b_j) = 1 for every handle j using single-handle twists.
  have hclearB : ∀ (m : ℕ) (hm : m ≤ g),
      ∃ α : OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g,
        ∀ j : Fin g, j.1 < m → χ (α (PresentedGroup.of (.b j))) = 1 := by
    intro m
    induction m with
    | zero => intro _; exact ⟨MulEquiv.refl _, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨α, hα⟩ := ih (Nat.le_of_succ_le hm)
      let km : Fin g := ⟨m, hm⟩
      let χ' := χ.comp α.toMonoidHom
      have hstep : ∃ β : OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g,
          (∀ j : Fin g, j ≠ km → β (PresentedGroup.of (.b j)) = PresentedGroup.of (.b j)) ∧
          χ' (β (PresentedGroup.of (.b km))) = 1 := by
        rcases zmod2_eq_one_or_gen (χ' (PresentedGroup.of (.b km))) with hb1 | hbg
        · exact ⟨MulEquiv.refl _, fun _ _ => rfl, hb1⟩
        · rcases zmod2_eq_one_or_gen (χ' (PresentedGroup.of (.a km))) with ha1 | hag
          · refine ⟨(surfTwistB km).trans (surfTwistA km), ?_, ?_⟩
            · intro j hne
              change (surfTwistA km) ((surfTwistB km) (PresentedGroup.of (.b j))) = PresentedGroup.of (.b j)
              simp [surfTwistA, surfTwistB, mkSurfaceAut, hne]
            · change χ' ((surfTwistA km) ((surfTwistB km) (PresentedGroup.of (.b km)))) = 1
              simp only [surfTwistB, surfTwistA, mkSurfaceAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
                PresentedGroup.toGroup.of, ↓reduceIte, map_mul, ha1, hbg, one_mul]
              exact zmod2_mul_self _
          · refine ⟨surfTwistB km, ?_, ?_⟩
            · intro j hne
              simp [surfTwistB, mkSurfaceAut, hne]
            · simp only [surfTwistB, mkSurfaceAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
                PresentedGroup.toGroup.of, ↓reduceIte, map_mul, hag, hbg]
              exact zmod2_mul_self _
      obtain ⟨β, hβ_fix, hβ_km⟩ := hstep
      refine ⟨β.trans α, fun j hj => ?_⟩
      by_cases hjk : j = km
      · subst hjk; exact hβ_km
      · have hlt : j.1 < m := by have : j.1 ≠ m := fun h => hjk (Fin.ext h); omega
        change χ (α (β (PresentedGroup.of (.b j)))) = 1
        rw [hβ_fix j hjk]
        exact hα j hlt
  obtain ⟨α₁, hα₁⟩ := hclearB g (le_refl g)
  let χ₁ := χ.comp α₁.toMonoidHom
  have hχ₁_b : ∀ j : Fin g, χ₁ (PresentedGroup.of (.b j)) = 1 := fun j => hα₁ j j.isLt
  have hχ₁_surj : Function.Surjective χ₁ := hsurj.comp α₁.surjective
  have hswap_eval : ∀ (ψ : OrientableSurfaceGroup g →* Multiplicative (ZMod 2))
      (j : ℕ) (hj : j + 1 < g),
      (∀ i : Fin g, ψ (surfSwapAdj j hj (PresentedGroup.of (.a i))) =
        if i = ⟨j, by omega⟩ then ψ (PresentedGroup.of (.a ⟨j + 1, hj⟩))
        else if i = ⟨j + 1, hj⟩ then ψ (PresentedGroup.of (.a ⟨j, by omega⟩))
        else ψ (PresentedGroup.of (.a i))) ∧
      (∀ i : Fin g, ψ (surfSwapAdj j hj (PresentedGroup.of (.b i))) =
        if i = ⟨j, by omega⟩ then ψ (PresentedGroup.of (.b ⟨j + 1, hj⟩))
        else if i = ⟨j + 1, hj⟩ then ψ (PresentedGroup.of (.b ⟨j, by omega⟩))
        else ψ (PresentedGroup.of (.b i))) := by
    intro ψ j hj
    have hcomm1 : ∀ x y : OrientableSurfaceGroup g, ψ (surfComm x y) = 1 := fun x y => by
      simp [surfComm, mul_assoc]
    constructor
    · intro i
      simp only [surfSwapAdj, mkSurfaceAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        PresentedGroup.toGroup.of]
      split_ifs <;> simp [hcomm1]
    · intro i
      simp only [surfSwapAdj, mkSurfaceAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        PresentedGroup.toGroup.of]
      split_ifs <;> simp [hcomm1]
  have hbubble0 : ∀ (k : ℕ) (hk : k < g),
      ∃ γ : OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g,
        ∀ (ψ : OrientableSurfaceGroup g →* Multiplicative (ZMod 2)),
          (∀ i, ψ (PresentedGroup.of (.b i)) = 1) →
          (∀ i, ψ (γ (PresentedGroup.of (.b i))) = 1) ∧
          ψ (γ (PresentedGroup.of (.a ⟨0, hg⟩))) = ψ (PresentedGroup.of (.a ⟨k, hk⟩)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨MulEquiv.refl _, fun _ hb => ⟨hb, rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨γ, hγ⟩ := ih (by omega)
      refine ⟨γ.trans (surfSwapAdj k hk), fun ψ hb => ?_⟩
      let ψ' := ψ.comp (surfSwapAdj k hk).toMonoidHom
      have hb' : ∀ i, ψ' (PresentedGroup.of (.b i)) = 1 := by
        intro i
        change ψ (surfSwapAdj k hk (PresentedGroup.of (.b i))) = 1
        rw [(hswap_eval ψ k hk).2 i]
        split_ifs <;> exact hb _
      obtain ⟨h1, h2⟩ := hγ ψ' hb'
      refine ⟨h1, ?_⟩
      change ψ' (γ (PresentedGroup.of (.a ⟨0, hg⟩))) = ψ (PresentedGroup.of (.a ⟨k + 1, hk⟩))
      rw [h2]
      change ψ (surfSwapAdj k hk (PresentedGroup.of (.a ⟨k, by omega⟩))) = _
      rw [(hswap_eval ψ k hk).1 ⟨k, by omega⟩]
      simp
  have hex_nz : ∃ k : Fin g, χ₁ (PresentedGroup.of (.a k)) ≠ 1 := by
    by_contra hall
    push Not at hall
    have htriv : χ₁ = 1 := by
      apply PresentedGroup.ext; intro s
      cases s with
      | a j => exact hall j
      | b j => exact hχ₁_b j
    obtain ⟨x, hx⟩ := hχ₁_surj (Multiplicative.ofAdd (1 : ZMod 2))
    rw [htriv] at hx
    exact zmod2_gen_ne_one hx.symm
  obtain ⟨k0, hk0⟩ := hex_nz
  obtain ⟨γ₀, hγ₀⟩ := hbubble0 k0.1 k0.isLt
  let α₂ := γ₀.trans α₁
  let χ₂ := χ.comp α₂.toMonoidHom
  have hχ₂_b : ∀ i : Fin g, χ₂ (PresentedGroup.of (.b i)) = 1 := (hγ₀ χ₁ hχ₁_b).1
  have hχ₂_a0 : χ₂ (PresentedGroup.of (.a ⟨0, hg⟩)) = Multiplicative.ofAdd (1 : ZMod 2) := by
    have hne : χ₂ (PresentedGroup.of (.a ⟨0, hg⟩)) ≠ 1 := by
      change χ₁ (γ₀ (PresentedGroup.of (.a ⟨0, hg⟩))) ≠ 1
      rw [(hγ₀ χ₁ hχ₁_b).2]
      exact hk0
    exact (zmod2_eq_one_or_gen _).resolve_left hne
  have hbubble1 : ∀ (t : ℕ) (ht : t + 1 < g)
      (ψ : OrientableSurfaceGroup g →* Multiplicative (ZMod 2)),
      (∀ i, ψ (PresentedGroup.of (.b i)) = 1) →
      ψ (PresentedGroup.of (.a ⟨0, hg⟩)) = Multiplicative.ofAdd (1 : ZMod 2) →
      ∃ σ : OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g,
        (∀ i, ψ (σ (PresentedGroup.of (.b i))) = 1) ∧
        ψ (σ (PresentedGroup.of (.a ⟨0, hg⟩))) = Multiplicative.ofAdd (1 : ZMod 2) ∧
        ψ (σ (PresentedGroup.of (.a ⟨1, by omega⟩))) = ψ (PresentedGroup.of (.a ⟨t + 1, ht⟩)) ∧
        (Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ (σ (PresentedGroup.of (.a i))) ≠ 1).card =
          (Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ (PresentedGroup.of (.a i)) ≠ 1).card := by
    intro t
    induction t with
    | zero =>
      intro _ ψ hb ha0
      exact ⟨MulEquiv.refl _, hb, ha0, rfl, rfl⟩
    | succ t iht =>
      intro ht ψ hb ha0
      let sw := surfSwapAdj (t + 1) ht
      let ψ' := ψ.comp sw.toMonoidHom
      have hψ'_b : ∀ i, ψ' (PresentedGroup.of (.b i)) = 1 := by
        intro i
        change ψ (sw (PresentedGroup.of (.b i))) = 1
        rw [(hswap_eval ψ (t + 1) ht).2 i]
        split_ifs <;> exact hb _
      have hψ'_a0 : ψ' (PresentedGroup.of (.a ⟨0, hg⟩)) = Multiplicative.ofAdd (1 : ZMod 2) := by
        change ψ (sw (PresentedGroup.of (.a ⟨0, hg⟩))) = _
        rw [(hswap_eval ψ (t + 1) ht).1 ⟨0, hg⟩]
        have hne1 : (⟨0, hg⟩ : Fin g) ≠ ⟨t + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨0, hg⟩ : Fin g) ≠ ⟨t + 2, ht⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne1, hne2, ha0]
      have hψ'_card :
          (Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ' (PresentedGroup.of (.a i)) ≠ 1).card =
          (Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ (PresentedGroup.of (.a i)) ≠ 1).card := by
        let e : Fin g ≃ Fin g := Equiv.swap ⟨t + 1, by omega⟩ ⟨t + 2, ht⟩
        refine Finset.card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro i hi
          obtain ⟨_, hi0, hinz⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · dsimp only [e]
            by_cases h1 : i = ⟨t + 1, by omega⟩
            · subst h1; simp
            · by_cases h2 : i = ⟨t + 2, ht⟩
              · subst h2; simp
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi0
          · change ψ (sw (PresentedGroup.of (.a i))) ≠ 1 at hinz
            rw [(hswap_eval ψ (t + 1) ht).1 i] at hinz
            dsimp only [e]
            by_cases h1 : i = ⟨t + 1, by omega⟩
            · subst h1; simpa using hinz
            · by_cases h2 : i = ⟨t + 2, ht⟩
              · subst h2; simpa [h1] using hinz
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simpa [h1, h2] using hinz
        · intro i hi
          obtain ⟨_, hi0, hinz⟩ := Finset.mem_filter.mp hi
          refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            Equiv.swap_apply_self _ _ i⟩
          · dsimp only [e]
            by_cases h1 : i = ⟨t + 1, by omega⟩
            · subst h1; simp
            · by_cases h2 : i = ⟨t + 2, ht⟩
              · subst h2; simp
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi0
          · change ψ (sw (PresentedGroup.of (.a (e i)))) ≠ 1
            rw [(hswap_eval ψ (t + 1) ht).1 (e i)]
            dsimp only [e]
            by_cases h1 : i = ⟨t + 1, by omega⟩
            · subst h1
              have hne : (⟨t + 2, ht⟩ : Fin g) ≠ ⟨t + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simpa [hne] using hinz
            · by_cases h2 : i = ⟨t + 2, ht⟩
              · subst h2; simpa using hinz
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simpa [h1, h2] using hinz
      obtain ⟨σ, hσ_b, hσ_a0, hσ_a1, hσ_card⟩ := iht (by omega) ψ' hψ'_b hψ'_a0
      refine ⟨σ.trans sw, hσ_b, hσ_a0, ?_, hσ_card.trans hψ'_card⟩
      change ψ' (σ (PresentedGroup.of (.a ⟨1, by omega⟩))) = ψ (PresentedGroup.of (.a ⟨t + 2, ht⟩))
      rw [hσ_a1]
      change ψ (sw (PresentedGroup.of (.a ⟨t + 1, by omega⟩))) = _
      rw [(hswap_eval ψ (t + 1) ht).1 ⟨t + 1, by omega⟩]
      simp
  have hclearA : ∀ (N : ℕ) (ψ : OrientableSurfaceGroup g →* Multiplicative (ZMod 2)),
      (∀ i, ψ (PresentedGroup.of (.b i)) = 1) →
      ψ (PresentedGroup.of (.a ⟨0, hg⟩)) = Multiplicative.ofAdd (1 : ZMod 2) →
      (Finset.univ.filter fun j : Fin g => j.1 ≠ 0 ∧ ψ (PresentedGroup.of (.a j)) ≠ 1).card = N →
      ∃ δ : OrientableSurfaceGroup g ≃* OrientableSurfaceGroup g,
        ψ.comp δ.toMonoidHom = stdSurfaceZMod2 g hg := by
    intro N
    induction N with
    | zero =>
      intro ψ hb ha0 hcard
      refine ⟨MulEquiv.refl _, ?_⟩
      apply PresentedGroup.ext; intro s
      cases s with
      | b j => simpa [stdSurfaceZMod2] using hb j
      | a j =>
        by_cases hj0 : j = ⟨0, hg⟩
        · subst hj0; simpa [stdSurfaceZMod2] using ha0
        · have hj1 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
          have hmem : j ∉ Finset.univ.filter (fun i : Fin g => i.1 ≠ 0 ∧ ψ (PresentedGroup.of (.a i)) ≠ 1) := by
            rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty j
          have h1 : ψ (PresentedGroup.of (.a j)) = 1 := by
            by_contra hne
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hne⟩)
          simpa [stdSurfaceZMod2, hj0] using h1
    | succ N ih =>
      intro ψ hb ha0 hcard
      have hne_set : (Finset.univ.filter fun j : Fin g => j.1 ≠ 0 ∧ ψ (PresentedGroup.of (.a j)) ≠ 1).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne_set
      obtain ⟨_, hj0, hj_nz⟩ := Finset.mem_filter.mp hj
      have hjlt : j.1 < g := j.isLt
      have hg1 : 1 < g := by omega
      have hjt : (j.1 - 1) + 1 < g := by omega
      obtain ⟨σ, hσ_b, hσ_a0, hσ_a1, hσ_card⟩ := hbubble1 (j.1 - 1) hjt ψ hb ha0
      let ψ₁ := ψ.comp σ.toMonoidHom
      have hψ₁_b : ∀ i, ψ₁ (PresentedGroup.of (.b i)) = 1 := hσ_b
      have hψ₁_a0 : ψ₁ (PresentedGroup.of (.a ⟨0, hg⟩)) = Multiplicative.ofAdd (1 : ZMod 2) := hσ_a0
      have hψ₁_a1 : ψ₁ (PresentedGroup.of (.a ⟨1, hg1⟩)) = Multiplicative.ofAdd (1 : ZMod 2) := by
        have hne : ψ₁ (PresentedGroup.of (.a ⟨1, hg1⟩)) ≠ 1 := by
          change ψ (σ (PresentedGroup.of (.a ⟨1, hg1⟩))) ≠ 1
          rw [hσ_a1]
          have hj_eq : (⟨j.1 - 1 + 1, hjt⟩ : Fin g) = j := Fin.ext (by dsimp; omega)
          rw [hj_eq]; exact hj_nz
        exact (zmod2_eq_one_or_gen _).resolve_left hne
      let sl := surfHandleSlide01 hg1
      let ψ₂ := ψ₁.comp sl.toMonoidHom
      have h01 : (⟨0, hg⟩ : Fin g) ≠ ⟨1, hg1⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hψ₂_b : ∀ i, ψ₂ (PresentedGroup.of (.b i)) = 1 := by
        intro i
        change ψ₁ (sl (PresentedGroup.of (.b i))) = 1
        simp only [sl, surfHandleSlide01, mkSurfaceAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          PresentedGroup.toGroup.of]
        by_cases h0 : i = ⟨0, hg⟩
        · subst h0
          simp only [↓reduceIte, map_mul, map_inv, hψ₁_b, hψ₁_a0, hψ₁_a1,
            mul_one, inv_one, inv_mul_cancel]
        · by_cases h1 : i = ⟨1, hg1⟩
          · subst h1; simp only [h0, ↓reduceIte, hψ₁_b]
          · simp only [h0, h1, ↓reduceIte, hψ₁_b]
      have hψ₂_a0 : ψ₂ (PresentedGroup.of (.a ⟨0, hg⟩)) = Multiplicative.ofAdd (1 : ZMod 2) := by
        change ψ₁ (sl (PresentedGroup.of (.a ⟨0, hg⟩))) = _
        simp only [sl, surfHandleSlide01, mkSurfaceAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          PresentedGroup.toGroup.of, ↓reduceIte, hψ₁_a0]
      have hψ₂_a : ∀ i : Fin g, ψ₂ (PresentedGroup.of (.a i)) =
          if i = ⟨1, hg1⟩ then 1 else ψ₁ (PresentedGroup.of (.a i)) := by
        intro i
        change ψ₁ (sl (PresentedGroup.of (.a i))) = _
        simp only [sl, surfHandleSlide01, mkSurfaceAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          PresentedGroup.toGroup.of]
        by_cases h0 : i = ⟨0, hg⟩
        · subst h0; simp only [↓reduceIte, h01]
        · by_cases h1 : i = ⟨1, hg1⟩
          · subst h1
            simp only [h0, ↓reduceIte, map_mul, map_inv, hψ₁_b, hψ₁_a0, hψ₁_a1,
              inv_one, mul_one, inv_mul_cancel]
          · simp only [h0, h1, ↓reduceIte]
      have hψ₂_card :
          (Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ₂ (PresentedGroup.of (.a i)) ≠ 1).card = N := by
        let S₁ := Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ₁ (PresentedGroup.of (.a i)) ≠ 1
        let S₂ := Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ₂ (PresentedGroup.of (.a i)) ≠ 1
        have h1mem : (⟨1, hg1⟩ : Fin g) ∈ S₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
          rw [hψ₁_a1]; exact zmod2_gen_ne_one
        have hS₂_eq : S₂ = S₁.erase ⟨1, hg1⟩ := by
          ext i
          simp only [S₂, S₁, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
            hψ₂_a i]
          by_cases h1 : i = ⟨1, hg1⟩
          · subst h1; simp
          · simp [h1]
        rw [show (Finset.univ.filter fun i : Fin g => i.1 ≠ 0 ∧ ψ₂ (PresentedGroup.of (.a i)) ≠ 1) = S₂ from rfl,
          hS₂_eq, Finset.card_erase_of_mem h1mem]
        have hS₁card : S₁.card = N + 1 := hσ_card.trans hcard
        omega
      obtain ⟨δ', hδ'⟩ := ih ψ₂ hψ₂_b hψ₂_a0 hψ₂_card
      exact ⟨(δ'.trans sl).trans σ, hδ'⟩
  obtain ⟨δ, hδ⟩ := hclearA _ χ₂ hχ₂_b hχ₂_a0 rfl
  exact ⟨δ.trans α₂, hδ⟩

/-! ### 3. Twisted `ℤ/2ℤ` Group Extension & Modular Construction of `(stdSurfaceZMod2 (m + 1) _).ker ≃* OrientableSurfaceGroup (2 * m + 1)` -/

@[ext]
private structure TwistedZ2Ext (G : Type*) [Group G] (τ : G →* G) (c : G) where
  fst : G
  snd : Bool

private def tzMul {G : Type*} [Group G] {τ : G →* G} {c : G}
    (p q : TwistedZ2Ext G τ c) : TwistedZ2Ext G τ c :=
  if p.snd then
    if q.snd then ⟨p.fst * τ q.fst * c, false⟩
    else ⟨p.fst * τ q.fst, true⟩
  else ⟨p.fst * q.fst, q.snd⟩

private def tzInv {G : Type*} [Group G] {τ : G →* G} {c : G}
    (p : TwistedZ2Ext G τ c) : TwistedZ2Ext G τ c :=
  if p.snd then ⟨c⁻¹ * τ p.fst⁻¹, true⟩
  else ⟨p.fst⁻¹, false⟩

@[instance_reducible]
private def twistedZ2ExtGroup {G : Type*} [Group G] (τ : G →* G) (c : G)
    (hτc : τ c = c) (hττ : ∀ x : G, τ (τ x) = c * x * c⁻¹) :
    Group (TwistedZ2Ext G τ c) where
  mul := tzMul
  one := ⟨1, false⟩
  inv := tzInv
  mul_assoc := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, d⟩
    change tzMul (tzMul ⟨x, a⟩ ⟨y, b⟩) ⟨z, d⟩ = tzMul ⟨x, a⟩ (tzMul ⟨y, b⟩ ⟨z, d⟩)
    cases a <;> cases b <;> cases d <;>
    · apply TwistedZ2Ext.ext
      · simp only [tzMul, Bool.false_eq_true, ↓reduceIte, map_mul, hττ, hτc]
        group
      · rfl
  one_mul := by
    rintro ⟨x, a⟩
    change tzMul ⟨1, false⟩ ⟨x, a⟩ = ⟨x, a⟩
    cases a <;> apply TwistedZ2Ext.ext <;> simp [tzMul]
  mul_one := by
    rintro ⟨x, a⟩
    change tzMul ⟨x, a⟩ ⟨1, false⟩ = ⟨x, a⟩
    cases a <;> apply TwistedZ2Ext.ext <;> simp [tzMul]
  inv_mul_cancel := by
    rintro ⟨x, a⟩
    change tzMul (tzInv ⟨x, a⟩) ⟨x, a⟩ = ⟨1, false⟩
    cases a
    · apply TwistedZ2Ext.ext <;> simp [tzMul, tzInv]
    · apply TwistedZ2Ext.ext
      · simp only [tzMul, tzInv, ↓reduceIte, map_inv]
        group
      · rfl

section CoverDefs

variable (m : ℕ)

private abbrev sA0 : OrientableSurfaceGroup (2 * m + 1) :=
  PresentedGroup.of (.a ⟨0, by omega⟩)
private abbrev sB0 : OrientableSurfaceGroup (2 * m + 1) :=
  PresentedGroup.of (.b ⟨0, by omega⟩)
private abbrev sAk (k : Fin m) : OrientableSurfaceGroup (2 * m + 1) :=
  PresentedGroup.of (.a ⟨k.1 + 1, by omega⟩)
private abbrev sBk (k : Fin m) : OrientableSurfaceGroup (2 * m + 1) :=
  PresentedGroup.of (.b ⟨k.1 + 1, by omega⟩)
private abbrev sAk' (k : Fin m) : OrientableSurfaceGroup (2 * m + 1) :=
  PresentedGroup.of (.a ⟨k.1 + 1 + m, by omega⟩)
private abbrev sBk' (k : Fin m) : OrientableSurfaceGroup (2 * m + 1) :=
  PresentedGroup.of (.b ⟨k.1 + 1 + m, by omega⟩)
private def sP2 : OrientableSurfaceGroup (2 * m + 1) :=
  (List.ofFn fun k : Fin m => surfComm (sAk m k) (sBk m k)).prod
private def sP2' : OrientableSurfaceGroup (2 * m + 1) :=
  (List.ofFn fun k : Fin m => surfComm (sAk' m k) (sBk' m k)).prod

private lemma sRel2 : surfComm (sA0 m) (sB0 m) * sP2 m * sP2' m = 1 := by
  have h := surface_rel_eq_one (2 * m + 1)
  rw [list_ofFn_two_mul_add_one m] at h
  exact h

private abbrev bA0 : OrientableSurfaceGroup (m + 1) :=
  PresentedGroup.of (.a ⟨0, Nat.succ_pos m⟩)
private abbrev bB0 : OrientableSurfaceGroup (m + 1) :=
  PresentedGroup.of (.b ⟨0, Nat.succ_pos m⟩)
private abbrev bAk (k : Fin m) : OrientableSurfaceGroup (m + 1) :=
  PresentedGroup.of (.a k.succ)
private abbrev bBk (k : Fin m) : OrientableSurfaceGroup (m + 1) :=
  PresentedGroup.of (.b k.succ)
private def bP1 : OrientableSurfaceGroup (m + 1) :=
  (List.ofFn fun k : Fin m => surfComm (bAk m k) (bBk m k)).prod

private lemma bRel1 : surfComm (bA0 m) (bB0 m) * bP1 m = 1 := by
  have h := surface_rel_eq_one (m + 1)
  rw [List.ofFn_succ, List.prod_cons] at h
  exact h

private lemma bConj0 : bA0 m * bB0 m * (bA0 m)⁻¹ = (bP1 m)⁻¹ * bB0 m := by
  have h1 : bA0 m * bB0 m * (bA0 m)⁻¹ * (bB0 m)⁻¹ * bP1 m = 1 := bRel1 m
  calc bA0 m * bB0 m * (bA0 m)⁻¹
      = (bA0 m * bB0 m * (bA0 m)⁻¹ * (bB0 m)⁻¹ * bP1 m) * (bP1 m)⁻¹ * bB0 m := by group
    _ = 1 * (bP1 m)⁻¹ * bB0 m := by rw [h1]
    _ = (bP1 m)⁻¹ * bB0 m := by group

private def surfCoverTauGen :
    OrientableSurfaceGen (2 * m + 1) → OrientableSurfaceGroup (2 * m + 1)
  | .a j =>
    if h0 : j.1 = 0 then sA0 m
    else if h : j.1 < m + 1 then sAk' m ⟨j.1 - 1, by omega⟩
    else sA0 m * sAk m ⟨j.1 - (m + 1), by have := j.isLt; omega⟩ * (sA0 m)⁻¹
  | .b j =>
    if h0 : j.1 = 0 then (sP2 m)⁻¹ * sB0 m
    else if h : j.1 < m + 1 then sBk' m ⟨j.1 - 1, by omega⟩
    else sA0 m * sBk m ⟨j.1 - (m + 1), by have := j.isLt; omega⟩ * (sA0 m)⁻¹

private lemma surfCoverTau_rel :
    ∀ w ∈ ({orientableSurfaceRelator (2 * m + 1)} :
      Set (FreeGroup (OrientableSurfaceGen (2 * m + 1)))),
      FreeGroup.lift (surfCoverTauGen m) w = 1 := by
  intro w hw
  rcases Set.mem_singleton_iff.mp hw with rfl
  rw [freeGroup_lift_orientableSurfaceRelator, list_ofFn_two_mul_add_one m]
  have hmid1 : (List.ofFn fun k : Fin m =>
      surfComm (surfCoverTauGen m (.a ⟨k.1 + 1, by omega⟩))
        (surfCoverTauGen m (.b ⟨k.1 + 1, by omega⟩))).prod = sP2' m := by
    unfold sP2'
    congr 1; apply congrArg List.ofFn; funext k
    have h1 : k.1 + 1 ≠ 0 := by omega
    have h2 : k.1 + 1 < m + 1 := by omega
    simp only [surfCoverTauGen, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
  have hmid2 : (List.ofFn fun k : Fin m =>
      surfComm (surfCoverTauGen m (.a ⟨k.1 + 1 + m, by omega⟩))
        (surfCoverTauGen m (.b ⟨k.1 + 1 + m, by omega⟩))).prod =
      sA0 m * sP2 m * (sA0 m)⁻¹ := by
    let conjA : OrientableSurfaceGroup (2 * m + 1) →* OrientableSurfaceGroup (2 * m + 1) :=
      { toFun := fun x => sA0 m * x * (sA0 m)⁻¹
        map_one' := by group
        map_mul' := fun x y => by group }
    have hconj : sA0 m * sP2 m * (sA0 m)⁻¹ =
        (List.ofFn fun k : Fin m => sA0 m * surfComm (sAk m k) (sBk m k) * (sA0 m)⁻¹).prod := by
      change conjA (sP2 m) = _
      unfold sP2
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [hconj]
    congr 1; apply congrArg List.ofFn; funext k
    have h1 : k.1 + 1 + m ≠ 0 := by omega
    have h2 : ¬ (k.1 + 1 + m < m + 1) := by omega
    have hk_eq : (⟨k.1 + 1 + m - (m + 1), by have := k.isLt; omega⟩ : Fin m) = k :=
      Fin.ext (by dsimp; omega)
    simp only [surfCoverTauGen, h1, h2, ↓reduceDIte, hk_eq, surfComm]
    group
  rw [hmid1, hmid2]
  have hhead : surfComm (surfCoverTauGen m (.a ⟨0, by omega⟩))
      (surfCoverTauGen m (.b ⟨0, by omega⟩)) =
      surfComm (sA0 m) ((sP2 m)⁻¹ * sB0 m) := by
    simp only [surfCoverTauGen, ↓reduceDIte]
  rw [hhead]
  have hrel_rearr : sB0 m * (sA0 m)⁻¹ * (sB0 m)⁻¹ * sP2 m * sP2' m = (sA0 m)⁻¹ := by
    have h1 : sA0 m * sB0 m * (sA0 m)⁻¹ * (sB0 m)⁻¹ * sP2 m * sP2' m = 1 := sRel2 m
    calc sB0 m * (sA0 m)⁻¹ * (sB0 m)⁻¹ * sP2 m * sP2' m
        = (sA0 m)⁻¹ * (sA0 m * sB0 m * (sA0 m)⁻¹ * (sB0 m)⁻¹ * sP2 m * sP2' m) := by group
      _ = (sA0 m)⁻¹ * 1 := by rw [h1]
      _ = (sA0 m)⁻¹ := mul_one _
  calc surfComm (sA0 m) ((sP2 m)⁻¹ * sB0 m) * sP2' m * (sA0 m * sP2 m * (sA0 m)⁻¹)
      = sA0 m * (sP2 m)⁻¹ * (sB0 m * (sA0 m)⁻¹ * (sB0 m)⁻¹ * sP2 m * sP2' m) *
          sA0 m * sP2 m * (sA0 m)⁻¹ := by simp only [surfComm]; group
    _ = sA0 m * (sP2 m)⁻¹ * (sA0 m)⁻¹ * sA0 m * sP2 m * (sA0 m)⁻¹ := by rw [hrel_rearr]
    _ = 1 := by group

private def surfCoverTau :
    OrientableSurfaceGroup (2 * m + 1) →* OrientableSurfaceGroup (2 * m + 1) :=
  PresentedGroup.toGroup (surfCoverTau_rel m)

private lemma surfCoverTau_A0 : surfCoverTau m (sA0 m) = sA0 m := by
  simp [surfCoverTau, surfCoverTauGen]

private lemma surfCoverTau_B0 : surfCoverTau m (sB0 m) = (sP2 m)⁻¹ * sB0 m := by
  simp [surfCoverTau, surfCoverTauGen]

private lemma surfCoverTau_Ak (k : Fin m) : surfCoverTau m (sAk m k) = sAk' m k := by
  have h1 : k.1 + 1 ≠ 0 := by omega
  have h2 : k.1 + 1 < m + 1 := by omega
  simp only [surfCoverTau, sAk, PresentedGroup.toGroup.of, surfCoverTauGen, h1, h2,
    ↓reduceDIte, Nat.add_sub_cancel]

private lemma surfCoverTau_Bk (k : Fin m) : surfCoverTau m (sBk m k) = sBk' m k := by
  have h1 : k.1 + 1 ≠ 0 := by omega
  have h2 : k.1 + 1 < m + 1 := by omega
  simp only [surfCoverTau, sBk, PresentedGroup.toGroup.of, surfCoverTauGen, h1, h2,
    ↓reduceDIte, Nat.add_sub_cancel]

private lemma surfCoverTau_Ak' (k : Fin m) :
    surfCoverTau m (sAk' m k) = sA0 m * sAk m k * (sA0 m)⁻¹ := by
  have h1 : k.1 + 1 + m ≠ 0 := by omega
  have h2 : ¬ (k.1 + 1 + m < m + 1) := by omega
  have hk_eq : (⟨k.1 + 1 + m - (m + 1), by have := k.isLt; omega⟩ : Fin m) = k :=
    Fin.ext (by dsimp; omega)
  simp only [surfCoverTau, sAk', PresentedGroup.toGroup.of, surfCoverTauGen, h1, h2,
    ↓reduceDIte, hk_eq]

private lemma surfCoverTau_Bk' (k : Fin m) :
    surfCoverTau m (sBk' m k) = sA0 m * sBk m k * (sA0 m)⁻¹ := by
  have h1 : k.1 + 1 + m ≠ 0 := by omega
  have h2 : ¬ (k.1 + 1 + m < m + 1) := by omega
  have hk_eq : (⟨k.1 + 1 + m - (m + 1), by have := k.isLt; omega⟩ : Fin m) = k :=
    Fin.ext (by dsimp; omega)
  simp only [surfCoverTau, sBk', PresentedGroup.toGroup.of, surfCoverTauGen, h1, h2,
    ↓reduceDIte, hk_eq]

private lemma surfCoverTau_P2 : surfCoverTau m (sP2 m) = sP2' m := by
  unfold sP2 sP2'
  rw [map_list_prod, List.map_ofFn]
  congr 1; apply congrArg List.ofFn; funext k
  simp [surfComm, surfCoverTau_Ak m k, surfCoverTau_Bk m k]

private lemma surfCoverTau_sq (x : OrientableSurfaceGroup (2 * m + 1)) :
    surfCoverTau m (surfCoverTau m x) = sA0 m * x * (sA0 m)⁻¹ := by
  let conjA : OrientableSurfaceGroup (2 * m + 1) →* OrientableSurfaceGroup (2 * m + 1) :=
    { toFun := fun y => sA0 m * y * (sA0 m)⁻¹
      map_one' := by group
      map_mul' := fun y z => by group }
  have hc : (surfCoverTau m).comp (surfCoverTau m) = conjA := by
    apply PresentedGroup.ext; intro s
    cases s with
    | a j =>
      by_cases h0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj]
        change surfCoverTau m (surfCoverTau m (sA0 m)) = sA0 m * sA0 m * (sA0 m)⁻¹
        rw [surfCoverTau_A0, surfCoverTau_A0]; group
      · by_cases h1 : j.1 < m + 1
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverTau m (surfCoverTau m (sAk m k)) = sA0 m * sAk m k * (sA0 m)⁻¹
          rw [surfCoverTau_Ak, surfCoverTau_Ak']
        · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
          have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverTau m (surfCoverTau m (sAk' m k)) = sA0 m * sAk' m k * (sA0 m)⁻¹
          rw [surfCoverTau_Ak', map_mul, map_mul, map_inv, surfCoverTau_A0, surfCoverTau_Ak]
    | b j =>
      by_cases h0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj]
        change surfCoverTau m (surfCoverTau m (sB0 m)) = sA0 m * sB0 m * (sA0 m)⁻¹
        rw [surfCoverTau_B0, map_mul, map_inv, surfCoverTau_P2, surfCoverTau_B0]
        have h1 : sA0 m * sB0 m * (sA0 m)⁻¹ * (sB0 m)⁻¹ * sP2 m * sP2' m = 1 := sRel2 m
        calc (sP2' m)⁻¹ * ((sP2 m)⁻¹ * sB0 m)
            = (sA0 m * sB0 m * (sA0 m)⁻¹ * (sB0 m)⁻¹ * sP2 m * sP2' m)⁻¹ *
                (sA0 m * sB0 m * (sA0 m)⁻¹) := by group
          _ = 1⁻¹ * (sA0 m * sB0 m * (sA0 m)⁻¹) := by rw [h1]
          _ = sA0 m * sB0 m * (sA0 m)⁻¹ := by group
      · by_cases h1 : j.1 < m + 1
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverTau m (surfCoverTau m (sBk m k)) = sA0 m * sBk m k * (sA0 m)⁻¹
          rw [surfCoverTau_Bk, surfCoverTau_Bk']
        · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
          have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverTau m (surfCoverTau m (sBk' m k)) = sA0 m * sBk' m k * (sA0 m)⁻¹
          rw [surfCoverTau_Bk', map_mul, map_mul, map_inv, surfCoverTau_A0, surfCoverTau_Bk]
  exact congrArg (fun f : OrientableSurfaceGroup (2 * m + 1) →* _ => f x) hc

private def surfCoverFGen :
    OrientableSurfaceGen (2 * m + 1) → OrientableSurfaceGroup (m + 1)
  | .a j =>
    if h0 : j.1 = 0 then bA0 m * bA0 m
    else if h : j.1 < m + 1 then bAk m ⟨j.1 - 1, by omega⟩
    else bA0 m * bAk m ⟨j.1 - (m + 1), by have := j.isLt; omega⟩ * (bA0 m)⁻¹
  | .b j =>
    if h0 : j.1 = 0 then bB0 m
    else if h : j.1 < m + 1 then bBk m ⟨j.1 - 1, by omega⟩
    else bA0 m * bBk m ⟨j.1 - (m + 1), by have := j.isLt; omega⟩ * (bA0 m)⁻¹

private lemma surfCoverF_rel :
    ∀ w ∈ ({orientableSurfaceRelator (2 * m + 1)} :
      Set (FreeGroup (OrientableSurfaceGen (2 * m + 1)))),
      FreeGroup.lift (surfCoverFGen m) w = 1 := by
  intro w hw
  rcases Set.mem_singleton_iff.mp hw with rfl
  rw [freeGroup_lift_orientableSurfaceRelator, list_ofFn_two_mul_add_one m]
  have hmid1 : (List.ofFn fun k : Fin m =>
      surfComm (surfCoverFGen m (.a ⟨k.1 + 1, by omega⟩))
        (surfCoverFGen m (.b ⟨k.1 + 1, by omega⟩))).prod = bP1 m := by
    unfold bP1
    congr 1; apply congrArg List.ofFn; funext k
    have h1 : k.1 + 1 ≠ 0 := by omega
    have h2 : k.1 + 1 < m + 1 := by omega
    simp only [surfCoverFGen, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
  have hmid2 : (List.ofFn fun k : Fin m =>
      surfComm (surfCoverFGen m (.a ⟨k.1 + 1 + m, by omega⟩))
        (surfCoverFGen m (.b ⟨k.1 + 1 + m, by omega⟩))).prod =
      bA0 m * bP1 m * (bA0 m)⁻¹ := by
    let conjA0 : OrientableSurfaceGroup (m + 1) →* OrientableSurfaceGroup (m + 1) :=
      { toFun := fun x => bA0 m * x * (bA0 m)⁻¹
        map_one' := by group
        map_mul' := fun x y => by group }
    have hconj : bA0 m * bP1 m * (bA0 m)⁻¹ =
        (List.ofFn fun k : Fin m => bA0 m * surfComm (bAk m k) (bBk m k) * (bA0 m)⁻¹).prod := by
      change conjA0 (bP1 m) = _
      unfold bP1
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [hconj]
    congr 1; apply congrArg List.ofFn; funext k
    have h1 : k.1 + 1 + m ≠ 0 := by omega
    have h2 : ¬ (k.1 + 1 + m < m + 1) := by omega
    have hk_eq : (⟨k.1 + 1 + m - (m + 1), by have := k.isLt; omega⟩ : Fin m) = k :=
      Fin.ext (by dsimp; omega)
    simp only [surfCoverFGen, h1, h2, ↓reduceDIte, hk_eq, surfComm]
    group
  rw [hmid1, hmid2]
  have hhead : surfComm (surfCoverFGen m (.a ⟨0, by omega⟩))
      (surfCoverFGen m (.b ⟨0, by omega⟩)) =
      surfComm (bA0 m * bA0 m) (bB0 m) := by
    simp only [surfCoverFGen, ↓reduceDIte]
  rw [hhead]
  have hb0invP : (bB0 m)⁻¹ * bP1 m = bA0 m * (bB0 m)⁻¹ * (bA0 m)⁻¹ := by
    have h1 := congrArg Inv.inv (bConj0 m)
    calc (bB0 m)⁻¹ * bP1 m = ((bP1 m)⁻¹ * bB0 m)⁻¹ := by group
      _ = (bA0 m * bB0 m * (bA0 m)⁻¹)⁻¹ := by rw [← h1]
      _ = bA0 m * (bB0 m)⁻¹ * (bA0 m)⁻¹ := by group
  calc surfComm (bA0 m * bA0 m) (bB0 m) * bP1 m * (bA0 m * bP1 m * (bA0 m)⁻¹)
      = bA0 m * (bA0 m * bB0 m * (bA0 m)⁻¹) * (bA0 m)⁻¹ * ((bB0 m)⁻¹ * bP1 m) *
          (bA0 m * bP1 m * (bA0 m)⁻¹) := by simp only [surfComm]; group
    _ = bA0 m * ((bP1 m)⁻¹ * bB0 m) * (bA0 m)⁻¹ * (bA0 m * (bB0 m)⁻¹ * (bA0 m)⁻¹) *
          (bA0 m * bP1 m * (bA0 m)⁻¹) := by rw [bConj0 m, hb0invP]
    _ = 1 := by group

private def surfCoverF :
    OrientableSurfaceGroup (2 * m + 1) →* OrientableSurfaceGroup (m + 1) :=
  PresentedGroup.toGroup (surfCoverF_rel m)

private lemma surfCoverF_A0 : surfCoverF m (sA0 m) = bA0 m * bA0 m := by
  simp [surfCoverF, surfCoverFGen]

private lemma surfCoverF_B0 : surfCoverF m (sB0 m) = bB0 m := by
  simp [surfCoverF, surfCoverFGen]

private lemma surfCoverF_Ak (k : Fin m) : surfCoverF m (sAk m k) = bAk m k := by
  have h1 : k.1 + 1 ≠ 0 := by omega
  have h2 : k.1 + 1 < m + 1 := by omega
  simp only [surfCoverF, sAk, PresentedGroup.toGroup.of, surfCoverFGen, h1, h2,
    ↓reduceDIte, Nat.add_sub_cancel]

private lemma surfCoverF_Bk (k : Fin m) : surfCoverF m (sBk m k) = bBk m k := by
  have h1 : k.1 + 1 ≠ 0 := by omega
  have h2 : k.1 + 1 < m + 1 := by omega
  simp only [surfCoverF, sBk, PresentedGroup.toGroup.of, surfCoverFGen, h1, h2,
    ↓reduceDIte, Nat.add_sub_cancel]

private lemma surfCoverF_Ak' (k : Fin m) :
    surfCoverF m (sAk' m k) = bA0 m * bAk m k * (bA0 m)⁻¹ := by
  have h1 : k.1 + 1 + m ≠ 0 := by omega
  have h2 : ¬ (k.1 + 1 + m < m + 1) := by omega
  have hk_eq : (⟨k.1 + 1 + m - (m + 1), by have := k.isLt; omega⟩ : Fin m) = k :=
    Fin.ext (by dsimp; omega)
  simp only [surfCoverF, sAk', PresentedGroup.toGroup.of, surfCoverFGen, h1, h2,
    ↓reduceDIte, hk_eq]

private lemma surfCoverF_Bk' (k : Fin m) :
    surfCoverF m (sBk' m k) = bA0 m * bBk m k * (bA0 m)⁻¹ := by
  have h1 : k.1 + 1 + m ≠ 0 := by omega
  have h2 : ¬ (k.1 + 1 + m < m + 1) := by omega
  have hk_eq : (⟨k.1 + 1 + m - (m + 1), by have := k.isLt; omega⟩ : Fin m) = k :=
    Fin.ext (by dsimp; omega)
  simp only [surfCoverF, sBk', PresentedGroup.toGroup.of, surfCoverFGen, h1, h2,
    ↓reduceDIte, hk_eq]

private lemma surfCoverF_P2 : surfCoverF m (sP2 m) = bP1 m := by
  unfold sP2 bP1
  rw [map_list_prod, List.map_ofFn]
  congr 1; apply congrArg List.ofFn; funext k
  simp [surfComm, surfCoverF_Ak m k, surfCoverF_Bk m k]

private lemma surfCoverF_tau (x : OrientableSurfaceGroup (2 * m + 1)) :
    surfCoverF m (surfCoverTau m x) = bA0 m * surfCoverF m x * (bA0 m)⁻¹ := by
  let conjA0 : OrientableSurfaceGroup (m + 1) →* OrientableSurfaceGroup (m + 1) :=
    { toFun := fun y => bA0 m * y * (bA0 m)⁻¹
      map_one' := by group
      map_mul' := fun y z => by group }
  have hc : (surfCoverF m).comp (surfCoverTau m) = conjA0.comp (surfCoverF m) := by
    apply PresentedGroup.ext; intro s
    cases s with
    | a j =>
      by_cases h0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj]
        change surfCoverF m (surfCoverTau m (sA0 m)) = bA0 m * surfCoverF m (sA0 m) * (bA0 m)⁻¹
        rw [surfCoverTau_A0, surfCoverF_A0]; group
      · by_cases h1 : j.1 < m + 1
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverF m (surfCoverTau m (sAk m k)) = bA0 m * surfCoverF m (sAk m k) * (bA0 m)⁻¹
          rw [surfCoverTau_Ak, surfCoverF_Ak', surfCoverF_Ak]
        · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
          have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverF m (surfCoverTau m (sAk' m k)) = bA0 m * surfCoverF m (sAk' m k) * (bA0 m)⁻¹
          rw [surfCoverTau_Ak', map_mul, map_mul, map_inv, surfCoverF_A0, surfCoverF_Ak,
            surfCoverF_Ak']; group
    | b j =>
      by_cases h0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj]
        change surfCoverF m (surfCoverTau m (sB0 m)) = bA0 m * surfCoverF m (sB0 m) * (bA0 m)⁻¹
        rw [surfCoverTau_B0, map_mul, map_inv, surfCoverF_P2, surfCoverF_B0, bConj0]
      · by_cases h1 : j.1 < m + 1
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverF m (surfCoverTau m (sBk m k)) = bA0 m * surfCoverF m (sBk m k) * (bA0 m)⁻¹
          rw [surfCoverTau_Bk, surfCoverF_Bk', surfCoverF_Bk]
        · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
          have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change surfCoverF m (surfCoverTau m (sBk' m k)) = bA0 m * surfCoverF m (sBk' m k) * (bA0 m)⁻¹
          rw [surfCoverTau_Bk', map_mul, map_mul, map_inv, surfCoverF_A0, surfCoverF_Bk,
            surfCoverF_Bk']; group
  exact congrArg (fun f : OrientableSurfaceGroup (2 * m + 1) →* _ => f x) hc

private lemma stdSurfaceZMod2_surfCoverF (x : OrientableSurfaceGroup (2 * m + 1)) :
    stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (surfCoverF m x) = 1 := by
  have hc : (stdSurfaceZMod2 (m + 1) (Nat.succ_pos m)).comp (surfCoverF m) = 1 := by
    apply PresentedGroup.ext; intro s
    cases s with
    | a j =>
      by_cases h0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj]
        change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (surfCoverF m (sA0 m)) = 1
        rw [surfCoverF_A0, map_mul]
        exact zmod2_mul_self _
      · by_cases h1 : j.1 < m + 1
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (surfCoverF m (sAk m k)) = 1
          rw [surfCoverF_Ak]; simp [stdSurfaceZMod2, bAk]
        · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
          have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (surfCoverF m (sAk' m k)) = 1
          rw [surfCoverF_Ak', map_mul, map_mul, map_inv]; simp [stdSurfaceZMod2, bAk]
    | b j =>
      by_cases h0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj]
        change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (surfCoverF m (sB0 m)) = 1
        rw [surfCoverF_B0]; simp [stdSurfaceZMod2, bB0]
      · by_cases h1 : j.1 < m + 1
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (surfCoverF m (sBk m k)) = 1
          rw [surfCoverF_Bk]; simp [stdSurfaceZMod2, bBk]
        · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
          have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]
          change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (surfCoverF m (sBk' m k)) = 1
          rw [surfCoverF_Bk', map_mul, map_mul, map_inv]; simp [stdSurfaceZMod2, bBk]
  exact congrArg (fun f : OrientableSurfaceGroup (2 * m + 1) →* _ => f x) hc

end CoverDefs

/-- Explicit isomorphism between the kernel of `stdSurfaceZMod2 (m + 1) _` and
`OrientableSurfaceGroup (2 * m + 1)`. -/
theorem stdSurfaceZMod2_ker_iso (m : ℕ) :
    Nonempty ((stdSurfaceZMod2 (m + 1) (Nat.succ_pos m)).ker ≃*
      OrientableSurfaceGroup (2 * m + 1)) := by
  let _ : Group (TwistedZ2Ext (OrientableSurfaceGroup (2 * m + 1)) (surfCoverTau m) (sA0 m)) :=
    twistedZ2ExtGroup (surfCoverTau m) (sA0 m) (surfCoverTau_A0 m) (surfCoverTau_sq m)
  let ιE : OrientableSurfaceGroup (2 * m + 1) →*
      TwistedZ2Ext (OrientableSurfaceGroup (2 * m + 1)) (surfCoverTau m) (sA0 m) :=
    { toFun := fun x => ⟨x, false⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ΦGen : OrientableSurfaceGen (m + 1) →
      TwistedZ2Ext (OrientableSurfaceGroup (2 * m + 1)) (surfCoverTau m) (sA0 m) := fun
    | .a j => Fin.cases ⟨1, true⟩ (fun k => ⟨sAk m k, false⟩) j
    | .b j => Fin.cases ⟨sB0 m, false⟩ (fun k => ⟨sBk m k, false⟩) j
  have hΦ_rel : ∀ w ∈ ({orientableSurfaceRelator (m + 1)} :
      Set (FreeGroup (OrientableSurfaceGen (m + 1)))),
      FreeGroup.lift ΦGen w = 1 := by
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    rw [freeGroup_lift_orientableSurfaceRelator, List.ofFn_succ, List.prod_cons]
    have hhead : surfComm (ΦGen (.a 0)) (ΦGen (.b 0)) = ⟨(sP2 m)⁻¹, false⟩ := by
      simp only [ΦGen, Fin.cases_zero, surfComm]
      apply TwistedZ2Ext.ext
      · change (1 * surfCoverTau m (sB0 m) * surfCoverTau m ((sA0 m)⁻¹ * surfCoverTau m 1⁻¹) *
            sA0 m) * (sB0 m)⁻¹ = (sP2 m)⁻¹
        rw [inv_one, map_one, mul_one, map_inv, surfCoverTau_A0, surfCoverTau_B0]
        group
      · rfl
    have htail : (List.ofFn fun k : Fin m =>
        surfComm (ΦGen (.a k.succ)) (ΦGen (.b k.succ))).prod = ⟨sP2 m, false⟩ := by
      change (List.ofFn fun k : Fin m => ιE (surfComm (sAk m k) (sBk m k))).prod = ιE (sP2 m)
      unfold sP2
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [hhead, htail]
    apply TwistedZ2Ext.ext
    · change (sP2 m)⁻¹ * sP2 m = 1; exact inv_mul_cancel _
    · rfl
  let Φ : OrientableSurfaceGroup (m + 1) →*
      TwistedZ2Ext (OrientableSurfaceGroup (2 * m + 1)) (surfCoverTau m) (sA0 m) :=
    PresentedGroup.toGroup hΦ_rel
  let F_ext : TwistedZ2Ext (OrientableSurfaceGroup (2 * m + 1)) (surfCoverTau m) (sA0 m) →*
      OrientableSurfaceGroup (m + 1) :=
    { toFun := fun p => if p.snd then surfCoverF m p.fst * bA0 m else surfCoverF m p.fst
      map_one' := by
        change surfCoverF m 1 = 1
        exact map_one _
      map_mul' := by
        rintro ⟨x, a⟩ ⟨y, b⟩
        cases a <;> cases b
        · change surfCoverF m (x * y) = surfCoverF m x * surfCoverF m y
          exact map_mul (surfCoverF m) x y
        · change surfCoverF m (x * y) * bA0 m = surfCoverF m x * (surfCoverF m y * bA0 m)
          rw [map_mul, mul_assoc]
        · change surfCoverF m (x * surfCoverTau m y) * bA0 m =
            surfCoverF m x * bA0 m * surfCoverF m y
          rw [map_mul, surfCoverF_tau]; group
        · change surfCoverF m (x * surfCoverTau m y * sA0 m) =
            (surfCoverF m x * bA0 m) * (surfCoverF m y * bA0 m)
          rw [map_mul, map_mul, surfCoverF_tau, surfCoverF_A0]; group }
  have hF_ext_Φ : ∀ g : OrientableSurfaceGroup (m + 1), F_ext (Φ g) = g := by
    have hc : F_ext.comp Φ = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro s
      cases s with
      | a j =>
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [F_ext, Φ, ΦGen, bA0]
        · simp [F_ext, Φ, ΦGen, surfCoverF_Ak, bAk]
      | b j =>
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [F_ext, Φ, ΦGen, surfCoverF_B0, bB0]
        · simp [F_ext, Φ, ΦGen, surfCoverF_Bk, bBk]
    intro g; exact congrArg (fun f : OrientableSurfaceGroup (m + 1) →* _ => f g) hc
  have hΦ_a0 : Φ (bA0 m) = ⟨1, true⟩ := by
    simp [Φ, ΦGen, bA0]
  have hΦ_F : ∀ x : OrientableSurfaceGroup (2 * m + 1), Φ (surfCoverF m x) = ⟨x, false⟩ := by
    have hc : Φ.comp (surfCoverF m) = ιE := by
      apply PresentedGroup.ext; intro s
      cases s with
      | a j =>
        by_cases h0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj]
          change Φ (surfCoverF m (sA0 m)) = ⟨sA0 m, false⟩
          rw [surfCoverF_A0, map_mul, hΦ_a0]
          apply TwistedZ2Ext.ext
          · change 1 * surfCoverTau m 1 * sA0 m = sA0 m; simp
          · rfl
        · by_cases h1 : j.1 < m + 1
          · let k : Fin m := ⟨j.1 - 1, by omega⟩
            have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hj]
            change Φ (surfCoverF m (sAk m k)) = ⟨sAk m k, false⟩
            rw [surfCoverF_Ak]; simp [Φ, ΦGen, bAk]
          · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
            have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hj]
            change Φ (surfCoverF m (sAk' m k)) = ⟨sAk' m k, false⟩
            rw [surfCoverF_Ak', map_mul, map_mul, map_inv, hΦ_a0]
            have hΦak : Φ (bAk m k) = ⟨sAk m k, false⟩ := by simp [Φ, ΦGen, bAk]
            rw [hΦak]
            apply TwistedZ2Ext.ext
            · change 1 * surfCoverTau m (sAk m k) *
                  surfCoverTau m ((sA0 m)⁻¹ * surfCoverTau m 1⁻¹) * sA0 m = sAk' m k
              rw [inv_one, map_one, mul_one, map_inv, surfCoverTau_A0, surfCoverTau_Ak]; group
            · rfl
      | b j =>
        by_cases h0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj]
          change Φ (surfCoverF m (sB0 m)) = ⟨sB0 m, false⟩
          rw [surfCoverF_B0]; simp [Φ, ΦGen, bB0]
        · by_cases h1 : j.1 < m + 1
          · let k : Fin m := ⟨j.1 - 1, by omega⟩
            have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hj]
            change Φ (surfCoverF m (sBk m k)) = ⟨sBk m k, false⟩
            rw [surfCoverF_Bk]; simp [Φ, ΦGen, bBk]
          · let k : Fin m := ⟨j.1 - (m + 1), by have := j.isLt; omega⟩
            have hj : j = ⟨k.1 + 1 + m, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hj]
            change Φ (surfCoverF m (sBk' m k)) = ⟨sBk' m k, false⟩
            rw [surfCoverF_Bk', map_mul, map_mul, map_inv, hΦ_a0]
            have hΦbk : Φ (bBk m k) = ⟨sBk m k, false⟩ := by simp [Φ, ΦGen, bBk]
            rw [hΦbk]
            apply TwistedZ2Ext.ext
            · change 1 * surfCoverTau m (sBk m k) *
                  surfCoverTau m ((sA0 m)⁻¹ * surfCoverTau m 1⁻¹) * sA0 m = sBk' m k
              rw [inv_one, map_one, mul_one, map_inv, surfCoverTau_A0, surfCoverTau_Bk]; group
            · rfl
    intro x; exact congrArg (fun f : OrientableSurfaceGroup (2 * m + 1) →* _ => f x) hc
  have hmem_ker_iff : ∀ g : OrientableSurfaceGroup (m + 1),
      g ∈ (stdSurfaceZMod2 (m + 1) (Nat.succ_pos m)).ker ↔ (Φ g).snd = false := by
    intro g
    rw [MonoidHom.mem_ker]
    have hg : g = F_ext (Φ g) := (hF_ext_Φ g).symm
    cases hb : (Φ g).snd
    · rw [eq_self, iff_true, hg]
      change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m)
        (if (Φ g).snd then surfCoverF m (Φ g).fst * bA0 m else surfCoverF m (Φ g).fst) = 1
      rw [hb]; simp [stdSurfaceZMod2_surfCoverF]
    · rw [Bool.true_eq_false, iff_false, hg]
      change stdSurfaceZMod2 (m + 1) (Nat.succ_pos m)
        (if (Φ g).snd then surfCoverF m (Φ g).fst * bA0 m else surfCoverF m (Φ g).fst) ≠ 1
      rw [hb]
      simp only [↓reduceIte, map_mul, stdSurfaceZMod2_surfCoverF, one_mul]
      have ha0_val : stdSurfaceZMod2 (m + 1) (Nat.succ_pos m) (bA0 m) =
          Multiplicative.ofAdd (1 : ZMod 2) := by
        simp [stdSurfaceZMod2, bA0]
      rw [ha0_val]
      exact zmod2_gen_ne_one
  refine ⟨{
    toFun := fun g => (Φ g.1).fst
    invFun := fun x => ⟨surfCoverF m x, stdSurfaceZMod2_surfCoverF m x⟩
    left_inv := fun g => by
      apply Subtype.ext
      have hsnd : (Φ g.1).snd = false := (hmem_ker_iff g.1).mp g.2
      have h1 : F_ext (Φ g.1) = g.1 := hF_ext_Φ g.1
      change surfCoverF m (Φ g.1).fst = g.1
      have h2 : F_ext (Φ g.1) = surfCoverF m (Φ g.1).fst := by
        change (if (Φ g.1).snd then surfCoverF m (Φ g.1).fst * bA0 m else surfCoverF m (Φ g.1).fst) = _
        rw [hsnd]; rfl
      exact h2.symm.trans h1
    right_inv := fun x => by
      change (Φ (surfCoverF m x)).fst = x
      rw [hΦ_F x]
    map_mul' := fun g₁ g₂ => by
      have hs1 : (Φ g₁.1).snd = false := (hmem_ker_iff g₁.1).mp g₁.2
      change (Φ (g₁.1 * g₂.1)).fst = (Φ g₁.1).fst * (Φ g₂.1).fst
      rw [map_mul]
      rcases h1 : Φ g₁.1 with ⟨x₁, b₁⟩
      rcases h2 : Φ g₂.1 with ⟨x₂, b₂⟩
      have hb1 : b₁ = false := by rw [← hs1, h1]
      subst hb1
      rfl }⟩

/-! ### 4. Main Unconditional Index-2 Surface Cover Theorem -/

/-- **100% Unconditional Algebraic Index-2 Surface Cover Theorem (Zero Topology, Zero External Axioms):**
Every index-2 subgroup `Y` of `OrientableSurfaceGroup g` (`g ≥ 1`) is isomorphic to
`OrientableSurfaceGroup (2 * g - 1)` (with `1 ≤ 2 * g - 1`). -/
theorem index2_subgroup_orientableSurfaceGroup_iso {g : ℕ} (hg : 1 ≤ g)
    (Y : Subgroup (OrientableSurfaceGroup g)) (hY_idx : Y.index = 2) :
    1 ≤ 2 * g - 1 ∧ Nonempty (Y ≃* OrientableSurfaceGroup (2 * g - 1)) := by
  classical
  refine ⟨by omega, ?_⟩
  have hY_norm : Y.Normal := Subgroup.normal_of_index_eq_two hY_idx
  have hcard : Nat.card (OrientableSurfaceGroup g ⧸ Y) = 2 := by
    rw [← Subgroup.index_eq_card, hY_idx]
  have : Finite (OrientableSurfaceGroup g ⧸ Y) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (OrientableSurfaceGroup g ⧸ Y) := Fintype.ofFinite _
  have hfcard : Fintype.card (OrientableSurfaceGroup g ⧸ Y) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  let ψ : (OrientableSurfaceGroup g ⧸ Y) →* Multiplicative (ZMod 2) :=
    { toFun := fun q => if q = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp
      map_mul' := fun x y => by
        by_cases hx : x = 1
        · subst hx; simp
        · by_cases hy : y = 1
          · subst hy; simp
          · have hxy : x = y := by
              have hcp : ({1, x} : Finset (OrientableSurfaceGroup g ⧸ Y)).card = 2 :=
                Finset.card_pair (Ne.symm hx)
              have hu : ({1, x} : Finset (OrientableSurfaceGroup g ⧸ Y)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by rw [hcp, hfcard])
              have hym : y ∈ ({1, x} : Finset (OrientableSurfaceGroup g ⧸ Y)) := by
                rw [hu]; exact Finset.mem_univ y
              simp only [Finset.mem_insert, Finset.mem_singleton] at hym
              exact (hym.resolve_left hy).symm
            subst hxy
            have hx2 : x * x = 1 := by
              have hp := pow_card_eq_one (x := x)
              rw [hfcard, sq] at hp; exact hp
            simp only [hx2, hx, ↓reduceIte]
            decide }
  let χ : OrientableSurfaceGroup g →* Multiplicative (ZMod 2) := ψ.comp (QuotientGroup.mk' Y)
  have hχ_ker : χ.ker = Y := by
    ext x
    simp only [MonoidHom.mem_ker, χ, MonoidHom.comp_apply, ψ, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hq : QuotientGroup.mk' Y x = 1
    · simp only [hq, ↓reduceIte, true_iff]
      exact (QuotientGroup.eq_one_iff x).mp hq
    · simp only [hq, ↓reduceIte, zmod2_gen_ne_one, false_iff]
      intro hxY
      exact hq ((QuotientGroup.eq_one_iff x).mpr hxY)
  have hχ_surj : Function.Surjective χ := by
    intro z
    rcases zmod2_eq_one_or_gen z with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · have hex : ∃ q : OrientableSurfaceGroup g ⧸ Y, q ≠ 1 := by
        by_contra hall
        push Not at hall
        have : Subsingleton (OrientableSurfaceGroup g ⧸ Y) :=
          ⟨fun a b => (hall a).trans (hall b).symm⟩
        have h1 : Fintype.card (OrientableSurfaceGroup g ⧸ Y) ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr this
        omega
      obtain ⟨q, hq⟩ := hex
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Y q
      refine ⟨x, ?_⟩
      change (if QuotientGroup.mk' Y x = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _
      exact ite_eq_right (fun h => (hq h).elim)
  obtain ⟨α, hα⟩ := exists_aut_surface_eq_std_zmod2 g hg χ hχ_surj
  let eKer : Y ≃* (stdSurfaceZMod2 g hg).ker :=
    { toFun := fun y => ⟨α.symm y.1, by
        rw [MonoidHom.mem_ker]
        have h1 := congrArg (fun f : OrientableSurfaceGroup g →* _ => f (α.symm y.1)) hα
        change χ (α (α.symm y.1)) = stdSurfaceZMod2 g hg (α.symm y.1) at h1
        rw [← h1, α.apply_symm_apply]
        exact MonoidHom.mem_ker.mp (hχ_ker.symm ▸ y.2)⟩
      invFun := fun x => ⟨α x.1, by
        rw [← hχ_ker, MonoidHom.mem_ker]
        have h1 := congrArg (fun f : OrientableSurfaceGroup g →* _ => f x.1) hα
        change χ (α x.1) = stdSurfaceZMod2 g hg x.1 at h1
        rw [h1]
        exact MonoidHom.mem_ker.mp x.2⟩
      left_inv := fun y => Subtype.ext (α.apply_symm_apply y.1)
      right_inv := fun x => Subtype.ext (α.symm_apply_apply x.1)
      map_mul' := fun y₁ y₂ => Subtype.ext (α.symm.map_mul y₁.1 y₂.1) }
  cases g with
  | zero => omega
  | succ m =>
    obtain ⟨eStd⟩ := stdSurfaceZMod2_ker_iso m
    exact ⟨eKer.trans eStd⟩

end BridsonSeifertProfinite.Proofs
