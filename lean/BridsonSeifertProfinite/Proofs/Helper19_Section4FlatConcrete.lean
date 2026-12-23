-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper3_Section4RealizeAndScale
public import BridsonSeifertProfinite.Proofs.Helper10_Section4GeometriesCore
public import BridsonSeifertProfinite.Proofs.Helper11_BridgeAndSection4Prep
public import BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import all BridsonSeifertProfinite.Proofs.Helper13_Section4AssemblyCore

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Concrete Flat 3-Manifold Groups & Rigidity Assembly

Proves the three cleared Flat geometry theorems using the concrete crystallographic
predicate `IsOrientableClosedFlat3ManifoldGroup` (free orientation-preserving `SL₃(ℤ) ⋉ ℝ³`
affine action on `ℝ³`), tying `Helper3_Section4RealizeAndScale` (`bieberbach_cocycle_averaging`), `Helper10_Section4GeometriesCore`
(`flat_lattice_recognition`), `Helper11_BridgeAndSection4Prep` (`completion_iso_of_sameFiniteQuotientSet`),
and `Helper13_Section4AssemblyCore` (`flat_det_one_and_faithful_of_completion_intertwining`) to `[Platycosms, Table 6]`. -/

/-- Conjugation action `(G ⧸ L) →* MulAut L` induced on a normal lattice `L ≃* ℤ^d`. -/
def flatLatticeConjAct {G : Type} [Group G] {d : ℕ}
    (L : Subgroup G) [L.Normal] (eL : L ≃* (Fin d → Multiplicative ℤ)) :
    (G ⧸ L) →* MulAut L :=
  QuotientGroup.lift L
    { toFun := fun g => conjOnNormal L g
      map_one' := MulEquiv.ext fun x => Subtype.ext (by
        change 1 * x.1 * 1⁻¹ = x.1
        rw [one_mul, inv_one, mul_one])
      map_mul' := fun a b => MulEquiv.ext fun x => Subtype.ext (by
        change a * b * x.1 * (a * b)⁻¹ = a * (b * x.1 * b⁻¹) * a⁻¹
        simp only [mul_inv_rev, mul_assoc]) }
    (by
      intro x hx
      refine MulEquiv.ext fun y => Subtype.ext ?_
      change x * y.1 * x⁻¹ = y.1
      have hcomm : (⟨x, hx⟩ : L) * y = y * ⟨x, hx⟩ := by
        apply eL.injective
        rw [map_mul, map_mul, mul_comm]
      have hval : x * y.1 = y.1 * x := congrArg Subtype.val hcomm
      rw [hval, mul_inv_cancel_right])

/-- Algebraic lattice characterization of an orientable flat 3-manifold group: finitely
generated, torsion-free, with normal finite-index `L ≃* ℤ³` on which `G ⧸ L` acts faithfully
with determinant `1`. -/
def IsAlgebraicOrientableFlat3Group (G : Type) [Group G] : Prop :=
  Group.FG G ∧
  (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
  ∃ (L : Subgroup G) (_ : L.Normal) (_ : L.FiniteIndex)
    (eL : L ≃* (Fin 3 → Multiplicative ℤ)),
    Function.Injective (flatLatticeConjAct L eL) ∧
    ∀ f : G ⧸ L,
      (Matrix.of fun i j : Fin 3 =>
        Multiplicative.toAdd
          (((eL.symm.trans (flatLatticeConjAct L eL f)).trans eL)
            (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ))) i)).det = 1

/-- **Concrete Crystallographic Predicate (`IsOrientableClosedFlat3ManifoldGroup`, Subsection 4.1, crystallographic lattice):**
A finitely generated group `G` admitting a concrete **free** orientation-preserving affine
crystallographic action `v ↦ M(g) v + t(g)` on `ℝ³`, with `M : G →* SL₃(ℤ)` having finite-index
translation lattice `L = ker M ≃* ℤ³` acting by lattice translations `t(l) = eL(l)`. -/
def IsOrientableClosedFlat3ManifoldGroup (G : Type) [Group G] : Prop :=
  Group.FG G ∧
  ∃ (L : Subgroup G) (_ : L.Normal) (_ : L.FiniteIndex)
    (eL : L ≃* (Fin 3 → Multiplicative ℤ))
    (M : G →* Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (t : G → (Fin 3 → ℝ)),
    L = M.ker ∧
    (∀ g₁ g₂, t (g₁ * g₂) = t g₁ + ((M g₁).1.map (Int.cast : ℤ → ℝ)).mulVec (t g₂)) ∧
    (∀ l : L, t l.1 = fun i => ((eL l i).toAdd : ℝ)) ∧
    (∀ (g : G) (v : Fin 3 → ℝ),
      ((M g).1.map (Int.cast : ℤ → ℝ)).mulVec v + t g = v → g = 1)

/-! ### Matrices of lattice automorphisms -/

/-- A lattice automorphism acts on coordinates through its matrix. -/
private lemma toAdd_mulAut_apply {d : ℕ}
    (α : (Fin d → Multiplicative ℤ) ≃* (Fin d → Multiplicative ℤ))
    (v : Fin d → Multiplicative ℤ) (i : Fin d) :
    (α v i).toAdd = ∑ j, mulAutZPowMatrix α i j * (v j).toAdd := by
  have h1 := zpow_hom_eq_sum ((Pi.evalMonoidHom (fun _ : Fin d => Multiplicative ℤ) i).comp
    α.toMonoidHom) v
  refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_eq_mul, mul_comm]
  rfl

private lemma mulAutZPowMatrix_trans {d : ℕ}
    (α β : (Fin d → Multiplicative ℤ) ≃* (Fin d → Multiplicative ℤ)) :
    mulAutZPowMatrix (β.trans α) = mulAutZPowMatrix α * mulAutZPowMatrix β := by
  ext i j
  rw [Matrix.mul_apply]
  exact toAdd_mulAut_apply α (β (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)))) i

private lemma mulAutZPowMatrix_refl {d : ℕ} :
    mulAutZPowMatrix (MulEquiv.refl (Fin d → Multiplicative ℤ)) = 1 := by
  ext i j
  change ((Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ) i).toAdd = _
  rcases eq_or_ne i j with rfl | hij
  · rw [Pi.mulSingle_eq_same, Matrix.one_apply_eq, toAdd_ofAdd]
  · rw [Pi.mulSingle_eq_of_ne hij, Matrix.one_apply_ne hij, toAdd_one]

private lemma mulAutZPowMatrix_injective {d : ℕ} :
    Function.Injective (mulAutZPowMatrix (d := d)) := by
  intro α β h
  refine MulEquiv.ext fun v => funext fun i => Multiplicative.toAdd.injective ?_
  rw [toAdd_mulAut_apply, toAdd_mulAut_apply, h]

/-! ### The holonomy matrices of a normal lattice -/

/-- The integral matrix by which `f : G ⧸ L` acts on the lattice `L ≃* ℤ^d`. -/
private def holonomyMatrix {G : Type} [Group G] {d : ℕ} (L : Subgroup G) [L.Normal]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (f : G ⧸ L) : Matrix (Fin d) (Fin d) ℤ :=
  mulAutZPowMatrix ((eL.symm.trans (flatLatticeConjAct L eL f)).trans eL)

private lemma holonomyMatrix_mul {G : Type} [Group G] {d : ℕ} (L : Subgroup G) [L.Normal]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (f₁ f₂ : G ⧸ L) :
    holonomyMatrix L eL (f₁ * f₂) = holonomyMatrix L eL f₁ * holonomyMatrix L eL f₂ := by
  rw [holonomyMatrix, holonomyMatrix, holonomyMatrix, ← mulAutZPowMatrix_trans]
  congr 1
  refine MulEquiv.ext fun v => ?_
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, map_mul, MulAut.mul_apply]

private lemma holonomyMatrix_eq_one_iff {G : Type} [Group G] {d : ℕ} (L : Subgroup G) [L.Normal]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (f : G ⧸ L) :
    holonomyMatrix L eL f = 1 ↔ flatLatticeConjAct L eL f = 1 := by
  rw [holonomyMatrix, ← mulAutZPowMatrix_refl, mulAutZPowMatrix_injective.eq_iff]
  constructor
  · intro h
    refine MulEquiv.ext fun x => eL.injective ?_
    have h1 : eL (flatLatticeConjAct L eL f (eL.symm (eL x))) = eL x :=
      DFunLike.congr_fun h (eL x)
    rw [eL.symm_apply_apply] at h1
    exact h1
  · intro h
    refine MulEquiv.ext fun v => ?_
    rw [h]
    exact eL.apply_symm_apply v

/-- The holonomy representation of `G` in `SL_d(ℤ)` when all holonomy determinants are `1`. -/
private def holonomyHom {G : Type} [Group G] {d : ℕ} (L : Subgroup G) [L.Normal]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (hdet : ∀ f, (holonomyMatrix L eL f).det = 1) :
    G →* Matrix.SpecialLinearGroup (Fin d) ℤ :=
  MonoidHom.mk' (fun g => ⟨holonomyMatrix L eL (QuotientGroup.mk g), hdet _⟩) fun g₁ g₂ =>
    Subtype.ext (holonomyMatrix_mul L eL (QuotientGroup.mk g₁) (QuotientGroup.mk g₂))

private lemma holonomyHom_ker {G : Type} [Group G] {d : ℕ} (L : Subgroup G) [L.Normal]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (hdet : ∀ f, (holonomyMatrix L eL f).det = 1)
    (hfaith : Function.Injective (flatLatticeConjAct L eL)) :
    L = (holonomyHom L eL hdet).ker := by
  ext g
  have h1 : holonomyHom L eL hdet g = 1 ↔ holonomyMatrix L eL (QuotientGroup.mk g) = 1 :=
    Subtype.ext_iff
  rw [MonoidHom.mem_ker, h1, holonomyMatrix_eq_one_iff, map_eq_one_iff _ hfaith,
    QuotientGroup.eq_one_iff]

/-- Conjugation by `g` on lattice coordinates is multiplication by the holonomy matrix. -/
private lemma toAdd_conj_apply {G : Type} [Group G] {d : ℕ} (L : Subgroup G) [L.Normal]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (g : G) (l : L) (i : Fin d) :
    (eL (conjOnNormal L g l) i).toAdd =
      ∑ j, holonomyMatrix L eL (QuotientGroup.mk g) i j * (eL l j).toAdd := by
  rw [holonomyMatrix, ← toAdd_mulAut_apply]
  change _ = (eL (conjOnNormal L g (eL.symm (eL l))) i).toAdd
  rw [eL.symm_apply_apply]

/-! ### Affine crystallographic actions -/

section Affine

variable {G : Type} [Group G] {d : ℕ} (M : G →* Matrix.SpecialLinearGroup (Fin d) ℤ)
  (t : G → (Fin d → ℝ))

private lemma translation_one
    (hcoc : ∀ g₁ g₂, t (g₁ * g₂) = t g₁ + ((M g₁).1.map (Int.cast : ℤ → ℝ)).mulVec (t g₂)) :
    t 1 = 0 := by
  have h1 := hcoc 1 1
  rw [mul_one, map_one, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec] at h1
  exact left_eq_add.mp h1

/-- A free affine action has no torsion: the barycentre of a finite orbit is a fixed point. -/
private lemma torsionFree_of_free_affine
    (hcoc : ∀ g₁ g₂, t (g₁ * g₂) = t g₁ + ((M g₁).1.map (Int.cast : ℤ → ℝ)).mulVec (t g₂))
    (hfree : ∀ (g : G) (v : Fin d → ℝ),
      ((M g).1.map (Int.cast : ℤ → ℝ)).mulVec v + t g = v → g = 1)
    (g : G) (n : ℕ) (hn : 0 < n) (hg : g ^ n = 1) : g = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcyc : ∑ k ∈ Finset.range n, t (g ^ (k + 1)) = ∑ k ∈ Finset.range n, t (g ^ k) := by
    have h1 := (Finset.sum_range_succ' (fun k => t (g ^ k)) n).symm.trans
      (Finset.sum_range_succ (fun k => t (g ^ k)) n)
    rw [hg, pow_zero] at h1
    exact add_right_cancel h1
  refine hfree g ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, t (g ^ k)) ?_
  have hstep : ∀ k, t (g ^ (k + 1)) =
      t g + ((M g).1.map (Int.cast : ℤ → ℝ)).mulVec (t (g ^ k)) := fun k => by
    rw [pow_succ', hcoc]
  conv_rhs => rw [← hcyc]
  rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, ← Matrix.mulVec_sum, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn0, one_smul, Matrix.mulVec_smul, add_comm]

/-- Conjugation on translations is given by the linear part. -/
private lemma translation_conj
    (hcoc : ∀ g₁ g₂, t (g₁ * g₂) = t g₁ + ((M g₁).1.map (Int.cast : ℤ → ℝ)).mulVec (t g₂))
    (g l : G) (hl : M l = 1) :
    t (g * l * g⁻¹) = ((M g).1.map (Int.cast : ℤ → ℝ)).mulVec (t l) := by
  have h1 := hcoc g g⁻¹
  rw [mul_inv_cancel, translation_one M t hcoc] at h1
  rw [mul_assoc, hcoc, hcoc, hl, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec, Matrix.mulVec_add,
    add_left_comm, ← h1, add_zero]

/-- The linear part of a crystallographic action is the holonomy matrix of its lattice. -/
private lemma linearPart_eq_holonomyMatrix (L : Subgroup G) [L.Normal]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (hL : L = M.ker)
    (hcoc : ∀ g₁ g₂, t (g₁ * g₂) = t g₁ + ((M g₁).1.map (Int.cast : ℤ → ℝ)).mulVec (t g₂))
    (htL : ∀ l : L, t l.1 = fun i => ((eL l i).toAdd : ℝ)) (g : G) :
    holonomyMatrix L eL (QuotientGroup.mk g) = (M g).1 := by
  ext i j
  let l : L := eL.symm (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)))
  have hl : M l.1 = 1 := MonoidHom.mem_ker.mp ((SetLike.ext_iff.mp hL l.1).mp l.2)
  have h1 := congrFun (translation_conj M t hcoc g l.1 hl) i
  have h2 := congrFun (htL (conjOnNormal L g l)) i
  have h3 : t l.1 = Pi.single j (1 : ℝ) := by
    rw [htL, eL.apply_symm_apply]
    funext k
    rcases eq_or_ne k j with rfl | hkj
    · rw [Pi.mulSingle_eq_same, Pi.single_eq_same, toAdd_ofAdd, Int.cast_one]
    · rw [Pi.mulSingle_eq_of_ne hkj, Pi.single_eq_of_ne hkj, toAdd_one, Int.cast_zero]
  rw [h3, Matrix.mulVec_single_one] at h1
  exact Int.cast_injective (α := ℝ) (h2.symm.trans h1)

/-- An affine action by lattice translations on a finite-index normal subgroup of a torsion-free
group is free. -/
private lemma free_of_torsionFree (L : Subgroup G) [L.Normal] [L.FiniteIndex]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (hL : L = M.ker)
    (hcoc : ∀ g₁ g₂, t (g₁ * g₂) = t g₁ + ((M g₁).1.map (Int.cast : ℤ → ℝ)).mulVec (t g₂))
    (htL : ∀ l : L, t l.1 = fun i => ((eL l i).toAdd : ℝ))
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (g : G) (v : Fin d → ℝ)
    (hv : ((M g).1.map (Int.cast : ℤ → ℝ)).mulVec v + t g = v) : g = 1 := by
  have hpow : ∀ k : ℕ, ((M (g ^ k)).1.map (Int.cast : ℤ → ℝ)).mulVec v + t (g ^ k) = v := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, map_one, Matrix.SpecialLinearGroup.coe_one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec,
        translation_one M t hcoc, add_zero]
    | succ k ih =>
      have hmap : ((M g * M (g ^ k)).1.map (Int.cast : ℤ → ℝ)) =
          (M g).1.map (Int.cast : ℤ → ℝ) * (M (g ^ k)).1.map (Int.cast : ℤ → ℝ) :=
        Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [pow_succ', map_mul, hmap, hcoc, ← Matrix.mulVec_mulVec, add_left_comm,
        ← Matrix.mulVec_add, ih, add_comm, hv]
  have hmem : g ^ L.index ∈ L := L.pow_index_mem g
  have hM : M (g ^ L.index) = 1 := MonoidHom.mem_ker.mp ((SetLike.ext_iff.mp hL _).mp hmem)
  have h1 := hpow L.index
  rw [hM, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one,
    Matrix.one_mulVec, add_eq_left] at h1
  have h2 : (⟨g ^ L.index, hmem⟩ : L) = 1 := by
    apply eL.injective
    rw [map_one]
    funext i
    apply Multiplicative.toAdd.injective
    have h3 := congrFun ((htL ⟨g ^ L.index, hmem⟩).symm.trans h1) i
    exact Int.cast_eq_zero.mp h3
  exact htf g L.index (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    (congrArg Subtype.val h2)

end Affine

/-! ### Realizing the affine action by cocycle averaging -/

/-- A finite-index normal lattice determines translation parts `t : G → ℝ^d` extending the lattice
translations and satisfying the cocycle law for the holonomy matrices. -/
private lemma exists_translation_cocycle {G : Type} [Group G] {d : ℕ} (L : Subgroup G) [L.Normal]
    [L.FiniteIndex] (eL : L ≃* (Fin d → Multiplicative ℤ)) :
    ∃ t : G → (Fin d → ℝ),
      (∀ g₁ g₂, t (g₁ * g₂) = t g₁ +
        ((holonomyMatrix L eL (QuotientGroup.mk g₁)).map (Int.cast : ℤ → ℝ)).mulVec (t g₂)) ∧
      (∀ l : L, t l.1 = fun i => ((eL l i).toAdd : ℝ)) := by
  let _ : Fintype (G ⧸ L) := Fintype.ofFinite _
  let s : G ⧸ L → G := Quotient.out
  have hs : ∀ x : G ⧸ L, (QuotientGroup.mk (s x) : G ⧸ L) = x := fun x => QuotientGroup.out_eq' x
  -- The defect cocycle of the section `s`, as an element of the lattice.
  have hcL : ∀ x y : G ⧸ L, s x * s y * (s (x * y))⁻¹ ∈ L := fun x y => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hs, hs, hs, mul_inv_cancel]
  have hrL : ∀ g : G, g * (s (QuotientGroup.mk g))⁻¹ ∈ L := fun g => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, mul_inv_cancel]
  let coord : L → (Fin d → ℤ) := fun l i => (eL l i).toAdd
  have hcoord_mul : ∀ l₁ l₂ : L, coord (l₁ * l₂) = coord l₁ + coord l₂ := fun l₁ l₂ => by
    funext i
    simp only [coord, map_mul, Pi.mul_apply, toAdd_mul, Pi.add_apply]
  let c : G ⧸ L → G ⧸ L → (Fin d → ℤ) := fun x y => coord ⟨_, hcL x y⟩
  -- The action of the quotient on the lattice, in additive coordinates.
  let ρ : G ⧸ L → ((Fin d → ℤ) ≃+ (Fin d → ℤ)) := fun x =>
    { toFun := fun v i =>
        (eL (flatLatticeConjAct L eL x (eL.symm fun k => Multiplicative.ofAdd (v k))) i).toAdd
      invFun := fun v i =>
        (eL ((flatLatticeConjAct L eL x).symm
          (eL.symm fun k => Multiplicative.ofAdd (v k))) i).toAdd
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' := fun v w => by
        funext i
        have h1 : (fun k => Multiplicative.ofAdd ((v + w) k)) =
            (fun k => Multiplicative.ofAdd (v k)) * fun k => Multiplicative.ofAdd (w k) := rfl
        rw [h1, map_mul, map_mul, map_mul]
        rfl }
  have hρ_coord : ∀ (x : G ⧸ L) (l : L), ρ x (coord l) = coord (flatLatticeConjAct L eL x l) := by
    intro x l
    funext i
    change (eL (flatLatticeConjAct L eL x (eL.symm (eL l))) i).toAdd = _
    rw [eL.symm_apply_apply]
  have hcoord_surj : ∀ v : Fin d → ℤ, ∃ l : L, coord l = v := fun v =>
    ⟨eL.symm fun k => Multiplicative.ofAdd (v k), by
      funext i; simp only [coord, MulEquiv.apply_symm_apply, toAdd_ofAdd]⟩
  have hact : ∀ (x : G ⧸ L) (l : L), flatLatticeConjAct L eL x l = conjOnNormal L (s x) l := by
    intro x l
    conv_lhs => rw [← hs x]
    rfl
  obtain ⟨ρQ, τ, hρQ_one, -, hρQ, hτ⟩ := bieberbach_cocycle_averaging ρ
    (fun v => by
      obtain ⟨l, rfl⟩ := hcoord_surj v
      rw [hρ_coord, map_one, MulAut.one_apply])
    (fun x y v => by
      obtain ⟨l, rfl⟩ := hcoord_surj v
      rw [hρ_coord, hρ_coord, hρ_coord, map_mul, MulAut.mul_apply])
    c
    (fun x y z => by
      change coord _ + coord _ = coord _ + ρ x (coord _)
      rw [hρ_coord, hact, add_comm (coord ⟨_, hcL x (y * z)⟩), ← hcoord_mul, ← hcoord_mul]
      refine congrArg coord (Subtype.ext ?_)
      change s x * s y * (s (x * y))⁻¹ * (s (x * y) * s z * (s (x * y * z))⁻¹) =
        s x * (s y * s z * (s (y * z))⁻¹) * (s x)⁻¹ * (s x * s (y * z) * (s (x * (y * z)))⁻¹)
      rw [mul_assoc x y z]
      group)
  -- The rational extension of the action is given by the holonomy matrix.
  have hρQ_mat : ∀ (x : G ⧸ L) (w : Fin d → ℚ) (i : Fin d),
      ρQ x w i = ∑ j, (holonomyMatrix L eL x i j : ℚ) * w j := by
    intro x w i
    have hsingle : ∀ j : Fin d, ρQ x (Pi.single j 1) i = (holonomyMatrix L eL x i j : ℚ) := by
      intro j
      have h1 : (Pi.single j (1 : ℚ) : Fin d → ℚ) =
          fun k => (((Pi.single j 1 : Fin d → ℤ) k : ℤ) : ℚ) := by
        funext k
        rcases eq_or_ne k j with rfl | hkj
        · rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
        · rw [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hkj, Int.cast_zero]
      rw [h1, hρQ]
      rfl
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : (Pi.single j (w j) : Fin d → ℚ) = w j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2, map_smul, Pi.smul_apply, hsingle, smul_eq_mul, mul_comm]
  refine ⟨fun g i => (coord ⟨_, hrL g⟩ i : ℝ) + ((τ (QuotientGroup.mk g) i : ℚ) : ℝ), ?_, ?_⟩
  · intro g₁ g₂
    funext i
    have h1 : coord ⟨_, hrL (g₁ * g₂)⟩ = coord (conjOnNormal L g₁ ⟨_, hrL g₂⟩) +
        coord ⟨_, hrL g₁⟩ + c (QuotientGroup.mk g₁) (QuotientGroup.mk g₂) := by
      rw [← hcoord_mul, ← hcoord_mul]
      refine congrArg coord (Subtype.ext ?_)
      change g₁ * g₂ * (s (QuotientGroup.mk g₁ * QuotientGroup.mk g₂))⁻¹ =
        g₁ * (g₂ * (s (QuotientGroup.mk g₂))⁻¹) * g₁⁻¹ * (g₁ * (s (QuotientGroup.mk g₁))⁻¹) *
          (s (QuotientGroup.mk g₁) * s (QuotientGroup.mk g₂) *
            (s (QuotientGroup.mk g₁ * QuotientGroup.mk g₂))⁻¹)
      group
    have h2 : (coord ⟨_, hrL (g₁ * g₂)⟩ i : ℝ) = (coord (conjOnNormal L g₁ ⟨_, hrL g₂⟩) i : ℝ) +
        (coord ⟨_, hrL g₁⟩ i : ℝ) + (c (QuotientGroup.mk g₁) (QuotientGroup.mk g₂) i : ℝ) := by
      exact_mod_cast congrFun h1 i
    have h3 : (coord (conjOnNormal L g₁ ⟨_, hrL g₂⟩) i : ℝ) =
        ∑ j, (holonomyMatrix L eL (QuotientGroup.mk g₁) i j : ℝ) * (coord ⟨_, hrL g₂⟩ j : ℝ) := by
      exact_mod_cast toAdd_conj_apply L eL g₁ ⟨_, hrL g₂⟩ i
    have h4 := hτ (QuotientGroup.mk g₁) (QuotientGroup.mk g₂) i
    rw [hρQ_mat] at h4
    have h5 : ((τ (QuotientGroup.mk g₁) i : ℚ) : ℝ) +
        ∑ j, (holonomyMatrix L eL (QuotientGroup.mk g₁) i j : ℝ) *
          ((τ (QuotientGroup.mk g₂) j : ℚ) : ℝ) -
        ((τ (QuotientGroup.mk g₁ * QuotientGroup.mk g₂) i : ℚ) : ℝ) =
        (c (QuotientGroup.mk g₁) (QuotientGroup.mk g₂) i : ℝ) := by
      exact_mod_cast h4
    change (coord ⟨_, hrL (g₁ * g₂)⟩ i : ℝ) +
      ((τ (QuotientGroup.mk g₁ * QuotientGroup.mk g₂) i : ℚ) : ℝ) = _
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_add,
      Finset.sum_add_distrib]
    rw [← h3]
    linear_combination h2 - h5
  · intro l
    funext i
    have hl : (QuotientGroup.mk l.1 : G ⧸ L) = 1 := (QuotientGroup.eq_one_iff _).mpr l.2
    have h1 : coord l = coord ⟨_, hrL l.1⟩ + c 1 1 := by
      rw [← hcoord_mul]
      refine congrArg coord (Subtype.ext ?_)
      change l.1 = l.1 * (s (QuotientGroup.mk l.1))⁻¹ * (s 1 * s 1 * (s (1 * 1))⁻¹)
      rw [hl, mul_one]
      group
    have h2 : (coord l i : ℝ) = (coord ⟨_, hrL l.1⟩ i : ℝ) + (c 1 1 i : ℝ) := by
      exact_mod_cast congrFun h1 i
    have h3 := hτ 1 1 i
    rw [hρQ_one, mul_one, add_sub_cancel_right] at h3
    have h4 : ((τ 1 i : ℚ) : ℝ) = (c 1 1 i : ℝ) := by exact_mod_cast h3
    change (coord ⟨_, hrL l.1⟩ i : ℝ) + ((τ (QuotientGroup.mk l.1) i : ℚ) : ℝ) = (coord l i : ℝ)
    have h5 : τ (QuotientGroup.mk l.1) i = τ 1 i := by rw [hl]
    rw [h5, h4, h2]

/-- **Bieberbach Cocycle-Averaging Equivalence (Subsection 4.1, crystallographic lattice):** -/
theorem isOrientableClosedFlat3ManifoldGroup_iff_algebraic (G : Type) [Group G] :
    IsOrientableClosedFlat3ManifoldGroup G ↔ IsAlgebraicOrientableFlat3Group G := by
  constructor
  · rintro ⟨hFG, L, hN, hFI, eL, M, t, hL, hcoc, htL, hfree⟩
    have hmat := linearPart_eq_holonomyMatrix M t L eL hL hcoc htL
    refine ⟨hFG, torsionFree_of_free_affine M t hcoc hfree, L, hN, hFI, eL, ?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro f hf
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective f
      have h1 : (M g).1 = 1 := by
        rw [← hmat, holonomyMatrix_eq_one_iff, hf]
      rw [QuotientGroup.eq_one_iff, hL, MonoidHom.mem_ker]
      exact Subtype.ext h1
    · intro f
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective f
      change (holonomyMatrix L eL (QuotientGroup.mk g)).det = 1
      rw [hmat]
      exact (M g).2
  · rintro ⟨hFG, htf, L, hN, hFI, eL, hfaith, hdet⟩
    obtain ⟨t, hcoc, htL⟩ := exists_translation_cocycle L eL
    have hdet' : ∀ f, (holonomyMatrix L eL f).det = 1 := hdet
    have hL := holonomyHom_ker L eL hdet' hfaith
    exact ⟨hFG, L, hN, hFI, eL, holonomyHom L eL hdet', t, hL, hcoc, htL,
      free_of_torsionFree (holonomyHom L eL hdet') t L eL hL hcoc htL htf⟩

/-- **Flat Competitor Recognition (Subsection 4.2, Flat):** -/
theorem flat_competitor_is_orientableClosedFlat3ManifoldGroup
    (Pi : Type) [Group Pi]
    (hPi : IsOrientableClosedFlat3ManifoldGroup Pi)
    (hPi_hat_tf : ∀ (x : completion (GrpCat.of Pi)) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G Pi) :
    IsOrientableClosedFlat3ManifoldGroup G ∧
    Nonempty (Abelianization G ≃* Abelianization Pi) := by
  obtain ⟨hPi_FG, -, L, hN, hFI, eL, hfaith, hdet⟩ :=
    (isOrientableClosedFlat3ManifoldGroup_iff_algebraic Pi).mp hPi
  obtain ⟨Φ⟩ := completion_iso_of_sameFiniteQuotientSet G Pi hsame
  let ψ : G →* completion (GrpCat.of Pi) := (profHom Φ.hom).comp (etaHom G)
  have hψ_inj : Function.Injective ψ :=
    (Function.LeftInverse.injective (profHom_inv_hom Φ)).comp (etaHom_injective hG_RF)
  have htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1 := fun g n hn hg =>
    hψ_inj ((hPi_hat_tf (ψ g) n hn (by rw [← map_pow, hg, map_one])).trans (map_one ψ).symm)
  obtain ⟨hN', hFI', ⟨eL'⟩, hab, eF, eLHat, hinter⟩ :=
    flat_lattice_recognition 3 Pi L ⟨eL⟩ G hG_RF Φ
  obtain ⟨hfaith', hdet'⟩ := flat_det_one_and_faithful_of_completion_intertwining 3 _ _ _ _
    eL eL' (flatLatticeConjAct L eL) (flatLatticeConjAct _ eL') eF eLHat
    (fun f' x => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective f'
      obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (eF (QuotientGroup.mk g))
      rw [← hp]
      exact hinter g p hp.symm x)
    hfaith hdet
  exact ⟨(isOrientableClosedFlat3ManifoldGroup_iff_algebraic G).mpr
    ⟨inferInstance, htf, _, hN', hFI', eL', hfaith', hdet'⟩, hab⟩

/-- **Concrete Flat Profinite Rigidity Assembly (Subsection 4.2, Flat + `[Platycosms, Table 6]`):** -/
theorem flat_profinite_rigid_from_platycosms
    (hPlatycosms : ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂],
      IsOrientableClosedFlat3ManifoldGroup G₁ →
      IsOrientableClosedFlat3ManifoldGroup G₂ →
      Nonempty (Abelianization G₁ ≃* Abelianization G₂) →
      Nonempty (G₁ ≃* G₂))
    (Pi : Type) [Group Pi]
    (hPi : IsOrientableClosedFlat3ManifoldGroup Pi)
    (hPi_hat_tf : ∀ (x : completion (GrpCat.of Pi)) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (hsame : HasSameFiniteQuotientSet G Pi) :
    Nonempty (G ≃* Pi) := by
  obtain ⟨hG, hab⟩ :=
    flat_competitor_is_orientableClosedFlat3ManifoldGroup Pi hPi hPi_hat_tf G hG_RF hsame
  exact hPlatycosms G Pi hG hPi hab

end BridsonSeifertProfinite.Proofs
