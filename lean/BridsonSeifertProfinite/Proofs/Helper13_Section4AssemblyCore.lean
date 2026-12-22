-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.FoxShapiroCore
public import BridsonSeifertProfinite.Proofs.Helper1_Theorem21Full
public import BridsonSeifertProfinite.Proofs.Helper3_Section4RealizeAndScale
public import BridsonSeifertProfinite.Proofs.Helper5_ProductBridge
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import BridsonSeifertProfinite.Proofs.Section4Main
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import BridsonSeifertProfinite.Proofs.FP2AndSurfaceCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical Matrix
open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Section 4 Assembly Cores (Genus, Flat `det = 1`, Hyperbolic Recognition, Comparison)

Proves four clean Section 4 theorems bridging `Helper1_Theorem21Full`, `Helper3_Section4RealizeAndScale`, `Helper10_Section4GeometriesCore`, `Lemma42Main`,
and `Section4Main` directly to the printed Theorem 4.1 (Section 4, Theorem 4.1):
1. `orbifoldGroup_orientable_rationalB1_eq_two_mul_genus`: `rationalB1` of an orientable
   orbifold group equals `2 * g` (determines the underlying orientable genus from `Ab(B)`).
2. `flat_det_one_and_faithful_of_completion_intertwining`: Faithfulness and `det = 1` transfer
   from `Π/L` on `L ≃* ℤ^d` to `G/L'` on `L' ≃* ℤ^d` via the `completion L' ≅ completion L`
   intertwining of `Helper10_Section4GeometriesCore` (using reduction modulo every `m ≥ 1`).
3. `seifert_compare_of_orientable_ab_homs`: Direct comparison of orientable Seifert symbols
   `O₁, O₂` (and nonorientable halving for `S₁, S₂`) from two-way mod-`n` abelianization homs
   via `Helper3_Section4RealizeAndScale`, concluding `DiscreteEquiv` (`e ≠ 0`) or `CommonUnitRelated` (`e = 0`)
   purely via `ZMod` arithmetic (no `RawSeifertScaling` ring needed!).
4. `hyperbolic_seifert_recognition_step`: Full hyperbolic-base competitor recognition
   (Theorem 2.1 + Lemma 4.2 + `Helper3_Section4RealizeAndScale` torsion-free Seifert realization). -/

/-- **Step 1 (Unconditional Orientable Orbifold First Betti Number, Subsection 4.3):**
For any `g : ℕ` and cone orders `orders : List ℕ` with `∀ p ∈ orders, 1 ≤ p`,
`rationalB1 (OrbifoldGroup (.orientable g) orders) = 2 * g`. -/
theorem orbifoldGroup_orientable_rationalB1_eq_two_mul_genus
    (g : ℕ) (orders : List ℕ) (hord : ∀ p ∈ orders, 1 ≤ p) :
    rationalB1 (OrbifoldGroup (.orientable g) orders) = 2 * g := by
  let L : HomToRat (OrbifoldGroup (.orientable g) orders) →ₗ[ℚ] (Fin g → ℚ) × (Fin g → ℚ) :=
    { toFun := fun φ =>
        (fun j => Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.surfU j))),
          fun j => Multiplicative.toAdd (Additive.toMul φ (PresentedGroup.of (.surfV j))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcone : ∀ (φ : OrbifoldGroup (.orientable g) orders →* Multiplicative ℚ)
      (i : Fin orders.length), φ (PresentedGroup.of (.a i)) = 1 := by
    intro φ i
    have h1 : (PresentedGroup.of (.a i) : OrbifoldGroup (.orientable g) orders) ^ orders.get i = 1 :=
      PresentedGroup.one_of_mem (rels := { r | OrbifoldRel (.orientable g) orders r })
        (OrbifoldRel.conePow i)
    have h2 := congrArg φ h1
    rw [map_pow, map_one] at h2
    have h3 : (orders.get i) • Multiplicative.toAdd (φ (PresentedGroup.of (.a i))) = 0 :=
      congrArg Multiplicative.toAdd h2
    have hp : orders.get i ≠ 0 := Nat.one_le_iff_ne_zero.mp (hord _ (List.get_mem _ _))
    exact Multiplicative.toAdd.injective ((smul_eq_zero.mp h3).resolve_left hp)
  have hL : Function.Bijective L := by
    constructor
    · intro φ ψ hφψ
      apply Additive.toMul.injective
      refine PresentedGroup.ext fun x => ?_
      cases x with
      | a i => rw [hcone, hcone]
      | surfU j => exact congrArg Multiplicative.ofAdd (congrFun (congrArg Prod.fst hφψ) j)
      | surfV j => exact congrArg Multiplicative.ofAdd (congrFun (congrArg Prod.snd hφψ) j)
      | crosscap j => exact Fin.elim0 j
    · rintro ⟨u, v⟩
      let ψ : OrbifoldGen (.orientable g) orders.length → Multiplicative ℚ := fun
        | .a _ => 1
        | .surfU j => Multiplicative.ofAdd (u j)
        | .surfV j => Multiplicative.ofAdd (v j)
        | .crosscap j => Fin.elim0 j
      have hψ : ∀ r ∈ { r | OrbifoldRel (.orientable g) orders r }, FreeGroup.lift ψ r = 1 := by
        intro r hr
        cases hr with
        | conePow i =>
          rw [map_pow, FreeGroup.lift_apply_of]
          exact one_pow _
        | surfRel =>
          rw [orbifoldSurfaceWord, map_mul, map_mul, map_list_prod, map_list_prod, map_list_prod]
          have h1 : ∀ x ∈ List.map (FreeGroup.lift ψ)
              (List.ofFn fun i : Fin orders.length => FreeGroup.of (.a i)), x = 1 := by
            intro x hx
            simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, FreeGroup.lift_apply_of] at hx
            obtain ⟨i, rfl⟩ := hx
            rfl
          have h2 : ∀ x ∈ List.map (FreeGroup.lift ψ)
              (List.ofFn fun j : Fin (BaseSurface.orientable g).orientGenus =>
                FreeGroup.of (OrbifoldGen.surfU j) * FreeGroup.of (.surfV j) *
                (FreeGroup.of (.surfU j))⁻¹ * (FreeGroup.of (.surfV j))⁻¹), x = 1 := by
            intro x hx
            simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, map_mul, map_inv] at hx
            obtain ⟨i, rfl⟩ := hx
            rw [mul_right_comm (FreeGroup.lift ψ _), mul_inv_cancel_right, mul_inv_cancel]
          have h3 : ∀ x ∈ List.map (FreeGroup.lift ψ)
              (List.ofFn fun j : Fin (BaseSurface.orientable g).crosscapCount =>
                (FreeGroup.of (OrbifoldGen.crosscap j)) ^ 2), x = 1 := by
            intro x hx
            simp only [List.map_ofFn, List.mem_ofFn] at hx
            obtain ⟨i, -⟩ := hx
            exact Fin.elim0 i
          rw [List.prod_eq_one h1, List.prod_eq_one h2, List.prod_eq_one h3, mul_one, mul_one]
      refine ⟨Additive.ofMul (PresentedGroup.toGroup hψ), Prod.ext (funext fun j => ?_)
        (funext fun j => ?_)⟩
      · exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of hψ)
      · exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of hψ)
  unfold rationalB1
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
    two_mul]

/-- Matrix of a group automorphism `α : (Fin d → Multiplicative ℤ) ≃* (Fin d → Multiplicative ℤ)`
over `ℤ`. -/
def mulAutZPowMatrix {d : ℕ}
    (α : (Fin d → Multiplicative ℤ) ≃* (Fin d → Multiplicative ℤ)) :
    Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => Multiplicative.toAdd (α (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ))) i)

/-! ### Lattice reductions modulo `m` -/

/-- A homomorphism from `ℤ^d` to an additive group is determined by the images of the basis. -/
private lemma zpow_hom_eq_sum {d : ℕ} {A : Type*} [AddCommGroup A]
    (φ : (Fin d → Multiplicative ℤ) →* Multiplicative A) (v : Fin d → Multiplicative ℤ) :
    (φ v).toAdd = ∑ j, (v j).toAdd •
      (φ (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)))).toAdd := by
  have hv : (∏ j, (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ)) : Fin d → Multiplicative ℤ) ^
      (v j).toAdd) = v := by
    funext i
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · rw [Pi.pow_apply, Pi.mulSingle_eq_same, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    · intro j _ hj
      rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hj.symm, one_zpow]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h1 := congrArg (fun w => (φ w).toAdd) hv
  simp only [map_prod, toAdd_prod, map_zpow, toAdd_zpow] at h1
  exact h1.symm

/-- Reduction of `L ≃* ℤ^d` modulo `m`. -/
private def latticeMod {d : ℕ} {L : Type} [Group L] (eL : L ≃* (Fin d → Multiplicative ℤ)) (m : ℕ) :
    L →* Multiplicative (Fin d → ZMod m) where
  toFun x := Multiplicative.ofAdd fun i => (((eL x i).toAdd : ℤ) : ZMod m)
  map_one' := by
    rw [map_one]
    exact congrArg Multiplicative.ofAdd (funext fun i => Int.cast_zero)
  map_mul' x y := by
    rw [map_mul, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (funext fun i => Int.cast_add _ _)

/-- An automorphism of the lattice acts on the reduction modulo `m` through its matrix. -/
private lemma latticeMod_apply_aut {d : ℕ} {L : Type} [Group L]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (m : ℕ) (α : L ≃* L) (x : L) :
    (latticeMod eL m (α x)).toAdd =
      ((mulAutZPowMatrix ((eL.symm.trans α).trans eL)).map (Int.cast : ℤ → ZMod m)).mulVec
        (latticeMod eL m x).toAdd := by
  have h1 := zpow_hom_eq_sum ((latticeMod eL m).comp
    (α.toMonoidHom.comp eL.symm.toMonoidHom)) (eL x)
  have h2 : ((latticeMod eL m).comp (α.toMonoidHom.comp eL.symm.toMonoidHom)) (eL x) =
      latticeMod eL m (α x) :=
    congrArg (fun y => latticeMod eL m (α y)) (eL.symm_apply_apply x)
  rw [h2] at h1
  rw [h1]
  funext i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, zsmul_eq_mul, mul_comm]
  rfl

/-- The reduction modulo `m` is onto. -/
private lemma latticeMod_surjective {d : ℕ} {L : Type} [Group L]
    (eL : L ≃* (Fin d → Multiplicative ℤ)) (m : ℕ) : Function.Surjective (latticeMod eL m) := by
  intro q
  choose v hv using fun i => ZMod.intCast_surjective (q.toAdd i)
  refine ⟨eL.symm fun i => Multiplicative.ofAdd (v i), ?_⟩
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  rw [MulEquiv.apply_symm_apply]
  exact hv i

/-- Integers agreeing modulo every positive `m` are equal. -/
private lemma int_eq_of_forall_zmod {a b : ℤ} (h : ∀ (m : ℕ) [NeZero m], (a : ZMod m) = b) :
    a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b ((b - a).natAbs + 1)).mp (h _)
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [Int.abs_eq_natAbs]; push_cast; omega)
  omega

/-- Locally constant functions on a completion are determined by the discrete group. -/
private lemma locConst_completion_funext {X Y : Type} [Group X]
    {f g : completion (GrpCat.of X) → Y} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (h : ∀ x, f (etaHom X x) = g (etaHom X x)) : f = g := by
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  exact completion_funext hf.continuous hg.continuous h

/-- A homomorphism to a finite group extends to a locally constant homomorphism of the
completion. -/
private lemma exists_locConst_extension {X Q : Type} [Group X] [Group Q] [Finite Q] (q : X →* Q) :
    ∃ r : completion (GrpCat.of X) →* Q, IsLocallyConstant r ∧ ∀ x, r (etaHom X x) = q x := by
  let PQ : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q)
  have hdisc : DiscreteTopology PQ := ⟨rfl⟩
  exact ⟨liftHom (P := PQ) q,
    fun s => (isOpen_discrete (show Set PQ from s)).preimage (continuous_liftHom (P := PQ) q),
    liftHom_eta (P := PQ) q⟩

/-- The comparison matrix modulo `m`: an isomorphism of completions intertwining lattice
automorphisms makes their matrices conjugate modulo `m`. -/
private lemma exists_mod_conjugator {d : ℕ} {F F' L L' : Type} [Group F] [Group F'] [Group L]
    [Group L'] (eL : L ≃* (Fin d → Multiplicative ℤ)) (eL' : L' ≃* (Fin d → Multiplicative ℤ))
    (act : F →* MulAut L) (act' : F' →* MulAut L') (eF : F' ≃* F)
    (eLHat : completion (GrpCat.of L') ≅ completion (GrpCat.of L))
    (hinter : ∀ (f' : F') (x : L'),
      (profHom eLHat.hom) ((eta (GrpCat.of L')).hom (act' f' x)) =
        (profHom (ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (act (eF f')).toMonoidHom)))
          ((profHom eLHat.hom) ((eta (GrpCat.of L')).hom x)))
    (m : ℕ) [NeZero m] :
    ∃ P : Matrix (Fin d) (Fin d) (ZMod m), IsUnit P ∧ ∀ f' : F',
      P * (mulAutZPowMatrix ((eL'.symm.trans (act' f')).trans eL')).map (Int.cast : ℤ → ZMod m) =
        (mulAutZPowMatrix ((eL.symm.trans (act (eF f'))).trans eL)).map (Int.cast : ℤ → ZMod m) *
          P := by
  obtain ⟨red, hred, hred_eta⟩ := exists_locConst_extension (latticeMod eL m)
  -- The completed action on the reduction is still given by the matrix.
  have hred_act : ∀ (f : F) (y : completion (GrpCat.of L)),
      red (profHom (ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (act f).toMonoidHom)) y) =
      Multiplicative.ofAdd (((mulAutZPowMatrix ((eL.symm.trans (act f)).trans eL)).map
        (Int.cast : ℤ → ZMod m)).mulVec (red y).toAdd) := by
    intro f
    refine congrFun (locConst_completion_funext (hred.comp_continuous (continuous_profHom _))
      (hred.comp fun z => Multiplicative.ofAdd (((mulAutZPowMatrix
        ((eL.symm.trans (act f)).trans eL)).map (Int.cast : ℤ → ZMod m)).mulVec z.toAdd))
      fun x => ?_)
    have h2 : profHom (ProfiniteGrp.profiniteCompletion.map
        (GrpCat.ofHom (act f).toMonoidHom)) (etaHom L x) = etaHom L (act f x) :=
      liftHom_eta (P := completion (GrpCat.of L)) ((etaHom L).comp (act f).toMonoidHom) x
    refine (congrArg red h2).trans ?_
    rw [hred_eta]
    refine (congrArg Multiplicative.ofAdd (latticeMod_apply_aut eL m (act f) x)).trans ?_
    rw [← hred_eta x]
  -- The image of the lattice `L'` in the reduction of `L`.
  let red' : L' →* Multiplicative (Fin d → ZMod m) :=
    red.comp ((profHom eLHat.hom).comp (etaHom L'))
  have hred'_surj : Function.Surjective red' := by
    intro q
    obtain ⟨x, hx⟩ := latticeMod_surjective eL m q
    have hopen : IsOpen ((fun y => red (profHom eLHat.hom y)) ⁻¹' {q}) :=
      hred.comp_continuous (continuous_profHom eLHat.hom) {q}
    obtain ⟨x', hx'⟩ := (denseRange_etaHom L').exists_mem_open hopen
      ⟨profHom eLHat.inv (etaHom L x), by
        change red (profHom eLHat.hom (profHom eLHat.inv (etaHom L x))) = q
        rw [show profHom eLHat.hom (profHom eLHat.inv (etaHom L x)) = etaHom L x from
          ProfiniteGrp.hom_inv_apply eLHat _, hred_eta, hx]⟩
    exact ⟨x', hx'⟩
  have hred'_act : ∀ (f' : F') (x : L'), (red' (act' f' x)).toAdd =
      ((mulAutZPowMatrix ((eL.symm.trans (act (eF f'))).trans eL)).map
        (Int.cast : ℤ → ZMod m)).mulVec (red' x).toAdd := fun f' x =>
    congrArg Multiplicative.toAdd ((congrArg red (hinter f' x)).trans (hred_act (eF f') _))
  let P : Matrix (Fin d) (Fin d) (ZMod m) := Matrix.of fun i j =>
    (red' (eL'.symm (Pi.mulSingle j (Multiplicative.ofAdd (1 : ℤ))))).toAdd i
  have hP : ∀ x, P.mulVec (latticeMod eL' m x).toAdd = (red' x).toAdd := by
    intro x
    have h1 := zpow_hom_eq_sum (red'.comp eL'.symm.toMonoidHom) (eL' x)
    have h2 : (red'.comp eL'.symm.toMonoidHom) (eL' x) = red' x :=
      congrArg red' (eL'.symm_apply_apply x)
    rw [← h2, h1]
    funext i
    rw [Finset.sum_apply]
    change ∑ j, P i j * (latticeMod eL' m x).toAdd j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, zsmul_eq_mul, mul_comm]
    rfl
  refine ⟨P, ?_, fun f' => ?_⟩
  · obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp fun q => by
      obtain ⟨x, hx⟩ := hred'_surj (Multiplicative.ofAdd q)
      exact ⟨_, (hP x).trans (congrArg Multiplicative.toAdd hx)⟩
    exact (Matrix.isUnit_iff_isUnit_det P).mpr (Matrix.isUnit_det_of_right_inverse hB)
  · apply Matrix.mulVec_injective
    funext v
    obtain ⟨x, hx⟩ := latticeMod_surjective eL' m (Multiplicative.ofAdd v)
    have hv : v = (latticeMod eL' m x).toAdd := (congrArg Multiplicative.toAdd hx).symm
    rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, ← latticeMod_apply_aut, hP,
      hred'_act]

/-- **Step 2 (Flat Holonomy Faithfulness & Determinant-1 Transfer, Subsection 4.2, Flat):**
Given finite groups `F, F'` acting on `L ≃* ℤ^d`, `L' ≃* ℤ^d`, an isomorphism `eF : F' ≃* F`,
and a continuous isomorphism `eLHat : completion L' ≅ completion L` intertwining the actions
(the exact output of `Helper10_Section4GeometriesCore`'s `flat_lattice_recognition`):
1. If `F` acts faithfully on `L`, then `F'` acts faithfully on `L'`.
2. If every `f ∈ F` has `det = 1` on `L ≃* ℤ^d`, then every `f' ∈ F'` has `det = 1` on `L' ≃* ℤ^d`. -/
theorem flat_det_one_and_faithful_of_completion_intertwining
    (d : ℕ) (F F' : Type) [Group F] [Group F']
    (L L' : Type) [Group L] [Group L']
    (eL : L ≃* (Fin d → Multiplicative ℤ))
    (eL' : L' ≃* (Fin d → Multiplicative ℤ))
    (act : F →* MulAut L) (act' : F' →* MulAut L')
    (eF : F' ≃* F)
    (eLHat : completion (GrpCat.of L') ≅ completion (GrpCat.of L))
    (hinter : ∀ (f' : F') (x : L'),
      (profHom eLHat.hom) ((eta (GrpCat.of L')).hom (act' f' x)) =
        (profHom (ProfiniteGrp.profiniteCompletion.map
          (GrpCat.ofHom (act (eF f')).toMonoidHom)))
          ((profHom eLHat.hom) ((eta (GrpCat.of L')).hom x)))
    (hfaith : Function.Injective act)
    (hdet : ∀ f : F, (mulAutZPowMatrix ((eL.symm.trans (act f)).trans eL)).det = 1) :
    Function.Injective act' ∧
    (∀ f' : F', (mulAutZPowMatrix ((eL'.symm.trans (act' f')).trans eL')).det = 1) := by
  have hdetmod : ∀ (m : ℕ) (α : (Fin d → Multiplicative ℤ) ≃* (Fin d → Multiplicative ℤ)),
      ((mulAutZPowMatrix α).map (Int.cast : ℤ → ZMod m)).det =
        (((mulAutZPowMatrix α).det : ℤ) : ZMod m) := fun m α =>
    ((Int.castRingHom (ZMod m)).map_det (mulAutZPowMatrix α)).symm
  constructor
  · intro f₁ f₂ h12
    apply eF.injective
    apply hfaith
    ext x
    apply eL.injective
    funext i
    apply Multiplicative.toAdd.injective
    refine int_eq_of_forall_zmod fun m _ => ?_
    obtain ⟨P, hP, hconj⟩ := exists_mod_conjugator eL eL' act act' eF eLHat hinter m
    have h₁ := hconj f₁
    rw [h12, hconj f₂] at h₁
    have hM := hP.mul_right_cancel h₁
    have h1 : (latticeMod eL m (act (eF f₁) x)).toAdd = (latticeMod eL m (act (eF f₂) x)).toAdd := by
      rw [latticeMod_apply_aut, latticeMod_apply_aut, hM]
    exact congrFun h1 i
  · intro f'
    refine int_eq_of_forall_zmod fun m _ => ?_
    obtain ⟨P, hP, hconj⟩ := exists_mod_conjugator eL eL' act act' eF eLHat hinter m
    have h1 := congrArg Matrix.det (hconj f')
    rw [Matrix.det_mul, Matrix.det_mul, hdetmod, hdetmod, hdet, mul_comm] at h1
    exact ((Matrix.isUnit_iff_isUnit_det P).mp hP).mul_right_cancel h1

/-- Mod-`n` abelianization comparison datum between two orientable Seifert symbols `O₁, O₂`
with cone-order bijection `σ`, extracted from a fibre- and cone-matching isomorphism of
profinite completions `completion (SeifertGroup O₁) ≅ completion (SeifertGroup O₂)`. -/
def HasOrientableModAbComparison (O₁ O₂ : SeifertSymbol)
    (σ : Fin O₁.cones.length ≃ Fin O₂.cones.length) : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∃ (φ : Additive (Abelianization (SeifertGroup O₁)) →+
        (Additive (Abelianization (SeifertGroup O₂)) ⧸ AddSubgroup.map (nsmulAddMonoidHom n) ⊤))
      (lam : ℤ) (k m : Fin O₁.cones.length → ℤ),
      IsUnit (lam : ZMod n) ∧
      (∀ i : Fin O₁.cones.length, IsUnit (k i : ZMod (O₁.cones.get i).p)) ∧
      φ (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₁)))) =
        lam • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₂)))) ∧
      (∀ i : Fin O₁.cones.length,
        φ (Additive.ofMul (Abelianization.of (PresentedGroup.of (.a i : SeifertGen O₁)))) =
        k i • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.a (σ i) : SeifertGen O₂)))) +
        m i • QuotientAddGroup.mk (Additive.ofMul (Abelianization.of (PresentedGroup.of (.h : SeifertGen O₂))))) ∧
      (∀ i : Fin O₁.cones.length,
        (((O₁.cones.get i).p : ℤ) * m i : ZMod n) =
          (k i : ZMod n) * ((O₂.cones.get (σ i)).q : ZMod n) -
            (lam : ZMod n) * ((O₁.cones.get i).q : ZMod n))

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

/-- The Euler sum of a symbol cleared by a common multiple `d` of the cone orders. -/
private def clearedEuler (d : ℕ) (O : SeifertSymbol) : ℤ :=
  (d : ℤ) * O.b + ∑ i : Fin O.cones.length,
    ((d / (O.cones.get i).p : ℕ) : ℤ) * ((O.cones.get i).q : ℤ)

private lemma clearedEuler_comp {O₁ O₂ : SeifertSymbol}
    (σ : Fin O₁.cones.length ≃ Fin O₂.cones.length)
    (horders : ∀ i : Fin O₁.cones.length, (O₂.cones.get (σ i)).p = (O₁.cones.get i).p) (d : ℕ) :
    clearedEuler d O₂ = (d : ℤ) * O₂.b + ∑ i : Fin O₁.cones.length,
      ((d / (O₁.cones.get i).p : ℕ) : ℤ) * ((O₂.cones.get (σ i)).q : ℤ) := by
  rw [clearedEuler, ← Equiv.sum_comp σ]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [horders i])

/-- The scaling equations modulo `n` extracted from one abelianization comparison: a unit `lam`
and a multiplier `κ` relating the cone residues modulo every cone order dividing `n` and the
cleared Euler sums modulo `n`. -/
private lemma orientable_scaling_kappa {O₁ O₂ : SeifertSymbol}
    (hO₁_or : O₁.base.isOrientable = true) (hO₂_or : O₂.base.isOrientable = true)
    (σ : Fin O₁.cones.length ≃ Fin O₂.cones.length)
    (horders : ∀ i : Fin O₁.cones.length, (O₂.cones.get (σ i)).p = (O₁.cones.get i).p)
    (hcmp : HasOrientableModAbComparison O₁ O₂ σ)
    (d : ℕ) (hd : ∀ i : Fin O₁.cones.length, (O₁.cones.get i).p ∣ d) (n : ℕ) (hn : 0 < n) :
    ∃ lam κ : ℤ, IsUnit (lam : ZMod n) ∧
      (∀ i : Fin O₁.cones.length, (O₁.cones.get i).p ∣ n →
        IsUnit (κ : ZMod (O₁.cones.get i).p) ∧
        (lam : ZMod (O₁.cones.get i).p) * ((O₁.cones.get i).q : ZMod (O₁.cones.get i).p) =
          (κ : ZMod (O₁.cones.get i).p) * ((O₂.cones.get (σ i)).q : ZMod (O₁.cones.get i).p)) ∧
      (lam : ZMod n) * (clearedEuler d O₁ : ZMod n) =
        (κ : ZMod n) * (clearedEuler d O₂ : ZMod n) := by
  obtain ⟨φ, lam, k, m, hlam, hkunit, hφ_h, hφ_a, hcone_mod⟩ := hcmp n hn
  obtain ⟨e, he_h, he_a⟩ := orientable_seifertGroup_abelianization_equiv O₂ hO₂_or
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
  have hcone' : ∀ i, ((O₁.cones.get i).p : ZMod n) * (m i : ZMod n) =
      (k i : ZMod n) * ((O₂.cones.get (σ i)).q : ZMod n) -
        (lam : ZMod n) * ((O₁.cones.get i).q : ZMod n) :=
    fun i => by simpa using hcone_mod i
  refine ⟨lam, κ, hlam, fun i hi => ?_, ?_⟩
  · have hk1 := congrArg (ZMod.castHom hi (ZMod (O₁.cones.get i).p)) (hk' i)
    have hc1 := congrArg (ZMod.castHom hi (ZMod (O₁.cones.get i).p)) (hcone' i)
    simp only [map_add, map_mul, map_sub, map_intCast, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero] at hk1 hc1
    rw [← hk1]
    exact ⟨hkunit i, (sub_eq_zero.mp hc1.symm).symm⟩
  · have hfinal := (seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.1
      (fun i => (O₁.cones.get i).p) (fun i => (O₁.cones.get i).q)
      (fun i => (O₂.cones.get (σ i)).q) (fun i => (m i : ZMod n)) (fun i => (k i : ZMod n))
      (fun i => (t (σ i) : ZMod n)) (O₁.b : ZMod n) (O₂.b : ZMod n) (lam : ZMod n) (κ : ZMod n)
      d hd hcone' hk' hb').2
    rw [clearedEuler_comp σ horders, clearedEuler]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast] using hfinal

private lemma lcmOrders_dvd {S : SeifertSymbol} {d : ℕ}
    (h : ∀ i : Fin S.cones.length, (S.cones.get i).p ∣ d) : S.lcmOrders ∣ d := by
  have h' : ∀ c ∈ S.cones, c.p ∣ d := fun c hc => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    exact h i
  unfold SeifertSymbol.lcmOrders
  generalize S.cones = L at h'
  induction L with
  | nil => exact one_dvd _
  | cons a t ih =>
    exact Nat.lcm_dvd (h' a List.mem_cons_self) (ih fun c hc => h' c (List.mem_cons_of_mem _ hc))

private lemma isCoprime_lcmOrders {S : SeifertSymbol} {x : ℤ}
    (h : ∀ i : Fin S.cones.length, IsCoprime ((S.cones.get i).p : ℤ) x) :
    IsCoprime (S.lcmOrders : ℤ) x := by
  have h' : ∀ c ∈ S.cones, IsCoprime (c.p : ℤ) x := fun c hc => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    exact h i
  unfold SeifertSymbol.lcmOrders
  generalize S.cones = L at h'
  induction L with
  | nil => exact Nat.cast_one (R := ℤ) ▸ isCoprime_one_left
  | cons a t ih =>
    refine IsCoprime.of_isCoprime_of_dvd_left ((h' a List.mem_cons_self).mul_left
      (ih fun c hc => h' c (List.mem_cons_of_mem _ hc))) ?_
    rw [← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr (Nat.lcm_dvd_mul _ _)

/-- Matching cone data along a bijection of positions gives a permutation of the cone lists. -/
private lemma conePairs_perm_of_equiv {O₁ O₂ : SeifertSymbol}
    (σ : Fin O₁.cones.length ≃ Fin O₂.cones.length) (f : ConeData → ℕ × ℕ)
    (h : ∀ i, ((O₂.cones.get (σ i)).p, (O₂.cones.get (σ i)).q) = f (O₁.cones.get i)) :
    List.Perm O₂.conePairs (O₁.cones.map f) := by
  have hmap : ∀ (L : List ConeData) (f' : ConeData → ℕ × ℕ),
      ((L.map f' : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
        (Finset.univ : Finset (Fin L.length)).val.map fun i => f' (L.get i) := by
    intro L f'
    rw [Fin.univ_val_map]
    conv_lhs => rw [← List.ofFn_get L, List.map_ofFn]
    rfl
  rw [← Multiset.coe_eq_coe, SeifertSymbol.conePairs, hmap, hmap, ← Finset.map_univ_equiv σ,
    Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => h i

/-- Halving: a permutation between the cone lists of the orientation covers descends. -/
private lemma perm_of_orientationCover_perm {S₁ S₂ O₁ O₂ : SeifertSymbol}
    (hbase : S₁.base = S₂.base) (hO₁ : O₁ = S₁.orientationCover) (hO₂ : O₂ = S₂.orientationCover)
    (f : ConeData → ℕ × ℕ) (h : List.Perm O₂.conePairs (O₁.cones.map f)) :
    List.Perm S₂.conePairs (S₁.cones.map f) := by
  subst hO₁ hO₂
  cases hb : S₁.base with
  | orientable g =>
    simpa [SeifertSymbol.orientationCover, hb, hbase.symm.trans hb] using h
  | nonorientable g hpos =>
    refine seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.2 _ _ ?_
    simpa [SeifertSymbol.orientationCover, SeifertSymbol.conePairs, hb, hbase.symm.trans hb,
      List.map_append] using h

private lemma orientationCover_isOrientable (S : SeifertSymbol) :
    S.orientationCover.base.isOrientable = true := by
  rw [orientationCover_base]
  cases S.base <;> rfl

/-- The Euler numbers of two symbols over one base are scaled equally by orientation covers. -/
private lemma eulerNumber_orientationCover_scale {S₁ S₂ : SeifertSymbol}
    (hbase : S₁.base = S₂.base) :
    ∃ c : ℚ, c ≠ 0 ∧ S₁.orientationCover.eulerNumber = c * S₁.eulerNumber ∧
      S₂.orientationCover.eulerNumber = c * S₂.eulerNumber := by
  cases hb : S₁.base with
  | orientable g =>
    refine ⟨1, one_ne_zero, ?_, ?_⟩ <;>
      simp [SeifertSymbol.orientationCover, hb, hbase.symm.trans hb]
  | nonorientable g hpos =>
    have hhalf := seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1
    exact ⟨2, two_ne_zero, (hhalf S₁ (by rw [hb]; rfl)).2,
      (hhalf S₂ (by rw [← hbase, hb]; rfl)).2⟩

private lemma dvd_of_mul_natAbs_dvd {d : ℕ} {E x : ℤ} (hE : E ≠ 0)
    (h : ((d * E.natAbs : ℕ) : ℤ) ∣ x * E) : (d : ℤ) ∣ x := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  exact Int.natCast_dvd.mpr (Nat.dvd_of_mul_dvd_mul_right (Int.natAbs_pos.mpr hE) h)

/-- The comparison of Step 3 on named orientation covers `O₁, O₂`. -/
private lemma seifert_compare_core
    (S₁ S₂ O₁ O₂ : SeifertSymbol) (hO₁ : O₁ = S₁.orientationCover)
    (hO₂ : O₂ = S₂.orientationCover) (hbase : S₁.base = S₂.base)
    (σ : Fin O₁.cones.length ≃ Fin O₂.cones.length)
    (horders : ∀ i : Fin O₁.cones.length, (O₂.cones.get (σ i)).p = (O₁.cones.get i).p)
    (hfwd : HasOrientableModAbComparison O₁ O₂ σ)
    (hbwd : HasOrientableModAbComparison O₂ O₁ σ.symm) :
    (S₁.eulerNumber = S₂.eulerNumber ∨ S₁.eulerNumber = -S₂.eulerNumber) ∧
    (S₁.eulerNumber ≠ 0 → S₁.DiscreteEquiv S₂) ∧
    (S₁.eulerNumber = 0 → S₁.CommonUnitRelated S₂) := by
  have hor₁ : O₁.base.isOrientable = true := hO₁ ▸ orientationCover_isOrientable S₁
  have hor₂ : O₂.base.isOrientable = true := hO₂ ▸ orientationCover_isOrientable S₂
  have horders' : ∀ j, (O₁.cones.get (σ.symm j)).p = (O₂.cones.get j).p := fun j => by
    rw [← horders, Equiv.apply_symm_apply]
  have hdvd₁ : ∀ i, (O₁.cones.get i).p ∣ O₁.lcmOrders :=
    fun i => dvd_lcmOrders_of_mem (List.get_mem _ _)
  have hdvd₂ : ∀ j, (O₂.cones.get j).p ∣ O₁.lcmOrders := fun j => horders' j ▸ hdvd₁ _
  have hlcm : O₂.lcmOrders = O₁.lcmOrders := Nat.dvd_antisymm (lcmOrders_dvd hdvd₂)
    (lcmOrders_dvd fun i => horders i ▸ dvd_lcmOrders_of_mem (List.get_mem _ _))
  have hd_pos : 0 < O₁.lcmOrders := lcmOrders_pos O₁
  have hdQ : (O₁.lcmOrders : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hE₁ : (O₁.lcmOrders : ℚ) * (-O₁.eulerNumber) = (clearedEuler O₁.lcmOrders O₁ : ℤ) :=
    cleared_euler_eq_int O₁
  have hE₂ : (O₁.lcmOrders : ℚ) * (-O₂.eulerNumber) = (clearedEuler O₁.lcmOrders O₂ : ℤ) := by
    have h1 := cleared_euler_eq_int O₂
    rw [hlcm] at h1
    exact h1
  have hfwd' := orientable_scaling_kappa hor₁ hor₂ σ horders hfwd O₁.lcmOrders hdvd₁
  have hbwd' := orientable_scaling_kappa hor₂ hor₁ σ.symm horders' hbwd O₁.lcmOrders hdvd₂
  obtain ⟨c, hc, hc₁, hc₂⟩ := eulerNumber_orientationCover_scale hbase
  rw [← hO₁] at hc₁
  rw [← hO₂] at hc₂
  -- The cleared Euler sums agree up to sign.
  have hE : clearedEuler O₁.lcmOrders O₁ = clearedEuler O₁.lcmOrders O₂ ∨
      clearedEuler O₁.lcmOrders O₁ = -clearedEuler O₁.lcmOrders O₂ := by
    refine int_eq_or_neg_of_unit_mod_eq _ _ fun n hn => ⟨?_, ?_⟩
    · obtain ⟨lam, κ, ⟨lu, hlu⟩, -, h⟩ := hfwd' n hn
      exact ⟨lu, κ, hlu ▸ h⟩
    · obtain ⟨lam, κ, ⟨lu, hlu⟩, -, h⟩ := hbwd' n hn
      exact ⟨lu, κ, hlu ▸ h⟩
  have he_eq : clearedEuler O₁.lcmOrders O₁ = clearedEuler O₁.lcmOrders O₂ →
      S₁.eulerNumber = S₂.eulerNumber := fun h => by
    rw [h, ← hE₂] at hE₁
    have h1 := mul_left_cancel₀ hdQ hE₁
    rw [hc₁, hc₂] at h1
    exact mul_left_cancel₀ hc (neg_injective h1)
  have he_neg : clearedEuler O₁.lcmOrders O₁ = -clearedEuler O₁.lcmOrders O₂ →
      S₁.eulerNumber = -S₂.eulerNumber := fun h => by
    rw [h, Int.cast_neg, ← hE₂, ← mul_neg] at hE₁
    have h1 := mul_left_cancel₀ hdQ hE₁
    rw [hc₁, hc₂, neg_neg] at h1
    exact mul_left_cancel₀ hc (by linear_combination -h1)
  have hq_lt : ∀ i, (O₂.cones.get (σ i)).q < (O₁.cones.get i).p :=
    fun i => horders i ▸ (O₂.cones.get (σ i)).hq_lt
  refine ⟨hE.imp he_eq he_neg, fun hne => ?_, fun he0 => ?_⟩
  · -- Nonzero Euler number: compare modulo `d * |E₁|`.
    have hE₁_ne : clearedEuler O₁.lcmOrders O₁ ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, hc₁] at hE₁
      exact (mul_ne_zero hdQ (neg_ne_zero.mpr (mul_ne_zero hc hne))) hE₁
    obtain ⟨lam, κ, hlam, hcone, hscale⟩ := hfwd'
      (O₁.lcmOrders * (clearedEuler O₁.lcmOrders O₁).natAbs)
      (Nat.mul_pos hd_pos (Int.natAbs_pos.mpr hE₁_ne))
    have hpn : ∀ i, (O₁.cones.get i).p ∣
        O₁.lcmOrders * (clearedEuler O₁.lcmOrders O₁).natAbs := fun i =>
      Dvd.dvd.mul_right (hdvd₁ i) _
    have hlam_p : ∀ i, IsUnit (lam : ZMod (O₁.cones.get i).p) := fun i => by
      simpa only [map_intCast] using hlam.map (ZMod.castHom (hpn i) (ZMod (O₁.cones.get i).p))
    rw [← Int.cast_mul, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub] at hscale
    have hκ_p : ∀ x : ℤ, (O₁.lcmOrders : ℤ) ∣ x → ∀ i, (x : ZMod (O₁.cones.get i).p) = 0 :=
      fun x hx i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ((Int.natCast_dvd_natCast.mpr (hdvd₁ i)).trans hx)
    refine ⟨hbase, ?_⟩
    rcases hE with heq | hneg
    · left
      have hdvd := dvd_of_mul_natAbs_dvd (x := κ - lam) hE₁_ne (by
        rw [← heq] at hscale
        rw [sub_mul]
        exact hscale)
      have hperm : List.Perm S₂.conePairs S₁.conePairs := by
        refine perm_of_orientationCover_perm hbase hO₁ hO₂ (fun c => (c.p, c.q))
          (conePairs_perm_of_equiv σ _ fun i => Prod.ext (horders i) ?_)
        have h1 := (hcone i (hpn i)).2
        have h2 := hκ_p _ hdvd i
        rw [Int.cast_sub, sub_eq_zero] at h2
        rw [h2] at h1
        have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp ((hlam_p i).mul_left_cancel h1)
        rw [Nat.mod_eq_of_lt (O₁.cones.get i).hq_lt, Nat.mod_eq_of_lt (hq_lt i)] at h3
        exact h3.symm
      exact ⟨(eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm.symm).mp (he_eq heq), hperm.symm⟩
    · right
      have hdvd := dvd_of_mul_natAbs_dvd (x := κ + lam) hE₁_ne (by
        rw [← dvd_neg]
        convert hscale using 1
        rw [hneg]
        ring)
      have hperm : List.Perm S₂.conePairs S₁.negate.conePairs := by
        rw [conePairs_negate_eq]
        refine perm_of_orientationCover_perm hbase hO₁ hO₂ (fun c => (c.p, c.p - c.q))
          (conePairs_perm_of_equiv σ _ fun i => Prod.ext (horders i) ?_)
        have h1 := (hcone i (hpn i)).2
        have h2 := hκ_p _ hdvd i
        rw [Int.cast_add] at h2
        have h3 : (lam : ZMod (O₁.cones.get i).p) *
            (((O₁.cones.get i).q + (O₂.cones.get (σ i)).q : ℕ) : ZMod (O₁.cones.get i).p) =
            (lam : ZMod (O₁.cones.get i).p) * 0 := by
          rw [Nat.cast_add]
          linear_combination h1 + ((O₂.cones.get (σ i)).q : ZMod (O₁.cones.get i).p) * h2
        have h4 := (ZMod.natCast_eq_zero_iff _ _).mp ((hlam_p i).mul_left_cancel h3)
        have h5 := (O₁.cones.get i).hq_lt
        have h6 := (O₁.cones.get i).hq_pos
        have h7 := hq_lt i
        change (O₂.cones.get (σ i)).q = (O₁.cones.get i).p - (O₁.cones.get i).q
        obtain ⟨r, hr⟩ := h4
        have hr1 : r = 1 := by
          have hr0 : r ≠ 0 := by rintro rfl; omega
          have hr2 : r < 2 := by
            by_contra hge
            have := Nat.mul_le_mul_left (O₁.cones.get i).p (Nat.not_lt.mp hge)
            omega
          omega
        rw [hr1, mul_one] at hr
        omega
      refine ⟨(eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm.symm).mp ?_, hperm.symm⟩
      rw [eulerNumber_negate, he_neg hneg, neg_neg]
  · -- Zero Euler number: compare modulo `d`.
    have he0' : S₂.eulerNumber = 0 := by
      rcases hE with h | h
      · rw [← he_eq h, he0]
      · rw [← neg_eq_zero, ← he_neg h, he0]
    obtain ⟨lam, κ, ⟨lu, hlu⟩, hcone, -⟩ := hfwd' O₁.lcmOrders hd_pos
    have hκ : IsUnit (κ : ZMod O₁.lcmOrders) := by
      rw [ZMod.coe_int_isUnit_iff_isCoprime]
      exact isCoprime_lcmOrders fun i =>
        (ZMod.coe_int_isUnit_iff_isCoprime _ _).mp (hcone i (hdvd₁ i)).1
    obtain ⟨ku, hku⟩ := hκ
    have : NeZero O₁.lcmOrders := ⟨hd_pos.ne'⟩
    refine ⟨hbase, he0, he0', ((lu * ku⁻¹ : (ZMod O₁.lcmOrders)ˣ) : ZMod O₁.lcmOrders).val, ?_, ?_⟩
    · rw [← lcmOrders_orientationCover S₁, ← hO₁]
      exact ZMod.val_coe_unit_coprime _
    · refine perm_of_orientationCover_perm hbase hO₁ hO₂ (fun c => (c.p, _ * c.q % c.p))
        (conePairs_perm_of_equiv σ _ fun i => Prod.ext (horders i) ?_)
      set u := ((lu * ku⁻¹ : (ZMod O₁.lcmOrders)ˣ) : ZMod O₁.lcmOrders).val with hu
      have hu1 : (u : ZMod O₁.lcmOrders) * (κ : ZMod O₁.lcmOrders) = lam := by
        rw [hu, ZMod.natCast_zmod_val, ← hku, ← hlu, ← Units.val_mul, inv_mul_cancel_right]
      have hu2 := congrArg (ZMod.castHom (hdvd₁ i) (ZMod (O₁.cones.get i).p)) hu1
      simp only [map_mul, map_natCast, map_intCast] at hu2
      obtain ⟨hκ_i, h1⟩ := hcone i (hdvd₁ i)
      have h2 : (κ : ZMod (O₁.cones.get i).p) *
          ((O₂.cones.get (σ i)).q : ZMod (O₁.cones.get i).p) =
          κ * ((u * (O₁.cones.get i).q : ℕ) : ZMod (O₁.cones.get i).p) := by
        rw [← h1, ← hu2, Nat.cast_mul]
        ring
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (hκ_i.mul_left_cancel h2)
      rw [Nat.mod_eq_of_lt (hq_lt i)] at h3
      exact h3

/-- **Step 3 (Direct Seifert Symbol Comparison — Orientable & Nonorientable Halving, Subsection 4.3):**
Let `S₁, S₂` be two Seifert symbols with `S₁.base = S₂.base`, and put `O₁ := S₁.orientationCover`,
`O₂ := S₂.orientationCover`. If there is a cone-order bijection `σ : Fin O₁.cones.length ≃ Fin O₂.cones.length`
with `(O₂.cones.get (σ i)).p = (O₁.cones.get i).p` satisfying two-way mod-`n` abelianization
comparisons (`HasOrientableModAbComparison O₁ O₂ σ` and `HasOrientableModAbComparison O₂ O₁ σ.symm`),
then:
1. `S₁.eulerNumber = S₂.eulerNumber ∨ S₁.eulerNumber = -S₂.eulerNumber`,
2. If `S₁.eulerNumber ≠ 0`, then `S₁.DiscreteEquiv S₂`,
3. If `S₁.eulerNumber = 0`, then `S₁.CommonUnitRelated S₂`. -/
theorem seifert_compare_of_orientable_ab_homs
    (S₁ S₂ : SeifertSymbol) (hbase : S₁.base = S₂.base)
    (σ : Fin S₁.orientationCover.cones.length ≃ Fin S₂.orientationCover.cones.length)
    (horders : ∀ i : Fin S₁.orientationCover.cones.length,
      (S₂.orientationCover.cones.get (σ i)).p = (S₁.orientationCover.cones.get i).p)
    (hfwd : HasOrientableModAbComparison S₁.orientationCover S₂.orientationCover σ)
    (hbwd : HasOrientableModAbComparison S₂.orientationCover S₁.orientationCover σ.symm) :
    (S₁.eulerNumber = S₂.eulerNumber ∨ S₁.eulerNumber = -S₂.eulerNumber) ∧
    (S₁.eulerNumber ≠ 0 → S₁.DiscreteEquiv S₂) ∧
    (S₁.eulerNumber = 0 → S₁.CommonUnitRelated S₂) := by
  exact seifert_compare_core S₁ S₂ _ _ rfl rfl hbase σ horders hfwd hbwd

/-! ### Completed homomorphisms and isomorphisms of completions -/

/-- The morphism of completions induced by a homomorphism of discrete groups. -/
private noncomputable def hatMap {A B : Type} [Group A] [Group B] (φ : A →* B) :
    completion (GrpCat.of A) ⟶ completion (GrpCat.of B) :=
  lift (GrpCat.ofHom ((etaHom B).comp φ))

private lemma hatMap_eta {A B : Type} [Group A] [Group B] (φ : A →* B) (x : A) :
    profHom (hatMap φ) (etaHom A x) = etaHom B (φ x) :=
  liftHom_eta ((etaHom B).comp φ) x

private lemma hatMap_surjective {A B : Type} [Group A] [Group B] (φ : A →* B)
    (hφ : Function.Surjective φ) : Function.Surjective (profHom (hatMap φ)) := by
  refine liftHom_surjective ((etaHom B).comp φ) ?_
  rw [DenseRange, MonoidHom.coe_comp, hφ.range_comp]
  exact denseRange_etaHom B

private lemma profHom_inv_hom {A B : ProfiniteGrp.{0}} (e : A ≅ B) (x : A) :
    profHom e.inv (profHom e.hom x) = x :=
  ProfiniteGrp.inv_hom_apply e x

private lemma profHom_hom_inv {A B : ProfiniteGrp.{0}} (e : A ≅ B) (x : B) :
    profHom e.hom (profHom e.inv x) = x :=
  ProfiniteGrp.hom_inv_apply e x

private lemma etaHom_injective {X : Type} [Group X] (hX : IsResiduallyFinite X) :
    Function.Injective (etaHom X) :=
  (etaFn_injective_iff_residuallyFinite (GrpCat.of X)).mpr
    ((isResiduallyFinite_iff_mathlib X).mp hX)

/-- Right exactness: the discrete kernel is dense in the kernel of the completed surjection. -/
private lemma closure_etaHom_ker {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) :
    closure (etaHom A '' (f.ker : Set A)) =
      ((profHom (hatMap f)).ker : Set (completion (GrpCat.of A))) := by
  have hc := continuous_profHom (hatMap f)
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_singleton.preimage hc)
    rintro _ ⟨a, ha, rfl⟩
    change profHom (hatMap f) (etaHom A a) = 1
    rw [hatMap_eta, MonoidHom.mem_ker.mp ha, map_one]
  · intro x hx
    have hx1 : profHom (hatMap f) x = 1 := hx
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hO.preimage (continuous_const_mul x)) (show x * 1 ∈ O by rwa [mul_one])
    have hVo : IsOpen (V.toSubgroup : Set (completion (GrpCat.of A))) := V.isOpen'
    have hVfin : Finite (completion (GrpCat.of A) ⧸ V.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen _ hVo
    have hVidx : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let N : Subgroup A := V.toSubgroup.comap (etaHom A)
    have hNidx : N.FiniteIndex := inferInstance
    have hNn : (N.map f).Normal := (inferInstance : N.Normal).map f hf
    have hNf : (N.map f).FiniteIndex :=
      ⟨fun h0 => hNidx.index_ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ N.index_map_dvd hf))⟩
    obtain ⟨W, -, hWo, hW⟩ := exists_open_normal_comap_eta (N.map f)
    obtain ⟨a, ha1, ha2⟩ := (denseRange_etaHom A).exists_mem_open
      ((hVo.preimage (continuous_const_mul x⁻¹)).inter (hWo.preimage hc))
      ⟨x, by simp, by
        change profHom (hatMap f) x ∈ W
        rw [hx1]; exact W.one_mem⟩
    have ha3 : f a ∈ N.map f := by
      rw [← hW, Subgroup.mem_comap, ← hatMap_eta]
      exact ha2
    obtain ⟨n, hn, hna⟩ := ha3
    refine ⟨etaHom A (a * n⁻¹), ?_, a * n⁻¹, ?_, rfl⟩
    · have h1 : x⁻¹ * etaHom A (a * n⁻¹) ∈ V.toSubgroup := by
        rw [map_mul, map_inv, ← mul_assoc]
        exact mul_mem ha1 (inv_mem hn)
      have h2 : x * (x⁻¹ * etaHom A (a * n⁻¹)) ∈ O := hV h1
      rwa [mul_inv_cancel_left] at h2
    · change f (a * n⁻¹) = 1
      rw [map_mul, map_inv, hna, mul_inv_cancel]

/-! ### Sign actions on closures of cyclic subgroups -/

section SignAction

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]

private lemma conj_eq_self_on_closure {c x : T} (h : x * c * x⁻¹ = c) :
    ∀ y ∈ closure (Subgroup.zpowers c : Set T), x * y * x⁻¹ = y := by
  intro y hy
  have hcl : IsClosed {y : T | x * y * x⁻¹ = y} := isClosed_eq (by fun_prop) continuous_id
  refine closure_minimal ?_ hcl hy
  rintro _ ⟨k, rfl⟩
  change x * c ^ k * x⁻¹ = c ^ k
  rw [← conj_zpow, h]

private lemma conj_eq_inv_on_closure {c x : T} (h : x * c * x⁻¹ = c⁻¹) :
    ∀ y ∈ closure (Subgroup.zpowers c : Set T), x * y * x⁻¹ = y⁻¹ := by
  intro y hy
  have hcl : IsClosed {y : T | x * y * x⁻¹ = y⁻¹} := isClosed_eq (by fun_prop) continuous_inv
  refine closure_minimal ?_ hcl hy
  rintro _ ⟨k, rfl⟩
  change x * c ^ k * x⁻¹ = (c ^ k)⁻¹
  rw [← conj_zpow, h, inv_zpow]

private lemma comm_on_closure {c : T} : ∀ x ∈ closure (Subgroup.zpowers c : Set T),
    ∀ y ∈ closure (Subgroup.zpowers c : Set T), x * y = y * x := by
  intro x hx y hy
  have hcl : IsClosed {x : T | x * c * x⁻¹ = c} := isClosed_eq (by fun_prop) continuous_const
  have hxc : x * c * x⁻¹ = c := by
    refine closure_minimal ?_ hcl hx
    rintro _ ⟨k, rfl⟩
    change c ^ k * c * (c ^ k)⁻¹ = c
    group
  exact mul_inv_eq_iff_eq_mul.mp (conj_eq_self_on_closure hxc y hy)

variable {X : Type*} [Group X] {ψ : X →* T} {h : X}

/-- A sign action on a cyclic subgroup of a dense subgroup extends to the closures. -/
private lemma sign_on_closure (hd : DenseRange ψ)
    (hs : ∀ g : X, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹) (x : T) :
    (∀ y ∈ closure (Subgroup.zpowers (ψ h) : Set T), x * y * x⁻¹ = y) ∨
      ∀ y ∈ closure (Subgroup.zpowers (ψ h) : Set T), x * y * x⁻¹ = y⁻¹ := by
  have hx : x * ψ h * x⁻¹ = ψ h ∨ x * ψ h * x⁻¹ = (ψ h)⁻¹ := by
    refine hd.induction_on (p := fun x => x * ψ h * x⁻¹ = ψ h ∨ x * ψ h * x⁻¹ = (ψ h)⁻¹) x
      ((isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)) fun g => ?_
    simp only [← map_inv, ← map_mul]
    exact (hs g).imp (congrArg ψ) (congrArg ψ)
  exact hx.imp conj_eq_self_on_closure conj_eq_inv_on_closure

end SignAction

private lemma image_ker_eq_zpowers {X B T : Type*} [Group X] [Group B] [Group T] (ψ : X →* T)
    (π : X →* B) {h : X} (hker : h ∈ π.ker) (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k) :
    ψ '' (π.ker : Set X) = (Subgroup.zpowers (ψ h) : Set T) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, rfl⟩ := hgen y hy
    exact ⟨k, (map_zpow ψ h k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨h ^ k, zpow_mem hker k, map_zpow ψ h k⟩

/-- An infinite cyclic kernel, presented by a generator, is isomorphic to `ℤ`. -/
private lemma ker_equiv_int {X B : Type} [Group X] [Group B] (π : X →* B) {h : X}
    (hker : h ∈ π.ker) (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k)
    (hinf : ∀ k : ℤ, h ^ k = 1 → k = 0) : Nonempty (π.ker ≃* Multiplicative ℤ) := by
  let z : Multiplicative ℤ →* π.ker := zpowersHom π.ker ⟨h, hker⟩
  have hz : ∀ k : Multiplicative ℤ, (z k : X) = h ^ k.toAdd := fun k => by simp [z]
  refine ⟨(MulEquiv.ofBijective z ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_one]
    intro k hk
    have h0 := hinf k.toAdd (by rw [← hz, hk, Subgroup.coe_one])
    exact Multiplicative.toAdd.injective h0
  · intro y
    obtain ⟨k, hk⟩ := hgen y.1 y.2
    exact ⟨Multiplicative.ofAdd k, Subtype.ext ((hz _).trans hk.symm)⟩

/-- A group isomorphic to `ℤ` sitting as a kernel has a generator of infinite order. -/
private lemma exists_ker_generator {X B : Type} [Group X] [Group B] (π : X →* B)
    (e : π.ker ≃* Multiplicative ℤ) :
    ∃ h ∈ π.ker, (∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k) ∧ ∀ k : ℤ, h ^ k = 1 → k = 0 := by
  let t : π.ker := e.symm (Multiplicative.ofAdd 1)
  have ht : ∀ k : ℤ, e (t ^ k) = Multiplicative.ofAdd k := fun k => by
    rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨t.1, t.2, fun y hy => ⟨(e ⟨y, hy⟩).toAdd, ?_⟩, fun k hk => ?_⟩
  · have h1 : (⟨y, hy⟩ : π.ker) = t ^ (e ⟨y, hy⟩).toAdd := e.injective (by rw [ht, ofAdd_toAdd])
    exact congrArg Subtype.val h1
  · have h1 : t ^ k = 1 := Subtype.ext hk
    have h2 := ht k
    rw [h1, map_one] at h2
    exact Multiplicative.ofAdd.injective h2.symm

/-- The closed kernel upstairs is `ℤ̂`, transported back from the model extension. -/
private lemma closure_ker_equiv_zhat {G Pi B C : Type} [Group G] [Group Pi] [Group B] [Group C]
    (π : Pi →* B) {h : Pi} (hker : h ∈ π.ker) (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k)
    (hinf : ∀ k : ℤ, h ^ k = 1 → k = 0) (hinj : Function.Injective (subHat π.ker))
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) (u : G →* C)
    (hcl : closure (((profHom Φ.hom).comp (etaHom G)) '' (u.ker : Set G)) =
      closure (Subgroup.zpowers (etaHom Pi h) : Set (completion (GrpCat.of Pi)))) :
    Nonempty (ContinuousMulEquiv (Subgroup.topologicalClosure (u.ker.map (etaHom G)))
      (completion (GrpCat.of (Multiplicative ℤ)))) := by
  have hΦ := continuous_profHom Φ.hom
  have hmem : ∀ x, x ∈ Subgroup.topologicalClosure (u.ker.map (etaHom G)) ↔
      profHom Φ.hom x ∈ (subHat π.ker).range := by
    intro x
    have h1 : ((subHat π.ker).range : Set (completion (GrpCat.of Pi))) =
        profHom Φ.hom '' closure (etaHom G '' (u.ker : Set G)) := by
      rw [subHat_range, Subgroup.topologicalClosure_coe, Subgroup.coe_map,
        image_ker_eq_zpowers (etaHom Pi) π hker hgen, ← hcl, MonoidHom.coe_comp, Set.image_comp,
        hΦ.isClosedMap.closure_image_eq_of_continuous hΦ]
    rw [← SetLike.mem_coe (x := profHom Φ.hom x), h1,
      (Function.LeftInverse.injective (profHom_inv_hom Φ)).mem_set_image]
    rfl
  let κ : completion (GrpCat.of π.ker) →* Subgroup.topologicalClosure (u.ker.map (etaHom G)) :=
    ((profHom Φ.inv).comp (subHat π.ker)).codRestrict _ fun x => (hmem _).mpr (by
      rw [MonoidHom.comp_apply, profHom_hom_inv]
      exact ⟨x, rfl⟩)
  have hκ : Continuous κ :=
    ((continuous_profHom Φ.inv).comp (continuous_subHat π.ker)).subtype_mk _
  obtain ⟨eκ⟩ := nonempty_continuousMulEquiv_of_bijective κ hκ ⟨fun x y hxy =>
      hinj (Function.LeftInverse.injective (profHom_hom_inv Φ) (congrArg Subtype.val hxy)),
    fun y => by
      obtain ⟨x, hx⟩ := (hmem y.1).mp y.2
      refine ⟨x, Subtype.ext ?_⟩
      change profHom Φ.inv (subHat π.ker x) = y.1
      rw [hx, profHom_inv_hom]⟩
  obtain ⟨e⟩ := ker_equiv_int π hker hgen hinf
  obtain ⟨eZ⟩ := nonempty_continuousMulEquiv_of_bijective (isoHat e) (continuous_isoHat e)
    (isoHat_bijective e)
  exact ⟨eκ.symm.trans eZ⟩

private lemma isFinitelyPresented_orbifoldGroup (base : BaseSurface) (orders : List ℕ) :
    Group.IsFinitelyPresented (OrbifoldGroup base orders) := by
  have hgen : Finite (OrbifoldGen base orders.length) := by
    refine Finite.of_surjective (Sum.elim (Sum.elim OrbifoldGen.a OrbifoldGen.surfU)
      (Sum.elim OrbifoldGen.surfV OrbifoldGen.crosscap)) ?_
    rintro (i | j | j | j)
    · exact ⟨Sum.inl (Sum.inl i), rfl⟩
    · exact ⟨Sum.inl (Sum.inr j), rfl⟩
    · exact ⟨Sum.inr (Sum.inl j), rfl⟩
    · exact ⟨Sum.inr (Sum.inr j), rfl⟩
  have hrel : Finite { w : FreeGroup (OrbifoldGen base orders.length) |
      OrbifoldRel base orders w } := by
    refine Set.Finite.subset ((Set.finite_range fun i : Fin orders.length =>
      (FreeGroup.of (OrbifoldGen.a i) : FreeGroup (OrbifoldGen base orders.length)) ^
        orders.get i).union (Set.finite_singleton
          ((List.ofFn fun i : Fin orders.length => FreeGroup.of (OrbifoldGen.a i)).prod *
            orbifoldSurfaceWord base orders.length))) ?_
    rintro _ (i | _)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr rfl
  infer_instance

/-- An open subgroup of `B̂` modelled on the completion of a finite-index subgroup of `B`. -/
private lemma subHat_range_equiv {B Y : Type} [Group B] [Group Y] (U : Subgroup B) [U.FiniteIndex]
    (e : U ≃* Y) :
    Nonempty (ContinuousMulEquiv (subHat U).range (completion (GrpCat.of Y))) := by
  have hρc : Continuous (subHat U).rangeRestrict := (continuous_subHat U).subtype_mk _
  obtain ⟨eρ⟩ := nonempty_continuousMulEquiv_of_bijective _ hρc
    ⟨fun a b hab => subHat_injective U (congrArg Subtype.val hab),
      (subHat U).rangeRestrict_surjective⟩
  obtain ⟨eM⟩ := nonempty_continuousMulEquiv_of_bijective (isoHat e) (continuous_isoHat e)
    (isoHat_bijective e)
  exact ⟨eρ.symm.trans eM⟩

/-- Kernel density for the competitor `G` over the base completion, together with the resulting
description of the closed kernel inside the completion of the model `Pi`. -/
private lemma competitor_kernel_density
    (hPro2 : ProTwoDetectionStmt) (hSurf : SurfaceFiniteCoverInput)
    {G Pi B : Type} [Group G] [Group.FG G] [Group Pi] [Group B]
    (U : Subgroup B) [U.FiniteIndex] (g_cov : ℕ) (hg_cov : 2 ≤ g_cov)
    (hU : Nonempty (U ≃* OrientableSurfaceGroup g_cov))
    (π : Pi →* B) (hπ : Function.Surjective π) {h : Pi} (hker : h ∈ π.ker)
    (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) :
    let f : completion (GrpCat.of G) ⟶ completion (GrpCat.of B) := Φ.hom ≫ hatMap π
    let discreteHom : G →* completion (GrpCat.of B) := (profHom f).comp (etaHom G)
    CategoryTheory.IsIso (lift (GrpCat.ofHom discreteHom.range.subtype)) ∧
    closure (etaHom G '' (discreteHom.ker : Set G)) =
      ((profHom f).ker : Set (completion (GrpCat.of G))) ∧
    closure (((profHom Φ.hom).comp (etaHom G)) '' (discreteHom.ker : Set G)) =
      closure (Subgroup.zpowers (etaHom Pi h) : Set (completion (GrpCat.of Pi))) := by
  intro f discreteHom
  have hp_ker : ((profHom (hatMap π)).ker : Set (completion (GrpCat.of Pi))) =
      closure (Subgroup.zpowers (etaHom Pi h) : Set (completion (GrpCat.of Pi))) := by
    rw [← image_ker_eq_zpowers (etaHom Pi) π hker hgen]
    exact (closure_etaHom_ker π hπ).symm
  have hf_apply : ∀ x, profHom f x = profHom (hatMap π) (profHom Φ.hom x) := fun _ => rfl
  have hf_surj : Function.Surjective (profHom f) := fun z => by
    obtain ⟨y, hy⟩ := hatMap_surjective π hπ z
    exact ⟨profHom Φ.inv y, by rw [hf_apply, profHom_hom_inv]; exact hy⟩
  let c : completion (GrpCat.of G) := profHom Φ.inv (etaHom Pi h)
  have hc : c ∈ (profHom f).ker := by
    rw [MonoidHom.mem_ker, hf_apply, profHom_hom_inv, hatMap_eta, MonoidHom.mem_ker.mp hker,
      map_one]
  have htop : Subgroup.topologicalClosure (Subgroup.closure
      (({c} : Finset (completion (GrpCat.of G))) : Set (completion (GrpCat.of G)))) =
        (profHom f).ker := by
    rw [Finset.coe_singleton]
    apply le_antisymm
    · refine Subgroup.topologicalClosure_minimal _ ?_
        (isClosed_singleton.preimage (continuous_profHom f))
      rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact hc
    · intro x hx
      have h1 : profHom Φ.hom x ∈ ((profHom (hatMap π)).ker : Set (completion (GrpCat.of Pi))) := hx
      rw [hp_ker] at h1
      have h2 := image_closure_subset_closure_image (continuous_profHom Φ.inv) ⟨_, h1, rfl⟩
      rw [profHom_inv_hom] at h2
      refine closure_mono ?_ h2
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      change profHom Φ.inv (etaHom Pi h ^ k) ∈ Subgroup.closure {c}
      rw [map_zpow]
      exact zpow_mem (Subgroup.subset_closure (Set.mem_singleton c)) k
  obtain ⟨eU⟩ := hU
  obtain ⟨-, hiso, hcl⟩ := thm_kernel_density_from_pro2 hPro2 G (completion (GrpCat.of B)) f
    hf_surj ⟨{c}, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc, htop⟩
    (.surface g_cov hg_cov) (fun _ => hSurf) (subHat U).range (isOpen_subHat_range U)
    (subHat_range_equiv U eU)
  refine ⟨hiso, hcl, ?_⟩
  have hΦ := continuous_profHom Φ.hom
  rw [MonoidHom.coe_comp, Set.image_comp, hΦ.isClosedMap.closure_image_eq_of_continuous hΦ,
    ← hp_ker]
  refine (congrArg _ hcl).trans (Set.Subset.antisymm ?_ fun y hy => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · refine ⟨profHom Φ.inv y, ?_, profHom_hom_inv Φ y⟩
    change profHom (hatMap π) (profHom Φ.hom (profHom Φ.inv y)) = 1
    rw [profHom_hom_inv]
    exact hy

/-- **Step 4 (Hyperbolic-Base Competitor Recognition & Seifert Realization, Subsection 4.2, Hyperbolic base):**
Let `Π` be a finitely generated extension `1 → ⟨hPi⟩ ≅ ℤ → Π → B → 1` with sign action over a
finitely presented base `B` having a finite-index subgroup `U ≃* OrientableSurfaceGroup g_cov`
(`2 ≤ g_cov`), whose profinite completion `completion Π` is torsion-free.
Let `G` be finitely generated and residually finite with `Φ : completion G ≅ completion Π`.
Put `f := Φ.hom ≫ πPî : completion G ⟶ completion B`, `A := (f ∘ η_G).range ≤ completion B`,
`K := (f ∘ η_G).ker ≤ G`.
Assuming ONLY `ProTwoDetectionStmt` (Lemma 2.2) and `SurfaceFiniteCoverInput`:
1. `CategoryTheory.IsIso (lift (GrpCat.ofHom A.subtype))` (`completion A ≅ completion B`),
2. `closure (etaFn G '' K) = (profHom f).ker`,
3. `G` is torsion-free,
4. For ANY orbifold presentation `B' = OrbifoldGroup base' orders'` (`∀ p ∈ orders', 1 < p`)
   with a finite-index positive-genus surface subgroup `U' ≃* OrientableSurfaceGroup g'` (`1 ≤ g'`)
   and isomorphism `eA : A ≃* B'` (from `[GoelCoc Thm 1.1]` or `[GoelNEC Thm A, Prop 8.3]`)
   whose base orientation character matches the conjugation action of `G` on `K`:
   `Nonempty (K ≃* Multiplicative ℤ)` AND there exists a normalized `S' : SeifertSymbol` with
   `S'.base = base'`, `S'.cones.map (·.p) = orders'`, and `Nonempty (G ≃* SeifertGroup S')`! -/
theorem hyperbolic_seifert_recognition_step
    (hPro2 : ProTwoDetectionStmt)
    (hSurf : SurfaceFiniteCoverInput)
    (B : Type) [Group B] [Group.IsFinitelyPresented B]
    (U : Subgroup B) [U.FiniteIndex]
    (g_cov : ℕ) (hg_cov : 2 ≤ g_cov)
    (hU : Nonempty (U ≃* OrientableSurfaceGroup g_cov))
    (Pi : Type) [Group Pi] [Group.FG Pi]
    (πPi : Pi →* B) (hπPi : Function.Surjective πPi)
    (hPi : Pi) (hhPi_ker : hPi ∈ πPi.ker)
    (hhPi_gen : ∀ y ∈ πPi.ker, ∃ k : ℤ, y = hPi ^ k)
    (hhPi_inf : ∀ k : ℤ, hPi ^ k = 1 → k = 0)
    (hsignPi : ∀ x : Pi, x * hPi * x⁻¹ = hPi ∨ x * hPi * x⁻¹ = hPi⁻¹)
    (hPiHat_tf : ∀ (x : completion (GrpCat.of Pi)) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (G : Type) [Group G] [Group.FG G] (hG_RF : IsResiduallyFinite G)
    (Φ : completion (GrpCat.of G) ≅ completion (GrpCat.of Pi)) :
    let f : completion (GrpCat.of G) ⟶ completion (GrpCat.of B) :=
      Φ.hom ≫ ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom πPi)
    let discreteHom : G →* completion (GrpCat.of B) := (profHom f).comp (eta (GrpCat.of G)).hom
    let A : Subgroup (completion (GrpCat.of B)) := discreteHom.range
    CategoryTheory.IsIso (lift (GrpCat.ofHom A.subtype)) ∧
    closure (etaFn (GrpCat.of G) '' (discreteHom.ker : Set G)) =
      ((profHom f).ker : Set (completion (GrpCat.of G))) ∧
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
    (∀ (base' : BaseSurface) (orders' : List ℕ), (∀ p ∈ orders', 1 < p) →
      (∀ i : Fin orders'.length,
        orderOf (PresentedGroup.of (.a i) : OrbifoldGroup base' orders') = orders'.get i) →
      ∀ (U' : Subgroup (OrbifoldGroup base' orders')) [U'.FiniteIndex]
        (g' : ℕ), 1 ≤ g' → Nonempty (U' ≃* OrientableSurfaceGroup g') →
      ∀ (eA : A ≃* OrbifoldGroup base' orders'),
        let π' : G →* OrbifoldGroup base' orders' := eA.toMonoidHom.comp discreteHom.rangeRestrict
        (∀ (g : G) (y : G), y ∈ discreteHom.ker →
          (∀ j : Fin orders'.length, π' g = PresentedGroup.of (.a j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.orientGenus, π' g = PresentedGroup.of (.surfU j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.orientGenus, π' g = PresentedGroup.of (.surfV j) → g * y * g⁻¹ = y) ∧
          (∀ j : Fin base'.crosscapCount, π' g = PresentedGroup.of (.crosscap j) → g * y * g⁻¹ = y⁻¹)) →
        Nonempty (discreteHom.ker ≃* Multiplicative ℤ) ∧
        ∃ S' : SeifertSymbol,
          S'.base = base' ∧
          S'.cones.map (·.p) = orders' ∧
          ∃ e : G ≃* SeifertGroup S',
            discreteHom.ker.map e.toMonoidHom =
              Subgroup.zpowers (PresentedGroup.of (.h : SeifertGen S'))) := by
  intro f discreteHom A
  obtain ⟨hiso, hcl, hclPi⟩ := competitor_kernel_density hPro2 hSurf U g_cov hg_cov hU πPi hπPi
    hhPi_ker hhPi_gen Φ
  -- the competitor as a dense subgroup of the completion of `Pi`
  let ψ : G →* completion (GrpCat.of Pi) := (profHom Φ.hom).comp (etaHom G)
  have hψ_inj : Function.Injective ψ :=
    (Function.LeftInverse.injective (profHom_inv_hom Φ)).comp (etaHom_injective hG_RF)
  have htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1 := fun g n hn hg =>
    hψ_inj ((hPiHat_tf (ψ g) n hn (by rw [← map_pow, hg, map_one])).trans (map_one ψ).symm)
  refine ⟨hiso, hcl, htf, ?_⟩
  intro base' orders' horders' hexact U' _ g' hg' hU' eA π' hact
  have hπ'_surj : Function.Surjective π' :=
    eA.surjective.comp discreteHom.rangeRestrict_surjective
  have hker : π'.ker = discreteHom.ker :=
    (MonoidHom.ker_mulEquiv_comp discreteHom.rangeRestrict eA).trans
      discreteHom.ker_rangeRestrict
  have hclπ' : closure (ψ '' (π'.ker : Set G)) =
      closure (Subgroup.zpowers (etaHom Pi hPi) : Set (completion (GrpCat.of Pi))) := by
    rw [hker]
    exact hclPi
  have hψ_ker : ∀ x ∈ π'.ker, ψ x ∈
      closure (Subgroup.zpowers (etaHom Pi hPi) : Set (completion (GrpCat.of Pi))) :=
    fun x hx => hclπ' ▸ subset_closure ⟨x, hx, rfl⟩
  have hsign : ∀ g : G,
      (∀ x ∈ π'.ker, g * x * g⁻¹ = x) ∨ (∀ x ∈ π'.ker, g * x * g⁻¹ = x⁻¹) := fun g =>
    (sign_on_closure (denseRange_etaHom Pi) hsignPi (ψ g)).imp
      (fun hg x hx => hψ_inj (by simpa only [map_mul, map_inv] using hg _ (hψ_ker x hx)))
      (fun hg x hx => hψ_inj (by simpa only [map_mul, map_inv] using hg _ (hψ_ker x hx)))
  -- the closed kernel upstairs is the completion of `ℤ`
  have hPi_sub : Function.Injective (subHat πPi.ker) :=
    (lem_cyclic_kernel_unconditional πPi hπPi
      (fun x hx y hy => by
        obtain ⟨m, rfl⟩ := hhPi_gen x hx
        obtain ⟨n, rfl⟩ := hhPi_gen y hy
        exact zpow_mul_comm hPi m n)
      (fun g => (hsignPi g).imp
        (fun hg x hx => by obtain ⟨m, rfl⟩ := hhPi_gen x hx; rw [← conj_zpow, hg])
        (fun hg x hx => by obtain ⟨m, rfl⟩ := hhPi_gen x hx; rw [← conj_zpow, hg, inv_zpow]))
      U (Or.inr ⟨g_cov, by omega, hU⟩)).2.2.1
  have hfp := isFinitelyPresented_orbifoldGroup base' orders'
  obtain ⟨-, -, -, hZ⟩ := lem_cyclic_kernel_unconditional π' hπ'_surj
    (fun x hx y hy => hψ_inj (by
      rw [map_mul, map_mul]
      exact comm_on_closure _ (hψ_ker x hx) _ (hψ_ker y hy)))
    hsign U' (Or.inr ⟨g', hg', hU'⟩)
  obtain ⟨eG⟩ := hZ (closure_ker_equiv_zhat πPi hhPi_ker hhPi_gen hhPi_inf hPi_sub Φ π' hclπ')
  obtain ⟨z, hz_ker, hz_gen, hz_inf⟩ := exists_ker_generator π' eG
  have hz : z ∈ discreteHom.ker := hker ▸ hz_ker
  obtain ⟨S', hbase', hord', e, hez⟩ :=
    realize_seifert_presentation_of_torsion_free base' orders' horders' hexact G htf π' hπ'_surj
      z hz_ker hz_gen hz_inf (fun i g hg => (hact g z hz).1 i hg)
      (fun j g hg => (hact g z hz).2.1 j hg) (fun j g hg => (hact g z hz).2.2.1 j hg)
      (fun j g hg => (hact g z hz).2.2.2 j hg)
  refine ⟨⟨(MulEquiv.subgroupCongr hker).symm.trans eG⟩, S', hbase', hord', e, ?_⟩
  ext w
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := hz_gen x (hker.symm ▸ hx)
    exact ⟨k, by rw [map_zpow, hez]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨z ^ k, hker ▸ Subgroup.zpow_mem _ hz_ker k, by rw [map_zpow, hez]⟩

end BridsonSeifertProfinite.Proofs
