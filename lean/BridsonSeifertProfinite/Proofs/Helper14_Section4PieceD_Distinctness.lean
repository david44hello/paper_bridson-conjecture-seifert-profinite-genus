-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper3_Section4RealizeAndScale
public import BridsonSeifertProfinite.Proofs.Section4Main
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical

/-! ### Helper 14: Section 4 Piece D (Circle Rotation Conjugacy, D1+D2 Distinctness, Proposition 4.3)

Proves the complete "no further identifications" theorem (Subsection 4.3, distinctness) AND Proposition 4.3
(Section 4, Proposition 4.3) without assuming "geometric isomorphism":
1. Concrete group `CircleHomeoLift` of lifted circle homeomorphisms with orientation sign
   `CircleHomeoLift.sign` and rotation number `CircleHomeoLift.rotationNumber` (from Mathlib's
   `CircleDeg1Lift.translationNumber`), proving unconditionally that conjugation by `h` preserves
   rotation numbers if `h.isOriPres = true` and negates them if `h.isOriPres = false`.
2. Piece D1 (pure algebra): geometric base isomorphism + fibre preservation ⇒ `S.DiscreteEquiv S'`.
3. Piece D2 (geometry + D1): for symbols with the same base and Euler number zero,
   `Nonempty (SeifertGroup S ≃* SeifertGroup S') → S.DiscreteEquiv S'`, from the hypotheses listed
   at `seifert_discreteEquiv_of_iso_piece_D`.
4. Full Proposition 4.3 (`prop_nonorientable_example_from_piece_D`). -/

/-! ### 1. Lifted Circle Homeomorphisms and Rotation-Number Conjugacy -/

/-- A homeomorphism `h : ℝ ≃ₜ ℝ` lifting a homeomorphism of `ℝ / ℤ`: either orientation-preserving
(`Monotone` and `h (x + 1) = h x + 1`) or orientation-reversing (`Antitone` and `h (x + 1) = h x - 1`). -/
@[ext]
structure CircleHomeoLift where
  toHomeomorph : ℝ ≃ₜ ℝ
  isOriPres : Bool
  mono_or_anti : if isOriPres then Monotone toHomeomorph else Antitone toHomeomorph
  map_add_one' : ∀ x : ℝ,
    toHomeomorph (x + 1) = if isOriPres then toHomeomorph x + 1 else toHomeomorph x - 1

/-- Orientation sign `+1` or `-1` of a lifted circle homeomorphism. -/
def CircleHomeoLift.sign (h : CircleHomeoLift) : ℤˣ :=
  if h.isOriPres then 1 else -1

/-- Convert an orientation-preserving `CircleHomeoLift` to a `CircleDeg1Lift`. -/
def CircleHomeoLift.toDeg1Lift (h : CircleHomeoLift)
    (hpos : h.isOriPres = true) : CircleDeg1Lift where
  toFun := h.toHomeomorph
  monotone' := by simpa [hpos] using h.mono_or_anti
  map_add_one' := fun x => by simpa [hpos] using h.map_add_one' x

/-- Rotation number in `AddCircle (1 : ℝ)` of an orientation-preserving lifted circle homeomorphism. -/
noncomputable def CircleHomeoLift.rotationNumber (h : CircleHomeoLift)
    (hpos : h.isOriPres = true) : AddCircle (1 : ℝ) :=
  ((h.toDeg1Lift hpos).translationNumber : AddCircle (1 : ℝ))

private lemma monotone_symm_of_monotone (e : ℝ ≃ₜ ℝ) (hm : Monotone e) : Monotone e.symm := by
  intro x y hxy
  by_contra hlt
  have h1 : e.symm y < e.symm x := lt_of_not_ge hlt
  have h2 : e (e.symm y) ≤ e (e.symm x) := hm h1.le
  rw [e.apply_symm_apply, e.apply_symm_apply] at h2
  have heq : y = x := le_antisymm h2 hxy
  subst heq
  exact lt_irrefl _ h1

private lemma antitone_symm_of_antitone (e : ℝ ≃ₜ ℝ) (ha : Antitone e) : Antitone e.symm := by
  intro x y hxy
  by_contra hlt
  have h1 : e.symm x < e.symm y := lt_of_not_ge hlt
  have h2 : e (e.symm y) ≤ e (e.symm x) := ha h1.le
  rw [e.apply_symm_apply, e.apply_symm_apply] at h2
  have heq : y = x := le_antisymm h2 hxy
  subst heq
  exact lt_irrefl _ h1

/-- Group structure on `CircleHomeoLift` (composition of homeomorphisms of `ℝ`). -/
instance instGroupCircleHomeoLift : Group CircleHomeoLift where
  mul f g :=
    { toHomeomorph := g.toHomeomorph.trans f.toHomeomorph
      isOriPres := (f.isOriPres == g.isOriPres)
      mono_or_anti := by
        have hf := f.mono_or_anti
        have hg := g.mono_or_anti
        cases hfb : f.isOriPres <;> cases hgb : g.isOriPres <;> simp [hfb, hgb] at hf hg ⊢
        · intro x y hxy; exact hf (hg hxy)
        · intro x y hxy; exact hf (hg hxy)
        · intro x y hxy; exact hf (hg hxy)
        · intro x y hxy; exact hf (hg hxy)
      map_add_one' := fun x => by
        change f.toHomeomorph (g.toHomeomorph (x + 1)) = _
        have hg := g.map_add_one' x
        have hf_add : ∀ y : ℝ, f.toHomeomorph (y + 1) =
            if f.isOriPres then f.toHomeomorph y + 1 else f.toHomeomorph y - 1 := f.map_add_one'
        have hf_sub : ∀ y : ℝ, f.toHomeomorph (y - 1) =
            if f.isOriPres then f.toHomeomorph y - 1 else f.toHomeomorph y + 1 := fun y => by
          have h1 := f.map_add_one' (y - 1)
          rw [sub_add_cancel] at h1
          cases hfb : f.isOriPres <;> simp [hfb] at h1 ⊢ <;> linarith
        cases hfb : f.isOriPres <;> cases hgb : g.isOriPres <;>
          simp [hgb] at hg ⊢ <;> rw [hg]
        · simpa [hfb] using hf_sub (g.toHomeomorph x)
        · simpa [hfb] using hf_add (g.toHomeomorph x)
        · simpa [hfb] using hf_sub (g.toHomeomorph x)
        · simpa [hfb] using hf_add (g.toHomeomorph x) }
  one :=
    { toHomeomorph := Homeomorph.refl ℝ
      isOriPres := true
      mono_or_anti := by simpa using monotone_id
      map_add_one' := fun _ => by simp }
  inv f :=
    { toHomeomorph := f.toHomeomorph.symm
      isOriPres := f.isOriPres
      mono_or_anti := by
        have hf := f.mono_or_anti
        cases hfb : f.isOriPres <;> simp [hfb] at hf ⊢
        · exact antitone_symm_of_antitone f.toHomeomorph hf
        · exact monotone_symm_of_monotone f.toHomeomorph hf
      map_add_one' := fun y => by
        apply f.toHomeomorph.injective
        rw [f.toHomeomorph.apply_symm_apply]
        cases hfb : f.isOriPres
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := f.map_add_one' (f.toHomeomorph.symm y - 1)
          rw [sub_add_cancel, f.toHomeomorph.apply_symm_apply] at h1
          simp only [hfb, Bool.false_eq_true, ↓reduceIte] at h1
          linarith
        · simp only [↓reduceIte]
          have h1 := f.map_add_one' (f.toHomeomorph.symm y)
          rw [f.toHomeomorph.apply_symm_apply] at h1
          simp only [hfb, ↓reduceIte] at h1
          exact h1.symm }
  mul_assoc a b c := by
    apply CircleHomeoLift.ext
    · ext x; rfl
    · change ((a.isOriPres == b.isOriPres) == c.isOriPres) =
        (a.isOriPres == (b.isOriPres == c.isOriPres))
      cases a.isOriPres <;> cases b.isOriPres <;> cases c.isOriPres <;> rfl
  one_mul a := by
    apply CircleHomeoLift.ext
    · ext x; rfl
    · change (true == a.isOriPres) = a.isOriPres
      cases a.isOriPres <;> rfl
  mul_one a := by
    apply CircleHomeoLift.ext
    · ext x; rfl
    · change (a.isOriPres == true) = a.isOriPres
      cases a.isOriPres <;> rfl
  inv_mul_cancel a := by
    apply CircleHomeoLift.ext
    · ext x; exact a.toHomeomorph.symm_apply_apply x
    · change (a.isOriPres == a.isOriPres) = true
      cases a.isOriPres <;> rfl

/-- Integer translations inside `CircleHomeoLift` (`x ↦ x + n`). -/
def circleIntTrans (n : ℤ) : CircleHomeoLift where
  toHomeomorph := Homeomorph.addRight (n : ℝ)
  isOriPres := true
  mono_or_anti := by
    simp only [↓reduceIte]
    intro x y hxy
    change x + (n : ℝ) ≤ y + (n : ℝ)
    linarith
  map_add_one' := fun x => by
    simp only [↓reduceIte]
    change (x + 1) + (n : ℝ) = (x + (n : ℝ)) + 1
    ring

private lemma circleHomeoLift_rotationNumber_congr {f g : CircleHomeoLift} (hfg : f = g)
    (hf : f.isOriPres = true) (hg : g.isOriPres = true) :
    f.rotationNumber hf = g.rotationNumber hg := by
  subst hfg; rfl

private lemma circleHomeoLift_isOriPres_mul {f g : CircleHomeoLift}
    (hf : f.isOriPres = true) (hg : g.isOriPres = true) : (f * g).isOriPres = true := by
  change (f.isOriPres == g.isOriPres) = true
  rw [hf, hg]; rfl

private lemma circleHomeoLift_toDeg1Lift_mul {f g : CircleHomeoLift}
    (hf : f.isOriPres = true) (hg : g.isOriPres = true) (hfg : (f * g).isOriPres = true) :
    (f * g).toDeg1Lift hfg = f.toDeg1Lift hf * g.toDeg1Lift hg :=
  CircleDeg1Lift.ext fun _ => rfl

private lemma circleHomeoLift_isOriPres_conj (h f : CircleHomeoLift) (hf : f.isOriPres = true) :
    (h * f * h⁻¹).isOriPres = true := by
  change ((h.isOriPres == f.isOriPres) == h.isOriPres) = true
  rw [hf]; cases h.isOriPres <;> rfl

/-- The conjugate `x ↦ -g (-x)` of a degree one lift by the reflection `x ↦ -x`. -/
private def negConjLift (g : CircleDeg1Lift) : CircleDeg1Lift where
  toFun x := -g (-x)
  monotone' := fun x y hxy => neg_le_neg (g.monotone (neg_le_neg hxy))
  map_add_one' := fun x => by
    have h1 := g.map_add_one (-(x + 1))
    have h2 : -(x + 1) + 1 = -x := by ring
    rw [h2] at h1
    linarith

private lemma negConjLift_apply (g : CircleDeg1Lift) (x : ℝ) : negConjLift g x = -g (-x) := rfl

private lemma negConjLift_pow_zero (g : CircleDeg1Lift) (n : ℕ) :
    (negConjLift g ^ n) 0 = -(g ^ n) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', CircleDeg1Lift.mul_apply, ih, negConjLift_apply,
      neg_neg, CircleDeg1Lift.mul_apply]

private lemma translationNumber_negConjLift (g : CircleDeg1Lift) :
    (negConjLift g).translationNumber = -g.translationNumber := by
  refine CircleDeg1Lift.translationNumber_eq_of_tendsto₀ _ ?_
  refine g.tendsto_translation_number₀.neg.congr fun n => ?_
  rw [← CircleDeg1Lift.coe_pow, negConjLift_pow_zero, neg_div]

/-- The degree one lift `x ↦ -h x` attached to an orientation-reversing `h`. -/
private def CircleHomeoLift.reflectLift (h : CircleHomeoLift) (hneg : h.isOriPres = false) :
    CircleDeg1Lift where
  toFun x := -h.toHomeomorph x
  monotone' := by
    have ha := h.mono_or_anti
    simp only [hneg, Bool.false_eq_true, ↓reduceIte] at ha
    exact fun x y hxy => neg_le_neg (ha hxy)
  map_add_one' := fun x => by
    have ha := h.map_add_one' x
    simp only [hneg, Bool.false_eq_true, ↓reduceIte] at ha
    rw [ha]; ring

/-- **Step 1 (Unconditional Rotation-Number Conjugacy Law on `CircleHomeoLift`):** -/
theorem circleHomeoLift_rotationNumber_conj
    (h f : CircleHomeoLift) (hf : f.isOriPres = true) :
    ∃ (hconj : (h * f * h⁻¹).isOriPres = true),
      (h * f * h⁻¹).rotationNumber hconj =
        (if h.isOriPres then (1 : ℤ) else -1) • f.rotationNumber hf := by
  have hconj := circleHomeoLift_isOriPres_conj h f hf
  refine ⟨hconj, ?_⟩
  have happ : ∀ x : ℝ, (h * f * h⁻¹).toHomeomorph (h.toHomeomorph x) =
      h.toHomeomorph (f.toHomeomorph x) := fun x => by
    change h.toHomeomorph (f.toHomeomorph (h.toHomeomorph.symm (h.toHomeomorph x))) = _
    rw [h.toHomeomorph.symm_apply_apply]
  unfold CircleHomeoLift.rotationNumber
  cases hb : h.isOriPres with
  | true =>
    have hsemi : SemiconjBy (h.toDeg1Lift hb) (f.toDeg1Lift hf)
        ((h * f * h⁻¹).toDeg1Lift hconj) :=
      CircleDeg1Lift.ext fun x => (happ x).symm
    rw [CircleDeg1Lift.translationNumber_eq_of_semiconjBy hsemi]
    simp
  | false =>
    have hsemi : SemiconjBy (h.reflectLift hb) (f.toDeg1Lift hf)
        (negConjLift ((h * f * h⁻¹).toDeg1Lift hconj)) := by
      refine CircleDeg1Lift.ext fun x => ?_
      change -h.toHomeomorph (f.toHomeomorph x) =
        -(h * f * h⁻¹).toHomeomorph (- -h.toHomeomorph x)
      rw [neg_neg, happ]
    have hτ := CircleDeg1Lift.translationNumber_eq_of_semiconjBy hsemi
    rw [translationNumber_negConjLift] at hτ
    rw [hτ]
    simp

private lemma circleHomeoLift_translationNumber_mul {f g : CircleHomeoLift}
    (hf : f.isOriPres = true) (hg : g.isOriPres = true) (hfg : (f * g).isOriPres = true)
    (hcomm : f * g = g * f) :
    ((f * g).toDeg1Lift hfg).translationNumber =
      (f.toDeg1Lift hf).translationNumber + (g.toDeg1Lift hg).translationNumber := by
  rw [circleHomeoLift_toDeg1Lift_mul hf hg hfg]
  refine CircleDeg1Lift.translationNumber_mul_of_commute (CircleDeg1Lift.ext fun x => ?_)
  exact congrArg (fun k : CircleHomeoLift => k.toHomeomorph x) hcomm

private lemma circleHomeoLift_translationNumber_zpow
    (f : CircleHomeoLift) (hf : f.isOriPres = true) (k : ℤ) :
    ∃ (hfk : (f ^ k).isOriPres = true),
      ((f ^ k).toDeg1Lift hfk).translationNumber = k * (f.toDeg1Lift hf).translationNumber := by
  induction k using Int.induction_on with
  | zero =>
    refine ⟨rfl, ?_⟩
    have h1 : (f ^ (0 : ℤ)).toDeg1Lift rfl = 1 := CircleDeg1Lift.ext fun _ => rfl
    rw [h1, CircleDeg1Lift.translationNumber_one, Int.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨hn, hτ⟩ := ih
    have hsucc : f ^ ((n : ℤ) + 1) = f ^ (n : ℤ) * f := zpow_add_one f n
    rw [hsucc]
    refine ⟨circleHomeoLift_isOriPres_mul hn hf, ?_⟩
    rw [circleHomeoLift_translationNumber_mul hn hf _ (Commute.zpow_self f n).eq, hτ]
    push_cast; ring
  | pred n ih =>
    obtain ⟨hn, hτ⟩ := ih
    have hinv : f⁻¹.isOriPres = true := hf
    have hpred : f ^ (-(n : ℤ) - 1) = f ^ (-(n : ℤ)) * f⁻¹ := zpow_sub_one f _
    rw [hpred]
    refine ⟨circleHomeoLift_isOriPres_mul hn hinv, ?_⟩
    have hzero : (f.toDeg1Lift hf).translationNumber + (f⁻¹.toDeg1Lift hinv).translationNumber =
        0 := by
      have hcan : (f * f⁻¹).isOriPres = true := circleHomeoLift_isOriPres_mul hf hinv
      rw [← circleHomeoLift_translationNumber_mul hf hinv hcan (by group)]
      have h1 : (f * f⁻¹).toDeg1Lift hcan = 1 :=
        CircleDeg1Lift.ext fun x => f.toHomeomorph.apply_symm_apply x
      rw [h1, CircleDeg1Lift.translationNumber_one]
    rw [circleHomeoLift_translationNumber_mul hn hinv _
      ((Commute.refl f).inv_right.zpow_left _).eq, hτ]
    push_cast; linarith

theorem circleHomeoLift_rotationNumber_zpow
    (f : CircleHomeoLift) (hf : f.isOriPres = true) (k : ℤ) :
    ∃ (hfk : (f ^ k).isOriPres = true),
      (f ^ k).rotationNumber hfk = k • f.rotationNumber hf := by
  obtain ⟨hfk, hτ⟩ := circleHomeoLift_translationNumber_zpow f hf k
  refine ⟨hfk, ?_⟩
  unfold CircleHomeoLift.rotationNumber
  rw [hτ, ← AddCircle.coe_zsmul, zsmul_eq_mul]

theorem circleHomeoLift_rotationNumber_mul_int
    (f : CircleHomeoLift) (hf : f.isOriPres = true) (n : ℤ) :
    ∃ (hfn : (f * circleIntTrans n).isOriPres = true),
      (f * circleIntTrans n).rotationNumber hfn = f.rotationNumber hf := by
  have hn : (circleIntTrans n).isOriPres = true := rfl
  refine ⟨circleHomeoLift_isOriPres_mul hf hn, ?_⟩
  have hcomm : f * circleIntTrans n = circleIntTrans n * f := by
    apply CircleHomeoLift.ext
    · ext x
      exact (f.toDeg1Lift hf).map_add_int x n
    · change (f.isOriPres == true) = (true == f.isOriPres)
      rw [hf]
  have htrans : ((circleIntTrans n).toDeg1Lift hn).translationNumber = n := by
    refine CircleDeg1Lift.translationNumber_of_eq_add_int _ (x := 0) ?_
    rfl
  unfold CircleHomeoLift.rotationNumber
  rw [circleHomeoLift_translationNumber_mul hf hn _ hcomm, htrans, AddCircle.coe_add,
    AddCircle.coe_eq_zero_iff (x := (n : ℝ)) (1 : ℝ) |>.mpr ⟨n, by simp⟩, add_zero]

/-! ### 2. Base Orbifold Group, Orientation Character, and Canonical Projection -/

/-- Base orbifold group of a Seifert symbol `S`. -/
abbrev SeifertBaseGroup (S : SeifertSymbol) : Type :=
  OrbifoldGroup S.base (S.cones.map (·.p))

/-- Regular fibre generator `h` in `SeifertGroup S`. -/
def seifertFibreGen (S : SeifertSymbol) : SeifertGroup S :=
  PresentedGroup.of (.h : SeifertGen S)

/-- `i`-th cone generator `a_i` in `SeifertBaseGroup S`. -/
def seifertBaseConeGen (S : SeifertSymbol) (i : Fin S.cones.length) : SeifertBaseGroup S :=
  PresentedGroup.of (.a (i.cast (List.length_map _).symm))

/-- Orientation character `ε : OrbifoldGroup base orders →* ℤˣ` sending crosscap generators to `-1`
and all cone / orientable surface generators to `+1`. -/
def orbifoldOrientationChar (base : BaseSurface) (orders : List ℕ) :
    OrbifoldGroup base orders →* ℤˣ :=
  PresentedGroup.toGroup (f := fun g : OrbifoldGen base orders.length =>
    match g with
    | .crosscap _ => -1
    | _ => 1) (by
    rintro r hr
    cases hr with
    | conePow i => simp
    | surfRel =>
      simp only [map_mul, orbifoldSurfaceWord, map_list_prod, List.map_ofFn, Function.comp_def,
        map_inv, map_pow]
      have h1 : ∀ l : List ℤˣ, (∀ x ∈ l, x = 1) → l.prod = 1 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.prod_cons, hl a (by simp), one_mul]
          exact ih fun x hx => hl x (by simp [hx])
      rw [h1 _ (by intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; simp),
          h1 _ (by intro x hx; rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; simp),
          h1 _ (by intro x hx; rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; simp)]
      simp)

/-- Canonical base projection `SeifertGroup S →* SeifertBaseGroup S` killing `h`. -/
def seifertBaseProj (S : SeifertSymbol) : SeifertGroup S →* SeifertBaseGroup S :=
  PresentedGroup.toGroup (f := fun g : SeifertGen S =>
    match g with
    | .h => 1
    | .a i => seifertBaseConeGen S i
    | .surfU j => PresentedGroup.of (.surfU j)
    | .surfV j => PresentedGroup.of (.surfV j)
    | .crosscap j => PresentedGroup.of (.crosscap j)) (by
    rintro r hr
    cases hr with
    | coneComm i => simp
    | conePow i =>
      simp only [map_mul, map_pow, map_zpow, FreeGroup.lift_apply_of, one_zpow, mul_one]
      have hrel := PresentedGroup.one_of_mem
        (rels := { r : FreeGroup (OrbifoldGen S.base (S.cones.map (·.p)).length) |
          OrbifoldRel S.base (S.cones.map (·.p)) r })
        (OrbifoldRel.conePow (i.cast (List.length_map _).symm))
      change (PresentedGroup.of (rels := { r | OrbifoldRel S.base (S.cones.map (·.p)) r })
        (.a (i.cast (List.length_map _).symm))) ^ (S.cones.get i).p = 1
      simpa [PresentedGroup.of, List.get_eq_getElem] using hrel
    | surfUComm j => simp
    | surfVComm j => simp
    | crosscapInv j => simp
    | surfRel =>
      have hrel := PresentedGroup.one_of_mem
        (rels := { r : FreeGroup (OrbifoldGen S.base (S.cones.map (·.p)).length) |
          OrbifoldRel S.base (S.cones.map (·.p)) r })
        (OrbifoldRel.surfRel (base := S.base) (orders := S.cones.map (·.p)))
      let toBase : SeifertGen S → SeifertBaseGroup S := fun g =>
        match g with
        | .h => 1
        | .a i => seifertBaseConeGen S i
        | .surfU j => PresentedGroup.of (.surfU j)
        | .surfV j => PresentedGroup.of (.surfV j)
        | .crosscap j => PresentedGroup.of (.crosscap j)
      change FreeGroup.lift toBase
        ((List.ofFn fun i : Fin S.cones.length => FreeGroup.of (.a i)).prod *
          seifertSurfaceWord S * (FreeGroup.of .h) ^ (-S.b)) = 1
      rw [map_mul, map_zpow, FreeGroup.lift_apply_of]
      change FreeGroup.lift toBase
        ((List.ofFn fun i : Fin S.cones.length => FreeGroup.of (.a i)).prod *
          seifertSurfaceWord S) * (1 : SeifertBaseGroup S) ^ (-S.b) = 1
      rw [one_zpow, mul_one]
      have hprod : FreeGroup.lift toBase
          ((List.ofFn fun i : Fin S.cones.length => FreeGroup.of (.a i)).prod *
            seifertSurfaceWord S) =
          PresentedGroup.mk { r : FreeGroup (OrbifoldGen S.base (S.cones.map (·.p)).length) |
              OrbifoldRel S.base (S.cones.map (·.p)) r }
            ((List.ofFn fun i : Fin (S.cones.map (·.p)).length =>
              FreeGroup.of (OrbifoldGen.a i)).prod *
              orbifoldSurfaceWord S.base (S.cones.map (·.p)).length) := by
        simp only [map_mul, seifertSurfaceWord, orbifoldSurfaceWord, map_list_prod, List.map_ofFn,
          Function.comp_def, FreeGroup.lift_apply_of, map_inv, map_pow, toBase, seifertBaseConeGen,
          PresentedGroup.of]
        congr 1
        congr 1
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp
      rw [hprod]
      exact hrel)

/-! ### 3. Piece D1 (Pure Algebra) & Piece D2 (Circle Rotation Numbers → Full Distinctness) -/

private lemma int_units_mul_self_val (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Every `x : SeifertGroup S` conjugates the fibre `h` to `h ^ ε(x)`, with `ε` the orientation
character of the base orbifold. -/
private lemma seifertFibreGen_conj (S : SeifertSymbol) (x : SeifertGroup S) :
    x * seifertFibreGen S * x⁻¹ = seifertFibreGen S ^
      ((orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S x) : ℤˣ) : ℤ) := by
  have hx : x ∈ Subgroup.closure (Set.range
      (PresentedGroup.of : SeifertGen S → SeifertGroup S)) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    cases y with
    | h =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of .h)) = 1 := map_one _
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_cancel_right _ _
    | a i =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.a i))) = 1 := rfl
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_eq_of_eq_mul (SeifertGroup.coneComm S i)
    | surfU j =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.surfU j))) = 1 := rfl
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_eq_of_eq_mul (SeifertGroup.surfUComm S j)
    | surfV j =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.surfV j))) = 1 := rfl
      rw [h1, Units.val_one, zpow_one]
      exact mul_inv_eq_of_eq_mul (SeifertGroup.surfVComm S j)
    | crosscap j =>
      have h1 : orbifoldOrientationChar S.base (S.cones.map (·.p))
          (seifertBaseProj S (PresentedGroup.of (.crosscap j))) = -1 := rfl
      rw [h1, Units.val_neg, Units.val_one, zpow_neg_one]
      exact SeifertGroup.crosscapInv S j
  | one => simp
  | mul x y _ _ hx hy =>
    have hxy : x * y * seifertFibreGen S * (x * y)⁻¹ =
        x * (y * seifertFibreGen S * y⁻¹) * x⁻¹ := by group
    rw [hxy, hy, ← conj_zpow, hx, ← zpow_mul, map_mul, map_mul, Units.val_mul]
  | inv x _ hx =>
    rw [map_inv, map_inv, Int.units_inv_eq_self]
    set e : ℤˣ := orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S x)
    have h1 : x⁻¹ * (x * seifertFibreGen S * x⁻¹) ^ (e : ℤ) * x⁻¹⁻¹ =
        seifertFibreGen S ^ (e : ℤ) := by
      rw [conj_zpow]; group
    rw [← h1, hx, ← zpow_mul, int_units_mul_self_val, zpow_one]

private lemma seifertFibreGen_conj_zpow (S : SeifertSymbol) (x : SeifertGroup S) (k : ℤ) :
    x * seifertFibreGen S ^ k * x⁻¹ = seifertFibreGen S ^
      (((orbifoldOrientationChar S.base (S.cones.map (·.p)) (seifertBaseProj S x) : ℤˣ) : ℤ) *
        k) := by
  rw [← conj_zpow, seifertFibreGen_conj, ← zpow_mul]

private lemma seifertFibre_normal (S : SeifertSymbol) :
    (Subgroup.zpowers (seifertFibreGen S)).Normal := by
  refine ⟨fun n hn x => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  rw [seifertFibreGen_conj_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _

private lemma seifertBaseProj_surjective (S : SeifertSymbol) :
    Function.Surjective (seifertBaseProj S) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← PresentedGroup.closure_range_of
      { r : FreeGroup (OrbifoldGen S.base (S.cones.map (·.p)).length) |
        OrbifoldRel S.base (S.cones.map (·.p)) r }, Subgroup.closure_le]
  rintro _ ⟨y, rfl⟩
  cases y with
  | a i => exact ⟨SeifertGroup.a S (i.cast (List.length_map _)), rfl⟩
  | surfU j => exact ⟨SeifertGroup.surfU S j, rfl⟩
  | surfV j => exact ⟨SeifertGroup.surfV S j, rfl⟩
  | crosscap j => exact ⟨SeifertGroup.crosscap S j, rfl⟩

/-- The kernel of the canonical base projection is the cyclic subgroup generated by the fibre. -/
private lemma seifertBaseProj_ker (S : SeifertSymbol) :
    (seifertBaseProj S).ker = Subgroup.zpowers (seifertFibreGen S) := by
  have := seifertFibre_normal S
  refine le_antisymm ?_ ?_
  · let quo : SeifertGroup S →* SeifertGroup S ⧸ Subgroup.zpowers (seifertFibreGen S) :=
      QuotientGroup.mk' _
    have hquo_h : quo (seifertFibreGen S) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    let genMap : OrbifoldGen S.base (S.cones.map (·.p)).length →
        SeifertGroup S ⧸ Subgroup.zpowers (seifertFibreGen S) := fun y =>
      match y with
      | .a i => quo (SeifertGroup.a S (i.cast (List.length_map _)))
      | .surfU j => quo (SeifertGroup.surfU S j)
      | .surfV j => quo (SeifertGroup.surfV S j)
      | .crosscap j => quo (SeifertGroup.crosscap S j)
    have hrels : ∀ r ∈ { r : FreeGroup (OrbifoldGen S.base
        (S.cones.map (fun cc : ConeData => cc.p)).length) |
        OrbifoldRel S.base (S.cones.map (fun cc : ConeData => cc.p)) r },
        FreeGroup.lift genMap r = 1 := by
      rintro r hr
      cases hr with
      | conePow i =>
        rw [map_pow, FreeGroup.lift_apply_of]
        have hget : (S.cones.map (·.p)).get i = (S.cones.get (i.cast (List.length_map _))).p := by
          simp
        rw [hget]
        change quo (SeifertGroup.a S (i.cast (List.length_map _))) ^ _ = 1
        rw [← map_pow, SeifertGroup.conePow, map_zpow]
        change quo (seifertFibreGen S) ^ _ = 1
        rw [hquo_h, one_zpow]
      | surfRel =>
        have hrel := congrArg quo (SeifertGroup.surfRel S)
        have hr1 : quo (SeifertGroup.h S ^ S.b) = 1 := by
          rw [map_zpow]
          change quo (seifertFibreGen S) ^ _ = 1
          rw [hquo_h, one_zpow]
        rw [hr1] at hrel
        rw [← hrel]
        simp only [map_mul, orbifoldSurfaceWord, map_list_prod, List.map_ofFn,
          Function.comp_def, FreeGroup.lift_apply_of, map_inv, map_pow, genMap]
        congr 2
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp
    let back : SeifertBaseGroup S →* SeifertGroup S ⧸ Subgroup.zpowers (seifertFibreGen S) :=
      PresentedGroup.toGroup hrels
    have hback : back.comp (seifertBaseProj S) = quo := by
      refine PresentedGroup.ext fun y => ?_
      cases y with
      | h => exact hquo_h.symm
      | a i => rfl
      | surfU j => rfl
      | surfV j => rfl
      | crosscap j => rfl
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have h1 : quo x = 1 := by
      rw [← hback, MonoidHom.comp_apply, hx, map_one]
    exact (QuotientGroup.eq_one_iff _).mp h1
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    rfl

private lemma seifertConePairs_eq_univ_map (S : SeifertSymbol) (f : ConeData → ℕ × ℕ) :
    ((S.cones.map f : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
      (Finset.univ : Finset (Fin S.cones.length)).val.map (fun i => f (S.cones.get i)) := by
  rw [Fin.univ_val_map]
  congr 1
  exact List.ext_getElem (by simp) fun idx h1 h2 => by simp

/-- A bijection of cone indices matching the images of the cone data gives a permutation. -/
private lemma seifertConePairs_perm (S S' : SeifertSymbol)
    (σ : Fin S.cones.length ≃ Fin S'.cones.length) (f f' : ConeData → ℕ × ℕ)
    (hmatch : ∀ i, f (S.cones.get i) = f' (S'.cones.get (σ i))) :
    List.Perm (S.cones.map f) (S'.cones.map f') := by
  rw [← Multiset.coe_eq_coe, seifertConePairs_eq_univ_map, seifertConePairs_eq_univ_map,
    ← Multiset.map_univ_val_equiv σ, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => hmatch i

/-- The exponent identity in `ℤ` attached to one cone: raising
`Ψ (a_i) = G * a'_j ^ (δ * ε) * G⁻¹ * h' ^ m` to the `p_i`-th power. -/
private lemma seifert_cone_exponent_identity
    (S S' : SeifertSymbol)
    (hh'_inf : ∀ k : ℤ, (seifertFibreGen S') ^ k = 1 → k = 0)
    (Ψ : SeifertGroup S ≃* SeifertGroup S') (lam : ℤˣ)
    (hlam : Ψ (seifertFibreGen S) = seifertFibreGen S' ^ (lam : ℤ))
    (φ : SeifertBaseGroup S ≃* SeifertBaseGroup S')
    (hφ_comm : ∀ x : SeifertGroup S, seifertBaseProj S' (Ψ x) = φ (seifertBaseProj S x))
    (δ : ℤˣ) (i : Fin S.cones.length) (j : Fin S'.cones.length)
    (horder : (S'.cones.get j).p = (S.cones.get i).p)
    (g : SeifertBaseGroup S')
    (hgeom : φ (seifertBaseConeGen S i) =
      g * (seifertBaseConeGen S' j) ^
        ((δ * orbifoldOrientationChar S'.base (S'.cones.map (·.p)) g : ℤˣ) : ℤ) * g⁻¹) :
    ∃ m : ℤ, -((lam : ℤ) * ((S.cones.get i).q : ℤ)) =
      -((δ : ℤ) * ((S'.cones.get j).q : ℤ)) + ((S.cones.get i).p : ℤ) * m := by
  obtain ⟨G, hG⟩ := seifertBaseProj_surjective S' g
  set ε : ℤˣ := orbifoldOrientationChar S'.base (S'.cones.map (·.p)) g with hε
  set X : SeifertGroup S' :=
    G * SeifertGroup.a S' j ^ ((δ * ε : ℤˣ) : ℤ) * G⁻¹ with hX
  have hprojX : seifertBaseProj S' X = seifertBaseProj S' (Ψ (SeifertGroup.a S i)) := by
    rw [hφ_comm, hX, map_mul, map_mul, map_inv, map_zpow, hG]
    exact hgeom.symm
  have hmem : X⁻¹ * Ψ (SeifertGroup.a S i) ∈ (seifertBaseProj S').ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hprojX, inv_mul_cancel]
  rw [seifertBaseProj_ker] at hmem
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hΨa : Ψ (SeifertGroup.a S i) = X * seifertFibreGen S' ^ m := by
    rw [hm, mul_inv_cancel_left]
  have hXcomm : Commute X (seifertFibreGen S') := by
    have hεX : orbifoldOrientationChar S'.base (S'.cones.map (·.p))
        (seifertBaseProj S' X) = 1 := by
      have ha : orbifoldOrientationChar S'.base (S'.cones.map (·.p))
          (seifertBaseProj S' (SeifertGroup.a S' j)) = 1 := rfl
      rw [hX, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, ha,
        one_zpow, mul_one, mul_inv_cancel]
    have h1 := seifertFibreGen_conj S' X
    rw [hεX, Units.val_one, zpow_one] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  have hXpow : X ^ (S.cones.get i).p =
      seifertFibreGen S' ^ (-((δ : ℤ) * ((S'.cones.get j).q : ℤ))) := by
    have ha : (SeifertGroup.a S' j ^ ((δ * ε : ℤˣ) : ℤ)) ^ (S.cones.get i).p =
        seifertFibreGen S' ^ (-((S'.cones.get j).q : ℤ) * ((δ * ε : ℤˣ) : ℤ)) := by
      rw [← horder, ← zpow_natCast, zpow_comm, zpow_natCast, SeifertGroup.conePow, zpow_mul]
      rfl
    rw [hX, conj_pow, ha, seifertFibreGen_conj_zpow, hG, ← hε]
    congr 1
    rw [Units.val_mul]
    linear_combination (-((S'.cones.get j).q : ℤ) * (δ : ℤ)) * int_units_mul_self_val ε
  refine ⟨m, ?_⟩
  have hL : Ψ (SeifertGroup.a S i) ^ (S.cones.get i).p =
      seifertFibreGen S' ^ (-((lam : ℤ) * ((S.cones.get i).q : ℤ))) := by
    rw [← map_pow, SeifertGroup.conePow, map_zpow]
    change Ψ (seifertFibreGen S) ^ _ = _
    rw [hlam, ← zpow_mul, mul_neg]
  have hR : Ψ (SeifertGroup.a S i) ^ (S.cones.get i).p =
      seifertFibreGen S' ^ (-((δ : ℤ) * ((S'.cones.get j).q : ℤ)) +
        ((S.cones.get i).p : ℤ) * m) := by
    rw [hΨa, (hXcomm.zpow_right m).mul_pow, hXpow, ← zpow_natCast (seifertFibreGen S' ^ m),
      ← zpow_mul, ← zpow_add, mul_comm m]
  have h0 := hh'_inf (-((lam : ℤ) * ((S.cones.get i).q : ℤ)) -
    (-((δ : ℤ) * ((S'.cones.get j).q : ℤ)) + ((S.cones.get i).p : ℤ) * m)) (by
      rw [zpow_sub, ← hL, ← hR, mul_inv_cancel])
  linarith

/-- Two residues in `(0, p)` that agree modulo `p` are equal. -/
private lemma int_eq_of_sub_eq_mul (p x y m : ℤ) (hx0 : 0 < x) (hxp : x < p) (hy0 : 0 < y)
    (hyp : y < p) (hm : x - y = p * m) : x = y := by
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  rw [hm0, mul_zero] at hm
  linarith

private lemma int_units_eq_neg_of_ne {u v : ℤˣ} (huv : u ≠ v) : u = -v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · exact absurd rfl huv
  · exact (neg_neg _).symm
  · rfl
  · exact absurd rfl huv

/-- **Step 2 (Piece D1 — Pure Algebra, 100% Unconditional):**
Let `Ψ : SeifertGroup S ≃* SeifertGroup S'` (`S.base = S'.base`, `S.eulerNumber = 0`,
`S'.eulerNumber = 0`) map `⟨h⟩` onto `⟨h'⟩` (with `h` and `h'` of infinite order), and suppose the
induced base isomorphism `φ` is geometric: there exist ONE `δ : ℤˣ`, a bijection `σ` matching cone
orders, and `g i` such that `φ (a_i) = g i * (a' (σ i))^(δ * ε(g i)) * (g i)⁻¹`.
Then `S.DiscreteEquiv S'`! -/
theorem seifert_discreteEquiv_of_geometric_base_iso
    (S S' : SeifertSymbol) (hbase : S.base = S'.base)
    (he0 : S.eulerNumber = 0) (he'0 : S'.eulerNumber = 0)
    (hh'_inf : ∀ k : ℤ, (seifertFibreGen S') ^ k = 1 → k = 0)
    (Ψ : SeifertGroup S ≃* SeifertGroup S')
    (hΨ_fibre : Ψ (seifertFibreGen S) = seifertFibreGen S' ∨
                Ψ (seifertFibreGen S) = (seifertFibreGen S')⁻¹)
    (φ : SeifertBaseGroup S ≃* SeifertBaseGroup S')
    (hφ_comm : ∀ x : SeifertGroup S, seifertBaseProj S' (Ψ x) = φ (seifertBaseProj S x))
    (δ : ℤˣ) (σ : Fin S.cones.length ≃ Fin S'.cones.length)
    (horders : ∀ i : Fin S.cones.length, (S'.cones.get (σ i)).p = (S.cones.get i).p)
    (g : Fin S.cones.length → SeifertBaseGroup S')
    (hgeom : ∀ i : Fin S.cones.length,
      φ (seifertBaseConeGen S i) =
        g i * (seifertBaseConeGen S' (σ i)) ^
          ((δ * orbifoldOrientationChar S'.base (S'.cones.map (·.p)) (g i) : ℤˣ) : ℤ) *
          (g i)⁻¹) :
    S.DiscreteEquiv S' := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℤˣ, Ψ (seifertFibreGen S) = seifertFibreGen S' ^ (lam : ℤ) := by
    rcases hΨ_fibre with h1 | h1
    · exact ⟨1, by rw [h1, Units.val_one, zpow_one]⟩
    · exact ⟨-1, by rw [h1, Units.val_neg, Units.val_one, zpow_neg_one]⟩
  -- The exponent identity in `ℤ` for every cone.
  have hexp : ∀ i : Fin S.cones.length, ∃ m : ℤ,
      -((lam : ℤ) * ((S.cones.get i).q : ℤ)) =
        -((δ : ℤ) * ((S'.cones.get (σ i)).q : ℤ)) + ((S.cones.get i).p : ℤ) * m := fun i =>
    seifert_cone_exponent_identity S S' hh'_inf Ψ lam hlam φ hφ_comm δ i (σ i) (horders i) (g i)
      (hgeom i)
  -- Compare residues modulo the cone orders.
  have hbounds : ∀ c : ConeData, (0 : ℤ) < c.q ∧ (c.q : ℤ) < c.p := fun c =>
    ⟨by exact_mod_cast c.hq_pos, by exact_mod_cast c.hq_lt⟩
  refine ⟨hbase, ?_⟩
  by_cases hsign : lam = δ
  · left
    have hperm : List.Perm S.conePairs S'.conePairs := by
      refine seifertConePairs_perm S S' σ _ _ fun i => ?_
      obtain ⟨m, hm⟩ := hexp i
      have hb1 := hbounds (S.cones.get i)
      have hb2 := hbounds (S'.cones.get (σ i))
      rw [horders i] at hb2
      have hq : ((S.cones.get i).q : ℤ) = ((S'.cones.get (σ i)).q : ℤ) := by
        rw [hsign] at hm
        refine int_eq_of_sub_eq_mul _ _ _ (-(δ : ℤ) * m) hb1.1 hb1.2 hb2.1 hb2.2 ?_
        linear_combination (-(δ : ℤ)) * hm - (((S.cones.get i).q : ℤ) -
          ((S'.cones.get (σ i)).q : ℤ)) * int_units_mul_self_val δ
      exact Prod.ext (horders i).symm (by exact_mod_cast hq)
    exact ⟨(eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm).mp (he0.trans he'0.symm), hperm⟩
  · right
    have hneg : lam = -δ := int_units_eq_neg_of_ne hsign
    have hperm : List.Perm S.negate.conePairs S'.conePairs := by
      rw [conePairs_negate_eq]
      refine seifertConePairs_perm S S' σ _ _ fun i => ?_
      obtain ⟨m, hm⟩ := hexp i
      have hb1 := hbounds (S.cones.get i)
      have hb2 := hbounds (S'.cones.get (σ i))
      rw [horders i] at hb2
      have hq : ((S.cones.get i).p : ℤ) - ((S.cones.get i).q : ℤ) =
          ((S'.cones.get (σ i)).q : ℤ) := by
        rw [hneg, Units.val_neg] at hm
        refine int_eq_of_sub_eq_mul _ _ _ (1 - (δ : ℤ) * m) (by linarith) (by linarith) hb2.1 hb2.2 ?_
        linear_combination (-(δ : ℤ)) * hm + (((S.cones.get i).q : ℤ) +
          ((S'.cones.get (σ i)).q : ℤ)) * int_units_mul_self_val δ
      refine Prod.ext (horders i).symm ?_
      have hle := (S.cones.get i).hq_lt
      change (S.cones.get i).p - (S.cones.get i).q = (S'.cones.get (σ i)).q
      omega
    exact ⟨(eulerNumber_eq_iff_b_eq_of_perm_conePairs hperm).mp
      (by rw [eulerNumber_negate, he0, neg_zero, he'0]), hperm⟩

/-- Textbook orbifold action on `S¹` via lifted circle homeomorphisms modulo `ℤ`-translations:
every element acts with orientation sign equal to `orbifoldOrientationChar`, and each cone
generator `a_i` has rotation number `1 / p_i (mod 1)`. -/
structure OrbifoldCircleAction (S : SeifertSymbol) where
  liftAct : SeifertBaseGroup S → CircleHomeoLift
  hmul : ∀ x y, ∃ n : ℤ, liftAct (x * y) = liftAct x * liftAct y * circleIntTrans n
  hsign : ∀ x, (liftAct x).sign = orbifoldOrientationChar S.base (S.cones.map (·.p)) x
  hcone_rot : ∀ i : Fin S.cones.length,
    ∃ (hpos : (liftAct (seifertBaseConeGen S i)).isOriPres = true),
      (liftAct (seifertBaseConeGen S i)).rotationNumber hpos =
        (((1 : ℝ) / ((S.cones.get i).p : ℝ)) : AddCircle (1 : ℝ))

/-- The subgroup of integer translations inside `CircleHomeoLift`. -/
private def circleTransSubgroup : Subgroup CircleHomeoLift where
  carrier := Set.range circleIntTrans
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, CircleHomeoLift.ext (Homeomorph.ext fun x => ?_) rfl⟩
    change x + ((m + n : ℤ) : ℝ) = (x + (n : ℝ)) + (m : ℝ)
    push_cast; ring
  one_mem' := by
    refine ⟨0, CircleHomeoLift.ext (Homeomorph.ext fun x => ?_) rfl⟩
    change x + ((0 : ℤ) : ℝ) = x
    simp
  inv_mem' := by
    rintro _ ⟨n, rfl⟩
    refine ⟨-n, CircleHomeoLift.ext (Homeomorph.ext fun x => ?_) rfl⟩
    change x + ((-n : ℤ) : ℝ) = x + -(n : ℝ)
    push_cast; ring

private lemma circleTransSubgroup_normal : circleTransSubgroup.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨n, rfl⟩ h
  have hori : (h * circleIntTrans n * h⁻¹).isOriPres = true :=
    circleHomeoLift_isOriPres_conj h _ rfl
  cases hb : h.isOriPres with
  | true =>
    refine ⟨n, CircleHomeoLift.ext (Homeomorph.ext fun x => ?_) hori.symm⟩
    change x + (n : ℝ) = h.toHomeomorph (h.toHomeomorph.symm x + (n : ℝ))
    have h1 : h.toHomeomorph (h.toHomeomorph.symm x + (n : ℝ)) =
        h.toHomeomorph (h.toHomeomorph.symm x) + n := (h.toDeg1Lift hb).map_add_int _ n
    rw [h1, h.toHomeomorph.apply_symm_apply]
  | false =>
    refine ⟨-n, CircleHomeoLift.ext (Homeomorph.ext fun x => ?_) hori.symm⟩
    change x + ((-n : ℤ) : ℝ) = h.toHomeomorph (h.toHomeomorph.symm x + (n : ℝ))
    have h1 : -h.toHomeomorph (h.toHomeomorph.symm x + (n : ℝ)) =
        -h.toHomeomorph (h.toHomeomorph.symm x) + n := (h.reflectLift hb).map_add_int _ n
    rw [h.toHomeomorph.apply_symm_apply] at h1
    push_cast; linarith

private lemma circleHomeoLift_sign_val (h : CircleHomeoLift) :
    ((h.sign : ℤˣ) : ℤ) = if h.isOriPres then (1 : ℤ) else -1 := by
  unfold CircleHomeoLift.sign
  cases h.isOriPres <;> simp

/-- The lifted action respects conjugated powers up to an integer translation. -/
private lemma orbifoldCircleAction_conj_zpow {S : SeifertSymbol} (act : OrbifoldCircleAction S)
    (g y : SeifertBaseGroup S) (k : ℤ) :
    ∃ n : ℤ, act.liftAct (g * y ^ k * g⁻¹) =
      act.liftAct g * act.liftAct y ^ k * (act.liftAct g)⁻¹ * circleIntTrans n := by
  have := circleTransSubgroup_normal
  let actQuo : SeifertBaseGroup S →* CircleHomeoLift ⧸ circleTransSubgroup :=
    MonoidHom.mk' (fun x => QuotientGroup.mk (act.liftAct x)) fun x y => by
      obtain ⟨n, hn⟩ := act.hmul x y
      rw [hn, ← QuotientGroup.mk_mul]
      exact QuotientGroup.mk_mul_of_mem _ ⟨n, rfl⟩
  have h1 : actQuo (g * y ^ k * g⁻¹) = actQuo g * actQuo y ^ k * (actQuo g)⁻¹ := by
    rw [map_mul, map_mul, map_zpow, map_inv]
  have h2 : (QuotientGroup.mk (act.liftAct g * act.liftAct y ^ k * (act.liftAct g)⁻¹) :
      CircleHomeoLift ⧸ circleTransSubgroup) =
      QuotientGroup.mk (act.liftAct (g * y ^ k * g⁻¹)) := h1.symm
  obtain ⟨n, hn⟩ := QuotientGroup.eq.mp h2
  exact ⟨n, by rw [hn, mul_inv_cancel_left]⟩

/-- Rotation number of `g * a_j ^ k * g⁻¹` under an orbifold circle action. -/
private lemma orbifoldCircleAction_rotationNumber {S : SeifertSymbol}
    (act : OrbifoldCircleAction S) (g : SeifertBaseGroup S) (j : Fin S.cones.length) (k : ℤ) :
    ∃ hpos : (act.liftAct (g * seifertBaseConeGen S j ^ k * g⁻¹)).isOriPres = true,
      (act.liftAct (g * seifertBaseConeGen S j ^ k * g⁻¹)).rotationNumber hpos =
        (((orbifoldOrientationChar S.base (S.cones.map (·.p)) g : ℤˣ) : ℤ) * k) •
          (((1 : ℝ) / ((S.cones.get j).p : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨n, hn⟩ := orbifoldCircleAction_conj_zpow act g (seifertBaseConeGen S j) k
  obtain ⟨hp1, hr1⟩ := act.hcone_rot j
  obtain ⟨hp2, hr2⟩ := circleHomeoLift_rotationNumber_zpow _ hp1 k
  obtain ⟨hp3, hr3⟩ := circleHomeoLift_rotationNumber_conj (act.liftAct g) _ hp2
  obtain ⟨hp4, hr4⟩ := circleHomeoLift_rotationNumber_mul_int _ hp3 n
  refine ⟨by rw [hn]; exact hp4, ?_⟩
  rw [circleHomeoLift_rotationNumber_congr hn _ hp4, hr4, hr3, hr2, hr1,
    ← circleHomeoLift_sign_val, act.hsign, ← mul_zsmul]

private lemma dvd_sub_of_zsmul_inv_eq (p : ℕ) (hp : 0 < p) (z w : ℤ)
    (hzw : z • (((1 : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      w • (((1 : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ))) : (p : ℤ) ∣ z - w := by
  have h1 : (((z - w) • ((1 : ℝ) / (p : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_zsmul, sub_zsmul, hzw, add_neg_cancel]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one_div, eq_div_iff hp0] at hn
  have h2 : ((z - w : ℤ) : ℝ) = (((p : ℤ) * n : ℤ) : ℝ) := by
    rw [← hn]; push_cast; ring
  exact_mod_cast h2

/-- An isomorphism of Seifert groups sends the fibre into the fibre subgroup as soon as the target
base group has no nontrivial cyclic normal subgroup. -/
private lemma seifert_iso_fibre_mem (S S' : SeifertSymbol)
    (hno_cyc : ∀ N : Subgroup (SeifertBaseGroup S'),
      N.Normal → (∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) → N = ⊥)
    (Ψ : SeifertGroup S ≃* SeifertGroup S') :
    ∃ a : ℤ, Ψ (seifertFibreGen S) = seifertFibreGen S' ^ a := by
  let toBase : SeifertGroup S →* SeifertBaseGroup S' := (seifertBaseProj S').comp Ψ.toMonoidHom
  have hsurj : Function.Surjective toBase :=
    (seifertBaseProj_surjective S').comp Ψ.surjective
  have hbot := hno_cyc ((Subgroup.zpowers (seifertFibreGen S)).map toBase)
    ((seifertFibre_normal S).map toBase hsurj)
    ⟨toBase (seifertFibreGen S), by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨k, map_zpow _ _ _⟩⟩
  have hmem : toBase (seifertFibreGen S) ∈
      (Subgroup.zpowers (seifertFibreGen S)).map toBase :=
    Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers _)
  rw [hbot, Subgroup.mem_bot] at hmem
  have hker : Ψ (seifertFibreGen S) ∈ (seifertBaseProj S').ker := hmem
  rw [seifertBaseProj_ker] at hker
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hker
  exact ⟨a, ha.symm⟩

private lemma seifert_iso_fibre_eq (S S' : SeifertSymbol)
    (hh'_inf : ∀ k : ℤ, (seifertFibreGen S') ^ k = 1 → k = 0)
    (hno_cyc_S : ∀ N : Subgroup (SeifertBaseGroup S),
      N.Normal → (∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) → N = ⊥)
    (hno_cyc_S' : ∀ N : Subgroup (SeifertBaseGroup S'),
      N.Normal → (∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) → N = ⊥)
    (Ψ : SeifertGroup S ≃* SeifertGroup S') :
    Ψ (seifertFibreGen S) = seifertFibreGen S' ∨
      Ψ (seifertFibreGen S) = (seifertFibreGen S')⁻¹ := by
  obtain ⟨a, ha⟩ := seifert_iso_fibre_mem S S' hno_cyc_S' Ψ
  obtain ⟨b, hb⟩ := seifert_iso_fibre_mem S' S hno_cyc_S Ψ.symm
  have h1 : seifertFibreGen S' ^ (a * b) = seifertFibreGen S' := by
    rw [zpow_mul, ← ha, ← map_zpow, ← hb, MulEquiv.apply_symm_apply]
  have h2 : a * b - 1 = 0 := hh'_inf _ (by rw [zpow_sub, h1, zpow_one, mul_inv_cancel])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.mp h2) with rfl | rfl
  · exact Or.inl (by rw [ha, zpow_one])
  · exact Or.inr (by rw [ha, zpow_neg_one])

/-- A fibre-preserving isomorphism descends to an isomorphism of base orbifold groups. -/
private lemma exists_seifert_base_iso (S S' : SeifertSymbol)
    (Ψ : SeifertGroup S ≃* SeifertGroup S')
    (hΨ : Ψ (seifertFibreGen S) = seifertFibreGen S' ∨
      Ψ (seifertFibreGen S) = (seifertFibreGen S')⁻¹) :
    ∃ φ : SeifertBaseGroup S ≃* SeifertBaseGroup S',
      ∀ x : SeifertGroup S, seifertBaseProj S' (Ψ x) = φ (seifertBaseProj S x) := by
  have hker : (seifertBaseProj S).ker.map (Ψ : SeifertGroup S →* SeifertGroup S') =
      (seifertBaseProj S').ker := by
    rw [seifertBaseProj_ker, seifertBaseProj_ker, MonoidHom.map_zpowers]
    change Subgroup.zpowers (Ψ (seifertFibreGen S)) = _
    rcases hΨ with h1 | h1 <;> rw [h1]
    exact Subgroup.zpowers_inv
  refine ⟨((QuotientGroup.quotientKerEquivOfSurjective _ (seifertBaseProj_surjective S)).symm.trans
    (QuotientGroup.congr _ _ Ψ hker)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (seifertBaseProj_surjective S')), fun x => ?_⟩
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective _ (seifertBaseProj_surjective S)).symm
      (seifertBaseProj S x) = QuotientGroup.mk x := by
    rw [MulEquiv.symm_apply_eq]; rfl
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1]
  rfl

private lemma map_conj_zpow_comp {A B : Type*} [Group A] [Group B] (f : A →* B)
    {x y g₁ : A} {z g₂ : B} {k l : ℤ} (hx : x = g₁ * y ^ k * g₁⁻¹)
    (hy : f y = g₂ * z ^ l * g₂⁻¹) :
    f x = (f g₁ * g₂) * z ^ (l * k) * (f g₁ * g₂)⁻¹ := by
  rw [hx, map_mul, map_mul, map_zpow, map_inv, hy, conj_zpow, zpow_mul]
  group

private lemma orderOf_conj_zpow_dvd {A : Type*} [Group A] (g x : A) (k : ℤ) :
    orderOf (g * x ^ k * g⁻¹) ∣ orderOf x := by
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [conj_pow, ← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one,
    mul_inv_cancel]

/-- Cone generators go to conjugates of powers of cone generators. -/
private lemma exists_cone_image (S S' : SeifertSymbol)
    (hord_S : ∀ i : Fin S.cones.length, orderOf (seifertBaseConeGen S i) = (S.cones.get i).p)
    (hfin_S' : ∀ x : SeifertBaseGroup S', x ≠ 1 → IsOfFinOrder x →
      ∃ (j : Fin S'.cones.length) (g : SeifertBaseGroup S') (k : ℤ),
        x = g * (seifertBaseConeGen S' j) ^ k * g⁻¹)
    (φ : SeifertBaseGroup S ≃* SeifertBaseGroup S') (i : Fin S.cones.length) :
    ∃ (j : Fin S'.cones.length) (g : SeifertBaseGroup S') (k : ℤ),
      φ (seifertBaseConeGen S i) = g * (seifertBaseConeGen S' j) ^ k * g⁻¹ := by
  have hord : orderOf (φ (seifertBaseConeGen S i)) = (S.cones.get i).p := by
    rw [MulEquiv.orderOf_eq, hord_S]
  have hp := (S.cones.get i).hp
  refine hfin_S' _ (fun h1 => ?_) (orderOf_pos_iff.mp (by omega))
  rw [h1, orderOf_one] at hord
  omega

/-- The exponent of a cone image is pinned down by rotation numbers. -/
private lemma cone_image_exponent (S S' : SeifertSymbol)
    (hord_S' : ∀ j : Fin S'.cones.length, orderOf (seifertBaseConeGen S' j) = (S'.cones.get j).p)
    (act : OrbifoldCircleAction S) (act' : OrbifoldCircleAction S')
    (φ : SeifertBaseGroup S ≃* SeifertBaseGroup S') (h : CircleHomeoLift)
    (hh : ∀ x, ∃ n : ℤ, act'.liftAct (φ x) = h * act.liftAct x * h⁻¹ * circleIntTrans n)
    (i : Fin S.cones.length) (j : Fin S'.cones.length)
    (horder : (S'.cones.get j).p = (S.cones.get i).p) (g : SeifertBaseGroup S') (k : ℤ)
    (hφ : φ (seifertBaseConeGen S i) = g * (seifertBaseConeGen S' j) ^ k * g⁻¹) :
    φ (seifertBaseConeGen S i) = g * (seifertBaseConeGen S' j) ^
      ((h.sign * orbifoldOrientationChar S'.base (S'.cones.map (·.p)) g : ℤˣ) : ℤ) * g⁻¹ := by
  obtain ⟨n, hn⟩ := hh (seifertBaseConeGen S i)
  obtain ⟨hp1, hr1⟩ := act.hcone_rot i
  obtain ⟨hp2, hr2⟩ := circleHomeoLift_rotationNumber_conj h _ hp1
  obtain ⟨hp3, hr3⟩ := circleHomeoLift_rotationNumber_mul_int _ hp2 n
  obtain ⟨hp4, hr4⟩ := orbifoldCircleAction_rotationNumber act' g j k
  rw [hφ] at hn
  have hrot := circleHomeoLift_rotationNumber_congr hn hp4 hp3
  rw [hr4, hr3, hr2, hr1, ← circleHomeoLift_sign_val, horder] at hrot
  set ε : ℤˣ := orbifoldOrientationChar S'.base (S'.cones.map (·.p)) g
  have hp0 : 0 < (S.cones.get i).p := by have := (S.cones.get i).hp; omega
  obtain ⟨m, hm⟩ := dvd_sub_of_zsmul_inv_eq _ hp0 _ _ hrot
  have hdvd : (orderOf (seifertBaseConeGen S' j) : ℤ) ∣ k - ((h.sign * ε : ℤˣ) : ℤ) := by
    rw [hord_S', horder]
    refine ⟨(ε : ℤ) * m, ?_⟩
    rw [Units.val_mul]
    linear_combination (ε : ℤ) * hm - k * int_units_mul_self_val ε
  have h1 := orderOf_dvd_iff_zpow_eq_one.mp hdvd
  rw [zpow_sub, mul_inv_eq_one] at h1
  rw [hφ, h1]

/-- **Step 3 (Piece D2, Subsection 4.3).** For two symbols with the same base and Euler number
zero: if `SeifertGroup S ≃* SeifertGroup S'`, then `S.DiscreteEquiv S'`. Hypotheses: the fibre of
`S'` has infinite order; the base groups have no nontrivial cyclic normal subgroup; each cone
generator has its exact order; every nontrivial element of finite order is conjugate to a power of
a cone generator; different cone generators are not conjugate to powers of each other; and circle
actions that every isomorphism of the base groups respects up to conjugation
(`[BoundarySurvey, Props. 2.20, 2.23]`). The isomorphism of the Seifert groups is arbitrary. -/
theorem seifert_discreteEquiv_of_iso_piece_D
    (S S' : SeifertSymbol) (hbase : S.base = S'.base)
    (he0 : S.eulerNumber = 0) (he'0 : S'.eulerNumber = 0)
    (hh'_inf : ∀ k : ℤ, (seifertFibreGen S') ^ k = 1 → k = 0)
    (hno_cyc_S : ∀ N : Subgroup (SeifertBaseGroup S),
      N.Normal → (∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) → N = ⊥)
    (hno_cyc_S' : ∀ N : Subgroup (SeifertBaseGroup S'),
      N.Normal → (∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) → N = ⊥)
    (hord_S : ∀ i : Fin S.cones.length, orderOf (seifertBaseConeGen S i) = (S.cones.get i).p)
    (hord_S' : ∀ j : Fin S'.cones.length, orderOf (seifertBaseConeGen S' j) = (S'.cones.get j).p)
    (hfin_S : ∀ x : SeifertBaseGroup S, x ≠ 1 → IsOfFinOrder x →
      ∃ (i : Fin S.cones.length) (g : SeifertBaseGroup S) (k : ℤ),
        x = g * (seifertBaseConeGen S i) ^ k * g⁻¹)
    (hfin_S' : ∀ x : SeifertBaseGroup S', x ≠ 1 → IsOfFinOrder x →
      ∃ (j : Fin S'.cones.length) (g : SeifertBaseGroup S') (k : ℤ),
        x = g * (seifertBaseConeGen S' j) ^ k * g⁻¹)
    (hnonconj_S : ∀ (i₁ i₂ : Fin S.cones.length) (g : SeifertBaseGroup S) (k : ℤ),
      seifertBaseConeGen S i₁ = g * (seifertBaseConeGen S i₂) ^ k * g⁻¹ → i₁ = i₂)
    (hnonconj_S' : ∀ (j₁ j₂ : Fin S'.cones.length) (g : SeifertBaseGroup S') (k : ℤ),
      seifertBaseConeGen S' j₁ = g * (seifertBaseConeGen S' j₂) ^ k * g⁻¹ → j₁ = j₂)
    (act : OrbifoldCircleAction S)
    (act' : OrbifoldCircleAction S')
    (hBoundary : ∀ φ : SeifertBaseGroup S ≃* SeifertBaseGroup S',
      ∃ h : CircleHomeoLift, ∀ x, ∃ n : ℤ,
        act'.liftAct (φ x) = h * act.liftAct x * h⁻¹ * circleIntTrans n)
    (hiso : Nonempty (SeifertGroup S ≃* SeifertGroup S')) :
    S.DiscreteEquiv S' := by
  obtain ⟨Ψ⟩ := hiso
  have hΨ := seifert_iso_fibre_eq S S' hh'_inf hno_cyc_S hno_cyc_S' Ψ
  obtain ⟨φ, hφ_comm⟩ := exists_seifert_base_iso S S' Ψ hΨ
  choose σf g k hσ using exists_cone_image S S' hord_S hfin_S' φ
  choose τf g' l hτ using exists_cone_image S' S hord_S' hfin_S φ.symm
  have hleft : ∀ i, τf (σf i) = i := fun i => by
    have h1 := map_conj_zpow_comp φ.symm.toMonoidHom (hσ i) (hτ (σf i))
    have h2 : φ.symm.toMonoidHom (φ (seifertBaseConeGen S i)) = seifertBaseConeGen S i :=
      φ.symm_apply_apply _
    rw [h2] at h1
    exact (hnonconj_S _ _ _ _ h1).symm
  have hright : ∀ j, σf (τf j) = j := fun j => by
    have h1 := map_conj_zpow_comp φ.toMonoidHom (hτ j) (hσ (τf j))
    have h2 : φ.toMonoidHom (φ.symm (seifertBaseConeGen S' j)) = seifertBaseConeGen S' j :=
      φ.apply_symm_apply _
    rw [h2] at h1
    exact (hnonconj_S' _ _ _ _ h1).symm
  have horders : ∀ i, (S'.cones.get (σf i)).p = (S.cones.get i).p := fun i => by
    refine Nat.dvd_antisymm ?_ ?_
    · have h1 := orderOf_conj_zpow_dvd (g' (σf i)) (seifertBaseConeGen S (τf (σf i))) (l (σf i))
      rwa [← hτ, MulEquiv.orderOf_eq, hord_S', hord_S, hleft] at h1
    · have h1 := orderOf_conj_zpow_dvd (g i) (seifertBaseConeGen S' (σf i)) (k i)
      rwa [← hσ, MulEquiv.orderOf_eq, hord_S', hord_S] at h1
  obtain ⟨h, hh⟩ := hBoundary φ
  exact seifert_discreteEquiv_of_geometric_base_iso S S' hbase he0 he'0 hh'_inf Ψ hΨ φ
    hφ_comm h.sign ⟨σf, τf, hleft, hright⟩ horders g fun i =>
      cone_image_exponent S S' hord_S' act act' φ h hh i (σf i) (horders i) (g i) (k i) (hσ i)

/-- **Step 4 (Full Proposition 4.3 from Piece D + Unconditional `Section4Main`):**
`seifertRP2_14` and `seifertRP2_23` have the same finite quotients, are NOT isomorphic, have
finite abelianizations, and have no nontrivial homomorphism to `ℤ` (hence neither fibres over `S¹`). -/
theorem prop_nonorientable_example_from_piece_D
    (hh_inf23 : ∀ k : ℤ, (seifertFibreGen seifertRP2_23) ^ k = 1 → k = 0)
    (hno_cyc14 : ∀ N : Subgroup (SeifertBaseGroup seifertRP2_14),
      N.Normal → (∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) → N = ⊥)
    (hno_cyc23 : ∀ N : Subgroup (SeifertBaseGroup seifertRP2_23),
      N.Normal → (∃ x, ∀ y ∈ N, ∃ k : ℤ, y = x ^ k) → N = ⊥)
    (hord14 : ∀ i : Fin seifertRP2_14.cones.length,
      orderOf (seifertBaseConeGen seifertRP2_14 i) = (seifertRP2_14.cones.get i).p)
    (hord23 : ∀ j : Fin seifertRP2_23.cones.length,
      orderOf (seifertBaseConeGen seifertRP2_23 j) = (seifertRP2_23.cones.get j).p)
    (hfin14 : ∀ x : SeifertBaseGroup seifertRP2_14, x ≠ 1 → IsOfFinOrder x →
      ∃ (i : Fin seifertRP2_14.cones.length) (g : SeifertBaseGroup seifertRP2_14) (k : ℤ),
        x = g * (seifertBaseConeGen seifertRP2_14 i) ^ k * g⁻¹)
    (hfin23 : ∀ x : SeifertBaseGroup seifertRP2_23, x ≠ 1 → IsOfFinOrder x →
      ∃ (j : Fin seifertRP2_23.cones.length) (g : SeifertBaseGroup seifertRP2_23) (k : ℤ),
        x = g * (seifertBaseConeGen seifertRP2_23 j) ^ k * g⁻¹)
    (hnonconj14 : ∀ (i₁ i₂ : Fin seifertRP2_14.cones.length)
      (g : SeifertBaseGroup seifertRP2_14) (k : ℤ),
      seifertBaseConeGen seifertRP2_14 i₁ =
        g * (seifertBaseConeGen seifertRP2_14 i₂) ^ k * g⁻¹ → i₁ = i₂)
    (hnonconj23 : ∀ (j₁ j₂ : Fin seifertRP2_23.cones.length)
      (g : SeifertBaseGroup seifertRP2_23) (k : ℤ),
      seifertBaseConeGen seifertRP2_23 j₁ =
        g * (seifertBaseConeGen seifertRP2_23 j₂) ^ k * g⁻¹ → j₁ = j₂)
    (act14 : OrbifoldCircleAction seifertRP2_14)
    (act23 : OrbifoldCircleAction seifertRP2_23)
    (hBoundary : ∀ φ : SeifertBaseGroup seifertRP2_14 ≃* SeifertBaseGroup seifertRP2_23,
      ∃ h : CircleHomeoLift, ∀ x, ∃ n : ℤ,
        act23.liftAct (φ x) = h * act14.liftAct x * h⁻¹ * circleIntTrans n) :
    HasSameFiniteQuotientSet (SeifertGroup seifertRP2_23) (SeifertGroup seifertRP2_14) ∧
    ¬ Nonempty (SeifertGroup seifertRP2_23 ≃* SeifertGroup seifertRP2_14) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_14)) ∧
    Finite (Abelianization (SeifertGroup seifertRP2_23)) ∧
    (∀ φ : SeifertGroup seifertRP2_14 →* Multiplicative ℤ, ∀ x, φ x = 1) ∧
    (∀ φ : SeifertGroup seifertRP2_23 →* Multiplicative ℤ, ∀ x, φ x = 1) := by
  have hunc := prop_nonorientable_example_unconditional_proof
  have harith := nonorientable_example_arithmetic_and_no_surj_int_proof.{0}
  refine ⟨hunc.1, fun hiso => harith.2.2.2.2.2.1 ?_, hunc.2⟩
  exact seifert_discreteEquiv_of_iso_piece_D seifertRP2_14 seifertRP2_23 rfl harith.2.2.1
    harith.2.2.2.1 hh_inf23 hno_cyc14 hno_cyc23 hord14 hord23 hfin14 hfin23 hnonconj14
    hnonconj23 act14 act23 hBoundary (hiso.map MulEquiv.symm)

end BridsonSeifertProfinite.Proofs
