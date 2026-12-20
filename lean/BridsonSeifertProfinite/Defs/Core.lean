-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Logic.Relation

@[expose] public section

namespace BridsonSeifertProfinite

open scoped BigOperators Classical

/-! ### Section 2 Concrete Definitions: Spectral Towers for Lück Approximation -/

/-- A sequence of finite nonnegative real spectra arising from the Gram matrices
`T_i = M_i^* M_i` of cellular boundary operators on descending finite covers of index `N i`,
with `s` columns downstairs, uniform spectral upper bound `L > 1`, and integral nonzero
eigenvalue product `≥ 1`. -/
structure EigenvalueSequence where
  /-- Number of columns `s` of the downstairs cellular boundary matrix over `ℤJ`. -/
  s : ℕ
  /-- Uniform spectral upper bound `L > 1` on all eigenvalues of `T_i`. -/
  L : ℝ
  hL : 1 < L
  /-- Index `N i = [J : J_i] > 0` of the `i`-th cover. -/
  N : ℕ → ℕ
  hN : ∀ i, 0 < N i
  /-- Eigenvalues of `T_i` (counted with algebraic multiplicity). -/
  vals : ∀ i, Fin (s * N i) → ℝ
  hnonneg : ∀ i j, 0 ≤ vals i j
  hle : ∀ i j, vals i j ≤ L
  /-- Product of all positive eigenvalues of `T_i` is at least `1` (integrality of the
  characteristic polynomial over `ℤ`). -/
  hprod_pos : ∀ i,
    (1 : ℝ) ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin (s * N i) => 0 < vals i j), vals i j

/-- Normalized `k`-th spectral moment `(1 / N_i) Tr(T_i^k)` of an `EigenvalueSequence`. -/
noncomputable def EigenvalueSequence.moment (E : EigenvalueSequence) (i k : ℕ) : ℝ :=
  (∑ j : Fin (E.s * E.N i), (E.vals i j) ^ k) / (E.N i : ℝ)

/-- Normalized nullity `(1 / N_i) dim ker(T_i)` (eigenvalue mass at `0`). -/
noncomputable def EigenvalueSequence.normalizedNullity (E : EigenvalueSequence) (i : ℕ) : ℝ :=
  ((Finset.univ.filter (fun j : Fin (E.s * E.N i) => E.vals i j = 0)).card : ℝ) / (E.N i : ℝ)

/-- Normalized spectral mass in `(0, ε]`. -/
noncomputable def EigenvalueSequence.normalizedMassIn (E : EigenvalueSequence) (i : ℕ) (ε : ℝ) : ℝ :=
  ((Finset.univ.filter (fun j : Fin (E.s * E.N i) => 0 < E.vals i j ∧ E.vals i j ≤ ε)).card : ℝ) /
    (E.N i : ℝ)

/-- Normalized integral of a continuous function `f : ℝ → ℝ` against the `i`-th eigenvalue
counting measure. -/
noncomputable def EigenvalueSequence.normalizedEval (E : EigenvalueSequence) (i : ℕ)
    (f : ℝ → ℝ) : ℝ :=
  (∑ j : Fin (E.s * E.N i), f (E.vals i j)) / (E.N i : ℝ)

/-! ### Section 4 Concrete Definitions: Normalized Seifert Symbols (Orientable & Nonorientable Bases) -/

/-- Underlying closed surface `Σ` of the base orbifold of a closed orientable Seifert
three-manifold (orientable of genus `g ≥ 0`, or nonorientable with `g ≥ 1` crosscaps). -/
inductive BaseSurface where
  | orientable (genus : ℕ)
  | nonorientable (crosscaps : ℕ) (hpos : 1 ≤ crosscaps)
  deriving DecidableEq

/-- Topological Euler characteristic `χ(Σ)` of a closed surface. -/
def BaseSurface.eulerChar : BaseSurface → ℤ
  | .orientable g => 2 - 2 * (g : ℤ)
  | .nonorientable g _ => 2 - (g : ℤ)

/-- Whether the base surface is orientable. -/
def BaseSurface.isOrientable : BaseSurface → Bool
  | .orientable _ => true
  | .nonorientable _ _ => false

/-- Base orientation double cover (`Σ` itself if orientable; orientable genus `g - 1` if
nonorientable with `g` crosscaps). -/
def BaseSurface.orientationCover : BaseSurface → BaseSurface
  | .orientable g => .orientable g
  | .nonorientable g _ => .orientable (g - 1)

/-- One normalized exceptional fibre cone datum `(p, q)` with `p > 1`, `0 < q < p`, `gcd(p, q) = 1`. -/
structure ConeData where
  p : ℕ
  q : ℕ
  hp : 1 < p
  hq_pos : 0 < q
  hq_lt : q < p
  hcoprime : Nat.Coprime p q
  deriving DecidableEq

/-- Simultaneous negation of a normalized cone datum: `(p, q) ↦ (p, p - q)`. -/
def ConeData.negate (c : ConeData) : ConeData where
  p := c.p
  q := c.p - c.q
  hp := c.hp
  hq_pos := Nat.sub_pos_of_lt c.hq_lt
  hq_lt := Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one c.hp) c.hq_pos
  hcoprime := (Nat.coprime_self_sub_right (Nat.le_of_lt c.hq_lt)).2 c.hcoprime

/-- Normalized Seifert symbol `(b, Σ; (p_1, q_1), ..., (p_r, q_r))` of a closed orientable
Seifert three-manifold following Wilkes Section 4. -/
structure SeifertSymbol where
  b : ℤ
  base : BaseSurface
  cones : List ConeData
  deriving DecidableEq

/-- Seifert Euler number `e = -(b + ∑_i q_i / p_i) ∈ ℚ`. -/
def SeifertSymbol.eulerNumber (S : SeifertSymbol) : ℚ :=
  -((S.b : ℚ) + (S.cones.map (fun c => (c.q : ℚ) / (c.p : ℚ))).sum)

/-- Base orbifold Euler characteristic `χ_orb = χ(Σ) - ∑_i (1 - 1 / p_i) ∈ ℚ`. -/
def SeifertSymbol.orbifoldEulerChar (S : SeifertSymbol) : ℚ :=
  (S.base.eulerChar : ℚ) - (S.cones.map (fun c => (1 : ℚ) - 1 / (c.p : ℚ))).sum

/-- Common cone order `d = lcm_i p_i` (`d = 1` for an empty cone list). -/
def SeifertSymbol.lcmOrders (S : SeifertSymbol) : ℕ :=
  S.cones.foldr (fun c acc => Nat.lcm c.p acc) 1

/-- Base geometry type determined by the sign of `χ_orb`. -/
def SeifertSymbol.isHyperbolicBase (S : SeifertSymbol) : Prop :=
  S.orbifoldEulerChar < 0

def SeifertSymbol.isEuclideanBase (S : SeifertSymbol) : Prop :=
  S.orbifoldEulerChar = 0

def SeifertSymbol.isSphericalBase (S : SeifertSymbol) : Prop :=
  0 < S.orbifoldEulerChar

/-- Orientation double cover of a closed orientable Seifert symbol over a nonorientable base
(identity on orientable bases): crosscap genus `g` lifts to orientable genus `g - 1`, `b`
doubles, and every cone pair occurs twice with the same normalized residue. -/
def SeifertSymbol.orientationCover (S : SeifertSymbol) : SeifertSymbol :=
  match S.base with
  | .orientable _ => S
  | .nonorientable g _ =>
      { b := 2 * S.b
        base := .orientable (g - 1)
        cones := S.cones ++ S.cones }

/-- Raw `(p, q)` pairs of a Seifert symbol. -/
def SeifertSymbol.conePairs (S : SeifertSymbol) : List (ℕ × ℕ) :=
  S.cones.map (fun c => (c.p, c.q))

/-- Simultaneous negation of all residues and corresponding Euler-sign flip `b ↦ -b - r`. -/
def SeifertSymbol.negate (S : SeifertSymbol) : SeifertSymbol where
  b := -S.b - (S.cones.length : ℤ)
  base := S.base
  cones := S.cones.map ConeData.negate

/-- Discrete equivalence of normalized Seifert symbols with hyperbolic base and `e = 0`:
same base surface, and cone lists agree up to permutation of equal orders and optional
simultaneous negation of all residues (with matching `b` forced by `e = 0`). -/
def SeifertSymbol.DiscreteEquiv (S₁ S₂ : SeifertSymbol) : Prop :=
  S₁.base = S₂.base ∧
  ((S₁.b = S₂.b ∧ List.Perm S₁.conePairs S₂.conePairs) ∨
   (S₁.negate.b = S₂.b ∧ List.Perm S₁.negate.conePairs S₂.conePairs))

/-- Common-unit relation in Theorem 4.1 for hyperbolic base and `e = 0`: same base surface,
both Euler numbers vanish, and a single unit `u ∈ (ℤ / dℤ)ˣ` maps `q_i ↦ u q_i mod p_i`
for all `i` simultaneously (up to permutation of equal-order cones). -/
def SeifertSymbol.CommonUnitRelated (S₁ S₂ : SeifertSymbol) : Prop :=
  S₁.base = S₂.base ∧
  S₁.eulerNumber = 0 ∧
  S₂.eulerNumber = 0 ∧
  ∃ u : ℕ, Nat.Coprime u S₁.lcmOrders ∧
    List.Perm S₂.conePairs (S₁.cones.map (fun c => (c.p, (u * c.q) % c.p)))

/-- First concrete Seifert symbol of Proposition 4.3: `(-1, ℝP²; (5, 1), (5, 4))`. -/
def seifertRP2_14 : SeifertSymbol where
  b := -1
  base := .nonorientable 1 (Nat.le_refl 1)
  cones :=
    [ ⟨5, 1, Nat.succ_lt_succ (Nat.zero_lt_succ 3), Nat.zero_lt_one,
        Nat.succ_lt_succ (Nat.zero_lt_succ 3), Nat.coprime_one_right 5⟩,
      ⟨5, 4, Nat.succ_lt_succ (Nat.zero_lt_succ 3), Nat.zero_lt_succ 3,
        Nat.lt_succ_self 4, (Nat.coprime_self_sub_right (Nat.le_of_lt (Nat.lt_succ_self 4))).2
          (Nat.coprime_one_right 5)⟩ ]

/-- Second concrete Seifert symbol of Proposition 4.3: `(-1, ℝP²; (5, 2), (5, 3))`. -/
def seifertRP2_23 : SeifertSymbol where
  b := -1
  base := .nonorientable 1 (Nat.le_refl 1)
  cones :=
    [ ⟨5, 2, Nat.succ_lt_succ (Nat.zero_lt_succ 3), Nat.zero_lt_succ 1,
        Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_trans (Nat.lt_succ_self 3) (Nat.lt_succ_self 4)),
        (Nat.coprime_add_mul_left_left 1 2 2).2 (Nat.coprime_one_left 2)⟩,
      ⟨5, 3, Nat.succ_lt_succ (Nat.zero_lt_succ 3), Nat.zero_lt_succ 2,
        Nat.lt_trans (Nat.lt_succ_self 3) (Nat.lt_succ_self 4),
        (Nat.coprime_self_sub_right (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self 3)
          (Nat.lt_succ_self 4)))).2
          ((Nat.coprime_add_mul_left_left 1 2 2).2 (Nat.coprime_one_left 2))⟩ ]

/-- Concrete group presentation property for an orientable Seifert group over `ℝP²` with
symbol `(b, ℝP²; (p_i, q_i))`: generated by the regular fibre `h`, crosscap lift `c`, and
cone lifts `a_i` satisfying `c h c⁻¹ = h⁻¹`, `a_i^{p_i} = h^{-q_i}`, and
`(∏_i a_i) c² = h^b`. -/
structure IsRP2SeifertPresentation (G : Type*) [Group G] (S : SeifertSymbol) where
  h : G
  c : G
  a : Fin S.cones.length → G
  hgen : Subgroup.closure ({h, c} ∪ Set.range a) = ⊤
  hconj : c * h * c⁻¹ = h⁻¹
  hcone : ∀ i : Fin S.cones.length,
    (a i) ^ (S.cones.get i).p = h ^ (-((S.cones.get i).q : ℤ))
  hsurf : (List.ofFn a).prod * c ^ 2 = h ^ S.b

/-- Six Thurston geometries of closed orientable Seifert three-manifolds
(Wilkes Proposition 4.6), splitting hyperbolic base by whether `e = 0`. -/
inductive SeifertGeometry where
  | spherical
  | s2xR
  | flat
  | nil
  | hyperbolicNonZeroEuler
  | hyperbolicZeroEuler
  deriving DecidableEq

/-- Three base/topology cases for compact connected orientable Seifert fibred three-manifolds
with nonempty boundary (Xu Section 8.1 / Corollary 8.3). -/
inductive BoundarySeifertCase where
  | solidOrThickenedTorus
  | kleinBottleBundle
  | hyperbolicVirtuallyFree
  deriving DecidableEq

/-! ### Section 5 Concrete Definitions: Free-Group Sign Vectors and Nielsen Moves -/

/-- Sign vector `ε ∈ {+1, -1}^ℓ` describing conjugation signs `x_j h x_j⁻¹ = h^{ε_j}`
(`true` = `+1`, `false` = `-1`). -/
abbrev SignVector (ℓ : ℕ) := Fin ℓ → Bool

/-- One elementary Nielsen move on a basis of `F_ℓ` acting on the sign vector:
either swapping coordinates `i` and `j`, or replacing `x_j` by `x_i x_j` (`i ≠ j`),
which multiplies `ε_j` by `ε_i`. -/
inductive SignNielsenStep {ℓ : ℕ} : SignVector ℓ → SignVector ℓ → Prop
  | swap (ε : SignVector ℓ) (i j : Fin ℓ) :
      SignNielsenStep ε (fun k => ε (Equiv.swap i j k))
  | mul (ε : SignVector ℓ) (i j : Fin ℓ) (hij : i ≠ j) :
      SignNielsenStep ε (fun k => if k = j then (ε i == ε j) else ε k)

/-- Equivalence of sign vectors under finite sequences of elementary Nielsen moves. -/
def SignNielsenEquiv {ℓ : ℕ} (ε₁ ε₂ : SignVector ℓ) : Prop :=
  Relation.ReflTransGen SignNielsenStep ε₁ ε₂

/-- Canonical sign normal form: all `+1` (`true`) when `hasNeg = false`, or `false` at
index `0` and `true` at all other indices when `hasNeg = true`. -/
def canonicalSignVector (ℓ : ℕ) (hasNeg : Bool) : SignVector ℓ :=
  fun k => if hasNeg && k.1 == 0 then false else true

/-! ### Residual Finiteness and the Klein Bottle Group `ℤ ⋊_{-1} ℤ` -/

/-- Concrete residual finiteness of a group: every nonidentity element survives in some
finite quotient group. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), φ g ≠ 1

/-- Sign action of `ℤ` on `ℤ` by parity: `(-1)^n * k`. -/
def intSignAct (n k : ℤ) : ℤ :=
  if n % 2 = 0 then k else -k

/-- Concrete fundamental group `ℤ ⋊_{-1} ℤ` of the twisted `I`-bundle over the Klein bottle,
with multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ + (-1)^{b₁} a₂, b₁ + b₂)`. -/
@[ext]
structure KleinBottleGroup where
  fibre : ℤ
  base : ℤ
  deriving DecidableEq

/-- Concrete characterization of a group `G` as a split extension `1 → ℤ → G → ℤ → 1` with
nontrivial inversion action: generated by `a` (fibre) and `b` (base) with `b * a * b⁻¹ = a⁻¹`
and unique normal form `(m, n) ↦ a^m * b^n`. -/
structure IsSplitInversionZByZ (G : Type*) [Group G] where
  a : G
  b : G
  hconj : b * a * b⁻¹ = a⁻¹
  hbij : Function.Bijective (fun p : ℤ × ℤ => a ^ p.1 * b ^ p.2)

/-- Concrete characterization of a group `G` as the infinite dihedral group `D_∞ = ℤ ⋊_{-1} C₂`:
generated by `t` (infinite cyclic translation) and `s` (involution) with `s^2 = 1`,
`s * t * s⁻¹ = t⁻¹`, and unique normal form `(k, b) : ℤ × Bool ↦ t^k * (if b then s else 1)`. -/
structure IsInfiniteDihedral (G : Type*) [Group G] where
  t : G
  s : G
  hs_sq : s ^ 2 = 1
  hconj : s * t * s⁻¹ = t⁻¹
  hbij : Function.Bijective (fun p : ℤ × Bool => t ^ p.1 * if p.2 then s else 1)

/-- Concrete integer shift data witnessing the Section 4.3 presentation-lifting identities
for `e = e' = 0`: matching base surface, matching cone orders (up to permutation), common
unit `u` coprime to `S.lcmOrders`, and integer fibre shifts `a_i` satisfying
`q'_i - u * q_i = p_i * a_i` and `∑_i a_i = u * b - b'`. -/
structure IntegerLiftData (S S' : SeifertSymbol) where
  hbase : S.base = S'.base
  he0 : S.eulerNumber = 0
  he'0 : S'.eulerNumber = 0
  permCones : List ConeData
  hperm : List.Perm S'.conePairs (permCones.map (fun c => (c.p, c.q)))
  hlen : permCones.length = S.cones.length
  horders : ∀ i : Fin S.cones.length,
    (permCones.get (i.cast hlen.symm)).p = (S.cones.get i).p
  u : ℕ
  hu_coprime : Nat.Coprime u S.lcmOrders
  shifts : Fin S.cones.length → ℤ
  hshift_cone : ∀ i : Fin S.cones.length,
    ((permCones.get (i.cast hlen.symm)).q : ℤ) - (u : ℤ) * ((S.cones.get i).q : ℤ) =
      ((S.cones.get i).p : ℤ) * shifts i
  hshift_sum : (∑ i : Fin S.cones.length, shifts i) = (u : ℤ) * S.b - S'.b

end BridsonSeifertProfinite
