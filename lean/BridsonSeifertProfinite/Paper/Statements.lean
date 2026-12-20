-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import BridsonSeifertProfinite.Proofs.Section2Core
import BridsonSeifertProfinite.Proofs.Section2Main
import BridsonSeifertProfinite.Proofs.Section3
import BridsonSeifertProfinite.Proofs.Section4Algebra
import BridsonSeifertProfinite.Proofs.Section4Cyclotomic
import BridsonSeifertProfinite.Proofs.Section4Main
import BridsonSeifertProfinite.Proofs.Section5
import BridsonSeifertProfinite.Proofs.Witnesses

@[expose] public section

namespace BridsonSeifertProfinite

open scoped BigOperators
open Filter Topology

/-! ### Section 2: Recovering Discrete Quotients -/

/-- Lemma 2.2 (Pro-2 detection): for `P` the profinite completion of a nonabelian free group
of finite rank or a closed orientable surface group of genus at least two, the map
`A ↪ P → P^{(2)}` is injective. -/
theorem lem_pro_two_detection (M : ProTwoModel) : M.ProTwoInj :=
  Proofs.lem_pro_two_detection M

/-- Lemma 2.3 (Comparing two towers of covers): for a finitely presented group `J` and
descending sequences of finite-index normal subgroups `J_i`, the normalized rational first
Betti number limit `lim_i b₁(J_i; ℚ) / [J : J_i]` exists and depends only on `⋂_i J_i`. -/
theorem lem_compare_towers (TC : TowerComparisonModel) :
    (∀ T : TC.Tower, ∃ L : ℝ,
      Tendsto (fun i => (TC.towerB1Q T i : ℝ) / (TC.towerIndex T i : ℝ)) atTop (nhds L)) ∧
    (∀ T₁ T₂ : TC.Tower, TC.towerIntersection T₁ = TC.towerIntersection T₂ →
      ∀ L₁ L₂ : ℝ,
        Tendsto (fun i => (TC.towerB1Q T₁ i : ℝ) / (TC.towerIndex T₁ i : ℝ)) atTop (nhds L₁) →
        Tendsto (fun i => (TC.towerB1Q T₂ i : ℝ) / (TC.towerIndex T₂ i : ℝ)) atTop (nhds L₂) →
        L₁ = L₂) :=
  Proofs.lem_compare_towers TC

/-- Theorem 2.1 (Kernel density): for a finitely generated group `G` and continuous
epimorphism `f : Ĝ ↠ P` with topologically finitely generated kernel, where `P` has an open
subgroup isomorphic to the completion of a nonabelian free group of finite rank or a closed
orientable surface group of genus at least two, `ker(G → P)` has dense image in `ker f`,
equivalently for `A = im(G → P)` the natural map `Â → P` is an isomorphism. -/
theorem thm_kernel_density (K : KernelDensitySystem) :
    K.CTrivial ∧ K.KernelDense ∧ K.CompletionIso :=
  Proofs.thm_kernel_density K

/-- Corollary 2.4 (Fuchsian quotient recovery): for a non-elementary finitely generated
Fuchsian group `Γ` and finitely generated `G`, every continuous epimorphism `f : Ĝ → Γ̂`
with topologically finitely generated kernel factors as `f = α ∘ û` for a discrete
epimorphism `u : G → Γ` and continuous automorphism `α` of `Γ̂`, with `closure(ker u) = ker f`. -/
theorem cor_fuchsian_recovery (F : FuchsianRecoverySystem) :
    ∃ (u : F.G →* F.Gamma) (α : F.GammaHat →* F.GammaHat),
      Function.Surjective u ∧
      F.IsContAut α ∧
      α.comp (F.compGGamma u) = F.f ∧
      F.kerClosureSubgroup u.ker = F.kerProf :=
  Proofs.cor_fuchsian_recovery F

/-! ### Section 3: Products, Bridson's Conjecture, and Subdirect Kernels -/

/-- Theorem 3.1(a) (Grothendieck embedding into `X × ℤ^b`): if `G` is finitely generated and
residually finite with `Ĝ ≅ D̂` for `D = (∏_{j=1}^s Γ_j) × ℤ^b`, there is a single injective
Grothendieck embedding `φ : G ↪ D` that also realizes the prescribed profinite isomorphism up
to individual factor automorphisms when `b = 0` and is surjective when `G` is `FP₂(ℚ)`. -/
theorem thm_products_embedding (P : ProductProfiniteSystem) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      P.InducesProfIso φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) ∧
      (P.G_isFP2Q → Function.Surjective φ) :=
  Proofs.thm_products_embedding P

/-- Theorem 3.1(b) (`b = 0` realization up to factor automorphisms): when `b = 0`, there is a
Grothendieck embedding `φ : G ↪ X` realizing the prescribed isomorphism of completions up to
postcomposition by automorphisms of the individual completed factors `Γ̂_j`, and this same `φ`
is surjective when `G` is of type `FP₂(ℚ)`. -/
theorem thm_products_prescribed_iso (P : ProductProfiniteSystem) (hb : P.b = 0) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      P.InducesProfIso φ ∧
      P.RealizesUpToFactorAuts φ ∧
      (P.G_isFP2Q → Function.Surjective φ) :=
  Proofs.thm_products_prescribed_iso P hb

/-- Theorem 3.1(c) (Surjectivity under `FP₂(ℚ)`): if `G` is of type `FP₂(ℚ)`, there is a
bijective Grothendieck embedding `φ : G ≃* D` (preserving the `b = 0` factor-automorphism
realization when `b = 0`). -/
theorem thm_products_fp2_onto (P : ProductProfiniteSystem) (hfp2 : P.G_isFP2Q) :
    ∃ φ : P.G →* P.D,
      Function.Bijective φ ∧
      P.InducesProfIso φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) :=
  Proofs.thm_products_fp2_onto P hfp2

/-- Corollary 3.2(a) (Bridson's conjecture — `FP₂(ℚ)` rigidity): finite direct products of
free groups of finite rank (including cyclic and trivial factors) are determined by their
finite quotients among residually finite groups of type `FP₂(ℚ)`. -/
theorem cor_bridson_fp2_rigidity (B : BridsonConjectureSystem) :
    Nonempty (B.prodFP2.G ≃* B.prodFP2.D) :=
  Proofs.cor_bridson_fp2_rigidity B

/-- Corollary 3.2(b) (Countably infinite genus of `F_r × F_r`, `r ≥ 2`): among finitely
generated residually finite groups, the absolute profinite genus of `F_r × F_r` is
countably infinite. -/
theorem cor_bridson_square_genus_countable_infinite (B : BridsonConjectureSystem) :
    Countable B.GenusClass ∧ Infinite B.GenusClass :=
  Proofs.cor_bridson_square_genus_countable_infinite B

/-- Corollary 3.2(c) (Grothendieck embedding of every genus member of `F_r × F_r`): each
member `c` of the absolute profinite genus of `F_r × F_r` (`r ≥ 2`) embeds into `F_r × F_r`
inducing an isomorphism on profinite completions. -/
theorem cor_bridson_square_embedding (B : BridsonConjectureSystem) :
    ∀ c : B.GenusClass,
      ∃ φ : (B.memberSys c).G →* (B.memberSys c).D,
        Function.Injective φ ∧ (B.memberSys c).InducesProfIso φ :=
  Proofs.cor_bridson_square_embedding B

/-- Public abstract (3.3 embedding): for `D = ∏_{i=1}^s F_{r_i}` (`s ≥ 3`), `χ : D → ℤ^m`
(`m ≥ 0`, including `m = 0`) surjective on every factor, and `S = ker χ`, every finitely
generated residually finite competitor `G` admits an injective Grothendieck embedding into
`S` (without assuming `FP₂(ℚ)`). -/
theorem public_abstract_stallings_embedding (St : StallingsSubdirectSystem) :
    ∃ φ : St.G →* St.χ.ker,
      Function.Injective φ ∧
      St.InducesProfIsoKernel φ ∧
      (St.G_isFP2Q → Function.Surjective φ) :=
  Proofs.public_abstract_stallings_embedding St

/-- Theorem 3.3 (Subdirect products / Stallings-Bieri family): for `D = ∏_{i=1}^s F_{r_i}`
(`s ≥ 3`, `2 ≤ r_i < ∞`) and `χ : D → ℤ^m` (`m ≥ 0`) surjective on every factor, `S = ker χ`
is determined by its finite quotients among residually finite groups of type `FP₂(ℚ)`. -/
theorem thm_stallings (St : StallingsSubdirectSystem) (hfp2 : St.G_isFP2Q) :
    Nonempty (St.G ≃* St.χ.ker) :=
  Proofs.thm_stallings St hfp2

/-! ### Section 4: Closed Orientable Seifert Three-Manifolds -/

/-- Lemma 4.2 (Fibre finite generation, profinite injectivity, and `ℤ` recognition): in
`1 → K → G → B → 1` with `G` f.g., `B` f.p. virtually free or positive-genus orientable
surface, and `K` abelian with sign action, `K` is finitely generated, `K̂ → Ĝ` is injective,
and if `K̄ ≅ ℤ̂` then `K ≅ ℤ`. -/
theorem lem_cyclic_kernel (C : CyclicKernelSystem) :
    C.K.FG ∧ C.ProfiniteInj ∧ (C.ClosureIsoZHat → Nonempty (C.K ≃* Multiplicative ℤ)) :=
  Proofs.lem_cyclic_kernel_proof C

/-- Theorem 4.1(a) (Closed orientable Seifert rigidity outside hyperbolic base with `e = 0`):
for every closed orientable Seifert three-manifold whose base is not hyperbolic or whose
Euler number is nonzero, its fundamental group is determined by its finite quotients among
finitely generated residually finite groups. -/
theorem thm_closed_genus_rigid (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hnot : ¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0))
    (G : Type) [Group G] [Group.FG G] (hRF : IsResiduallyFinite G)
    (hprof : @C.SameFiniteQuotients G (C.Pi1 S) _ (C.instGroupPi1 S)) :
    Nonempty (G ≃* C.Pi1 S) :=
  Proofs.thm_closed_genus_rigid_proof C S hnot G hRF hprof

/-- Theorem 4.1(b) (Hyperbolic base with `e = 0` — exact common-unit classification over
orientable and nonorientable bases): the complete list of finitely generated residually
finite groups with the same finite quotients as `π₁(S)` is obtained by keeping the base
surface, scaling all cone residues simultaneously by a common unit `u ∈ (ℤ / dℤ)ˣ`
(`d = lcm_i p_i`), and setting `b` to keep `e = 0`; identifications are exactly permutations
of equal orders and simultaneous negation of all residues. -/
theorem thm_closed_genus_hyperbolic_zero_euler (C : ClosedSeifertSystem)
    (S : SeifertSymbol) (hhyp : S.isHyperbolicBase) (he0 : S.eulerNumber = 0) :
    (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
      @C.SameFiniteQuotients G (C.Pi1 S) _ (C.instGroupPi1 S) →
      ∃ S' : SeifertSymbol, S.CommonUnitRelated S' ∧ Nonempty (G ≃* C.Pi1 S')) ∧
    (∀ u : ℕ, Nat.Coprime u S.lcmOrders →
      ∃ S' : SeifertSymbol,
        S.CommonUnitRelated S' ∧
        S'.base = S.base ∧
        S'.eulerNumber = 0 ∧
        S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) ∧
        Group.FG (C.Pi1 S') ∧
        IsResiduallyFinite (C.Pi1 S') ∧
        @C.SameFiniteQuotients (C.Pi1 S') (C.Pi1 S) (C.instGroupPi1 S') (C.instGroupPi1 S)) ∧
    (∀ S' : SeifertSymbol, S'.eulerNumber = 0 →
      (Nonempty (C.Pi1 S' ≃* C.Pi1 S) ↔ S.DiscreteEquiv S')) :=
  Proofs.thm_closed_genus_hyperbolic_zero_euler_proof C S hhyp he0

/-- Proposition 4.3 (Nonorientable base counterexample to periodic bundle description):
the closed orientable manifolds `(-1, ℝP²; (5, 1), (5, 4))` and `(-1, ℝP²; (5, 2), (5, 3))`
have nonisomorphic fundamental groups with the same finite quotients, both have finite
abelianization, and neither manifold fibres over the circle. -/
theorem prop_nonorientable_example (C : ClosedSeifertSystem) :
    @C.SameFiniteQuotients (C.Pi1 seifertRP2_23) (C.Pi1 seifertRP2_14)
      (C.instGroupPi1 seifertRP2_23) (C.instGroupPi1 seifertRP2_14) ∧
    ¬ Nonempty (C.Pi1 seifertRP2_23 ≃* C.Pi1 seifertRP2_14) ∧
    Finite (Abelianization (C.Pi1 seifertRP2_14)) ∧
    Finite (Abelianization (C.Pi1 seifertRP2_23)) ∧
    ¬ C.FibresOverCircle seifertRP2_14 ∧
    ¬ C.FibresOverCircle seifertRP2_23 :=
  Proofs.prop_nonorientable_example_proof C

/-- Corollary 4.4 (Prescribed positive finite genus on a Seifert rational homology
three-sphere): for every positive integer `m`, there is a closed orientable Seifert
rational homology three-sphere whose fundamental group has absolute profinite genus of
exact cardinality `m` among finitely generated residually finite groups. -/
theorem cor_prescribed (C : ClosedSeifertSystem) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : SeifertSymbol,
      S.isHyperbolicBase ∧
      S.eulerNumber = 0 ∧
      C.IsRationalHomologySphere S ∧
      ∃ reps : Fin m → SeifertSymbol,
        (∀ i : Fin m, S.CommonUnitRelated (reps i) ∧
          Group.FG (C.Pi1 (reps i)) ∧
          IsResiduallyFinite (C.Pi1 (reps i)) ∧
          @C.SameFiniteQuotients (C.Pi1 (reps i)) (C.Pi1 S)
            (C.instGroupPi1 (reps i)) (C.instGroupPi1 S)) ∧
        (∀ i j : Fin m, Nonempty (C.Pi1 (reps i) ≃* C.Pi1 (reps j)) → i = j) ∧
        (∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
          @C.SameFiniteQuotients G (C.Pi1 S) _ (C.instGroupPi1 S) →
          ∃ i : Fin m, Nonempty (G ≃* C.Pi1 (reps i))) :=
  Proofs.cor_prescribed_proof C m hm

/-! ### Section 5: Compact Orientable Seifert Groups with Nonempty Boundary -/

/-- Theorem 5.1 (Seifert groups with nonempty boundary): the fundamental group of any
compact connected orientable Seifert fibred three-manifold with nonempty boundary is
determined by its finite quotients among finitely generated residually finite groups. -/
theorem thm_boundary (B : BoundarySeifertSystem) :
    Nonempty (B.G ≃* B.Pi) :=
  Proofs.thm_boundary_proof B

/-! ### Standalone Unconditional Mathlib Cores (Zero Extra Hypotheses) -/

/-- Unconditional Section 2.1 algebraic core: in characteristic `2` with `n = 2^k` (`k ≥ 1`),
every scalar matrix in `SL_n(K)` is the identity (so `SL_n` has trivial center), and on any
finite field `K` of characteristic `2`, the squaring map `t ↦ t^2` on `Kˣ` is surjective
(giving transitivity of diagonal conjugation on nontrivial additive characters of the
elementary subgroup `I + x E_{12}`). -/
theorem sl_pow_two_center_trivial_and_frob_surj
    (K : Type*) [Field K] [CharP K 2] :
    (∀ (k : ℕ) (c : K) (A : Matrix.SpecialLinearGroup (Fin (2 ^ k)) K),
      (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) = Matrix.scalar (Fin (2 ^ k)) c → c = 1) ∧
    (∀ [Fintype K] (y : Kˣ), ∃ t : Kˣ, t ^ 2 = y) :=
  Proofs.sl_pow_two_center_trivial_and_frob_surj K

/-- Unconditional Section 2.1 asymptotic counting core `(eq:top-count)`: for `n ≥ 2`,
`m = n² - 1`, `δ ≤ 1`, and cover rank `r₀ > (d + 1) m + 2`, the exponent inequality
`d m + (m - 1) r₀ < (r₀ - δ) m` holds, and the free/surface factoring count plus
nontrivial-`C` centralizer error satisfy `#Y(𝔽_{2^a}) / (2^a)^((r₀ - δ) m) → 1`. -/
theorem pro_two_top_count_asymptotic
    (n d r₀ δ : ℕ) (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hr₀ : (d + 1) * (n ^ 2 - 1) + 2 < r₀)
    (Ycount factoringCount nontrivialCCount SLnCard : ℕ → ℝ) (C_err : ℝ)
    (hC_err : 0 ≤ C_err)
    (hsplit : ∀ a, Ycount a = factoringCount a + nontrivialCCount a)
    (hnt : ∀ a, 0 ≤ nontrivialCCount a ∧
      nontrivialCCount a ≤ C_err * ((2 : ℝ) ^ a) ^ (d * (n ^ 2 - 1) + (n ^ 2 - 2) * r₀))
    (hSL_pos : ∀ a, 0 < SLnCard a)
    (hSL_asymp : Tendsto (fun a : ℕ => SLnCard a / ((2 : ℝ) ^ a) ^ (n ^ 2 - 1)) atTop (nhds 1))
    (hfac : (δ = 0 ∧ ∀ a, factoringCount a = (SLnCard a) ^ r₀) ∨
      (δ = 1 ∧ ∃ surfErr : ℕ → ℝ,
        (∀ a, factoringCount a = (SLnCard a) ^ (r₀ - 1) * (1 + surfErr a)) ∧
        (∀ a, 1 ≤ a → |surfErr a| ≤ SLnCard a / (((2 : ℝ) ^ a - 1) ^ (r₀ - 2))))) :
    d * (n ^ 2 - 1) + (n ^ 2 - 2) * r₀ < (r₀ - δ) * (n ^ 2 - 1) ∧
    Tendsto (fun a : ℕ => Ycount a / ((2 : ℝ) ^ a) ^ ((r₀ - δ) * (n ^ 2 - 1)))
      atTop (nhds 1) :=
  Proofs.pro_two_top_count_asymptotic n d r₀ δ hn hδ hr₀ Ycount factoringCount
    nontrivialCCount SLnCard C_err hC_err hsplit hnt hSL_pos hSL_asymp hfac

/-- Unconditional Section 2.2 Lück spectral cutoff theorem: for any `EigenvalueSequence` `E`
whose normalized moments `E.moment i k` converge to `m k` for every `k : ℕ`, the normalized
mass in `(0, ε]` satisfies `E.normalizedMassIn i ε ≤ E.s * Real.log E.L / Real.log (1 / ε)`
for every `0 < ε < 1`, the normalized nullity `E.normalizedNullity i` converges to a limit
`ν`, and two sequences with identical moment limits have identical nullity limits. -/
theorem luck_eigenvalue_cutoff_limit
    (E : EigenvalueSequence) (m : ℕ → ℝ)
    (hm : ∀ k : ℕ, Tendsto (fun i => E.moment i k) atTop (nhds (m k))) :
    (∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      E.normalizedMassIn i ε ≤ (E.s : ℝ) * Real.log E.L / Real.log (1 / ε)) ∧
    (∃ ν : ℝ, Tendsto E.normalizedNullity atTop (nhds ν)) ∧
    (∀ E' : EigenvalueSequence,
      (∀ k : ℕ, Tendsto (fun i => E'.moment i k) atTop (nhds (m k))) →
      ∀ ν ν' : ℝ,
        Tendsto E.normalizedNullity atTop (nhds ν) →
        Tendsto E'.normalizedNullity atTop (nhds ν') →
        ν = ν') :=
  Proofs.luck_eigenvalue_cutoff_limit E m hm

/-- Unconditional Section 2.2 Betti-gap arithmetic `(eq:gap-two)`: for any achievable cover
index `k ≥ δ + dU + 1`, `r₀ + dU - 1 < e * c₀` (`c₀ = k * (r - 1 - δ)`), so
`(b1F2 - 1) / e < c₀` whenever `b1F2 ≤ r₀ + dU`. -/
theorem kernel_density_betti_gap_and_relators
    (δ r e dU k : ℕ) (hδ : δ ≤ 1) (hr : 1 + δ < r) (he : 2 ≤ e) (hk : δ + dU + 1 ≤ k) :
    let r₀ := 1 + δ + k * (r - 1 - δ)
    let c₀ := k * (r - 1 - δ)
    1 ≤ k ∧ (r₀ + dU : ℝ) - 1 < (e : ℝ) * (c₀ : ℝ) ∧
    ∀ (b1F2 : ℕ), b1F2 ≤ r₀ + dU → ((b1F2 : ℝ) - 1) / (e : ℝ) < (c₀ : ℝ) :=
  Proofs.kernel_density_betti_gap_and_relators δ r e dU k hδ hr he hk

/-- Unconditional Section 3 algebraic cores:
(1) every countable group has at most countably many finitely generated subgroups;
(2) if `H, D₀ ≤ D`, `H` meets every left coset of `D₀`, and `D₀ ≤ H`, then `H = ⊤`;
(3) in a direct product of `s ≥ 3` groups with a homomorphism `χ : (∀ i : Fin s, G i) →* A`
into an abelian group `A` that is surjective on every coordinate factor, `ker χ` projects
surjectively onto every pair of distinct coordinates `(i, j)`. -/
theorem products_algebraic_cores :
    (∀ (D : Type) [Group D] [Countable D], Countable { H : Subgroup D // H.FG }) ∧
    (∀ (D : Type) [Group D] (H D₀ : Subgroup D),
      (∀ d : D, ∃ g ∈ H, ∃ h ∈ D₀, d = g * h) → D₀ ≤ H → H = ⊤) ∧
    (∀ (s : ℕ), 3 ≤ s →
      ∀ (G : Fin s → Type) [∀ i, Group (G i)] (A : Type) [CommGroup A]
        (χ : (∀ i : Fin s, G i) →* A),
        (∀ k : Fin s, Function.Surjective (fun x : G k => χ (Pi.mulSingle k x))) →
        ∀ (i j : Fin s), i ≠ j → ∀ (xi : G i) (xj : G j),
          ∃ z : ∀ k : Fin s, G k, χ z = 1 ∧ z i = xi ∧ z j = xj) :=
  Proofs.products_algebraic_cores

/-- Unconditional Section 4.1 sign-action finite generation core: if a subgroup `K ≤ G` is
normally generated by a finite set `S ⊆ K` and every `g ∈ G` acts on `K` by the identity or
inversion, then `K` is ordinarily generated by `S` (hence `K.FG`). -/
theorem cyclic_kernel_sign_fg_and_z_iso
    (G : Type*) [Group G] (K : Subgroup G)
    (hsign : ∀ g : G, (∀ x ∈ K, g * x * g⁻¹ = x) ∨ (∀ x ∈ K, g * x * g⁻¹ = x⁻¹))
    (S : Finset G) (hS : (S : Set G) ⊆ K)
    (hnorm : ∀ x ∈ K, x ∈ Subgroup.normalClosure (S : Set G)) :
    K = Subgroup.closure (S : Set G) ∧ K.FG :=
  Proofs.cyclic_kernel_sign_fg_and_z_iso_proof G K hsign S hS hnorm

/-- Unconditional Section 4.1 crystallographic cocycle averaging: for a finite group `F`
acting linearly on a `ℚ`-vector space `V` and a 2-cocycle `c : F × F → V`, the averaged
translation vector `t x = (|F| : ℚ)⁻¹ • ∑ z : F, c x z` satisfies
`t x + x • t y - t (x * y) = c x y` for all `x, y ∈ F`. -/
theorem lattice_cocycle_coboundary
    (F : Type*) [Group F] [Fintype F]
    (V : Type*) [AddCommGroup V] [Module ℚ V] [DistribMulAction F V]
    [SMulCommClass F ℚ V]
    (c : F → F → V)
    (hcocycle : ∀ x y z : F, c x y + c (x * y) z = x • c y z + c x (y * z)) :
    let t : F → V := fun x => ((Fintype.card F : ℚ)⁻¹) • ∑ z : F, c x z
    ∀ x y : F, t x + x • t y - t (x * y) = c x y :=
  Proofs.lattice_cocycle_coboundary_proof F V c hcocycle

/-- Unconditional Section 4.2 torsion-free Seifert extension constraints: in a torsion-free
group `G` with subgroup `⟨z⟩`:
(1) if `g` inverts `z` (`g * z * g⁻¹ = z⁻¹`) and `g ^ 2 ∈ Subgroup.zpowers z`, then `g = 1`
(ruling out reflection lifts);
(2) if `a` commutes with `z`, `a ^ p = z ^ (-(q : ℤ))`, and `c ∣ p`, `c ∣ q`, `0 < c`,
then `a ^ (p / c) * z ^ (q / c) = 1` (which forces `gcd(p, q) = 1` when the image of `a`
modulo `⟨z⟩` has exact order `p`). -/
theorem torsion_free_seifert_extension_constraints
    (G : Type*) [Group G]
    (htf : ∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (z : G) :
    (∀ g : G, g * z * g⁻¹ = z⁻¹ → g ^ 2 ∈ Subgroup.zpowers z → g = 1) ∧
    (∀ (a : G) (p q c : ℕ), a * z = z * a → a ^ p = z ^ (-(q : ℤ)) →
      c ∣ p → c ∣ q → 0 < c → a ^ (p / c) * z ^ (q / c) = 1) :=
  Proofs.torsion_free_seifert_extension_constraints_proof G htf z

/-- Unconditional Section 4.3 residue-scaling equation `(eq:seifert-scale)` and nonorientable
orientation-double-cover halving:
(1) over any commutative ring `R`, the completed abelianized Seifert equations
`p_i m_i = k_i q_i' - λ q_i`, `k_i = κ + p_i t_i`, and
`∑ m_i - λ b = -κ b' + ∑ t_i q_i'` imply `λ q_i ≡ κ q_i' (mod p_i)` for every `i` and
`λ (d e) = κ (d e')` (cleared by `d = lcm_i p_i`);
(2) for any nonorientable `SeifertSymbol`, its orientation double cover doubles both
`orbifoldEulerChar` and `eulerNumber`, and if two lists `L₁, L₂` satisfy
`List.Perm (L₁ ++ L₁) (L₂ ++ L₂)`, then `List.Perm L₁ L₂`. -/
theorem seifert_residue_scaling_and_nonorientable_halving :
    (∀ {R : Type*} [CommRing R] {r : ℕ}
      (p q q' : Fin r → ℕ) (m k t : Fin r → R) (b b' lam kap : R) (d : ℕ),
      (∀ i, p i ∣ d) →
      (∀ i, (p i : R) * m i = k i * (q' i : R) - lam * (q i : R)) →
      (∀ i, k i = kap + (p i : R) * t i) →
      (∑ i, m i) - lam * b = -kap * b' + ∑ i, t i * (q' i : R) →
      (∀ i, ∃ s : R, lam * (q i : R) - kap * (q' i : R) = (p i : R) * s) ∧
      lam * ((d : R) * b + ∑ i, ((d / p i : ℕ) : R) * (q i : R)) =
        kap * ((d : R) * b' + ∑ i, ((d / p i : ℕ) : R) * (q' i : R))) ∧
    (∀ S : SeifertSymbol, S.base.isOrientable = false →
      S.orientationCover.orbifoldEulerChar = 2 * S.orbifoldEulerChar ∧
      S.orientationCover.eulerNumber = 2 * S.eulerNumber) ∧
    (∀ {α : Type*} [DecidableEq α] (L₁ L₂ : List α),
      List.Perm (L₁ ++ L₁) (L₂ ++ L₂) → List.Perm L₁ L₂) :=
  Proofs.seifert_residue_scaling_and_nonorientable_halving_proof

/-- Unconditional Section 4.3 zero-Euler common-unit integrality: whenever `S.eulerNumber = 0`
and `Nat.Coprime u S.lcmOrders`, replacing every `q_i` by `(u * q_i) % p_i` preserves
coprimality and `0 < q_i' < p_i`, makes `∑ q_i' / p_i` an integer, and yields a normalized
`SeifertSymbol` `S'` with `S'.base = S.base`, `S'.eulerNumber = 0`,
`S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p))`, and
`S.CommonUnitRelated S'`. -/
theorem seifert_common_unit_zero_euler_integrality
    (S : SeifertSymbol) (he0 : S.eulerNumber = 0)
    (u : ℕ) (hu : Nat.Coprime u S.lcmOrders) :
    ∃ S' : SeifertSymbol,
      S.CommonUnitRelated S' ∧
      S'.base = S.base ∧
      S'.eulerNumber = 0 ∧
      S'.conePairs = S.cones.map (fun c => (c.p, (u * c.q) % c.p)) :=
  Proofs.seifert_common_unit_zero_euler_integrality_proof S he0 u hu

/-- Unconditional Proposition 4.3 arithmetic, finite abelianization, and `Hom(G, ℤ) = 0`:
(1) `seifertRP2_14` and `seifertRP2_23` have `orbifoldEulerChar = -3/5`,
`eulerNumber = 0`, `CommonUnitRelated seifertRP2_14 seifertRP2_23` (via `u = 2 mod 5`),
and `¬ DiscreteEquiv seifertRP2_14 seifertRP2_23`;
(2) for ANY group `G` admitting an `ℝP²` Seifert presentation `IsRP2SeifertPresentation G S`,
`Abelianization G` is `Finite` and every group homomorphism `G →* Multiplicative ℤ` is
identically trivial. -/
theorem nonorientable_example_arithmetic_and_no_surj_int :
    seifertRP2_14.orbifoldEulerChar = (-3 / 5 : ℚ) ∧
    seifertRP2_23.orbifoldEulerChar = (-3 / 5 : ℚ) ∧
    seifertRP2_14.eulerNumber = 0 ∧
    seifertRP2_23.eulerNumber = 0 ∧
    seifertRP2_14.CommonUnitRelated seifertRP2_23 ∧
    ¬ seifertRP2_14.DiscreteEquiv seifertRP2_23 ∧
    (∀ (G : Type*) [Group G] (S : SeifertSymbol),
      IsRP2SeifertPresentation G S →
      Finite (Abelianization G) ∧
      ∀ φ : G →* Multiplicative ℤ, ∀ x : G, φ x = 1) :=
  Proofs.nonorientable_example_arithmetic_and_no_surj_int_proof

/-- Unconditional Corollary 4.4 cyclotomic prime and exact index-`m` genus core:
for every integer `m ≥ 1`, setting `N = 2 * m`, there exists a prime divisor `p ≥ 5` of
`Φ_N(6N)` with `2 * m ∣ p - 1` such that taking the index-`m` subgroup `A ≤ (ZMod p)ˣ`
over `ℝP²` yields a normalized `SeifertSymbol` `S` with `S.lcmOrders = p`,
`S.base = .nonorientable 1 (Nat.le_refl 1)`, `S.isHyperbolicBase`, `S.eulerNumber = 0`, and
`m` coset symbols `reps : Fin m → SeifertSymbol` that are all `CommonUnitRelated` to `S`,
pairwise NOT `DiscreteEquiv`, and exhaust every `S'` with `S.CommonUnitRelated S'` up to
`DiscreteEquiv`. -/
theorem cyclotomic_prescribed_genus_core (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 2 * m ∣ p - 1 ∧
      (p : ℤ) ∣ Polynomial.eval (6 * (2 * m) : ℤ) (Polynomial.cyclotomic (2 * m) ℤ) ∧
      ∃ S : SeifertSymbol,
        S.lcmOrders = p ∧
        S.base = .nonorientable 1 (Nat.le_refl 1) ∧
        S.isHyperbolicBase ∧
        S.eulerNumber = 0 ∧
        ∃ reps : Fin m → SeifertSymbol,
          (∀ i : Fin m, S.CommonUnitRelated (reps i)) ∧
          (∀ i j : Fin m, (reps i).DiscreteEquiv (reps j) → i = j) ∧
          (∀ S' : SeifertSymbol, S.CommonUnitRelated S' →
            ∃ i : Fin m, (reps i).DiscreteEquiv S') :=
  Proofs.cyclotomic_prescribed_genus_core_proof m hm

/-- Unconditional Section 5 boundary cores:
(1) a residually finite group whose finite quotients are all abelian is abelian;
(2) any two groups admitting a split inversion extension `IsSplitInversionZByZ` are
isomorphic;
(3) in a torsion-free group, a cone lift `y` with `y ^ p = h ^ d` (`p ≥ 2`) inverting `h`
forces `h ^ d = 1`;
(4) every two sign vectors `ε₁, ε₂ : SignVector ℓ` agreeing on whether all entries are
`true` (`+1`) are `SignNielsenEquiv`. -/
theorem boundary_cone_cyclicity_and_sign_norm :
    (∀ (G : Type*) [Group G], IsResiduallyFinite G →
      (∀ (Q : Type) [Group Q] [Finite Q] (φ : G →* Q) (x y : G), φ x * φ y = φ y * φ x) →
      ∀ x y : G, x * y = y * x) ∧
    (∀ (G₁ G₂ : Type*) [Group G₁] [Group G₂],
      IsSplitInversionZByZ G₁ → IsSplitInversionZByZ G₂ → Nonempty (G₁ ≃* G₂)) ∧
    (∀ (G : Type*) [Group G],
      (∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) →
      ∀ (h y : G) (p : ℕ) (d : ℤ), 2 ≤ p → y ^ p = h ^ d →
        (y * h * y⁻¹ = h ∨ y * h * y⁻¹ = h⁻¹) →
        y * h * y⁻¹ = h⁻¹ → h ^ d = 1) ∧
    (∀ (ℓ : ℕ) (ε₁ ε₂ : SignVector ℓ),
      ((∀ j, ε₁ j = true) ↔ (∀ j, ε₂ j = true)) →
      SignNielsenEquiv ε₁ ε₂) :=
  Proofs.boundary_cone_cyclicity_and_sign_norm_proof

/-- Non-vacuity witnesses for the nine directly constructible paper interfaces
(`ProTwoModel`, `TowerComparisonModel`, `KernelDensitySystem`, `FuchsianRecoverySystem`,
`ProductProfiniteSystem`, `StallingsSubdirectSystem`, `CyclicKernelSystem`,
`ClosedSeifertSystem`, `BoundarySeifertSystem`). `BridsonConjectureSystem` is omitted here
because its separated `hD0_coset_meeting`, `hD0_dense`, `hclass_noniso`, and `hgenus_infinite`
fields encode an infinite family of pairwise nonisomorphic finitely generated residually
finite Grothendieck pairs (Bridson-Grunewald 2004 / Bridson Theorem 4.3). -/
theorem interfaces_nonvacuous :
    Nonempty ProTwoModel ∧
    Nonempty TowerComparisonModel ∧
    Nonempty KernelDensitySystem ∧
    Nonempty FuchsianRecoverySystem ∧
    Nonempty ProductProfiniteSystem ∧
    Nonempty StallingsSubdirectSystem ∧
    Nonempty CyclicKernelSystem ∧
    Nonempty ClosedSeifertSystem ∧
    Nonempty BoundarySeifertSystem :=
  Proofs.interfaces_nine_nonvacuous_proof

end BridsonSeifertProfinite
