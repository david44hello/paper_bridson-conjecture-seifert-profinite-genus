-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace BridsonSeifertProfinite

open scoped BigOperators
open Filter Topology

/-! ### Section 2 Interfaces: Pro-2 Detection, Tower Comparison, Kernel Density, and Fuchsian Recovery -/

/-- Explicit interface for Lemma 2.2 (pro-2 detection on a free or closed orientable
hyperbolic surface profinite model `P`). Separates the finite-quotient embedding into
`SL_n(𝔽₂)`, achievable `2`-power cyclic covers, representation-scheme point counts, affine
Lang-Weil [LW, TaoLW Theorem 9.0.3], and the paper's completed local ring surjection
`𝒪̂_{Y,y} ↠ R` (unformalized due to missing affine representation-scheme library; [JZ §2]
motivates the method) from the paper's exponent and asymptotic-count deduction. -/
structure ProTwoModel where
  /-- Model type: `δ = 0` for nonabelian free group, `δ = 1` for closed orientable hyperbolic
  surface group. -/
  δ : ℕ
  hδ_le : δ ≤ 1
  /-- Abelianization rank `r` of the discrete model, with `r - 1 - δ > 0`. -/
  r : ℕ
  hr_pos : 1 + δ < r
  /-- Number `d` of topological generators of the extra profinite kernel `C`. -/
  d : ℕ
  /-- Predicate asserting that `A ↪ P → P^{(2)}` is injective. -/
  ProTwoInj : Prop
  /-- If `A → P^{(2)}` kills some `h ≠ 1`, a finite quotient embeds into `SL_n(𝔽₂)` (`n = 2^k ≥ 2`),
  and there exists an achievable `2`-power-index open normal cover `P₀ ≤ P` of rank
  `r₀ > (d + 1)(n² - 1) + 2` whose representation scheme `Y` over `𝔽₂` satisfies the
  free/surface and nontrivial-`C` count bounds; once `#Y(𝔽_{2^a}) / (2^a)^D → 1`
  (`D = (r₀ - δ)(n² - 1)`), affine Lang-Weil [LW, TaoLW Theorem 9.0.3] plus the completed
  local ring surjections at the trivial and detecting points yield a contradiction. -/
  hpro_two_contradiction : ¬ ProTwoInj →
    ∃ n : ℕ, 2 ≤ n ∧
      ∃ r₀ : ℕ, (d + 1) * (n ^ 2 - 1) + 2 < r₀ ∧
        ∃ (Ycount factoringCount nontrivialCCount SLnCard : ℕ → ℝ) (C_err : ℝ),
          0 ≤ C_err ∧
          (∀ a, Ycount a = factoringCount a + nontrivialCCount a) ∧
          (∀ a, 0 ≤ nontrivialCCount a ∧
            nontrivialCCount a ≤ C_err * ((2 : ℝ) ^ a) ^ (d * (n ^ 2 - 1) + (n ^ 2 - 2) * r₀)) ∧
          (∀ a, 0 < SLnCard a) ∧
          Tendsto (fun a : ℕ => SLnCard a / ((2 : ℝ) ^ a) ^ (n ^ 2 - 1)) atTop (nhds 1) ∧
          ((δ = 0 ∧ ∀ a, factoringCount a = (SLnCard a) ^ r₀) ∨
           (δ = 1 ∧ ∃ surfErr : ℕ → ℝ,
             (∀ a, factoringCount a = (SLnCard a) ^ (r₀ - 1) * (1 + surfErr a)) ∧
             (∀ a, 1 ≤ a → |surfErr a| ≤ SLnCard a / (((2 : ℝ) ^ a - 1) ^ (r₀ - 2))))) ∧
          (Tendsto (fun a : ℕ => Ycount a / ((2 : ℝ) ^ a) ^ ((r₀ - δ) * (n ^ 2 - 1)))
            atTop (nhds 1) → False)

/-- Explicit interface for Lemma 2.3 (comparing two towers of covers in a single fixed
finitely presented group `J`): cellular boundary Gram-matrix eigenvalue sequences `E1, E2`
whose normalized moments stabilize to limits depending only on `⋂_i J_i`. -/
structure TowerComparisonModel where
  Tower : Type
  KernelSet : Type
  towerIntersection : Tower → KernelSet
  towerIndex : Tower → ℕ → ℕ
  towerIndex_pos : ∀ T i, 0 < towerIndex T i
  towerB1Q : Tower → ℕ → ℕ
  d1 : ℕ
  E1 : Tower → EigenvalueSequence
  E2 : Tower → EigenvalueSequence
  hE1_N : ∀ T, (E1 T).N = towerIndex T
  hE2_N : ∀ T, (E2 T).N = towerIndex T
  hb1Q_cellular : ∀ T i,
    (towerB1Q T i : ℝ) / (towerIndex T i : ℝ) =
      (d1 : ℝ) - (((E1 T).s : ℝ) - (E1 T).normalizedNullity i)
               - (((E2 T).s : ℝ) - (E2 T).normalizedNullity i)
  momentLimit1 : KernelSet → ℕ → ℝ
  momentLimit2 : KernelSet → ℕ → ℝ
  hmoment1 : ∀ T k,
    Tendsto (fun i => (E1 T).moment i k) atTop (nhds (momentLimit1 (towerIntersection T) k))
  hmoment2 : ∀ T k,
    Tendsto (fun i => (E2 T).moment i k) atTop (nhds (momentLimit2 (towerIntersection T) k))

/-- Explicit interface for Theorem 2.1 (Kernel density): matches the paper's exact
quantifier order — after fixing `U ◁ Â` with `e = [C : C ∩ U] ≥ 2` and finite `dU`, there
exists an open subgroup `P₀ ≤ π(U)` of sufficiently large index `k`, a fresh `ProTwoModel`
applied to `A₀ ↪ P₀`, and ONE finitely presented surjection `J ↠ A₀` (chosen after fixing
`B = A₀ ∩ U`) with its `TowerComparisonModel` and two towers `T_A, T_B`. -/
structure KernelDensitySystem where
  δ : ℕ
  hδ_le : δ ≤ 1
  r : ℕ
  hr_pos : 1 + δ < r
  CTrivial : Prop
  KernelDense : Prop
  CompletionIso : Prop
  hC_iff_dense : CTrivial ↔ KernelDense
  hC_iff_iso : CTrivial ↔ CompletionIso
  /-- When `C ≠ 1`, choose open normal `U ◁ Â` with `e ≥ 2` and finite `dU`. For any
  requested lower bound `K₀`, there exists an achievable cover `P₀ ≤ π(U)` of index `k ≥ K₀`
  with a fresh `ProTwoModel` `M_P0` for `A₀ ↪ P₀`; once `M_P0.ProTwoInj` holds (proved by
  Lemma 2.2), there exists ONE finite presentation `J ↠ A₀` (modeled by `TC`) preserving
  `b₁(B'; 𝔽₂) = b₁(B; 𝔽₂) ≤ r₀ + dU` and two towers `T_A`, `T_B` with identical intersection,
  indices `s_i → ∞` and `e s_i`, lower Betti bound, and pro-2 Schreier upper bound. -/
  hcover_and_presentation : ¬ CTrivial →
    ∃ e dU : ℕ, 2 ≤ e ∧
      ∀ K₀ : ℕ, ∃ (k : ℕ) (M_P0 : ProTwoModel),
        K₀ ≤ k ∧
        (M_P0.ProTwoInj →
          let r₀ := 1 + δ + k * (r - 1 - δ)
          let c₀ := k * (r - 1 - δ)
          ∃ (b1F2_B : ℕ) (TC : TowerComparisonModel) (T_A T_B : TC.Tower),
            b1F2_B ≤ r₀ + dU ∧
            TC.towerIntersection T_A = TC.towerIntersection T_B ∧
            Tendsto (fun i => (TC.towerIndex T_A i : ℝ)) atTop atTop ∧
            (∀ i, TC.towerIndex T_B i = e * TC.towerIndex T_A i) ∧
            (∀ i, (1 + δ : ℝ) + (c₀ : ℝ) * (TC.towerIndex T_A i : ℝ) ≤ (TC.towerB1Q T_A i : ℝ)) ∧
            (∀ i, (TC.towerB1Q T_B i : ℝ) ≤ 1 + (TC.towerIndex T_A i : ℝ) * ((b1F2_B : ℝ) - 1)))

/-- Explicit interface for Corollary 2.4 (Fuchsian quotient recovery): individual Fuchsian
recognition [GoelCoc Theorem 1.1, GoelNonCoc Corollary B] supplies ONLY an abstract
isomorphism `v : A ≃* Γ` once Theorem 2.1 yields `Â ≅ Γ̂`; Lean constructs `u = v ∘ q` and
`α = ι ∘ v̂⁻¹` and proves both `f = α ∘ û` and `closure(ker u) = ker f`. -/
structure FuchsianRecoverySystem where
  kd : KernelDensitySystem
  isCocompact : Bool
  hδ_match : kd.δ = if isCocompact then 1 else 0
  /-- Discrete source `G` (finitely generated), discrete image `A ≤ Γ̂`, and non-elementary
  finitely generated Fuchsian target `Γ`. -/
  G : Type
  [instGroupG : Group G]
  [instFGG : Group.FG G]
  A : Type
  [instGroupA : Group A]
  Gamma : Type
  [instGroupGamma : Group Gamma]
  /-- Natural surjection `q : G ↠ A` onto the discrete image in `Γ̂`. -/
  q : G →* A
  hq_surj : Function.Surjective q
  /-- Profinite completions `Ĝ`, `Â`, `Γ̂` as groups (continuous homomorphisms modeled
  functorially). -/
  GHat : Type
  [instGroupGHat : Group GHat]
  AHat : Type
  [instGroupAHat : Group AHat]
  GammaHat : Type
  [instGroupGammaHat : Group GammaHat]
  /-- Given continuous epimorphism `f : Ĝ ↠ Γ̂` with topologically f.g. kernel. -/
  f : GHat →* GammaHat
  /-- Natural map `ι : Â → Γ̂` induced by inclusion `A ↪ Γ̂`, satisfying `ι ∘ q̂ = f`. -/
  iota : AHat →* GammaHat
  /-- Functorial profinite completion of homomorphisms on `G`, `A`, `Gamma`. -/
  compGA : (G →* A) → (GHat →* AHat)
  compGGamma : (G →* Gamma) → (GHat →* GammaHat)
  compAGamma : (A →* Gamma) → (AHat →* GammaHat)
  compGammaA : (Gamma →* A) → (GammaHat →* AHat)
  hfactor : iota.comp (compGA q) = f
  hcomp_assoc : ∀ (v : A →* Gamma), compGGamma (v.comp q) = (compAGamma v).comp (compGA q)
  hcomp_iso_left : ∀ (v : A ≃* Gamma),
    (compGammaA v.symm.toMonoidHom).comp (compAGamma v.toMonoidHom) = MonoidHom.id AHat
  hcomp_iso_right : ∀ (v : A ≃* Gamma),
    (compAGamma v.toMonoidHom).comp (compGammaA v.symm.toMonoidHom) = MonoidHom.id GammaHat
  /-- Predicate asserting a profinite map `Γ̂ → Γ̂` is a continuous automorphism (holds for
  the composite of continuous isomorphisms `ι` and `v̂⁻¹`). -/
  IsContAut : (GammaHat →* GammaHat) → Prop
  hcont_aut_of_iso : kd.CompletionIso → ∀ (v : A ≃* Gamma),
    IsContAut (iota.comp (compGammaA v.symm.toMonoidHom))
  /-- Closure of discrete kernels in `Ĝ` and profinite kernel of `f`. -/
  ClosedNormal : Type
  kerClosureSubgroup : Subgroup G → ClosedNormal
  kerProf : ClosedNormal
  hdense_eq : kd.KernelDense → kerClosureSubgroup q.ker = kerProf
  /-- Individual recognition [GoelCoc Theorem 1.1 / GoelNonCoc Corollary B]: once
  Theorem 2.1 establishes `Â ≅ Γ̂` (`kd.CompletionIso`), there exists an abstract
  isomorphism `v : A ≃* Γ`. -/
  hrecognize_iso : kd.CompletionIso → Nonempty (A ≃* Gamma)

attribute [instance]
  FuchsianRecoverySystem.instGroupG
  FuchsianRecoverySystem.instFGG
  FuchsianRecoverySystem.instGroupA
  FuchsianRecoverySystem.instGroupGamma
  FuchsianRecoverySystem.instGroupGHat
  FuchsianRecoverySystem.instGroupAHat
  FuchsianRecoverySystem.instGroupGammaHat

/-! ### Section 3 Interfaces: Products of Fuchsian Groups, Bridson's Conjecture, and Subdirect Kernels -/

/-- Explicit interface for Theorem 3.1(a),(b),(c): `D = (∏_{j=1}^s Γ_j) × ℤ^b` with a
finitely generated residually finite competitor `G`. Uses coordinatewise Corollary 2.4 to
construct `u : G →* ∏ Γ_j`, integral Smith-normal-form abelian retraction to construct
`v : G →* ℤ^b`, residual finiteness + five-lemma for Grothendieck injectivity, and
[BW pp. 1-2] + [BHMS Theorem D] + [BW Theorem B] + unconditional coset saturation for
`FP₂(ℚ)` surjectivity. -/
structure ProductProfiniteSystem where
  s : ℕ
  b : ℕ
  G : Type
  [instGroupG : Group G]
  [instFGG : Group.FG G]
  hG_RF : IsResiduallyFinite G
  /-- Non-elementary finitely generated Fuchsian factors `Γ_j`. -/
  Gamma : Fin s → Type
  [instGroupGamma : ∀ j, Group (Gamma j)]
  [instCountableGamma : ∀ j, Countable (Gamma j)]
  /-- Coordinate Fuchsian recovery systems matching `G` and `Gamma j`. -/
  coordRecovery : Fin s → FuchsianRecoverySystem
  hcoord_G : ∀ j, (coordRecovery j).G = G
  hcoord_Gamma : ∀ j, (coordRecovery j).Gamma = Gamma j
  /-- Concrete transport maps witnessing the type equalities `hcoord_G`, `hcoord_Gamma`. -/
  coordMap : ∀ j : Fin s, ((coordRecovery j).G →* (coordRecovery j).Gamma) → (G →* Gamma j)
  /-- Predicate that `G` is of type `FP₂(ℚ)`. -/
  G_isFP2Q : Prop
  /-- Predicate that a homomorphism `φ : G →* (∀ j, Gamma j) × (Fin b → Multiplicative ℤ)`
  induces an isomorphism on profinite completions. -/
  InducesProfIso :
    (G →* ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ))) → Prop
  /-- Predicate that `φ` realizes the prescribed profinite isomorphism `Ĝ ≅ X̂` (when `b = 0`)
  up to postcomposition by a product of individual completed factor automorphisms `∏ α_j`. -/
  RealizesUpToFactorAuts :
    (G →* ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ))) → Prop
  /-- Integral abelian retraction step (Smith normal form over `ℤ` from `ℤ̂`-retraction on
  `ker(u_ab) ≅ ℤ^b`): given the Fuchsian coordinate map `u : G →* ∏ Γ_j` built from
  Corollary 2.4, there exists a homomorphism `v : G →* (Fin b → Multiplicative ℤ)` such that
  the product map `u.prod v` induces an isomorphism on profinite completions (via the five
  lemma on `1 → K̂ → Ĝ → X̂ → 1`), and when `b = 0` realizes the prescribed profinite
  isomorphism up to the coordinate automorphisms `α_j`. -/
  habelian_retraction :
    ∀ (u_raw : ∀ j : Fin s, (coordRecovery j).G →* (coordRecovery j).Gamma)
      (α : ∀ j : Fin s, (coordRecovery j).GammaHat →* (coordRecovery j).GammaHat),
      (∀ j, Function.Surjective (u_raw j) ∧
        (coordRecovery j).IsContAut (α j) ∧
        (α j).comp ((coordRecovery j).compGGamma (u_raw j)) = (coordRecovery j).f ∧
        (coordRecovery j).kerClosureSubgroup (u_raw j).ker = (coordRecovery j).kerProf) →
      ∃ v : G →* (Fin b → Multiplicative ℤ),
        let u : G →* (∀ j : Fin s, Gamma j) := MonoidHom.pi (fun j => coordMap j (u_raw j))
        InducesProfIso (u.prod v) ∧ (b = 0 → RealizesUpToFactorAuts (u.prod v))
  /-- Residual finiteness gives injectivity of any homomorphism inducing an isomorphism on
  profinite completions (`IsResiduallyFinite G` means every `g ≠ 1` survives in `Ĝ`). -/
  hinj_of_prof_iso :
    ∀ φ : G →* ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)),
      IsResiduallyFinite G → InducesProfIso φ → Function.Injective φ
  /-- Fixed finite-index residually free subgroup `D₀ ≤ D` [BW pp. 1-2] (replacing each
  `Γ_j` by a finite-index free or closed orientable hyperbolic surface subgroup), chosen
  independently of the competitor embedding `φ`. -/
  D₀ : Subgroup ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ))
  /-- Profinite density of `φ.range` in `D` (without `FP₂(ℚ)`): the image meets every left
  coset of the open finite-index subgroup `D₀`. -/
  hD0_coset_meeting :
    ∀ φ : G →* ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)),
      Function.Injective φ → InducesProfIso φ →
      ∀ d, ∃ g ∈ φ.range, ∃ h ∈ D₀, d = g * h
  /-- Profinite density of `G₀ = φ.range ∩ D₀` in `D₀` (without `FP₂(ℚ)`): in every finite
  quotient `q : D₀ →* Q`, every `x ∈ D₀` matches some element of `φ.range ∩ D₀`. -/
  hD0_dense :
    ∀ φ : G →* ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)),
      Function.Injective φ → InducesProfIso φ →
      ∀ (Q : Type) [Group Q] [Finite Q] (q : D₀ →* Q) (x : D₀),
        ∃ y : D₀, (y : (∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)) ∈ φ.range ∧ q y = q x
  /-- Subgroup separability under `FP₂(ℚ)` via [BHMS Theorem D] + [BW Theorem B]: when `G`
  is `FP₂(ℚ)`, `G₀ = φ.range ∩ D₀` is finitely presented and hence profinitely closed in
  `D₀`, so every `x ∈ D₀ \ φ.range` is separated from `φ.range ∩ D₀` by a finite quotient. -/
  hD0_closed_fp2 :
    ∀ φ : G →* ((∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)),
      Function.Injective φ → InducesProfIso φ → G_isFP2Q →
      ∀ x : D₀, (x : (∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)) ∉ φ.range →
        ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : D₀ →* Q),
          ∀ y : D₀, (y : (∀ j : Fin s, Gamma j) × (Fin b → Multiplicative ℤ)) ∈ φ.range →
            q y ≠ q x

/-- Ambient product group `D = (∏_{j=1}^s Γ_j) × ℤ^b` of a `ProductProfiniteSystem`. -/
abbrev ProductProfiniteSystem.D (P : ProductProfiniteSystem) : Type :=
  (∀ j : Fin P.s, P.Gamma j) × (Fin P.b → Multiplicative ℤ)

attribute [instance]
  ProductProfiniteSystem.instGroupG
  ProductProfiniteSystem.instFGG
  ProductProfiniteSystem.instGroupGamma
  ProductProfiniteSystem.instCountableGamma

/-- Explicit interface for Corollary 3.2 (Bridson's conjecture on direct products of free
groups, including cyclic and trivial factors, and countably infinite genus of `F_r × F_r`
for `r ≥ 2`). Does NOT assume members embed: Lean derives every embedding from Theorem 3.1(a)
and proves countability from unconditional countability of f.g. subgroups of `F_r × F_r`. -/
structure BridsonConjectureSystem where
  /-- Product system for an arbitrary finite direct product of finite-rank free groups
  (separating nonabelian factors `s ≥ 0` and infinite cyclic factors `b ≥ 0`, with trivial
  factors absorbed), with a residually finite competitor `G` of type `FP₂(ℚ)`. -/
  prodFP2 : ProductProfiniteSystem
  hG_FP2 : prodFP2.G_isFP2Q
  /-- Rank `r ≥ 2` for `F_r × F_r`. -/
  r : ℕ
  hr : 2 ≤ r
  /-- Nonabelian free group factor `F_r` (countable). -/
  Fr : Type
  [instGroupFr : Group Fr]
  [instCountableFr : Countable Fr]
  /-- Index type of isomorphism classes in the absolute profinite genus of `F_r × F_r`
  among finitely generated residually finite groups. -/
  GenusClass : Type
  /-- Representative finitely generated residually finite competitor group for each class. -/
  memberSys : GenusClass → ProductProfiniteSystem
  hmember_s : ∀ c, (memberSys c).s = 2
  hmember_b : ∀ c, (memberSys c).b = 0
  /-- Identification of `(memberSys c).D` with `F_r × F_r`. -/
  hmember_D : ∀ c, (memberSys c).D ≃* (Fr × Fr)
  /-- Distinct classes have nonisomorphic representative groups. -/
  hclass_noniso : ∀ c₁ c₂ : GenusClass, c₁ ≠ c₂ →
    ¬ Nonempty ((memberSys c₁).G ≃* (memberSys c₂).G)
  /-- Lower bound [Bridson Theorem 4.3 / BRS Theorem 8.1, §8.6, Lemma 8.8 with `C₂ * C₃`]:
  infinitely many pairwise nonisomorphic finitely generated residually finite competitors. -/
  hgenus_infinite : Infinite GenusClass

/-- Explicit interface for Theorem 3.3 and Public Abstract (3.3 embedding):
`D = ∏_{i=1}^s F_{r_i}` (`s ≥ 3`), `χ : D → ℤ^m` (`m ≥ 0`, including `m = 0`) surjective on
each factor, `S = ker χ`. Uses coordinatewise Corollary 2.4 to build `u : G →* D`, the
intermediate closed coabelian subgroup `H = D ∩ ker λ` containing `u.range`, factorwise
Nielsen automorphism `Ψ : D ≃* D` carrying `H` onto `S`, and `[BHMS Thm D] + [BW Thm B]`
for `u.range = H` under `FP₂(ℚ)`. -/
structure StallingsSubdirectSystem where
  s : ℕ
  hs : 3 ≤ s
  m : ℕ
  F : Fin s → Type
  [instGroupF : ∀ i, Group (F i)]
  χ : (∀ i : Fin s, F i) →* (Fin m → Multiplicative ℤ)
  hχ_factor_surj : ∀ i : Fin s, Function.Surjective (fun x : F i => χ (Pi.mulSingle i x))
  G : Type
  [instGroupG : Group G]
  [instFGG : Group.FG G]
  hG_RF : IsResiduallyFinite G
  G_isFP2Q : Prop
  coordRecovery : Fin s → FuchsianRecoverySystem
  coordMap : ∀ i : Fin s, ((coordRecovery i).G →* (coordRecovery i).Gamma) → (G →* F i)
  /-- Predicate that a homomorphism `φ : G →* χ.ker` induces an isomorphism of profinite
  completions. -/
  InducesProfIsoKernel : (G →* χ.ker) → Prop
  /-- Intermediate closed coabelian subgroup `H = D ∩ ker λ` (`u.range ≤ H`), factorwise
  Nielsen ambient automorphism `Ψ : D ≃* D` carrying `H` onto `S = χ.ker`, profinite
  isomorphism of the resulting embedding `G →* S` (transporting `S`'s induced topology via
  `Ψ⁻¹` — NO `FP₂(ℚ)` needed), and closure `H ≤ u.range` when `G` is `FP₂(ℚ)` via
  [BHMS Theorem D] + [BW Theorem B]. -/
  hcoabelian_nielsen :
    ∀ (u_raw : ∀ i : Fin s, (coordRecovery i).G →* (coordRecovery i).Gamma)
      (α : ∀ i : Fin s, (coordRecovery i).GammaHat →* (coordRecovery i).GammaHat),
      (∀ i, Function.Surjective (u_raw i) ∧
        (coordRecovery i).IsContAut (α i) ∧
        (α i).comp ((coordRecovery i).compGGamma (u_raw i)) = (coordRecovery i).f ∧
        (coordRecovery i).kerClosureSubgroup (u_raw i).ker = (coordRecovery i).kerProf) →
      let u : G →* (∀ i : Fin s, F i) := MonoidHom.pi (fun i => coordMap i (u_raw i))
      ∃ (H : Subgroup (∀ i : Fin s, F i)) (Ψ : (∀ i : Fin s, F i) ≃* (∀ i : Fin s, F i)),
        u.range ≤ H ∧
        (∀ d, Ψ d ∈ χ.ker ↔ d ∈ H) ∧
        Function.Injective u ∧
        (∀ φ : G →* χ.ker, (∀ g, (φ g : ∀ i : Fin s, F i) = Ψ (u g)) →
          InducesProfIsoKernel φ) ∧
        (G_isFP2Q → H ≤ u.range)

/-! ### Section 4 Interfaces: Cyclic Kernel Topology and Closed Orientable Seifert 3-Manifolds -/

/-- Explicit interface for Lemma 4.2: Lean proves `K.FG` unconditionally via sign-action
normal generation (`cyclic_kernel_sign_fg_and_z_iso`), then deduces `ProfiniteInj` and
`K ≃* Multiplicative ℤ`. -/
structure CyclicKernelSystem where
  G : Type
  [instGroupG : Group G]
  K : Subgroup G
  hK_normal : K.Normal
  hK_comm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x
  hK_sign : ∀ g : G, (∀ x ∈ K, g * x * g⁻¹ = x) ∨ (∀ x ∈ K, g * x * g⁻¹ = x⁻¹)
  relators : Finset G
  hrelators_sub : (relators : Set G) ⊆ K
  hK_normGen : ∀ x ∈ K, x ∈ Subgroup.normalClosure (relators : Set G)
  ProfiniteInj : Prop
  hprofinite_inj_of_fg : K.FG → ProfiniteInj
  ClosureIsoZHat : Prop
  hiso_Z_of_fg_inj : K.FG → ProfiniteInj → ClosureIsoZHat →
    Nonempty (K ≃* Multiplicative ℤ)

/-- Raw completed-abelianization residue comparison equations `(eq:seifert-scale)` over a
torsion-free commutative ring `R` (modeling `ℤ̂`) between two orientable-base symbols `O₁, O₂`
(the orientation covers of `S, S'`). -/
structure RawSeifertScaling (O₁ O₂ : SeifertSymbol) where
  R : Type
  [instCommRingR : CommRing R]
  /-- Torsion-free integer embedding: multiplying a nonzero integer by a nonzero `R` element
  is nonzero (here stated cleanly via cancellation of nonzero integer multiples and `|d e| = |d e'|`). -/
  hcanc_int : ∀ (n : ℤ) (x : R), n ≠ 0 → (n : R) * x = 0 → x = 0
  /-- Common cone order `d = O₁.lcmOrders = O₂.lcmOrders`, with `O₂.cones` permuted to match
  cone orders `p_i` of `O₁.cones`. -/
  permCones : List ConeData
  hperm : List.Perm O₂.conePairs (permCones.map (fun c => (c.p, c.q)))
  hlen : permCones.length = O₁.cones.length
  horders : ∀ i : Fin O₁.cones.length,
    (permCones.get (i.cast hlen.symm)).p = (O₁.cones.get i).p
  /-- Fibre multiplier `lam` (global unit in `ℤ̂`), common base multiplier `kap` (a unit
  modulo `d = O₁.lcmOrders`), and abelianized lifts `m, k, t` satisfying the raw Section 4.3
  equations. -/
  lam : R
  kap : R
  m : Fin O₁.cones.length → R
  k : Fin O₁.cones.length → R
  t : Fin O₁.cones.length → R
  hcone_rel : ∀ i : Fin O₁.cones.length,
    ((O₁.cones.get i).p : R) * m i =
      k i * ((permCones.get (i.cast hlen.symm)).q : R) - lam * ((O₁.cones.get i).q : R)
  hk_rel : ∀ i : Fin O₁.cones.length,
    k i = kap + ((O₁.cones.get i).p : R) * t i
  hsurf_rel :
    (∑ i : Fin O₁.cones.length, m i) - lam * (O₁.b : R) =
      -kap * (O₂.b : R) + ∑ i : Fin O₁.cones.length, t i * ((permCones.get (i.cast hlen.symm)).q : R)
  /-- Supplied absolute Euler-number equality from applying the comparison in both directions
  (so `d * e(O₁)` and `d * e(O₂)` generate the same ideal of `ℤ̂` and hence have equal
  absolute value as integers). -/
  heuler_abs_eq : O₁.eulerNumber = O₂.eulerNumber ∨ O₁.eulerNumber = -O₂.eulerNumber
  /-- Reduction of `lam / kap` modulo `d = O₁.lcmOrders` gives a unit `u` coprime to `d`
  realizing `lam * q_i ≡ kap * q_i' (mod p_i)` as integer congruences
  `q_i' ≡ u * q_i (mod p_i)`; moreover when `lam = kap` then `u ≡ 1 (mod d)` and when
  `lam = -kap` then `u ≡ -1 (mod d)`. -/
  u : ℕ
  hu_coprime : Nat.Coprime u O₁.lcmOrders
  hu_cong : ∀ i : Fin O₁.cones.length,
    (∀ s : R, lam * ((O₁.cones.get i).q : R) - kap * ((permCones.get (i.cast hlen.symm)).q : R) =
      ((O₁.cones.get i).p : R) * s →
      (permCones.get (i.cast hlen.symm)).q = (u * (O₁.cones.get i).q) % (O₁.cones.get i).p)
  hu_of_eq : lam = kap → ∀ i : Fin O₁.cones.length,
    (permCones.get (i.cast hlen.symm)).q = (O₁.cones.get i).q
  hu_of_neg : lam = -kap → ∀ i : Fin O₁.cones.length,
    (permCones.get (i.cast hlen.symm)).q = (O₁.cones.get i).p - (O₁.cones.get i).q

/-- Explicit interface for Section 4 (Theorem 4.1(a),(b), Proposition 4.3, Corollary 4.4):
separates the non-circular intermediate steps (three small geometries, Nil/hyperbolic
competitor symbol recognition + raw `(eq:seifert-scale)` scaling equations on orientation
covers, presentation lifting for `e = 0` sufficiency, and ideal-circle common-sign rotation
numbers [BoundarySurvey Prop 2.20, 2.23]) from Lean's genuine algebraic proofs of rigidity
for `e ≠ 0`, common-unit necessity and sufficiency for `e = 0`, exact discrete distinctness,
Proposition 4.3, and Corollary 4.4. -/
structure ClosedSeifertSystem where
  Pi1 : SeifertSymbol → Type
  [instGroupPi1 : ∀ S, Group (Pi1 S)]
  [instFGPi1 : ∀ S, Group.FG (Pi1 S)]
  hPi1_RF : ∀ S, IsResiduallyFinite (Pi1 S)
  geometry : SeifertSymbol → SeifertGeometry
  hgeom_hyp_zero : ∀ S, geometry S = .hyperbolicZeroEuler ↔
    (S.isHyperbolicBase ∧ S.eulerNumber = 0)
  hgeom_nil_nonzero : ∀ S, geometry S = .nil → S.eulerNumber ≠ 0
  hgeom_hyp_nonzero : ∀ S, geometry S = .hyperbolicNonZeroEuler →
    S.isHyperbolicBase ∧ S.eulerNumber ≠ 0
  /-- Profinite equivalence relation `Ĝ ≅ Ĥ`. -/
  SameFiniteQuotients : ∀ {A B : Type} [Group A] [Group B], Prop
  /-- Spherical geometry: `π₁(S)` and every competitor `G` are finite groups admitting
  surjections in both directions (from equal sets of finite quotients); Lean proves
  unconditionally that mutually surjecting finite groups are isomorphic. -/
  hspherical_finite :
    ∀ (S : SeifertSymbol) (G : Type) [Group G] [Group.FG G],
      IsResiduallyFinite G →
      geometry S = .spherical →
      @SameFiniteQuotients G (Pi1 S) _ (instGroupPi1 S) →
      Finite G ∧ Finite (Pi1 S) ∧
      (∃ f : G →* Pi1 S, Function.Surjective f) ∧
      (∃ g : Pi1 S →* G, Function.Surjective g)
  /-- `S² × ℝ` geometry: either `π₁(S) ≃* ℤ` and every finite quotient of `G` is abelian
  (giving `G` abelian via residual finiteness and hence `G ≃* ℤ`), or both `π₁(S)` and `G`
  carry `IsInfiniteDihedral` (and Lean proves unconditionally that any two infinite dihedral
  groups are isomorphic). -/
  hs2xR_models :
    ∀ (S : SeifertSymbol) (G : Type) [Group G] [Group.FG G],
      IsResiduallyFinite G →
      geometry S = .s2xR →
      @SameFiniteQuotients G (Pi1 S) _ (instGroupPi1 S) →
      (Nonempty (Pi1 S ≃* Multiplicative ℤ) ∧
        (∀ (Q : Type) [Group Q] [Finite Q] (φ : G →* Q) (x y : G), φ x * φ y = φ y * φ x) ∧
        ((∀ x y : G, x * y = y * x) → Nonempty (G ≃* Multiplicative ℤ))) ∨
      (Nonempty (IsInfiniteDihedral (Pi1 S)) ∧ Nonempty (IsInfiniteDihedral G))
  /-- Flat geometry: predicate identifying orientable closed flat 3-manifold groups;
  competitors of a flat Seifert group are flat 3-manifold groups with isomorphic
  abelianizations, and [Platycosms Table 6] distinguishes the six groups by abelianization. -/
  IsFlat3ManifoldGroup : ∀ {A : Type} [Group A], Prop
  hflat_recognition :
    ∀ (S : SeifertSymbol) (G : Type) [Group G] [Group.FG G],
      IsResiduallyFinite G →
      geometry S = .flat →
      @SameFiniteQuotients G (Pi1 S) _ (instGroupPi1 S) →
      @IsFlat3ManifoldGroup (Pi1 S) (instGroupPi1 S) ∧
      @IsFlat3ManifoldGroup G _ ∧
      Nonempty (Abelianization G ≃* Abelianization (Pi1 S))
  hflat_ab_separates :
    ∀ (A B : Type) [Group A] [Group B],
      @IsFlat3ManifoldGroup A _ →
      @IsFlat3ManifoldGroup B _ →
      Nonempty (Abelianization A ≃* Abelianization B) →
      Nonempty (A ≃* B)
  /-- Section 4.2 + 4.3 recognition for Nil and hyperbolic-base symbols: via Theorem 2.1 +
  [GoelCoc Thm 1.1] / [GoelNEC Thm A, Prop 8.3] (preserving orientation character) or Nil
  pullback + Lemma 4.2 + torsion-free presentation constraints, any f.g. residually finite
  competitor `G` is isomorphic to `π₁(S')` for a normalized symbol `S'` with matching base
  orientability, matching orientation-cover base surface, and a `RawSeifertScaling` witness
  on `(S.orientationCover, S'.orientationCover)`. -/
  hrecognize_nil_or_hyp :
    ∀ (S : SeifertSymbol) (G : Type) [Group G] [Group.FG G],
      IsResiduallyFinite G →
      (geometry S = .nil ∨ geometry S = .hyperbolicNonZeroEuler ∨
       geometry S = .hyperbolicZeroEuler) →
      @SameFiniteQuotients G (Pi1 S) _ (instGroupPi1 S) →
      ∃ S' : SeifertSymbol,
        Nonempty (G ≃* Pi1 S') ∧
        S.base.isOrientable = S'.base.isOrientable ∧
        S.orientationCover.base = S'.orientationCover.base ∧
        Nonempty (RawSeifertScaling S.orientationCover S'.orientationCover)
  /-- Presentation lifting for `e = e' = 0` sufficiency: once Lean proves `IntegerLiftData S S'`
  (matching cone orders, `e = e' = 0`, `q'_i - u q_i = p_i a_i`, and `∑ a_i = u b - b'`),
  upgrading `u` to a unit `λ ∈ ℤ̂ˣ` on the presentation defines a profinite isomorphism
  `π₁(S')̂ ≃* π₁(S)̂`. -/
  hpresentation_lift_prof_iso :
    ∀ S S' : SeifertSymbol,
      S.isHyperbolicBase → S.eulerNumber = 0 → S'.eulerNumber = 0 → IntegerLiftData S S' →
      @SameFiniteQuotients (Pi1 S') (Pi1 S) (instGroupPi1 S') (instGroupPi1 S)
  /-- Discrete relabelling / fibre reversal: `DiscreteEquiv S S'` (permutation of equal-order
  cones or simultaneous negation `λ = -1`) gives an isomorphism `π₁(S') ≃* π₁(S)`. -/
  hdiscrete_iso_of_equiv :
    ∀ S S' : SeifertSymbol, S.DiscreteEquiv S' → Nonempty (Pi1 S' ≃* Pi1 S)
  /-- Discrete isomorphism rigidity on hyperbolic `e = 0` symbols via fibre preservation and
  ideal-circle boundary homeomorphisms [BoundarySurvey Prop 2.20, 2.23]: any discrete
  isomorphism `π₁(S') ≃* π₁(S)` preserves the base surface and sends the orientation-cover
  cone pairs to a permutation of either the same cone pairs or their simultaneous negations. -/
  hdiscrete_iso_rotation_sign :
    ∀ S S' : SeifertSymbol,
      S.isHyperbolicBase → S.eulerNumber = 0 → S'.eulerNumber = 0 →
      Nonempty (Pi1 S' ≃* Pi1 S) →
      S.base = S'.base ∧
      (List.Perm S.orientationCover.conePairs S'.orientationCover.conePairs ∨
       List.Perm S.orientationCover.negate.conePairs S'.orientationCover.conePairs)
  /-- Orientable Seifert presentation over `ℝP²` [Wilkes Prop 4.3]. -/
  hRP2_presentation :
    ∀ S : SeifertSymbol, S.base = .nonorientable 1 (Nat.le_refl 1) →
      Nonempty (IsRP2SeifertPresentation (Pi1 S) S)
  /-- Fibering over `S¹` implies a surjection `π₁(S) ↠ ℤ`. -/
  FibresOverCircle : SeifertSymbol → Prop
  hfibres_surj_int : ∀ S, FibresOverCircle S →
    ∃ φ : Pi1 S →* Multiplicative ℤ, Function.Surjective φ
  /-- Rational homology 3-sphere follows by Poincaré duality from `Hom(π₁(S), ℤ) = 0`. -/
  IsRationalHomologySphere : SeifertSymbol → Prop
  hrhs_of_no_hom_int : ∀ S,
    (∀ φ : Pi1 S →* Multiplicative ℤ, ∀ x, φ x = 1) → IsRationalHomologySphere S

/-! ### Section 5 Interface: Compact Orientable Seifert 3-Manifolds with Nonempty Boundary -/

/-- Explicit interface for Theorem 5.1 (nonempty boundary): separates the three cases of
[Xu §8.1 / Cor 8.3] into concrete intermediate structures (abelian finite quotients + f.g.
abelian structure for solid/thickened torus; concrete `IsSplitInversionZByZ` for the Klein
bottle twisted `I`-bundle; sign-vector presentations from Theorem 2.1 + [GoelNonCoc Thm A] +
Lemma 4.2 + [Wilkes Thm 2.4, Cor 2.3; BCR Cor 2.16] for virtually free bases), with Lean
proving abelianity from residual finiteness, Klein-bottle isomorphism unconditionally, and
sign-vector Nielsen normalization unconditionally. -/
structure BoundarySeifertSystem where
  case : BoundarySeifertCase
  Pi : Type
  [instGroupPi : Group Pi]
  G : Type
  [instGroupG : Group G]
  [instFGG : Group.FG G]
  hG_RF : IsResiduallyFinite G
  /-- Case 1 (solid torus `ℤ` and thickened torus `ℤ²`): `Π ≃* ℤ^r` (`r ∈ {1, 2}`), every
  finite quotient of `G` is abelian (since `Ĝ ≅ Π̂`), and once Lean proves `G` is abelian
  from residual finiteness, the f.g. abelian structure theorem gives `G ≃* ℤ^r`. -/
  hcase_torus : case = .solidOrThickenedTorus →
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧
      Nonempty (Pi ≃* (Fin r → Multiplicative ℤ)) ∧
      (∀ (Q : Type) [Group Q] [Finite Q] (φ : G →* Q) (x y : G), φ x * φ y = φ y * φ x) ∧
      ((∀ x y : G, x * y = y * x) → Nonempty (G ≃* (Fin r → Multiplicative ℤ)))
  /-- Case 2 (twisted `I`-bundle over Klein bottle `ℤ ⋊_{-1} ℤ`): both `Π` and `G` carry a
  split inversion extension `1 → ℤ → · → ℤ → 1` (`IsSplitInversionZByZ`), and Lean proves
  unconditionally that any two such groups are isomorphic via `KleinBottleGroup`. -/
  hcase_klein : case = .kleinBottleBundle →
    Nonempty (IsSplitInversionZByZ Pi) ∧ Nonempty (IsSplitInversionZByZ G)
  /-- Case 3 (virtually free base `B = F_ℓ * C_{p_1} * ⋯ * C_{p_a}`, `χ_orb < 0`):
  Theorem 2.1 + [GoelNonCoc Thm A] + Lemma 4.2 + torsion-freeness give presentations with
  sign vectors `ε_G, ε_Pi : SignVector ℓ` agreeing on centrality, and Nielsen-equivalent
  sign vectors give isomorphic groups. -/
  hcase_virtually_free : case = .hyperbolicVirtuallyFree →
    ∃ (ℓ : ℕ) (ε_G ε_Pi : SignVector ℓ),
      ((∀ j, ε_G j = true) ↔ (∀ j, ε_Pi j = true)) ∧
      (SignNielsenEquiv ε_G ε_Pi → Nonempty (G ≃* Pi))

attribute [instance]
  BridsonConjectureSystem.instGroupFr
  BridsonConjectureSystem.instCountableFr
  StallingsSubdirectSystem.instGroupF
  StallingsSubdirectSystem.instGroupG
  StallingsSubdirectSystem.instFGG
  CyclicKernelSystem.instGroupG
  RawSeifertScaling.instCommRingR
  ClosedSeifertSystem.instGroupPi1
  ClosedSeifertSystem.instFGPi1
  BoundarySeifertSystem.instGroupPi
  BoundarySeifertSystem.instGroupG
  BoundarySeifertSystem.instFGG

end BridsonSeifertProfinite
