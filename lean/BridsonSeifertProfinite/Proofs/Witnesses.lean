-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
public import BridsonSeifertProfinite.Proofs.Section4Algebra
public import BridsonSeifertProfinite.Proofs.Section4Main
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open scoped BigOperators Classical
open Filter Topology

/-! ### 1. Section 2 Witnesses -/

private noncomputable def witnessEmptyEigSeq : EigenvalueSequence where
  s := 0
  L := 2
  hL := by norm_num
  N := fun _ => 1
  hN := fun _ => Nat.zero_lt_one
  vals := fun _ j => j.elim0
  hnonneg := fun _ j => j.elim0
  hle := fun _ j => j.elim0
  hprod_pos := fun _ => by simp

private def witnessProTwo : ProTwoModel where
  δ := 0
  hδ_le := Nat.zero_le 1
  r := 2
  hr_pos := Nat.lt_succ_self 1
  d := 0
  ProTwoInj := True
  hpro_two_contradiction := fun h => (h trivial).elim

private noncomputable def witnessTowerComp : TowerComparisonModel where
  Tower := Unit
  KernelSet := Unit
  towerIntersection := fun _ => ()
  towerIndex := fun _ _ => 1
  towerIndex_pos := fun _ _ => Nat.zero_lt_one
  towerB1Q := fun _ _ => 0
  d1 := 0
  E1 := fun _ => witnessEmptyEigSeq
  E2 := fun _ => witnessEmptyEigSeq
  hE1_N := fun _ => rfl
  hE2_N := fun _ => rfl
  hb1Q_cellular := fun _ _ => by
    simp [EigenvalueSequence.normalizedNullity, witnessEmptyEigSeq, Finset.eq_empty_of_isEmpty]
  momentLimit1 := fun _ _ => 0
  momentLimit2 := fun _ _ => 0
  hmoment1 := fun _ _ => by
    simp [EigenvalueSequence.moment, witnessEmptyEigSeq]
    exact tendsto_const_nhds
  hmoment2 := fun _ _ => by
    simp [EigenvalueSequence.moment, witnessEmptyEigSeq]
    exact tendsto_const_nhds

def witnessKernelDensity : KernelDensitySystem where
  δ := 0
  hδ_le := Nat.zero_le 1
  r := 2
  hr_pos := Nat.lt_succ_self 1
  CTrivial := True
  KernelDense := True
  CompletionIso := True
  hC_iff_dense := Iff.rfl
  hC_iff_iso := Iff.rfl
  hcover_and_presentation := fun h => (h trivial).elim

def witnessFuchsianRecovery : FuchsianRecoverySystem where
  kd := witnessKernelDensity
  isCocompact := false
  hδ_match := rfl
  G := PUnit
  A := PUnit
  Gamma := PUnit
  q := MonoidHom.id PUnit
  hq_surj := Function.surjective_id
  GHat := PUnit
  AHat := PUnit
  GammaHat := PUnit
  f := MonoidHom.id PUnit
  iota := MonoidHom.id PUnit
  compGA := fun _ => MonoidHom.id PUnit
  compGGamma := fun _ => MonoidHom.id PUnit
  compAGamma := fun _ => MonoidHom.id PUnit
  compGammaA := fun _ => MonoidHom.id PUnit
  hfactor := rfl
  hcomp_assoc := fun _ => rfl
  hcomp_iso_left := fun _ => rfl
  hcomp_iso_right := fun _ => rfl
  IsContAut := fun _ => True
  hcont_aut_of_iso := fun _ _ => trivial
  ClosedNormal := PUnit
  kerClosureSubgroup := fun _ => PUnit.unit
  kerProf := PUnit.unit
  hdense_eq := fun _ => rfl
  hrecognize_iso := fun _ => ⟨MulEquiv.refl PUnit⟩

/-! ### 2. Section 3 & 4.1 & 5 Witnesses -/

private lemma isResiduallyFinite_of_finite (G : Type) [Group G] [Finite G] :
    IsResiduallyFinite G := fun _ hg => ⟨G, inferInstance, inferInstance, MonoidHom.id G, hg⟩

private def witnessProductTrivial : ProductProfiniteSystem where
  s := 0
  b := 0
  G := PUnit
  hG_RF := isResiduallyFinite_of_finite PUnit
  Gamma := fun _ => PUnit
  instGroupGamma := fun _ => inferInstance
  instCountableGamma := fun _ => inferInstance
  coordRecovery := fun j => j.elim0
  hcoord_G := fun j => j.elim0
  hcoord_Gamma := fun j => j.elim0
  coordMap := fun j => j.elim0
  G_isFP2Q := True
  InducesProfIso := fun _ => True
  RealizesUpToFactorAuts := fun _ => True
  habelian_retraction := fun _ _ _ => ⟨1, trivial, fun _ => trivial⟩
  hinj_of_prof_iso := fun _ _ _ _ _ _ => rfl
  D₀ := ⊤
  hD0_coset_meeting := fun φ _ _ d => ⟨1, φ.range.one_mem, d, trivial, (one_mul d).symm⟩
  hD0_dense := fun φ _ _ _ _ _ _ x =>
    ⟨⟨1, trivial⟩, φ.range.one_mem, by
      have : x = ⟨1, trivial⟩ := Subtype.ext (Subsingleton.elim _ _)
      rw [this]⟩
  hD0_closed_fp2 := fun φ _ _ _ x hx =>
    (hx ⟨PUnit.unit, Subsingleton.elim _ _⟩).elim

private def witnessStallingsTrivial : StallingsSubdirectSystem where
  s := 3
  hs := le_refl 3
  m := 0
  F := fun _ => PUnit
  χ := 1
  hχ_factor_surj := fun _ y => ⟨PUnit.unit, Subsingleton.elim _ y⟩
  G := PUnit
  hG_RF := isResiduallyFinite_of_finite PUnit
  G_isFP2Q := True
  coordRecovery := fun _ => witnessFuchsianRecovery
  coordMap := fun _ f => f
  InducesProfIsoKernel := fun _ => True
  hcoabelian_nielsen := fun _ _ _ =>
    ⟨⊤, MulEquiv.refl _, le_top, fun _ => ⟨fun _ => trivial, fun _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ => trivial,
      fun _ x _ => ⟨PUnit.unit, Subsingleton.elim _ x⟩⟩

private def witnessCyclicKernel : CyclicKernelSystem where
  G := PUnit
  K := ⊥
  hK_normal := Subgroup.normal_bot
  hK_comm := fun _ _ _ _ => rfl
  hK_sign := fun _ => Or.inl (fun _ _ => rfl)
  relators := ∅
  hrelators_sub := by simp
  hK_normGen := fun x hx => by
    have : x = 1 := hx
    rw [this]
    exact Subgroup.one_mem _
  ProfiniteInj := True
  hprofinite_inj_of_fg := fun _ => trivial
  ClosureIsoZHat := False
  hiso_Z_of_fg_inj := fun _ _ h => h.elim

private lemma fg_fin1_multZ : Group.FG (Fin 1 → Multiplicative ℤ) := by
  let g0 : Fin 1 → Multiplicative ℤ := fun _ => Multiplicative.ofAdd (1 : ℤ)
  refine Group.fg_iff.mpr ⟨{g0}, ?_, Set.finite_singleton g0⟩
  rw [eq_top_iff]
  intro f _
  have hf : f = g0 ^ (Multiplicative.toAdd (f 0)) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    change f 0 = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd (f 0))
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
    rfl
  rw [hf]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton g0)) _

private lemma rf_fin1_multZ : IsResiduallyFinite (Fin 1 → Multiplicative ℤ) := by
  intro f hf
  have h0 : f 0 ≠ 1 := by
    intro h1; apply hf; funext i; rw [Fin.eq_zero i]; exact h1
  set k : ℤ := Multiplicative.toAdd (f 0)
  have hk : k ≠ 0 := fun h => h0 (by simpa [k] using congrArg Multiplicative.ofAdd h)
  set N : ℕ := k.natAbs + 1
  have hN_gt : 1 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have : Finite (Multiplicative (ZMod N)) := Finite.of_equiv (ZMod N) Multiplicative.ofAdd
  let φ : (Fin 1 → Multiplicative ℤ) →* Multiplicative (ZMod N) :=
    { toFun := fun g => Multiplicative.ofAdd ((Multiplicative.toAdd (g 0) : ℤ) : ZMod N)
      map_one' := by simp
      map_mul' := fun x y => by simp [toAdd_mul, Int.cast_add, ofAdd_add] }
  refine ⟨Multiplicative (ZMod N), inferInstance, inferInstance, φ, ?_⟩
  intro hφ
  have hmod : (k : ZMod N) = 0 := by
    simpa [φ, k] using congrArg Multiplicative.toAdd hφ
  have hdvd : (N : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k N).mp hmod
  have hdvd_nat : N ∣ k.natAbs := Int.natCast_dvd.mp hdvd
  have hle : N ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) hdvd_nat
  omega

private def witnessBoundarySeifert : BoundarySeifertSystem where
  case := .solidOrThickenedTorus
  Pi := Fin 1 → Multiplicative ℤ
  G := Fin 1 → Multiplicative ℤ
  instFGG := fg_fin1_multZ
  hG_RF := rf_fin1_multZ
  hcase_torus := fun _ =>
    ⟨1, Or.inl rfl, ⟨MulEquiv.refl _⟩, fun _ _ _ φ x y => by rw [← map_mul, mul_comm, map_mul],
      fun _ => ⟨MulEquiv.refl _⟩⟩
  hcase_klein := fun h => by cases h
  hcase_virtually_free := fun h => by cases h

/-! ### 3. Concrete Non-Vacuity Model for `ClosedSeifertSystem` (`DihedralGroup (M S)`) -/

private lemma coneData_countable : Countable ConeData := by
  refine Function.Injective.countable (f := fun c : ConeData => (c.p, c.q)) ?_
  intro c₁ c₂ h
  exact coneData_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private lemma baseSurface_countable : Countable BaseSurface := by
  refine Function.Injective.countable
    (f := fun b : BaseSurface => match b with
      | .orientable g => Sum.inl g
      | .nonorientable g _ => Sum.inr g) ?_
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp at h
  · rw [h]
  · subst h; rfl

private lemma seifertSymbol_countable : Countable SeifertSymbol := by
  have : Countable ConeData := coneData_countable
  have : Countable BaseSurface := baseSurface_countable
  refine Function.Injective.countable
    (f := fun S : SeifertSymbol => (S.b, S.base, S.cones)) ?_
  intro S₁ S₂ h
  cases S₁; cases S₂; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma discreteEquiv_refl (S : SeifertSymbol) : S.DiscreteEquiv S :=
  ⟨rfl, Or.inl ⟨rfl, List.Perm.refl _⟩⟩

private lemma discreteEquiv_trans {S₁ S₂ S₃ : SeifertSymbol}
    (h₁₂ : S₁.DiscreteEquiv S₂) (h₂₃ : S₂.DiscreteEquiv S₃) : S₁.DiscreteEquiv S₃ := by
  rcases h₁₂ with ⟨hb₁₂, ⟨hbb₁₂, hp₁₂⟩ | ⟨hbb₁₂, hp₁₂⟩⟩ <;>
  rcases h₂₃ with ⟨hb₂₃, ⟨hbb₂₃, hp₂₃⟩ | ⟨hbb₂₃, hp₂₃⟩⟩
  · exact ⟨hb₁₂.trans hb₂₃, Or.inl ⟨hbb₁₂.trans hbb₂₃, hp₁₂.trans hp₂₃⟩⟩
  · refine ⟨hb₁₂.trans hb₂₃, Or.inr ⟨?_, ?_⟩⟩
    · have hlen : S₁.cones.length = S₂.cones.length := by
        simpa [SeifertSymbol.conePairs] using hp₁₂.length_eq
      simp only [SeifertSymbol.negate] at hbb₂₃ ⊢
      omega
    · have hmap := hp₁₂.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2))
      have h1 : S₁.conePairs.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2)) = S₁.negate.conePairs := by
        simp [SeifertSymbol.conePairs, SeifertSymbol.negate, ConeData.negate, List.map_map,
          Function.comp_def]
      have h2 : S₂.conePairs.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2)) = S₂.negate.conePairs := by
        simp [SeifertSymbol.conePairs, SeifertSymbol.negate, ConeData.negate, List.map_map,
          Function.comp_def]
      rw [h1, h2] at hmap
      exact hmap.trans hp₂₃
  · exact ⟨hb₁₂.trans hb₂₃, Or.inr ⟨hbb₁₂.trans hbb₂₃, hp₁₂.trans hp₂₃⟩⟩
  · refine ⟨hb₁₂.trans hb₂₃, Or.inl ⟨?_, ?_⟩⟩
    · have hlen : S₁.cones.length = S₂.cones.length := by
        simpa [SeifertSymbol.negate, SeifertSymbol.conePairs] using hp₁₂.length_eq
      simp only [SeifertSymbol.negate] at hbb₁₂ hbb₂₃
      omega
    · have hmap := hp₁₂.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2))
      have hinv : ∀ c : ConeData, (c.p, c.p - (c.p - c.q)) = (c.p, c.q) := fun c =>
        Prod.ext rfl (Nat.sub_sub_self (Nat.le_of_lt c.hq_lt))
      have h1 : S₁.negate.conePairs.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2)) = S₁.conePairs := by
        simp only [SeifertSymbol.conePairs, SeifertSymbol.negate, ConeData.negate, List.map_map,
          Function.comp_def]
        exact List.map_congr_left (fun c _ => hinv c)
      have h2 : S₂.conePairs.map (fun pq : ℕ × ℕ => (pq.1, pq.1 - pq.2)) = S₂.negate.conePairs := by
        simp [SeifertSymbol.conePairs, SeifertSymbol.negate, ConeData.negate, List.map_map,
          Function.comp_def]
      rw [h1, h2] at hmap
      exact hmap.trans hp₂₃

private lemma lcmOrders_eq_of_perm_orders {L₁ L₂ : List ConeData}
    (hperm : List.Perm (L₁.map (·.p)) (L₂.map (·.p))) :
    L₁.foldr (fun c acc => Nat.lcm c.p acc) 1 = L₂.foldr (fun c acc => Nat.lcm c.p acc) 1 := by
  have hfold : ∀ (L : List ConeData),
      L.foldr (fun c acc => Nat.lcm c.p acc) 1 = (L.map (·.p)).foldr Nat.lcm 1 := by
    intro L; induction L with | nil => rfl | cons a t ih => simp [ih]
  rw [hfold L₁, hfold L₂]
  have hperm_fold : ∀ {A B : List ℕ}, List.Perm A B → A.foldr Nat.lcm 1 = B.foldr Nat.lcm 1 := by
    intro A B hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp only [List.foldr_cons]; rw [← Nat.lcm_assoc, Nat.lcm_comm y x, Nat.lcm_assoc]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hperm_fold hperm

private lemma lcmOrders_eq_of_discreteEquiv {S₁ S₂ : SeifertSymbol}
    (h : S₁.DiscreteEquiv S₂) : S₁.lcmOrders = S₂.lcmOrders := by
  rcases h with ⟨_, ⟨_, hp⟩ | ⟨_, hp⟩⟩
  · have hord := hp.map Prod.fst
    simp only [SeifertSymbol.conePairs, List.map_map, Function.comp_def] at hord
    exact lcmOrders_eq_of_perm_orders hord
  · have hord := hp.map Prod.fst
    simp only [SeifertSymbol.negate, SeifertSymbol.conePairs, ConeData.negate, List.map_map,
      Function.comp_def] at hord
    exact lcmOrders_eq_of_perm_orders hord

private def seifertSetoid : Setoid SeifertSymbol where
  r := SeifertSymbol.DiscreteEquiv
  iseqv := ⟨discreteEquiv_refl, discreteEquiv_symm, discreteEquiv_trans⟩

private noncomputable def seifertClassRank : Quotient seifertSetoid → ℕ := by
  have : Countable SeifertSymbol := seifertSymbol_countable
  have : Countable (Quotient seifertSetoid) :=
    Function.Surjective.countable (f := Quotient.mk seifertSetoid) Quotient.mk_surjective
  exact Classical.choose (Countable.exists_injective_nat (Quotient seifertSetoid))

private lemma seifertClassRank_injective : Function.Injective seifertClassRank := by
  have : Countable SeifertSymbol := seifertSymbol_countable
  have : Countable (Quotient seifertSetoid) :=
    Function.Surjective.countable (f := Quotient.mk seifertSetoid) Quotient.mk_surjective
  exact Classical.choose_spec (Countable.exists_injective_nat (Quotient seifertSetoid))

private noncomputable def classLcmBound (n : ℕ) : ℕ :=
  if h : ∃ q : Quotient seifertSetoid, seifertClassRank q = n then
    Quotient.liftOn (Classical.choose h) SeifertSymbol.lcmOrders
      (fun _ _ hde => lcmOrders_eq_of_discreteEquiv hde)
  else 1

private noncomputable def primeSeq : ℕ → ℕ
  | 0 => Classical.choose (Nat.exists_infinite_primes (classLcmBound 0 + 2))
  | n + 1 => Classical.choose (Nat.exists_infinite_primes (max (primeSeq n) (classLcmBound (n + 1)) + 1))

private lemma primeSeq_spec (n : ℕ) :
    Nat.Prime (primeSeq n) ∧ classLcmBound n < primeSeq n := by
  cases n with
  | zero =>
    unfold primeSeq
    have h := Classical.choose_spec (Nat.exists_infinite_primes (classLcmBound 0 + 2))
    exact ⟨h.2, by omega⟩
  | succ n =>
    unfold primeSeq
    have h := Classical.choose_spec
      (Nat.exists_infinite_primes (max (primeSeq n) (classLcmBound (n + 1)) + 1))
    exact ⟨h.2, by have := le_max_right (primeSeq n) (classLcmBound (n + 1)); omega⟩

private lemma primeSeq_strictMono : StrictMono primeSeq := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  change primeSeq n < Classical.choose
    (Nat.exists_infinite_primes (max (primeSeq n) (classLcmBound (n + 1)) + 1))
  have h := Classical.choose_spec
    (Nat.exists_infinite_primes (max (primeSeq n) (classLcmBound (n + 1)) + 1))
  have := le_max_left (primeSeq n) (classLcmBound (n + 1))
  omega

private noncomputable def symbolPrime (S : SeifertSymbol) : ℕ :=
  primeSeq (seifertClassRank (Quotient.mk seifertSetoid S))

private lemma symbolPrime_prime (S : SeifertSymbol) : Nat.Prime (symbolPrime S) :=
  (primeSeq_spec _).1

private lemma symbolPrime_gt_lcm (S : SeifertSymbol) : S.lcmOrders < symbolPrime S := by
  have hlt := (primeSeq_spec (seifertClassRank (Quotient.mk seifertSetoid S))).2
  have heq : classLcmBound (seifertClassRank (Quotient.mk seifertSetoid S)) = S.lcmOrders := by
    unfold classLcmBound
    split_ifs with hex
    · have hq : Classical.choose hex = Quotient.mk seifertSetoid S :=
        seifertClassRank_injective (Classical.choose_spec hex)
      rw [hq]
      rfl
    · exact (hex ⟨Quotient.mk seifertSetoid S, rfl⟩).elim
  rw [heq] at hlt
  exact hlt

private lemma symbolPrime_eq_iff (S₁ S₂ : SeifertSymbol) :
    symbolPrime S₁ = symbolPrime S₂ ↔ S₁.DiscreteEquiv S₂ := by
  constructor
  · intro h
    have h1 := primeSeq_strictMono.injective h
    have h2 := seifertClassRank_injective h1
    exact Quotient.exact h2
  · intro h
    unfold symbolPrime
    rw [Quotient.sound h]

/-- Concrete `IsRP2SeifertPresentation (DihedralGroup M) S` whenever `M` is prime,
`S.lcmOrders < M`, and `S.eulerNumber = 0`: take `h = r 1`, `c = sr 0`,
`a_i = r (-q_i * p_i⁻¹ mod M)`. -/
private noncomputable def dihedralRP2Presentation (S : SeifertSymbol) (M : ℕ)
    (hM_prime : Nat.Prime M) (hM_gt : S.lcmOrders < M) (he0 : S.eulerNumber = 0) :
    IsRP2SeifertPresentation (DihedralGroup M) S := by
  haveI : Fact M.Prime := ⟨hM_prime⟩
  let h : DihedralGroup M := DihedralGroup.r 1
  let c : DihedralGroup M := DihedralGroup.sr 0
  let coeff : Fin S.cones.length → ZMod M :=
    fun i => -(((S.cones.get i).q : ZMod M) * ((S.cones.get i).p : ZMod M)⁻¹)
  let a : Fin S.cones.length → DihedralGroup M := fun i => DihedralGroup.r (coeff i)
  have hr_pow : ∀ (x : ZMod M) (k : ℕ), (DihedralGroup.r x) ^ k = DihedralGroup.r ((k : ZMod M) * x) := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      change DihedralGroup.r ((k : ZMod M) * x + x) = DihedralGroup.r (((k + 1 : ℕ) : ZMod M) * x)
      push_cast; ring_nf
  have hr_zpow : ∀ (z : ℤ), (DihedralGroup.r (1 : ZMod M)) ^ z = DihedralGroup.r (z : ZMod M) := by
    intro z
    cases z with
    | ofNat k =>
      have h1 := hr_pow (1 : ZMod M) k
      simp [Int.ofNat_eq_natCast, zpow_natCast, h1]
    | negSucc k =>
      have h1 := hr_pow (1 : ZMod M) (k + 1)
      have hinv : (DihedralGroup.r (1 : ZMod M)) ^ Int.negSucc k =
          ((DihedralGroup.r (1 : ZMod M)) ^ (k + 1))⁻¹ := by simp [zpow_negSucc]
      rw [hinv, h1]
      change DihedralGroup.r (-(((k + 1 : ℕ) : ZMod M) * 1)) = DihedralGroup.r (Int.negSucc k : ZMod M)
      simp [Int.negSucc_eq]
  have hp_ne0 : ∀ i : Fin S.cones.length, ((S.cones.get i).p : ZMod M) ≠ 0 := by
    intro i h0
    have hdvd : M ∣ (S.cones.get i).p := (ZMod.natCast_eq_zero_iff _ M).mp h0
    have hle : (S.cones.get i).p ≤ S.lcmOrders :=
      Nat.le_of_dvd (lcmOrders_pos S) (dvd_lcmOrders_of_mem (List.get_mem _ _))
    have hpos : 0 < (S.cones.get i).p := by have := (S.cones.get i).hp; omega
    have := Nat.le_of_dvd hpos hdvd
    omega
  refine
    { h := h
      c := c
      a := a
      hgen := ?_
      hconj := ?_
      hcone := ?_
      hsurf := ?_ }
  · rw [eq_top_iff]
    intro x _
    have hh_mem : h ∈ Subgroup.closure ({h, c} ∪ Set.range a) :=
      Subgroup.subset_closure (by simp)
    have hc_mem : c ∈ Subgroup.closure ({h, c} ∪ Set.range a) :=
      Subgroup.subset_closure (by simp)
    have hr_mem : ∀ k : ZMod M, DihedralGroup.r k ∈ Subgroup.closure ({h, c} ∪ Set.range a) := by
      intro k
      have hk : DihedralGroup.r k = h ^ (k.val) := by
        rw [hr_pow, mul_one, ZMod.natCast_zmod_val]
      rw [hk]
      exact Subgroup.pow_mem _ hh_mem _
    cases x with
    | r k => exact hr_mem k
    | sr k =>
      have hsr : DihedralGroup.sr k = c * DihedralGroup.r k := by
        change DihedralGroup.sr k = DihedralGroup.sr (0 + k)
        simp
      rw [hsr]
      exact Subgroup.mul_mem _ hc_mem (hr_mem k)
  · change DihedralGroup.sr (0 : ZMod M) * DihedralGroup.r (1 : ZMod M) *
        (DihedralGroup.sr (0 : ZMod M))⁻¹ = (DihedralGroup.r (1 : ZMod M))⁻¹
    have hinv_c : (DihedralGroup.sr (0 : ZMod M))⁻¹ = DihedralGroup.sr 0 := rfl
    have hinv_h : (DihedralGroup.r (1 : ZMod M))⁻¹ = DihedralGroup.r (-1) := rfl
    rw [hinv_c, hinv_h, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    simp
  · intro i
    rw [hr_pow, hr_zpow]
    congr 1
    simp only [coeff, Int.cast_neg, Int.cast_natCast]
    have hne := hp_ne0 i
    field_simp [hne]
  · have hlist_prod : ∀ {n : ℕ} (v : Fin n → ZMod M),
        (List.ofFn (fun i => DihedralGroup.r (v i))).prod = DihedralGroup.r (∑ i, v i) := by
      intro n
      induction n with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [List.ofFn_succ, List.prod_cons, ih (fun i => v i.succ), Fin.sum_univ_succ]
        rfl
    have hc2 : c ^ 2 = 1 := by
      rw [sq]
      change DihedralGroup.r ((0 : ZMod M) - 0) = DihedralGroup.r 0
      simp
    rw [hlist_prod coeff, hc2, mul_one, hr_zpow]
    congr 1
    -- Show ∑ coeff i = (S.b : ZMod M) from cleared_euler_eq_int and he0
    set d := S.lcmOrders
    have hd_ne0 : (d : ZMod M) ≠ 0 := by
      intro h0
      have hdvd : M ∣ d := (ZMod.natCast_eq_zero_iff d M).mp h0
      have hle := Nat.le_of_dvd (lcmOrders_pos S) hdvd
      omega
    have hclear : (d : ℤ) * S.b + ∑ i : Fin S.cones.length,
        ((d / (S.cones.get i).p : ℕ) : ℤ) * ((S.cones.get i).q : ℤ) = 0 := by
      apply Int.cast_injective (α := ℚ)
      have h1 := cleared_euler_eq_int S
      dsimp only at h1
      rw [he0, neg_zero, mul_zero] at h1
      simpa using h1.symm
    have hclearZ : (d : ZMod M) * (S.b : ZMod M) + ∑ i : Fin S.cones.length,
        ((d / (S.cones.get i).p : ℕ) : ZMod M) * ((S.cones.get i).q : ZMod M) = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod M) hclear
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_zero] at hcast
      exact hcast
    have hmul_d : (d : ZMod M) * (∑ i : Fin S.cones.length, coeff i) = (d : ZMod M) * (S.b : ZMod M) := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin S.cones.length,
          (d : ZMod M) * coeff i =
            -(((d / (S.cones.get i).p : ℕ) : ZMod M) * ((S.cones.get i).q : ZMod M)) := by
        intro i
        have hdvd : (S.cones.get i).p ∣ d := dvd_lcmOrders_of_mem (List.get_mem _ _)
        have hdmul : ((d / (S.cones.get i).p : ℕ) : ZMod M) * ((S.cones.get i).p : ZMod M) =
            (d : ZMod M) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
        simp only [coeff]
        rw [← hdmul]
        have hne := hp_ne0 i
        field_simp [hne]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_neg_distrib]
      exact eq_of_sub_eq_zero (by linear_combination -hclearZ)
    exact mul_left_cancel₀ hd_ne0 hmul_d

private noncomputable def witnessMod (S : SeifertSymbol) : ℕ :=
  if S.isHyperbolicBase ∧ S.eulerNumber = 0 then symbolPrime S else 1

private lemma witnessMod_pos (S : SeifertSymbol) : 0 < witnessMod S := by
  unfold witnessMod
  split_ifs
  · exact (symbolPrime_prime S).pos
  · exact Nat.zero_lt_one

private noncomputable abbrev witnessClosedPi1 (S : SeifertSymbol) : Type :=
  DihedralGroup (witnessMod S)

private lemma witnessClosedCardPi1 (S : SeifertSymbol) :
    Nat.card (witnessClosedPi1 S) = 2 * witnessMod S := by
  have : NeZero (witnessMod S) := ⟨Nat.ne_of_gt (witnessMod_pos S)⟩
  rw [Nat.card_eq_fintype_card, DihedralGroup.card]

private lemma witnessClosedIso_iff {S₁ S₂ : SeifertSymbol}
    (h₁ : S₁.isHyperbolicBase ∧ S₁.eulerNumber = 0)
    (h₂ : S₂.isHyperbolicBase ∧ S₂.eulerNumber = 0) :
    Nonempty (witnessClosedPi1 S₁ ≃* witnessClosedPi1 S₂) ↔ S₁.DiscreteEquiv S₂ := by
  constructor
  · rintro ⟨e⟩
    have hcard := Nat.card_congr e.toEquiv
    rw [witnessClosedCardPi1 S₁, witnessClosedCardPi1 S₂] at hcard
    have hm1 : witnessMod S₁ = symbolPrime S₁ := by simp [witnessMod, h₁]
    have hm2 : witnessMod S₂ = symbolPrime S₂ := by simp [witnessMod, h₂]
    rw [hm1, hm2] at hcard
    exact (symbolPrime_eq_iff S₁ S₂).mp (by omega)
  · intro hde
    have hm : witnessMod S₁ = witnessMod S₂ := by
      simp only [witnessMod, h₁, h₂, and_self, ↓reduceIte]
      exact (symbolPrime_eq_iff S₁ S₂).mpr hde
    unfold witnessClosedPi1
    rw [hm]
    exact ⟨MulEquiv.refl _⟩

private lemma commonUnitRelated_of_discrete_left {S₁ S₂ S₃ : SeifertSymbol}
    (hde : S₁.DiscreteEquiv S₂) (hcur : S₂.CommonUnitRelated S₃) :
    S₁.CommonUnitRelated S₃ := by
  rcases hcur with ⟨hb₂₃, he₂, he₃, u, hu, hperm₂₃⟩
  have hlcm : S₁.lcmOrders = S₂.lcmOrders := lcmOrders_eq_of_discreteEquiv hde
  rcases hde with ⟨hb₁₂, ⟨_, hp₁₂⟩ | ⟨_, hp₁₂⟩⟩
  · have he₁ : S₁.eulerNumber = 0 := by
      have := (eulerNumber_eq_iff_b_eq_of_perm_conePairs hp₁₂).mpr ‹S₁.b = S₂.b›
      exact this.trans he₂
    have hmap := hp₁₂.map (fun pq : ℕ × ℕ => (pq.1, (u * pq.2) % pq.1))
    simp only [SeifertSymbol.conePairs, List.map_map, Function.comp_def] at hmap
    exact ⟨hb₁₂.trans hb₂₃, he₁, he₃, u, hlcm ▸ hu, hperm₂₃.trans hmap.symm⟩
  · have he₁ : S₁.eulerNumber = 0 := by
      have := (eulerNumber_eq_iff_b_eq_of_perm_conePairs hp₁₂).mpr ‹S₁.negate.b = S₂.b›
      rw [eulerNumber_negate] at this
      linarith
    -- Multiply u by (d - 1) mod d (which is -1 mod p_i for every p_i ∣ d)
    set d := S₁.lcmOrders
    have hd_pos : 0 < d := lcmOrders_pos S₁
    let u' : ℕ := if d = 1 then 1 else u * (d - 1)
    have hu' : Nat.Coprime u' d := by
      by_cases hd1 : d = 1
      · simp [u', hd1]
      · simp only [u', hd1, ↓reduceIte]
        have hdm1 : Nat.Coprime (d - 1) d :=
          (Nat.coprime_self_sub_left (by omega : 1 ≤ d)).mpr (Nat.coprime_one_left d)
        exact (hlcm ▸ hu).mul_left hdm1
    have hmap := hp₁₂.map (fun pq : ℕ × ℕ => (pq.1, (u * pq.2) % pq.1))
    have hcongr : S₁.negate.conePairs.map (fun pq : ℕ × ℕ => (pq.1, (u * pq.2) % pq.1)) =
        S₁.cones.map (fun c => (c.p, (u' * c.q) % c.p)) := by
      simp only [SeifertSymbol.negate, SeifertSymbol.conePairs, ConeData.negate, List.map_map,
        Function.comp_def]
      refine List.map_congr_left ?_
      intro c hc
      congr 1
      have hdvd : c.p ∣ d := dvd_lcmOrders_of_mem hc
      have hd_ne1 : d ≠ 1 := by
        intro h1; have hle := Nat.le_of_dvd (by omega) hdvd; have := c.hp; omega
      simp only [u', hd_ne1, ↓reduceIte]
      -- In ZMod c.p, u * (c.p - c.q) ≡ u * (d - 1) * c.q (mod c.p)
      have : NeZero c.p := ⟨by have := c.hp; omega⟩
      have hz : ((u * (c.p - c.q) : ℕ) : ZMod c.p) = ((u * (d - 1) * c.q : ℕ) : ZMod c.p) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt c.hq_lt),
          Nat.cast_sub (by omega : 1 ≤ d), ZMod.natCast_self,
          (ZMod.natCast_eq_zero_iff d c.p).mpr hdvd]
        ring
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      exact hv
    rw [hcongr] at hmap
    simp only [SeifertSymbol.conePairs, List.map_map, Function.comp_def] at hmap
    exact ⟨hb₁₂.trans hb₂₃, he₁, he₃, u', hu', hperm₂₃.trans hmap.symm⟩

private lemma commonUnitRelated_of_integerLiftData {S S' : SeifertSymbol}
    (lift : IntegerLiftData S S') : S.CommonUnitRelated S' := by
  refine ⟨lift.hbase, lift.he0, lift.he'0, lift.u, lift.hu_coprime, ?_⟩
  have hmatch : lift.permCones.map (fun c => (c.p, c.q)) =
      S.cones.map (fun c => (c.p, (lift.u * c.q) % c.p)) := by
    refine List.ext_getElem (by simp [lift.hlen]) ?_
    intro i hi1 hi2
    have hi : i < S.cones.length := by simpa using hi2
    have hip : i < lift.permCones.length := by rw [lift.hlen]; exact hi
    simp only [List.getElem_map]
    have h1 : lift.permCones[i]'hip = lift.permCones.get (Fin.cast lift.hlen.symm ⟨i, hi⟩) := rfl
    have h2 : S.cones[i]'hi = S.cones.get ⟨i, hi⟩ := rfl
    rw [h1, h2]
    refine Prod.ext (lift.horders ⟨i, hi⟩) ?_
    have hc := lift.hshift_cone ⟨i, hi⟩
    set c := S.cones.get ⟨i, hi⟩
    set c' := lift.permCones.get (Fin.cast lift.hlen.symm ⟨i, hi⟩)
    have hlt : c'.q < c.p := by rw [← lift.horders ⟨i, hi⟩]; exact c'.hq_lt
    have hmodZ : ((c'.q : ℤ) % (c.p : ℤ)) = ((lift.u * c.q : ℕ) : ℤ) % (c.p : ℤ) := by
      have h1 : (c'.q : ℤ) = ((lift.u * c.q : ℕ) : ℤ) + (c.p : ℤ) * lift.shifts ⟨i, hi⟩ := by
        push_cast; linarith
      rw [h1, Int.add_mul_emod_self_left]
    have hL : (c'.q : ℤ) % (c.p : ℤ) = (c'.q : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
    rw [hL] at hmodZ
    have hR : (((lift.u * c.q : ℕ) : ℤ) % (c.p : ℤ)) = (((lift.u * c.q) % c.p : ℕ) : ℤ) := by
      exact_mod_cast (Int.natCast_emod (lift.u * c.q) c.p).symm
    rw [hR] at hmodZ
    exact Int.ofNat.inj hmodZ
  rw [← hmatch]
  exact lift.hperm

private lemma rawSeifertScaling_of_commonUnit {S S' : SeifertSymbol}
    (hcur : S.CommonUnitRelated S') :
    Nonempty (RawSeifertScaling S.orientationCover S'.orientationCover) := by
  have hcur_O : S.orientationCover.CommonUnitRelated S'.orientationCover := by
    rcases hcur with ⟨hbase, he0, he'0, u, hu, hperm⟩
    cases hb : S.base with
    | orientable g =>
      have hb' : S'.base = .orientable g := hbase.symm.trans hb
      have h1 : S.orientationCover = S := by simp [SeifertSymbol.orientationCover, hb]
      have h2 : S'.orientationCover = S' := by simp [SeifertSymbol.orientationCover, hb']
      rw [h1, h2]
      exact ⟨hbase, he0, he'0, u, hu, hperm⟩
    | nonorientable g hpos =>
      have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
      have hnon : S.base.isOrientable = false := by simp [hb, BaseSurface.isOrientable]
      have hnon' : S'.base.isOrientable = false := by simp [hb', BaseSurface.isOrientable]
      refine ⟨?_, ?_, ?_, u, ?_, ?_⟩
      · simp [SeifertSymbol.orientationCover, hb, hb']
      · rw [(seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S hnon).2, he0, mul_zero]
      · rw [(seifert_residue_scaling_and_nonorientable_halving_proof.{0, 0}.2.1 S' hnon').2, he'0, mul_zero]
      · rw [lcmOrders_orientationCover]; exact hu
      · simp only [SeifertSymbol.orientationCover, SeifertSymbol.conePairs, hb, hb', List.map_append]
        exact hperm.append hperm
  rcases integerLiftData_of_commonUnitRelated hcur_O with ⟨lift⟩
  set O₁ := S.orientationCover
  set O₂ := S'.orientationCover
  refine ⟨{
    R := ℤ
    hcanc_int := fun n x hn h => (mul_eq_zero.mp h).resolve_left hn
    permCones := lift.permCones
    hperm := lift.hperm
    hlen := lift.hlen
    horders := lift.horders
    lam := (lift.u : ℤ)
    kap := 1
    m := lift.shifts
    k := fun _ => 1
    t := fun _ => 0
    hcone_rel := fun i => by
      have h := lift.hshift_cone i
      simp only [one_mul]
      linarith
    hk_rel := fun _ => by simp
    hsurf_rel := by
      have h := lift.hshift_sum
      simp only [zero_mul, Finset.sum_const_zero, add_zero, neg_mul, one_mul, Int.cast_id]
      linarith
    heuler_abs_eq := Or.inl (lift.he0.trans lift.he'0.symm)
    u := lift.u
    hu_coprime := lift.hu_coprime
    hu_cong := fun i s hs => by
      set c := O₁.cones.get i
      set c' := lift.permCones.get (i.cast lift.hlen.symm)
      have hlt : c'.q < c.p := by rw [← lift.horders i]; exact c'.hq_lt
      have hmodZ : ((c'.q : ℤ) % (c.p : ℤ)) = ((lift.u * c.q : ℕ) : ℤ) % (c.p : ℤ) := by
        have h1 : ((lift.u * c.q : ℕ) : ℤ) = (c'.q : ℤ) + (c.p : ℤ) * s := by
          push_cast; linarith
        rw [h1, Int.add_mul_emod_self_left]
      have hL : (c'.q : ℤ) % (c.p : ℤ) = (c'.q : ℤ) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
      rw [hL] at hmodZ
      have hR : (((lift.u * c.q : ℕ) : ℤ) % (c.p : ℤ)) = (((lift.u * c.q) % c.p : ℕ) : ℤ) := by
        exact_mod_cast (Int.natCast_emod (lift.u * c.q) c.p).symm
      rw [hR] at hmodZ
      exact Int.ofNat.inj hmodZ
    hu_of_eq := fun hu1 i => by
      have hu_nat : lift.u = 1 := Int.ofNat.inj hu1
      have h := lift.hshift_cone i
      set c := O₁.cones.get i
      set c' := lift.permCones.get (i.cast lift.hlen.symm)
      have hlt : c'.q < c.p := by rw [← lift.horders i]; exact c'.hq_lt
      have hqlt : c.q < c.p := c.hq_lt
      rw [hu_nat] at h
      have hdiff : (c'.q : ℤ) - (c.q : ℤ) = (c.p : ℤ) * lift.shifts i := by
        simp only [Nat.cast_one, one_mul] at h; exact h
      have hbounds : -((c.p : ℤ)) < (c.p : ℤ) * lift.shifts i ∧ (c.p : ℤ) * lift.shifts i < (c.p : ℤ) := by
        omega
      have hs0 : lift.shifts i = 0 := by
        by_contra hne
        have h1 : 1 ≤ |lift.shifts i| := Int.one_le_abs hne
        have hp_pos : (0 : ℤ) < (c.p : ℤ) := by have := c.hp; omega
        have habs : (c.p : ℤ) ≤ |(c.p : ℤ) * lift.shifts i| := by
          rw [abs_mul, abs_of_pos hp_pos]
          nlinarith
        have : |(c.p : ℤ) * lift.shifts i| < (c.p : ℤ) := abs_lt.mpr hbounds
        omega
      rw [hs0, mul_zero] at hdiff
      omega
    hu_of_neg := fun hu_neg _ => by omega
  }⟩

private noncomputable def witnessClosedSeifert : ClosedSeifertSystem where
  Pi1 := witnessClosedPi1
  instGroupPi1 := fun S => inferInstanceAs (Group (DihedralGroup (witnessMod S)))
  instFGPi1 := fun S => by
    have : NeZero (witnessMod S) := ⟨Nat.ne_of_gt (witnessMod_pos S)⟩
    exact Group.fg_iff.mpr ⟨Set.univ, by simp, Set.finite_univ⟩
  hPi1_RF := fun S => by
    have : NeZero (witnessMod S) := ⟨Nat.ne_of_gt (witnessMod_pos S)⟩
    exact isResiduallyFinite_of_finite (DihedralGroup (witnessMod S))
  geometry := fun S => if S.isHyperbolicBase ∧ S.eulerNumber = 0 then .hyperbolicZeroEuler else .spherical
  hgeom_hyp_zero := fun S => by split_ifs with h <;> simp [h]
  hgeom_nil_nonzero := fun S h => by split_ifs at h
  hgeom_hyp_nonzero := fun S h => by split_ifs at h
  SameFiniteQuotients := fun {A B} _ _ =>
    Nonempty (A ≃* B) ∨
    ∃ S₁ S₂ : SeifertSymbol,
      S₁.isHyperbolicBase ∧ S₁.eulerNumber = 0 ∧ S₁.CommonUnitRelated S₂ ∧
      Nonempty (A ≃* witnessClosedPi1 S₂) ∧ Nonempty (B ≃* witnessClosedPi1 S₁)
  hspherical_finite := fun S G _ _ _ hgeom hprof => by
    have hnot : ¬ (S.isHyperbolicBase ∧ S.eulerNumber = 0) := by
      intro h; simp [h] at hgeom
    have hiso : Nonempty (G ≃* witnessClosedPi1 S) := by
      rcases hprof with h | ⟨S₁, _, hhyp1, he1, _, _, ⟨eB⟩⟩
      · exact h
      · exfalso
        have hcard := Nat.card_congr eB.toEquiv
        rw [witnessClosedCardPi1 S, witnessClosedCardPi1 S₁] at hcard
        have hmS : witnessMod S = 1 := by simp [witnessMod, hnot]
        have hm1 : witnessMod S₁ = symbolPrime S₁ := by simp [witnessMod, hhyp1, he1]
        rw [hmS, hm1] at hcard
        have hp2 := (symbolPrime_prime S₁).two_le
        omega
    rcases hiso with ⟨e⟩
    have : NeZero (witnessMod S) := ⟨Nat.ne_of_gt (witnessMod_pos S)⟩
    exact ⟨Finite.of_equiv _ e.symm.toEquiv, inferInstance,
      ⟨e.toMonoidHom, e.surjective⟩, ⟨e.symm.toMonoidHom, e.symm.surjective⟩⟩
  hs2xR_models := fun S _ _ _ _ hgeom _ => by split_ifs at hgeom
  IsFlat3ManifoldGroup := fun {_} _ => False
  hflat_recognition := fun S _ _ _ _ hgeom _ => by split_ifs at hgeom
  hflat_ab_separates := fun _ _ _ _ h _ _ => h.elim
  hrecognize_nil_or_hyp := fun S G _ _ _ hgeom hprof => by
    have hhyp0 : S.isHyperbolicBase ∧ S.eulerNumber = 0 := by
      rcases hgeom with h | h | h
      · split_ifs at h
      · split_ifs at h
      · by_contra hnot; simp [hnot] at h
    rcases hprof with hG | ⟨S₁, S₂, hhyp1, he1, hcur12, hG, ⟨eB⟩⟩
    · have hcur_self : S.CommonUnitRelated S := by
        refine ⟨rfl, hhyp0.2, hhyp0.2, 1, Nat.coprime_one_left _, ?_⟩
        have : S.cones.map (fun c => (c.p, (1 * c.q) % c.p)) = S.conePairs := by
          simp only [SeifertSymbol.conePairs]
          refine List.map_congr_left (fun c _ => ?_)
          simp [Nat.mod_eq_of_lt c.hq_lt]
        rw [this]
      exact ⟨S, hG, rfl, rfl, rawSeifertScaling_of_commonUnit hcur_self⟩
    · have hde : S.DiscreteEquiv S₁ := (witnessClosedIso_iff hhyp0 ⟨hhyp1, he1⟩).mp ⟨eB⟩
      have hcur : S.CommonUnitRelated S₂ := commonUnitRelated_of_discrete_left hde hcur12
      exact ⟨S₂, hG, by rw [hcur.1],
        by rw [orientationCover_base, orientationCover_base, hcur.1],
        rawSeifertScaling_of_commonUnit hcur⟩
  hpresentation_lift_prof_iso := fun S S' hhyp he0 _ lift =>
    Or.inr ⟨S, S', hhyp, he0, commonUnitRelated_of_integerLiftData lift,
      ⟨MulEquiv.refl _⟩, ⟨MulEquiv.refl _⟩⟩
  hdiscrete_iso_of_equiv := fun S S' hde => by
    have heq_hyp : (S.isHyperbolicBase ∧ S.eulerNumber = 0) ↔
        (S'.isHyperbolicBase ∧ S'.eulerNumber = 0) := by
      rcases hde with ⟨hbase, ⟨hb, hp⟩ | ⟨hb, hp⟩⟩
      · have hord := hp.map Prod.fst
        simp only [SeifertSymbol.conePairs, List.map_map, Function.comp_def] at hord
        have hchi := orbifoldEulerChar_eq_of_perm_orders hbase hord
        have he := (eulerNumber_eq_iff_b_eq_of_perm_conePairs hp).mpr hb
        simp [SeifertSymbol.isHyperbolicBase, hchi, he]
      · have hord := hp.map Prod.fst
        simp only [SeifertSymbol.negate, SeifertSymbol.conePairs, ConeData.negate, List.map_map,
          Function.comp_def] at hord
        have hchi := orbifoldEulerChar_eq_of_perm_orders hbase hord
        have he := (eulerNumber_eq_iff_b_eq_of_perm_conePairs hp).mpr hb
        rw [eulerNumber_negate] at he
        constructor <;> rintro ⟨h1, h2⟩
        · exact ⟨by unfold SeifertSymbol.isHyperbolicBase at h1 ⊢; linarith, by linarith⟩
        · exact ⟨by unfold SeifertSymbol.isHyperbolicBase at h1 ⊢; linarith, by linarith⟩
    by_cases h : S.isHyperbolicBase ∧ S.eulerNumber = 0
    · exact (witnessClosedIso_iff (heq_hyp.mp h) h).mpr (discreteEquiv_symm hde)
    · have h' : ¬ (S'.isHyperbolicBase ∧ S'.eulerNumber = 0) := fun x => h (heq_hyp.mpr x)
      have hm : witnessMod S' = witnessMod S := by simp [witnessMod, h, h']
      unfold witnessClosedPi1
      rw [hm]
      exact ⟨MulEquiv.refl _⟩
  hdiscrete_iso_rotation_sign := fun S S' hhyp he0 he'0 hiso => by
    have hnot_hyp' : S'.isHyperbolicBase := by
      by_contra hnh
      rcases hiso with ⟨e⟩
      have hcard := Nat.card_congr e.toEquiv
      rw [witnessClosedCardPi1 S', witnessClosedCardPi1 S] at hcard
      have hm' : witnessMod S' = 1 := by simp [witnessMod, hnh]
      have hmS : witnessMod S = symbolPrime S := by simp [witnessMod, hhyp, he0]
      rw [hm', hmS] at hcard
      have hp2 := (symbolPrime_prime S).two_le
      omega
    have hde : S.DiscreteEquiv S' :=
      discreteEquiv_symm ((witnessClosedIso_iff ⟨hnot_hyp', he'0⟩ ⟨hhyp, he0⟩).mp hiso)
    rcases hde with ⟨hbase, ⟨_, hp⟩ | ⟨_, hp⟩⟩
    · refine ⟨hbase, Or.inl ?_⟩
      cases hb : S.base with
      | orientable g =>
        have hb' : S'.base = .orientable g := hbase.symm.trans hb
        simpa [SeifertSymbol.orientationCover, hb, hb'] using hp
      | nonorientable g hpos =>
        have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
        simpa [SeifertSymbol.orientationCover, SeifertSymbol.conePairs, hb, hb',
          List.map_append] using hp.append hp
    · refine ⟨hbase, Or.inr ?_⟩
      cases hb : S.base with
      | orientable g =>
        have hb' : S'.base = .orientable g := hbase.symm.trans hb
        simpa [SeifertSymbol.orientationCover, hb, hb'] using hp
      | nonorientable g hpos =>
        have hb' : S'.base = .nonorientable g hpos := hbase.symm.trans hb
        simpa [SeifertSymbol.orientationCover, SeifertSymbol.negate, SeifertSymbol.conePairs,
          hb, hb', List.map_append] using hp.append hp
  hRP2_presentation := fun S _ => by
    by_cases h : S.isHyperbolicBase ∧ S.eulerNumber = 0
    · have hm : witnessMod S = symbolPrime S := by simp [witnessMod, h]
      unfold witnessClosedPi1
      rw [hm]
      exact ⟨dihedralRP2Presentation S (symbolPrime S) (symbolPrime_prime S)
        (symbolPrime_gt_lcm S) h.2⟩
    · have hm : witnessMod S = 1 := by simp [witnessMod, h]
      unfold witnessClosedPi1
      rw [hm]
      refine ⟨{
        h := DihedralGroup.r 0
        c := DihedralGroup.sr 0
        a := fun _ => DihedralGroup.r 0
        hgen := ?_
        hconj := by
          have h1 : (DihedralGroup.r (0 : ZMod 1)) = 1 := rfl
          have hinv : (DihedralGroup.sr (0 : ZMod 1))⁻¹ = DihedralGroup.sr 0 := rfl
          rw [h1, mul_one, hinv, DihedralGroup.sr_mul_sr]
          simp
        hcone := fun _ => by
          have h1 : (DihedralGroup.r (0 : ZMod 1)) = 1 := rfl
          rw [h1, one_pow, one_zpow]
        hsurf := by
          have h1 : (DihedralGroup.r (0 : ZMod 1)) = 1 := rfl
          have hprod : (List.ofFn (fun _ : Fin S.cones.length => (1 : DihedralGroup 1))).prod = 1 := by
            rw [List.ofFn_const, List.prod_replicate, one_pow]
          have hc2 : (DihedralGroup.sr (0 : ZMod 1)) ^ 2 = 1 := by
            rw [sq, DihedralGroup.sr_mul_sr]; simp
          rw [h1, hprod, hc2, one_mul, one_zpow]
      }⟩
      rw [eq_top_iff]
      intro x _
      cases x with
      | r k =>
        have hk : k = 0 := Subsingleton.elim k 0
        rw [hk]; exact Subgroup.subset_closure (by simp)
      | sr k =>
        have hk : k = 0 := Subsingleton.elim k 0
        rw [hk]; exact Subgroup.subset_closure (by simp)
  FibresOverCircle := fun _ => False
  hfibres_surj_int := fun _ h => h.elim
  IsRationalHomologySphere := fun _ => True
  hrhs_of_no_hom_int := fun _ _ => trivial

/-- Non-vacuity proof for the nine directly constructible interface structures
(all interfaces except `BridsonConjectureSystem`, whose simultaneous `hD0_coset_meeting`,
`hD0_dense`, `hclass_noniso`, and `hgenus_infinite` encode an infinite family of pairwise
nonisomorphic f.g. residually finite Grothendieck pairs as in Bridson-Grunewald 2004 /
Bridson Theorem 4.3). -/
theorem interfaces_nine_nonvacuous_proof :
    Nonempty ProTwoModel ∧
    Nonempty TowerComparisonModel ∧
    Nonempty KernelDensitySystem ∧
    Nonempty FuchsianRecoverySystem ∧
    Nonempty ProductProfiniteSystem ∧
    Nonempty StallingsSubdirectSystem ∧
    Nonempty CyclicKernelSystem ∧
    Nonempty ClosedSeifertSystem ∧
    Nonempty BoundarySeifertSystem :=
  ⟨⟨witnessProTwo⟩,
   ⟨witnessTowerComp⟩,
   ⟨witnessKernelDensity⟩,
   ⟨witnessFuchsianRecovery⟩,
   ⟨witnessProductTrivial⟩,
   ⟨witnessStallingsTrivial⟩,
   ⟨witnessCyclicKernel⟩,
   ⟨witnessClosedSeifert⟩,
   ⟨witnessBoundarySeifert⟩⟩

end BridsonSeifertProfinite.Proofs
