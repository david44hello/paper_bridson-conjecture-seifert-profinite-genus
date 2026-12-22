-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Proofs.Section4Inputs
public import BridsonSeifertProfinite.Proofs.Helper22_Section4NilAndHypCompetitors
public import BridsonSeifertProfinite.Proofs.Helper26_TorsionFreeCompletion
public import BridsonSeifertProfinite.Proofs.Helper27_NoReversingInvolution
import all BridsonSeifertProfinite.Proofs.Helper20_Section4P2AndP5

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 28: Torsion-Free Profinite Completion of Closed Seifert Groups (`χ ≤ 0`)

Combines `Helper26_TorsionFreeCompletion` and `Helper27_NoReversingInvolution` with
finite-subgroup conjugacy in the orientation-preserving base subgroup `P = ker ε`. -/

private lemma orbifoldProfOriChar_eq_one_of_prime_pow_eq_one (hOrb : OrbifoldBaseFactsInput)
    (base : BaseSurface) (orders : List ℕ) (hord : ∀ p ∈ orders, 1 < p)
    (hχ : orbChi base orders ≤ 0)
    (y : completion (GrpCat.of (OrbifoldGroup base orders))) {l : ℕ} (hl : l.Prime)
    (hy : y ^ l = 1) : orbifoldProfOriChar base orders y = 1 := by
  rcases Int.units_eq_one_or (orbifoldProfOriChar base orders y) with h1 | hm1
  · exact h1
  · exfalso
    have hl2 : l = 2 := by
      have hpow : (-1 : ℤˣ) ^ l = 1 := by rw [← hm1, ← map_pow, hy, map_one]
      have heven : Even l := by
        rcases Nat.even_or_odd l with he | ho
        · exact he
        · have hneg : (-1 : ℤˣ) ^ l = -1 := ho.neg_one_pow
          rw [hneg] at hpow
          exact absurd hpow (by decide)
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (even_iff_two_dvd.mp heven)).symm
    subst hl2
    cases base with
    | orientable g₀ =>
      obtain ⟨hε_eta, hε_lc⟩ := orbifoldProfOriChar_spec (.orientable g₀) orders
      have hcl : closure (Set.range (etaHom (OrbifoldGroup (.orientable g₀) orders))) ⊆
          {z | orbifoldProfOriChar (.orientable g₀) orders z = 1} := by
        refine closure_minimal ?_ (hε_lc.isClosed_fiber 1)
        rintro _ ⟨b, rfl⟩
        exact (hε_eta b).trans (orbifoldOrientationChar_eq_one (.orientable g₀) orders rfl b)
      have h1 : orbifoldProfOriChar (.orientable g₀) orders y = 1 := hcl (denseRange_etaHom _ y)
      rw [hm1] at h1
      exact absurd h1 (by decide)
    | nonorientable k hk =>
      obtain ⟨N, hNn, hNf, hNε, h4⟩ :=
        exists_normal_le_oriChar_ker_four_dvd_index hOrb (.nonorientable k hk) orders hord hχ
      exact completion_no_reversing_involution k hk orders N hNε h4 y hy hm1

private lemma finite_zpowers_of_pow_eq_one {G : Type*} [Group G] {y : G} {l : ℕ}
    (hl : 0 < l) (hy : y ^ l = 1) : Finite (Subgroup.zpowers y) := by
  have hstep : ∀ (i : Fin l), ∃ j : Fin l, y ^ j.1 = y ^ i.1 * y := fun i => by
    by_cases h : i.1 + 1 < l
    · exact ⟨⟨i.1 + 1, h⟩, by rw [pow_succ]⟩
    · refine ⟨⟨0, hl⟩, ?_⟩
      have heq : i.1 + 1 = l := by omega
      rw [pow_zero, ← pow_succ, heq, hy]
  have hstep_inv : ∀ (i : Fin l), ∃ j : Fin l, y ^ j.1 = y ^ i.1 * y⁻¹ := fun i => by
    by_cases h : 0 < i.1
    · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      have heq : i.1 - 1 + 1 = i.1 := by omega
      conv_rhs => rw [← heq, pow_succ, mul_inv_cancel_right]
    · refine ⟨⟨l - 1, by omega⟩, ?_⟩
      have hi0 : i.1 = 0 := by omega
      have hl1 : l - 1 + 1 = l := by omega
      rw [hi0, pow_zero, one_mul, eq_inv_iff_mul_eq_one, ← pow_succ, hl1, hy]
  refine Finite.of_surjective (f := fun i : Fin l =>
      (⟨y ^ i.1, Subgroup.mem_zpowers_iff.mpr ⟨(i.1 : ℤ), by simp⟩⟩ : Subgroup.zpowers y)) fun z => ?_
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
  have hk_ex : ∃ i : Fin l, y ^ i.1 = y ^ k := by
    clear hk z
    induction k using Int.induction_on with
    | zero => exact ⟨⟨0, hl⟩, by simp⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := hstep i
      exact ⟨j, by rw [hj, hi, zpow_add_one]⟩
    | pred n ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := hstep_inv i
      exact ⟨j, by rw [hj, hi, zpow_sub_one]⟩
  obtain ⟨i, hi⟩ := hk_ex
  exact ⟨i, Subtype.ext (hi.trans hk)⟩

private lemma mem_subHat_range_of_char_eq_one {B : Type} [Group B]
    (ε : B →* ℤˣ) (εHat : completion (GrpCat.of B) →* ℤˣ)
    (hε_eta : ∀ b : B, εHat (etaHom B b) = ε b) (hε_lc : IsLocallyConstant εHat)
    (y : completion (GrpCat.of B)) (hy : εHat y = 1) :
    ∃ yP : completion (GrpCat.of ε.ker), subHat ε.ker yP = y := by
  have hO_open : IsOpen (εHat.ker : Set (completion (GrpCat.of B))) := hε_lc {1}
  have hO_comap : εHat.ker.comap (etaHom B) = ε.ker := by
    ext b
    change εHat (etaHom B b) = 1 ↔ ε b = 1
    rw [hε_eta b]
  have hy_range : y ∈ (subHat ε.ker).range := by
    rw [subHat_range]
    have hcl : Subgroup.topologicalClosure (ε.ker.map (etaHom B)) = εHat.ker := by
      rw [← hO_comap, ← subHat_range (εHat.ker.comap (etaHom B))]
      exact subHat_range_comap εHat.ker hO_open
    rw [hcl]
    exact hy
  exact hy_range

private lemma lift_to_ker_completion {B : Type} [Group B]
    (ε : B →* ℤˣ) (εHat : completion (GrpCat.of B) →* ℤˣ)
    (hε_eta : ∀ b : B, εHat (etaHom B b) = ε b) (hε_lc : IsLocallyConstant εHat)
    (y : completion (GrpCat.of B)) {l : ℕ} (hy : y ^ l = 1) (hεy : εHat y = 1) :
    ∃ yP : completion (GrpCat.of ε.ker), subHat ε.ker yP = y ∧ yP ^ l = 1 := by
  have hPfi : ε.ker.FiniteIndex := Subgroup.finiteIndex_ker ε
  obtain ⟨yP, hyP_eq⟩ := mem_subHat_range_of_char_eq_one ε εHat hε_eta hε_lc y hεy
  refine ⟨yP, hyP_eq, ?_⟩
  apply subHat_injective ε.ker
  rw [map_pow, hyP_eq, hy, map_one]

private lemma conj_etaHom_of_subHat {B : Type} [Group B] (P : Subgroup B)
    (y : completion (GrpCat.of B)) (yP uP : completion (GrpCat.of P)) (b : P)
    (hyP : subHat P yP = y) (hb : uP * yP * uP⁻¹ = (eta (GrpCat.of P)).hom b) :
    subHat P uP * y * (subHat P uP)⁻¹ = etaHom B b.1 := by
  have hb' : uP * yP * uP⁻¹ = etaHom P b := hb
  rw [← hyP, ← map_inv, ← map_mul, ← map_mul, hb', subHat_eta]

private lemma orbifold_completion_torsion_free_base
    (hOrb : OrbifoldBaseFactsInput) (base : BaseSurface) (orders : List ℕ)
    (hord : ∀ p ∈ orders, 1 < p) (hχ : orbChi base orders ≤ 0)
    (hcl1 : ∀ C : Subgroup (completion (GrpCat.of (orbifoldOrientationChar base orders).ker)),
      Finite C → ∃ u, ∀ c ∈ C,
        ∃ b : (orbifoldOrientationChar base orders).ker,
          u * c * u⁻¹ = (eta (GrpCat.of (orbifoldOrientationChar base orders).ker)).hom b)
    (y : completion (GrpCat.of (OrbifoldGroup base orders))) (l : ℕ) (hl : l.Prime)
    (hy : y ^ l = 1) :
    ∃ (u : completion (GrpCat.of (OrbifoldGroup base orders))) (b : OrbifoldGroup base orders),
      u * y * u⁻¹ = etaHom (OrbifoldGroup base orders) b := by
  obtain ⟨hε_eta, hε_lc⟩ := orbifoldProfOriChar_spec base orders
  have hεy := orbifoldProfOriChar_eq_one_of_prime_pow_eq_one hOrb base orders hord hχ y hl hy
  obtain ⟨yP, hyP_eq, hyP_pow⟩ := lift_to_ker_completion (orbifoldOrientationChar base orders)
    (orbifoldProfOriChar base orders) hε_eta hε_lc y hy hεy
  obtain ⟨uP, huP⟩ := hcl1 (Subgroup.zpowers yP) (finite_zpowers_of_pow_eq_one hl.pos hyP_pow)
  obtain ⟨b, hb⟩ := huP yP (Subgroup.mem_zpowers yP)
  exact ⟨subHat _ uP, b.1, conj_etaHom_of_subHat _ y yP uP b hyP_eq hb⟩

private lemma hcl1_cast (S : SeifertSymbol)
    (hcl1 : let P : Subgroup (SeifertBaseGroup S) :=
        (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
      let j : P →* completion (GrpCat.of P) := (eta (GrpCat.of P)).hom
      ∀ C : Subgroup (completion (GrpCat.of P)), Finite C →
        ∃ u : completion (GrpCat.of P), ∀ c ∈ C, ∃ b : P, u * c * u⁻¹ = j b) :
    ∀ C : Subgroup (completion (GrpCat.of (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker)),
      Finite C → ∃ u, ∀ c ∈ C,
        ∃ b : (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker,
          u * c * u⁻¹ = (eta (GrpCat.of (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker)).hom b :=
  hcl1

private lemma tf_of_hbase (hOrb : OrbifoldBaseFactsInput)
    (S : SeifertSymbol) (hχ : S.orbifoldEulerChar ≤ 0)
    (hh_inf : ∀ k : ℤ, (seifertFibreGen S) ^ k = 1 → k = 0)
    (htf : ∀ (x : SeifertGroup S) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (hbase : ∀ (y : completion (GrpCat.of (OrbifoldGroup S.base (S.cones.map (·.p))))) (l : ℕ),
      l.Prime → y ^ l = 1 →
      ∃ (u : completion (GrpCat.of (OrbifoldGroup S.base (S.cones.map (·.p)))))
        (b : OrbifoldGroup S.base (S.cones.map (·.p))),
        u * y * u⁻¹ = etaHom (OrbifoldGroup S.base (S.cones.map (·.p))) b) :
    ∀ (x : completion (GrpCat.of (SeifertGroup S))) (n : ℕ), 0 < n → x ^ n = 1 → x = 1 := by
  have hord : ∀ p ∈ S.cones.map (·.p), 1 < p := fun p hp => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
    exact c.hp
  have hχB : orbChi S.base (S.cones.map (·.p)) ≤ 0 := (orbChi_seifertSymbol S).le.trans hχ
  obtain ⟨hB_RF, -, ⟨U, hUfi, g, hg, -, hU⟩, -⟩ := hOrb S.base _ hord hχB
  have hfp := isFinitelyPresented_orbifoldGroup S.base (S.cones.map (·.p))
  have hSfg : Group.FG (SeifertGroup S) := SeifertGroup.fg S
  exact completion_torsion_free_of_base hB_RF (seifertBaseProj S) (seifertBaseProj_surjective S)
    U (Or.inr ⟨g, hg, hU⟩) (seifertFibreGen S) (seifertFibreGen_mem_ker S)
    (seifertBaseProj_ker_eq_zpow S) hh_inf (seifertFibreGen_conj_or S) htf hbase

/-- Torsion-free profinite completion of a closed Seifert group (`χ ≤ 0`), proved from
`Helper26_TorsionFreeCompletion`, `Helper27_NoReversingInvolution`, and finite-subgroup conjugacy
in the orientation-preserving base subgroup `P = ker ε`. The hypotheses `hh_inf` and `htf` say
that the fibre has infinite order and that the discrete group is torsion-free. -/
theorem seifert_completion_torsion_free_of_clauses (hOrb : OrbifoldBaseFactsInput)
    (S : SeifertSymbol) (hχ : S.orbifoldEulerChar ≤ 0)
    (hcl1 : let P : Subgroup (SeifertBaseGroup S) :=
        (orbifoldOrientationChar S.base (S.cones.map (·.p))).ker
      let j : P →* completion (GrpCat.of P) := (eta (GrpCat.of P)).hom
      ∀ C : Subgroup (completion (GrpCat.of P)), Finite C →
        ∃ u : completion (GrpCat.of P), ∀ c ∈ C, ∃ b : P, u * c * u⁻¹ = j b)
    (hh_inf : ∀ k : ℤ, (seifertFibreGen S) ^ k = 1 → k = 0)
    (htf : ∀ (x : SeifertGroup S) (n : ℕ), 0 < n → x ^ n = 1 → x = 1) :
    ∀ (x : completion (GrpCat.of (SeifertGroup S))) (n : ℕ), 0 < n → x ^ n = 1 → x = 1 := by
  have h1 := hcl1_cast S hcl1
  have hord : ∀ p ∈ S.cones.map (·.p), 1 < p := fun p hp => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
    exact c.hp
  have hχB : orbChi S.base (S.cones.map (·.p)) ≤ 0 := (orbChi_seifertSymbol S).le.trans hχ
  have hbase : ∀ (y : completion (GrpCat.of (OrbifoldGroup S.base (S.cones.map (·.p))))) (l : ℕ),
      l.Prime → y ^ l = 1 →
      ∃ (u : completion (GrpCat.of (OrbifoldGroup S.base (S.cones.map (·.p)))))
        (b : OrbifoldGroup S.base (S.cones.map (·.p))),
        u * y * u⁻¹ = etaHom (OrbifoldGroup S.base (S.cones.map (·.p))) b := by
    generalize S.cones.map (·.p) = orders at h1 hord hχB ⊢
    exact orbifold_completion_torsion_free_base hOrb S.base orders hord hχB h1
  exact tf_of_hbase hOrb S hχ hh_inf htf hbase

end BridsonSeifertProfinite.Proofs
