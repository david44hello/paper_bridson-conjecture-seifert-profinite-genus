-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Proofs.Helper1_CompletionCore
public import BridsonSeifertProfinite.Proofs.Helper17_Section4ConeBijection
public import BridsonSeifertProfinite.Proofs.Lemma42Main
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

open CategoryTheory Topology ProfiniteGrp.ProfiniteCompletion

/-! ### Helper 26: Torsion-free completions of infinite cyclic extensions

Let `1 → ⟨h⟩ → Π → B → 1` be an extension with infinite cyclic kernel, on which `Π` acts by signs,
over a residually finite, virtually free or virtually surface group `B`. If `Π` is torsion-free and
every element of prime order in the completion of `B` is conjugate to an element of `B`, then the
completion of `Π` is torsion-free. -/

/-! ### The completion of an infinite cyclic group -/

/-- Reduction modulo `l` on an infinite cyclic group with generator `t`. -/
private lemma exists_zmod_character {K : Type} [Group K] (t : K)
    (hgen : ∀ y : K, ∃ k : ℤ, y = t ^ k) (hinf : ∀ k : ℤ, t ^ k = 1 → k = 0) (l : ℕ) :
    ∃ χ : K →* Multiplicative (ZMod l), ∀ k : ℤ, χ (t ^ k) = Multiplicative.ofAdd (k : ZMod l) := by
  have hz : ∀ k : Multiplicative ℤ, zpowersHom K t k = t ^ k.toAdd := fun k => by simp
  have hbij : Function.Bijective (zpowersHom K t) := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro k hk
      exact Multiplicative.toAdd.injective (hinf k.toAdd (by rw [← hz, hk]))
    · intro y
      obtain ⟨k, rfl⟩ := hgen y
      exact ⟨Multiplicative.ofAdd k, hz _⟩
  let e : Multiplicative ℤ ≃* K := MulEquiv.ofBijective _ hbij
  refine ⟨(AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod l))).comp e.symm.toMonoidHom,
    fun k => ?_⟩
  have h1 : e.symm (t ^ k) = Multiplicative.ofAdd k := by
    rw [MulEquiv.symm_apply_eq]
    exact (hz _).symm
  change AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod l)) (e.symm (t ^ k)) = _
  rw [h1]
  rfl

/-- If the `m`-th power of the generator is an `l`-th power in the completion of an infinite cyclic
group, then `l` divides `m`. -/
private lemma dvd_of_generator_zpow_mul_pow_eq_one {K : Type} [Group K] (t : K)
    (hgen : ∀ y : K, ∃ k : ℤ, y = t ^ k) (hinf : ∀ k : ℤ, t ^ k = 1 → k = 0) {l : ℕ} (hl : 0 < l)
    (m : ℤ) (z : completion (GrpCat.of K)) (hz : etaHom K (t ^ m) * z ^ l = 1) : (l : ℤ) ∣ m := by
  obtain ⟨χ, hχ⟩ := exists_zmod_character t hgen hinf l
  have : NeZero l := ⟨hl.ne'⟩
  have : Finite (Multiplicative (ZMod l)) := inferInstanceAs (Finite (ZMod l))
  let Q : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod l)))
  let χQ : K →* Q := χ
  have h1 : χQ (t ^ m) * liftHom χQ z ^ l = 1 := by
    rw [← liftHom_eta χQ, ← map_pow, ← map_mul, hz, map_one]
  have h2 : ∀ q : Multiplicative (ZMod l), q ^ l = 1 := fun q =>
    Multiplicative.toAdd.injective (by simp)
  have h3 : liftHom χQ z ^ l = 1 := h2 _
  rw [h3, mul_one] at h1
  have h4 : Multiplicative.ofAdd (m : ZMod l) = 1 := (hχ m).symm.trans h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m l).mp (Multiplicative.ofAdd.injective h4)

/-- The completion of an infinite cyclic group is torsion-free. -/
private lemma cyclic_completion_torsionFree {K : Type} [Group K] (t : K)
    (hgen : ∀ y : K, ∃ k : ℤ, y = t ^ k) (hinf : ∀ k : ℤ, t ^ k = 1 → k = 0) {l : ℕ} (hl : 0 < l)
    (z : completion (GrpCat.of K)) (hz : z ^ l = 1) : z = 1 := by
  have hcomm : ∀ x y : K, Commute x y := by
    intro x y
    obtain ⟨a, rfl⟩ := hgen x
    obtain ⟨b, rfl⟩ := hgen y
    exact zpow_mul_comm t a b
  let ψ : K →* K :=
    { toFun := fun x => x ^ l
      map_one' := one_pow l
      map_mul' := fun x y => (hcomm x y).mul_pow l }
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨a, rfl⟩ := hgen x
    have h1 : t ^ (a * l) = 1 := by
      rw [zpow_mul, zpow_natCast]
      exact hx
    have h2 : a = 0 := (mul_eq_zero.mp (hinf _ h1)).resolve_right (by exact_mod_cast hl.ne')
    rw [h2, zpow_zero]
  have hfin : ψ.range.FiniteIndex := by
    obtain ⟨χ, hχ⟩ := exists_zmod_character t hgen hinf l
    have : NeZero l := ⟨hl.ne'⟩
    have : Finite (Multiplicative (ZMod l)) := inferInstanceAs (Finite (ZMod l))
    have hle : χ.ker ≤ ψ.range := by
      intro x hx
      obtain ⟨a, rfl⟩ := hgen x
      rw [MonoidHom.mem_ker, hχ] at hx
      obtain ⟨c, rfl⟩ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a l).mp (Multiplicative.ofAdd.injective hx)
      refine ⟨t ^ c, ?_⟩
      change (t ^ c) ^ l = _
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    exact Subgroup.finiteIndex_of_le hle
  have h1 : ∀ w : completion (GrpCat.of K),
      subHat ψ.range (isoHat (MonoidHom.ofInjective hψ) w) = w ^ l :=
    congrFun (completion_funext
      (f := fun w => subHat ψ.range (isoHat (MonoidHom.ofInjective hψ) w)) (g := fun w => w ^ l)
      ((continuous_subHat _).comp (continuous_isoHat _)) (continuous_pow l) fun x => by
        rw [isoHat_eta, subHat_eta]
        exact map_pow (etaHom K) x l)
  apply (isoHat_bijective (MonoidHom.ofInjective hψ)).1
  apply subHat_injective ψ.range
  rw [h1, hz, map_one, map_one]

/-! ### The completed projection -/

/-- The homomorphism of completions induced by a homomorphism of discrete groups. -/
private noncomputable def projHat {A B : Type} [Group A] [Group B] (f : A →* B) :
    completion (GrpCat.of A) →* completion (GrpCat.of B) :=
  liftHom ((etaHom B).comp f)

private lemma projHat_eta {A B : Type} [Group A] [Group B] (f : A →* B) (x : A) :
    projHat f (etaHom A x) = etaHom B (f x) :=
  liftHom_eta _ x

private lemma projHat_surjective {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) : Function.Surjective (projHat f) := by
  refine liftHom_surjective ((etaHom B).comp f) ?_
  rw [DenseRange, MonoidHom.coe_comp, hf.range_comp]
  exact denseRange_etaHom B

/-- Right exactness: the kernel of the completed surjection is the image of the completion of the
discrete kernel. -/
private lemma mem_subHat_range_of_projHat_eq_one {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) {x : completion (GrpCat.of A)} (hx : projHat f x = 1) :
    x ∈ (subHat f.ker).range := by
  have hc : Continuous (projHat f) := continuous_liftHom _
  rw [subHat_range, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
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
      change projHat f x ∈ W
      rw [hx]
      exact W.one_mem⟩
  have ha3 : f a ∈ N.map f := by
    rw [← hW, Subgroup.mem_comap, ← projHat_eta]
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

/-! ### The theorem -/

/-- An element of `Π` whose `l`-th power lies in `⟨h⟩`, and which has a translate by the closure of
`⟨h⟩` of order dividing `l`, already lies in `⟨h⟩`. -/
private lemma eq_zpow_of_translate_pow_eq_one {Pi : Type} [Group Pi] (K : Subgroup Pi)
    (hinj : Function.Injective (subHat K)) (h : Pi) (hK : h ∈ K)
    (hgen : ∀ y ∈ K, ∃ k : ℤ, y = h ^ k) (hinf : ∀ k : ℤ, h ^ k = 1 → k = 0)
    (htf : ∀ (x : Pi) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    {l : ℕ} (hl : 0 < l) (d : Pi) (hsign : d * h * d⁻¹ = h ∨ d * h * d⁻¹ = h⁻¹) (hd : d ^ l ∈ K)
    (z : completion (GrpCat.of K)) (hz : (etaHom Pi d * subHat K z) ^ l = 1) :
    ∃ k : ℤ, d = h ^ k := by
  obtain ⟨m, hm⟩ := hgen _ hd
  rcases hsign with hs | hs
  · have hcomm : ∀ k : ℤ, Commute d (h ^ k) := fun k =>
      Commute.zpow_right (mul_inv_eq_iff_eq_mul.mp hs) k
    have hcommHat : Commute (etaHom Pi d) (subHat K z) :=
      congrFun (completion_funext (f := fun w => etaHom Pi d * subHat K w)
        (g := fun w => subHat K w * etaHom Pi d)
        (continuous_const.mul (continuous_subHat K)) ((continuous_subHat K).mul continuous_const)
        fun y => by
          obtain ⟨k, hk⟩ := hgen y.1 y.2
          rw [subHat_eta, ← map_mul, ← map_mul, hk, (hcomm k).eq]) z
    have h1 : etaHom K ((⟨h, hK⟩ : K) ^ m) * z ^ l = 1 := by
      apply hinj
      rw [map_mul, subHat_eta, map_pow, map_one, ← hz, hcommHat.mul_pow, ← map_pow (etaHom Pi) d l, hm]
      rfl
    obtain ⟨k, rfl⟩ := dvd_of_generator_zpow_mul_pow_eq_one (⟨h, hK⟩ : K)
      (fun y => (hgen y.1 y.2).imp fun k hk => Subtype.ext hk)
      (fun k hk => hinf k (congrArg Subtype.val hk)) hl m z h1
    refine ⟨k, ?_⟩
    have h2 : (d * h ^ (-k)) ^ l = 1 := by
      rw [(hcomm (-k)).mul_pow, hm, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      convert zpow_zero h using 2
      ring
    have h3 := htf _ l hl h2
    rwa [zpow_neg, mul_inv_eq_one] at h3
  · have h1 : h ^ m = h ^ (-m) := by
      have h2 : d * h ^ m * d⁻¹ = h ^ m := by
        rw [← hm, ← pow_succ', pow_succ, mul_inv_cancel_right]
      rw [← conj_zpow, hs, inv_zpow, ← zpow_neg] at h2
      exact h2.symm
    have h3 : m = 0 := by
      have h4 := hinf (m + m) (by rw [zpow_add]; nth_rw 2 [h1]; rw [← zpow_add]; simp)
      omega
    exact ⟨0, by rw [zpow_zero]; exact htf d l hl (by rw [hm, h3, zpow_zero])⟩

/-- **Torsion-free completions of infinite cyclic extensions.** Let `π : Π → B` be surjective with
infinite cyclic kernel `⟨h⟩`, on which `Π` acts by signs, over a residually finite base `B` with a
finite-index free or surface subgroup. If `Π` is torsion-free and every element of prime order in
the completion of `B` is conjugate to an element of `B`, then the completion of `Π` is
torsion-free. -/
theorem completion_torsion_free_of_base
    {Pi B : Type} [Group Pi] [Group.FG Pi] [Group B] [Group.IsFinitelyPresented B]
    (hB_RF : IsResiduallyFinite B)
    (π : Pi →* B) (hπ : Function.Surjective π)
    (U : Subgroup B) [U.FiniteIndex] (hU : IsFreeOrPosGenusSurface U)
    (h : Pi) (hker : h ∈ π.ker) (hgen : ∀ y ∈ π.ker, ∃ k : ℤ, y = h ^ k)
    (hinf : ∀ k : ℤ, h ^ k = 1 → k = 0)
    (hsign : ∀ x : Pi, x * h * x⁻¹ = h ∨ x * h * x⁻¹ = h⁻¹)
    (htf : ∀ (x : Pi) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (hbase : ∀ (y : completion (GrpCat.of B)) (l : ℕ), l.Prime → y ^ l = 1 →
      ∃ (u : completion (GrpCat.of B)) (b : B), u * y * u⁻¹ = etaHom B b) :
    ∀ (x : completion (GrpCat.of Pi)) (n : ℕ), 0 < n → x ^ n = 1 → x = 1 := by
  have hinj : Function.Injective (subHat π.ker) :=
    (lem_cyclic_kernel_unconditional π hπ
      (fun x hx y hy => by
        obtain ⟨m, rfl⟩ := hgen x hx
        obtain ⟨n, rfl⟩ := hgen y hy
        exact zpow_mul_comm h m n)
      (fun g => (hsign g).imp
        (fun hg x hx => by obtain ⟨m, rfl⟩ := hgen x hx; rw [← conj_zpow, hg])
        (fun hg x hx => by obtain ⟨m, rfl⟩ := hgen x hx; rw [← conj_zpow, hg, inv_zpow]))
      U hU).2.2.1
  have hprime : ∀ (x : completion (GrpCat.of Pi)) (l : ℕ), l.Prime → x ^ l = 1 → x = 1 := by
    intro x l hl hx
    obtain ⟨u, b, hub⟩ := hbase (projHat π x) l hl (by rw [← map_pow, hx, map_one])
    obtain ⟨v, rfl⟩ := projHat_surjective π hπ u
    obtain ⟨d, rfl⟩ := hπ b
    have hbl : (π d) ^ l = 1 := by
      apply etaHom_injective_of_residuallyFinite hB_RF
      rw [map_pow, ← hub, conj_pow, ← map_pow, hx, map_one, map_one, mul_one, mul_inv_cancel]
    obtain ⟨z, hz⟩ := mem_subHat_range_of_projHat_eq_one π hπ
      (x := (etaHom Pi d)⁻¹ * (v * x * v⁻¹)) (by
        rw [map_mul, map_inv, projHat_eta, map_mul, map_mul, map_inv, hub, inv_mul_cancel])
    have hdz : etaHom Pi d * subHat π.ker z = v * x * v⁻¹ := by rw [hz, mul_inv_cancel_left]
    obtain ⟨k, hk⟩ := eq_zpow_of_translate_pow_eq_one π.ker hinj h hker hgen hinf htf hl.pos d
      (hsign d) (by rw [MonoidHom.mem_ker, map_pow, hbl]) z
      (by rw [hdz, conj_pow, hx, mul_one, mul_inv_cancel])
    have hd1 : π d = 1 := by rw [hk, map_zpow, MonoidHom.mem_ker.mp hker, one_zpow]
    have hx1 : projHat π x = 1 := by
      rw [hd1, map_one, conj_eq_one_iff] at hub
      exact hub
    obtain ⟨w, rfl⟩ := mem_subHat_range_of_projHat_eq_one π hπ hx1
    have hw : w = 1 := by
      refine cyclic_completion_torsionFree (⟨h, hker⟩ : π.ker)
        (fun y => (hgen y.1 y.2).imp fun k hk => Subtype.ext hk)
        (fun k hk => hinf k (congrArg Subtype.val hk)) hl.pos w (hinj ?_)
      rw [map_pow, hx, map_one]
    rw [hw, map_one]
  intro x n hn hx
  by_contra hne
  have hord : orderOf x ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, hx⟩)).ne'
  obtain ⟨l, hl, hdvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  have h1 := orderOf_pow_orderOf_div hord hdvd
  have h2 := pow_orderOf_eq_one (x ^ (orderOf x / l))
  rw [h1] at h2
  rw [hprime _ l hl h2, orderOf_one] at h1
  exact hl.one_lt.ne h1

end BridsonSeifertProfinite.Proofs
