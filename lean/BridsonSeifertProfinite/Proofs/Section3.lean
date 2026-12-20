-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BridsonSeifertProfinite.Defs.Core
public import BridsonSeifertProfinite.Defs.PaperInterfaces
import BridsonSeifertProfinite.Proofs.Section2Main
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.List

@[expose] public section

namespace BridsonSeifertProfinite.Proofs

/-! ### Unconditional Section 3 Algebraic Cores -/

/-- Unconditional Section 3 algebraic cores:
(1) every countable group has at most countably many finitely generated subgroups;
(2) coset saturation (`H` meets every left coset of `D₀` and `D₀ ≤ H` implies `H = ⊤`);
(3) subdirect pair-surjectivity for `s ≥ 3` coordinate factors into an abelian group. -/
theorem products_algebraic_cores :
    (∀ (D : Type) [Group D] [Countable D], Countable { H : Subgroup D // H.FG }) ∧
    (∀ (D : Type) [Group D] (H D₀ : Subgroup D),
      (∀ d : D, ∃ g ∈ H, ∃ h ∈ D₀, d = g * h) → D₀ ≤ H → H = ⊤) ∧
    (∀ (s : ℕ), 3 ≤ s →
      ∀ (G : Fin s → Type) [∀ i, Group (G i)] (A : Type) [CommGroup A]
        (χ : (∀ i : Fin s, G i) →* A),
        (∀ k : Fin s, Function.Surjective (fun x : G k => χ (Pi.mulSingle k x))) →
        ∀ (i j : Fin s), i ≠ j → ∀ (xi : G i) (xj : G j),
          ∃ z : ∀ k : Fin s, G k, χ z = 1 ∧ z i = xi ∧ z j = xj) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ _
    have hex : ∀ H : { H : Subgroup D // H.FG }, ∃ S : Finset D, Subgroup.closure (S : Set D) = H.1 := by
      intro H
      obtain ⟨S, hS⟩ := H.2
      refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, le_antisymm ?_ ?_⟩
      · rw [Subgroup.closure_le]
        intro x hx
        simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      · intro x hx
        have hsub : Subsemigroup.closure (S : Set H.1) ≤ (Subgroup.closure (S : Set H.1)).toSubsemigroup :=
          Subsemigroup.closure_le.mpr Subgroup.subset_closure
        have hmem : (⟨x, hx⟩ : H.1) ∈ Subgroup.closure (S : Set H.1) :=
          hsub (by rw [hS]; trivial)
        have hmap : x ∈ (Subgroup.closure (S : Set H.1)).map H.1.subtype :=
          ⟨⟨x, hx⟩, hmem, rfl⟩
        rw [MonoidHom.map_closure] at hmap
        simpa [Finset.coe_map] using hmap
    let f : { H : Subgroup D // H.FG } → Finset D := fun H => Classical.choose (hex H)
    have hf_inj : Function.Injective f := by
      intro H₁ H₂ heq
      have h1 : Subgroup.closure (f H₁ : Set D) = H₁.1 := Classical.choose_spec (hex H₁)
      have h2 : Subgroup.closure (f H₂ : Set D) = H₂.1 := Classical.choose_spec (hex H₂)
      apply Subtype.ext
      rw [← h1, ← h2, heq]
    exact hf_inj.countable
  · intro D _ H D₀ hcoset hsub
    rw [eq_top_iff]
    intro d _
    obtain ⟨g, hg, h, hh, rfl⟩ := hcoset d
    exact H.mul_mem hg (hsub hh)
  · intro s hs G _ A _ χ hsurj i j hij xi xj
    have hcard : ({i, j} : Finset (Fin s)).card < (Finset.univ : Finset (Fin s)).card := by
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]
      omega
    have hne : (Finset.univ \ ({i, j} : Finset (Fin s))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin s)) ⊆ ({i, j} : Finset (Fin s)) :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨k, hk⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hk
    obtain ⟨hki, hkj⟩ := hk
    obtain ⟨xk, hxk⟩ := hsurj k ((χ (Pi.mulSingle i xi) * χ (Pi.mulSingle j xj))⁻¹)
    refine ⟨Pi.mulSingle i xi * Pi.mulSingle j xj * Pi.mulSingle k xk, ?_, ?_, ?_⟩
    · dsimp only at hxk
      rw [map_mul, map_mul, hxk, mul_inv_cancel]
    · simp [hij, hki]
    · simp [hij.symm, hkj]

/-! ### Theorem 3.1(a), (b), (c): Products of Fuchsian and Free Abelian Groups -/

theorem thm_products_embedding (P : ProductProfiniteSystem) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      P.InducesProfIso φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) ∧
      (P.G_isFP2Q → Function.Surjective φ) := by
  have hrec : ∀ j : Fin P.s,
      ∃ (u : (P.coordRecovery j).G →* (P.coordRecovery j).Gamma)
        (α : (P.coordRecovery j).GammaHat →* (P.coordRecovery j).GammaHat),
        Function.Surjective u ∧
        (P.coordRecovery j).IsContAut α ∧
        α.comp ((P.coordRecovery j).compGGamma u) = (P.coordRecovery j).f ∧
        (P.coordRecovery j).kerClosureSubgroup u.ker = (P.coordRecovery j).kerProf :=
    fun j => cor_fuchsian_recovery (P.coordRecovery j)
  let u_raw : ∀ j : Fin P.s, (P.coordRecovery j).G →* (P.coordRecovery j).Gamma :=
    fun j => Classical.choose (hrec j)
  let α : ∀ j : Fin P.s, (P.coordRecovery j).GammaHat →* (P.coordRecovery j).GammaHat :=
    fun j => Classical.choose (Classical.choose_spec (hrec j))
  have hspec : ∀ j : Fin P.s,
      Function.Surjective (u_raw j) ∧
      (P.coordRecovery j).IsContAut (α j) ∧
      (α j).comp ((P.coordRecovery j).compGGamma (u_raw j)) = (P.coordRecovery j).f ∧
      (P.coordRecovery j).kerClosureSubgroup (u_raw j).ker = (P.coordRecovery j).kerProf :=
    fun j => Classical.choose_spec (Classical.choose_spec (hrec j))
  obtain ⟨v, hprof, hreal⟩ := P.habelian_retraction u_raw α hspec
  let u : P.G →* (∀ j : Fin P.s, P.Gamma j) := MonoidHom.pi (fun j => P.coordMap j (u_raw j))
  let φ : P.G →* P.D := u.prod v
  have hinj : Function.Injective φ := P.hinj_of_prof_iso φ P.hG_RF hprof
  have hsurj : P.G_isFP2Q → Function.Surjective φ := by
    intro hfp2
    have hD₀_le : P.D₀ ≤ φ.range := by
      intro x hx
      by_contra hxnot
      obtain ⟨Q, hGrpQ, hFinQ, q, hsep⟩ := P.hD0_closed_fp2 φ hinj hprof hfp2 ⟨x, hx⟩ hxnot
      obtain ⟨y, hy_range, hy_eq⟩ := @P.hD0_dense φ hinj hprof Q hGrpQ hFinQ q ⟨x, hx⟩
      exact hsep y hy_range hy_eq
    have htop : φ.range = ⊤ :=
      products_algebraic_cores.2.1 P.D φ.range P.D₀ (P.hD0_coset_meeting φ hinj hprof) hD₀_le
    exact MonoidHom.range_eq_top.mp htop
  exact ⟨φ, hinj, hprof, hreal, hsurj⟩

theorem thm_products_prescribed_iso (P : ProductProfiniteSystem) (hb : P.b = 0) :
    ∃ φ : P.G →* P.D,
      Function.Injective φ ∧
      P.InducesProfIso φ ∧
      P.RealizesUpToFactorAuts φ ∧
      (P.G_isFP2Q → Function.Surjective φ) := by
  obtain ⟨φ, hinj, hprof, hreal, hsurj⟩ := thm_products_embedding P
  exact ⟨φ, hinj, hprof, hreal hb, hsurj⟩

theorem thm_products_fp2_onto (P : ProductProfiniteSystem) (hfp2 : P.G_isFP2Q) :
    ∃ φ : P.G →* P.D,
      Function.Bijective φ ∧
      P.InducesProfIso φ ∧
      (P.b = 0 → P.RealizesUpToFactorAuts φ) := by
  obtain ⟨φ, hinj, hprof, hreal, hsurj⟩ := thm_products_embedding P
  exact ⟨φ, ⟨hinj, hsurj hfp2⟩, hprof, hreal⟩

/-! ### Corollary 3.2(a), (b), (c): Bridson's Conjecture and `F_r × F_r` Genus -/

theorem cor_bridson_fp2_rigidity (B : BridsonConjectureSystem) :
    Nonempty (B.prodFP2.G ≃* B.prodFP2.D) := by
  obtain ⟨φ, hbij, _, _⟩ := thm_products_fp2_onto B.prodFP2 B.hG_FP2
  exact ⟨MulEquiv.ofBijective φ hbij⟩

theorem cor_bridson_square_embedding (B : BridsonConjectureSystem) :
    ∀ c : B.GenusClass,
      ∃ φ : (B.memberSys c).G →* (B.memberSys c).D,
        Function.Injective φ ∧ (B.memberSys c).InducesProfIso φ := by
  intro c
  obtain ⟨φ, hinj, hprof, _, _⟩ := thm_products_embedding (B.memberSys c)
  exact ⟨φ, hinj, hprof⟩

private lemma fg_range_of_fg {G H : Type*} [Group G] [Group H] [hG : Group.FG G]
    (ψ : G →* H) : ψ.range.FG := by
  classical
  obtain ⟨S, hS⟩ := hG.out
  refine ⟨⟨S.image ψ.rangeRestrict, ?_⟩⟩
  rw [eq_top_iff]
  intro ⟨y, hy⟩ _
  obtain ⟨g, rfl⟩ := hy
  have hg : g ∈ Subsemigroup.closure (S : Set G) := by rw [hS]; trivial
  have hmem : ψ.rangeRestrict g ∈ (Subsemigroup.closure (S : Set G)).map ψ.rangeRestrict.toMulHom :=
    ⟨g, hg, rfl⟩
  rw [MulHom.map_mclosure] at hmem
  rw [Finset.coe_image]
  exact hmem

theorem cor_bridson_square_genus_countable_infinite (B : BridsonConjectureSystem) :
    Countable B.GenusClass ∧ Infinite B.GenusClass := by
  refine ⟨?_, B.hgenus_infinite⟩
  have hsub_countable : Countable { H : Subgroup (B.Fr × B.Fr) // H.FG } :=
    products_algebraic_cores.1 (B.Fr × B.Fr)
  have hemb : ∀ c : B.GenusClass,
      ∃ ψ : (B.memberSys c).G →* (B.Fr × B.Fr), Function.Injective ψ := by
    intro c
    obtain ⟨φ, hinj, _⟩ := cor_bridson_square_embedding B c
    exact ⟨(B.hmember_D c).toMonoidHom.comp φ, (B.hmember_D c).injective.comp hinj⟩
  let ψ : ∀ c : B.GenusClass, (B.memberSys c).G →* (B.Fr × B.Fr) :=
    fun c => Classical.choose (hemb c)
  have hψ_inj : ∀ c : B.GenusClass, Function.Injective (ψ c) :=
    fun c => Classical.choose_spec (hemb c)
  let repSub : B.GenusClass → { H : Subgroup (B.Fr × B.Fr) // H.FG } :=
    fun c => ⟨(ψ c).range, fg_range_of_fg (ψ c)⟩
  have hrep_inj : Function.Injective repSub := by
    intro c₁ c₂ hEq
    by_contra hne
    have hrange_eq : (ψ c₁).range = (ψ c₂).range := congrArg Subtype.val hEq
    let e₁ : (B.memberSys c₁).G ≃* (ψ c₁).range :=
      MulEquiv.ofBijective (ψ c₁).rangeRestrict
        ⟨fun x y hxy => hψ_inj c₁ (congrArg Subtype.val hxy), (ψ c₁).rangeRestrict_surjective⟩
    let e₂ : (B.memberSys c₂).G ≃* (ψ c₂).range :=
      MulEquiv.ofBijective (ψ c₂).rangeRestrict
        ⟨fun x y hxy => hψ_inj c₂ (congrArg Subtype.val hxy), (ψ c₂).rangeRestrict_surjective⟩
    let e_mid : (ψ c₁).range ≃* (ψ c₂).range := MulEquiv.subgroupCongr hrange_eq
    exact B.hclass_noniso c₁ c₂ hne ⟨(e₁.trans e_mid).trans e₂.symm⟩
  exact hrep_inj.countable

/-! ### Public Abstract (3.3 Embedding) and Theorem 3.3: Stallings-Bieri Family -/

theorem public_abstract_stallings_embedding (St : StallingsSubdirectSystem) :
    ∃ φ : St.G →* St.χ.ker,
      Function.Injective φ ∧
      St.InducesProfIsoKernel φ ∧
      (St.G_isFP2Q → Function.Surjective φ) := by
  have hrec : ∀ i : Fin St.s,
      ∃ (u : (St.coordRecovery i).G →* (St.coordRecovery i).Gamma)
        (α : (St.coordRecovery i).GammaHat →* (St.coordRecovery i).GammaHat),
        Function.Surjective u ∧
        (St.coordRecovery i).IsContAut α ∧
        α.comp ((St.coordRecovery i).compGGamma u) = (St.coordRecovery i).f ∧
        (St.coordRecovery i).kerClosureSubgroup u.ker = (St.coordRecovery i).kerProf :=
    fun i => cor_fuchsian_recovery (St.coordRecovery i)
  let u_raw : ∀ i : Fin St.s, (St.coordRecovery i).G →* (St.coordRecovery i).Gamma :=
    fun i => Classical.choose (hrec i)
  let α : ∀ i : Fin St.s, (St.coordRecovery i).GammaHat →* (St.coordRecovery i).GammaHat :=
    fun i => Classical.choose (Classical.choose_spec (hrec i))
  have hspec : ∀ i : Fin St.s,
      Function.Surjective (u_raw i) ∧
      (St.coordRecovery i).IsContAut (α i) ∧
      (α i).comp ((St.coordRecovery i).compGGamma (u_raw i)) = (St.coordRecovery i).f ∧
      (St.coordRecovery i).kerClosureSubgroup (u_raw i).ker = (St.coordRecovery i).kerProf :=
    fun i => Classical.choose_spec (Classical.choose_spec (hrec i))
  obtain ⟨H, Ψ, hu_le_H, hΨ_iff, hu_inj, hprof_ker, hfp2_H_le⟩ :=
    St.hcoabelian_nielsen u_raw α hspec
  let u : St.G →* (∀ i : Fin St.s, St.F i) := MonoidHom.pi (fun i => St.coordMap i (u_raw i))
  let φ : St.G →* St.χ.ker :=
    { toFun := fun g => ⟨Ψ (u g), (hΨ_iff (u g)).mpr (hu_le_H ⟨g, rfl⟩)⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        simp }
  have hinj : Function.Injective φ := by
    intro g₁ g₂ hEq
    have hval : Ψ (u g₁) = Ψ (u g₂) := congrArg Subtype.val hEq
    exact hu_inj (Ψ.injective hval)
  have hprof : St.InducesProfIsoKernel φ := hprof_ker φ (fun _ => rfl)
  have hsurj : St.G_isFP2Q → Function.Surjective φ := by
    intro hfp2 ⟨d, hd⟩
    have hmemH : Ψ.symm d ∈ H := (hΨ_iff (Ψ.symm d)).mp (by simpa using hd)
    obtain ⟨g, hg⟩ := hfp2_H_le hfp2 hmemH
    refine ⟨g, ?_⟩
    apply Subtype.ext
    change Ψ (u g) = d
    rw [hg, MulEquiv.apply_symm_apply]
  exact ⟨φ, hinj, hprof, hsurj⟩

theorem thm_stallings (St : StallingsSubdirectSystem) (hfp2 : St.G_isFP2Q) :
    Nonempty (St.G ≃* St.χ.ker) := by
  obtain ⟨φ, hinj, _, hsurj⟩ := public_abstract_stallings_embedding St
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj hfp2⟩⟩

end BridsonSeifertProfinite.Proofs
