/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OpenSubgroup.Quotient
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbital integrals on open-subgroup quotients as Kloosterman-type sums

Let $`G` be a separable group with separately continuous multiplication, an open subgroup
$`K \le G`, a subgroup $`U \le G`, and a left-invariant measure $`\mu`. For right-$`K`-
invariant functions $`\chi_1, \chi_2 : G \to A` supported in $`U \cdot K` (with values in a
finite-dimensional real non-unital normed ring $`A`) and $`s \in \operatorname{normalizer}(K)`:

* $`\operatorname{orbitalKloostermanSum}(K, U, \chi_1, \chi_2, x, s)`: the Kloosterman-type sum over
  $`(w, w') \in (U / (K \cap U)) \times (U / (K \cap U))` satisfying
  $`s^{-1} \cdot (w^{-1} \cdot x \cdot w') \in K` of $`\chi_1(w) \cdot \chi_2(w')` (on chosen
  representatives).
* {forward}`TauCeti.orbitalKloostermanSum_summand_mk` and
  {forward}`TauCeti.orbitalKloostermanSum_eq_tsum_of_section`: for right-$`K`-invariant
  $`\chi_1, \chi_2`, the summands do not depend on the chosen representatives, so the sum may be
  computed at any lifts.
* {forward}`TauCeti.tsum_mul_inv_eq_orbitalKloostermanSum`: reindexes the coset sum
  $`\sum_{q \in G / K} \chi_1(\operatorname{out}(q) \cdot s^{-1}) \cdot \chi_2(x^{-1} \cdot \operatorname{out}(q))`
  as $`\operatorname{orbitalKloostermanSum}(K, U, \chi_1, \chi_2, x, s)`.
* {forward}`MeasureTheory.integral_mul_inv_eq_measureReal_smul_orbitalKloostermanSum_of_isOpen`: the
  orbital integral $`\int \chi_1(y \cdot s^{-1}) \cdot \chi_2(x^{-1} \cdot y) \, d\mu(y)` equals the
  real number $`\mu(K)` times $`\operatorname{orbitalKloostermanSum}(K, U, \chi_1, \chi_2, x, s)`.
* {forward}`MeasureTheory.integral_mul_inv_mul_inv_eq_measureReal_smul_orbitalKloostermanSum_of_isOpen`:
  when $`\mu` is also right-invariant and $`s^{-1} \cdot a \cdot b^{-1} \in K`, the right-translated
  orbital integral
  $`\int \chi_1(y \cdot a^{-1}) \cdot \chi_2(x^{-1} \cdot y \cdot b^{-1}) \, d\mu(y)` equals the
  same Kloosterman-type sum at $`s`.

## Provenance

Adapted from the source's lemma on the coset sum of products of extended Bessel characters and
the source's lemma evaluating the Bessel orbital integral of a Bessel vector in
[src/New/Spanning/MainTerm/KloostermanSum.lean][KloostermanSum] of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from $`\mathbb{C}`, second-countable Borel groups, and finite Bessel functions to
arbitrary finite-dimensional real non-unital normed rings, separable {name}`OpensMeasurableSpace`
groups with separately continuous multiplication, and arbitrary right-$`K`-invariant functions
supported in $`U \cdot K`.

[KloostermanSum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/KloostermanSum.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory Measure Set TopologicalSpace
open scoped Pointwise

namespace TauCeti

open QuotientGroup

/-- The *orbital Kloosterman-type sum* attached to subgroups $`K, U \le G`, functions
$`\chi_1, \chi_2 : G \to A`, and $`x, s : G`: the sum over
$`(w, w') \in (U / (K \cap U)) \times (U / (K \cap U))` with
$`s^{-1} \cdot (w^{-1} \cdot x \cdot w') \in K` of $`\chi_1(w) \cdot \chi_2(w')`, evaluated on the
chosen representatives $`\operatorname{out}(w), \operatorname{out}(w')`. -/
noncomputable def orbitalKloostermanSum {G A : Type*} [Group G] [NonUnitalNonAssocSemiring A]
    [TopologicalSpace A] (K U : Subgroup G) [DecidablePred (· ∈ K)] (χ₁ χ₂ : G → A) (x s : G) :
    A :=
  ∑' w : (U ⧸ K.subgroupOf U) × (U ⧸ K.subgroupOf U),
    if s⁻¹ * ((w.1.out : G)⁻¹ * x * (w.2.out : G)) ∈ K then
      χ₁ (w.1.out : G) * χ₂ (w.2.out : G) else 0

/-- Unfolding lemma for {name}`TauCeti.orbitalKloostermanSum`. -/
theorem orbitalKloostermanSum_def {G A : Type*} [Group G] [NonUnitalNonAssocSemiring A]
    [TopologicalSpace A] (K U : Subgroup G) [DecidablePred (· ∈ K)] (χ₁ χ₂ : G → A) (x s : G) :
    orbitalKloostermanSum K U χ₁ χ₂ x s =
      ∑' w : (U ⧸ K.subgroupOf U) × (U ⧸ K.subgroupOf U),
        if s⁻¹ * ((w.1.out : G)⁻¹ * x * (w.2.out : G)) ∈ K then
          χ₁ (w.1.out : G) * χ₂ (w.2.out : G) else 0 :=
  (rfl)

/-- Each summand of {name}`TauCeti.orbitalKloostermanSum` is independent of the chosen
representatives: for right-{lean}`K`-invariant $`\chi_1, \chi_2` and
{lean}`s ∈ Subgroup.normalizer (K : Set G)`, the summand at the cosets of $`u, u' \in U` may be
computed at $`u, u'` themselves. -/
theorem orbitalKloostermanSum_summand_mk {G A : Type*} [Group G] [NonUnitalNonAssocSemiring A]
    {K U : Subgroup G} [DecidablePred (· ∈ K)] {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y) (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (x : G) {s : G} (hs : s ∈ Subgroup.normalizer (K : Set G)) (u u' : U) :
    (if s⁻¹ * ((((u : U ⧸ K.subgroupOf U).out : U) : G)⁻¹ * x *
        (((u' : U ⧸ K.subgroupOf U).out : U) : G)) ∈ K then
      χ₁ (((u : U ⧸ K.subgroupOf U).out : U) : G) *
        χ₂ (((u' : U ⧸ K.subgroupOf U).out : U) : G) else 0) =
      if s⁻¹ * ((u : G)⁻¹ * x * (u' : G)) ∈ K then χ₁ u * χ₂ u' else 0 := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf U) u
  obtain ⟨c', hc'⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf U) u'
  have hcK : ((c : U) : G) ∈ K := Subgroup.mem_subgroupOf.1 c.property
  have hc'K : ((c' : U) : G) ∈ K := Subgroup.mem_subgroupOf.1 c'.property
  have hconj : s⁻¹ * ((c : U) : G)⁻¹ * s ∈ K := by
    simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hs) _).mp (K.inv_mem hcK)
  have hcond : s⁻¹ * (((u : G) * c)⁻¹ * x * ((u' : G) * c')) ∈ K ↔
      s⁻¹ * ((u : G)⁻¹ * x * (u' : G)) ∈ K := by
    have heq : s⁻¹ * (((u : G) * c)⁻¹ * x * ((u' : G) * c')) =
        s⁻¹ * ((c : U) : G)⁻¹ * s * (s⁻¹ * ((u : G)⁻¹ * x * (u' : G))) * c' := by group
    rw [heq, K.mul_mem_cancel_right hc'K, K.mul_mem_cancel_left hconj]
  rw [hc, hc']
  simp only [Subgroup.coe_mul]
  rw [hχ₁ _ _ hcK, hχ₂ _ _ hc'K]
  exact if_congr hcond rfl rfl

/-- {name}`TauCeti.orbitalKloostermanSum` may be computed with any section {lean}`σ` of the
projection {lean}`U → U ⧸ K.subgroupOf U` in place of the chosen representatives, when
$`\chi_1, \chi_2` are right-{lean}`K`-invariant and {lean}`s ∈ Subgroup.normalizer (K : Set G)`. -/
theorem orbitalKloostermanSum_eq_tsum_of_section {G A : Type*} [Group G]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] {K U : Subgroup G} [DecidablePred (· ∈ K)]
    {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y) (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (x : G) {s : G} (hs : s ∈ Subgroup.normalizer (K : Set G))
    (σ : U ⧸ K.subgroupOf U → U) (hσ : ∀ w, (σ w : U ⧸ K.subgroupOf U) = w) :
    orbitalKloostermanSum K U χ₁ χ₂ x s =
      ∑' w : (U ⧸ K.subgroupOf U) × (U ⧸ K.subgroupOf U),
        if s⁻¹ * ((σ w.1 : G)⁻¹ * x * (σ w.2 : G)) ∈ K then
          χ₁ (σ w.1 : G) * χ₂ (σ w.2 : G) else 0 := by
  rw [orbitalKloostermanSum_def]
  refine tsum_congr fun w ↦ ?_
  have h := orbitalKloostermanSum_summand_mk hχ₁ hχ₂ x hs (σ w.1) (σ w.2)
  rwa [hσ, hσ] at h

/-- Reindexing of a coset sum {lean}`∑' q : G ⧸ K, χ₁ (q.out * s⁻¹) * χ₂ (x⁻¹ * q.out)` as the
Kloosterman-type sum {lean}`orbitalKloostermanSum K U χ₁ χ₂ x s` when $`\chi_1, \chi_2` are
right-{lean}`K`-invariant and supported in {lean}`(U : Set G) * K`, and
{lean}`s ∈ Subgroup.normalizer (K : Set G)`. -/
theorem tsum_mul_inv_eq_orbitalKloostermanSum {G A : Type*} [Group G]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] {K U : Subgroup G} [DecidablePred (· ∈ K)]
    {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y) (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (hsupp₁ : Function.support χ₁ ⊆ (U : Set G) * K)
    (hsupp₂ : Function.support χ₂ ⊆ (U : Set G) * K)
    (x : G) {s : G} (hs : s ∈ Subgroup.normalizer (K : Set G)) :
    ∑' q : G ⧸ K, χ₁ (q.out * s⁻¹) * χ₂ (x⁻¹ * q.out) = orbitalKloostermanSum K U χ₁ χ₂ x s := by
  rw [orbitalKloostermanSum_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun w ↦ (x * (w.val.2.out : G) : G ⧸ K)) ?_ ?_ ?_
  · rintro ⟨⟨w₁, w₁'⟩, hw₁⟩ ⟨⟨w₂, w₂'⟩, hw₂⟩ heq
    have hw' : w₁' = w₂' :=
      eq_of_out_inv_mul_out_mem (by simpa [mul_assoc] using QuotientGroup.eq.1 heq)
    subst hw'
    simp only [Function.mem_support, ite_ne_right_iff,
      ← Subgroup.mem_normalizer_iff'.mp (inv_mem hs)] at hw₁ hw₂
    exact Subtype.ext (Prod.ext (eq_of_out_inv_mul_out_mem (by
      simpa [mul_assoc] using K.mul_mem hw₁.1 (K.inv_mem hw₂.1))) (Eq.refl _))
  · intro q hq
    rw [Function.mem_support] at hq
    obtain ⟨w, hleft⟩ :=
      exists_out_inv_mul_mem (hsupp₁ (Function.mem_support.2 (left_ne_zero_of_mul hq)))
    obtain ⟨w', hright⟩ :=
      exists_out_inv_mul_mem (hsupp₂ (Function.mem_support.2 (right_ne_zero_of_mul hq)))
    have hcond : s⁻¹ * ((w.out : G)⁻¹ * x * (w'.out : G)) ∈ K := by
      rw [← mul_assoc, Subgroup.mem_normalizer_iff'.mp (inv_mem hs)] at hleft
      simpa [mul_assoc] using K.mul_mem hleft (K.inv_mem hright)
    refine ⟨⟨(w, w'), ?_⟩,
      (QuotientGroup.eq.2 (by simpa [mul_assoc] using hright)).trans q.out_eq'⟩
    rwa [Function.mem_support, ite_eq_left hcond, ← apply_eq_apply_of_inv_mul_mem hχ₁ hleft,
      ← apply_eq_apply_of_inv_mul_mem hχ₂ hright]
  · rintro ⟨⟨w, w'⟩, hw⟩
    have hcond : s⁻¹ * ((w.out : G)⁻¹ * x * (w'.out : G)) ∈ K := (ite_ne_right_iff.1 hw).1
    have hright : (w'.out : G)⁻¹ * (x⁻¹ * ((x * (w'.out : G) : G) : G ⧸ K).out) ∈ K := by
      simpa [mul_assoc] using QuotientGroup.eq.1 ((x * (w'.out : G) : G) : G ⧸ K).out_eq'.symm
    have hleft : (w.out : G)⁻¹ * (((x * (w'.out : G) : G) : G ⧸ K).out * s⁻¹) ∈ K := by
      rw [← mul_assoc, Subgroup.mem_normalizer_iff'.mp (inv_mem hs)]
      simpa [mul_assoc] using K.mul_mem hcond hright
    rw [ite_eq_left hcond, apply_eq_apply_of_inv_mul_mem hχ₁ hleft,
      apply_eq_apply_of_inv_mul_mem hχ₂ hright]

end TauCeti

namespace MeasureTheory

section OrbitalKloosterman

variable {G A : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [SeparableSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [NonUnitalNormedRing A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A]

/-- *Orbital integral as a Kloosterman-type sum.* Let {lean}`μ` be a left-invariant measure on a
separable group {lean}`G` with separately continuous multiplication, $`K \le G` an open subgroup,
$`U \le G` a subgroup, and {lean}`s ∈ Subgroup.normalizer (K : Set G)`. For
right-{lean}`K`-invariant functions $`\chi_1, \chi_2 : G \to A` supported in
{lean}`(U : Set G) * K`, the orbital integral {lean}`∫ y, χ₁ (y * s⁻¹) * χ₂ (x⁻¹ * y) ∂μ` equals
{lean}`μ.real K` times the sum over $`(w, w') \in (U / (K \cap U)) \times (U / (K \cap U))` with
$`s^{-1} \cdot (w^{-1} \cdot x \cdot w') \in K` of $`\chi_1(w) \cdot \chi_2(w')`, that is,
{lean}`TauCeti.orbitalKloostermanSum K U χ₁ χ₂ x s`. -/
theorem integral_mul_inv_eq_measureReal_smul_orbitalKloostermanSum_of_isOpen {K U : Subgroup G}
    [DecidablePred (· ∈ K)] (hK : IsOpen (K : Set G)) {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y)
    (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (hsupp₁ : Function.support χ₁ ⊆ (U : Set G) * K)
    (hsupp₂ : Function.support χ₂ ⊆ (U : Set G) * K)
    (x : G) {s : G} (hs : s ∈ Subgroup.normalizer (K : Set G)) :
    ∫ y : G, χ₁ (y * s⁻¹) * χ₂ (x⁻¹ * y) ∂μ =
      μ.real K • TauCeti.orbitalKloostermanSum K U χ₁ χ₂ x s := by
  have hinv : ∀ y : G, ∀ k ∈ K,
      χ₁ (y * k * s⁻¹) * χ₂ (x⁻¹ * (y * k)) = χ₁ (y * s⁻¹) * χ₂ (x⁻¹ * y) := by
    intro y k hk
    have hk' : s * k * s⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hs k).mp hk
    have h1 : χ₁ (y * k * s⁻¹) = χ₁ (y * s⁻¹) := by
      simpa [mul_assoc] using hχ₁ (y * s⁻¹) (s * k * s⁻¹) hk'
    have h2 : χ₂ (x⁻¹ * (y * k)) = χ₂ (x⁻¹ * y) := by
      simpa [mul_assoc] using hχ₂ (x⁻¹ * y) k hk
    rw [h1, h2]
  rw [integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen hK hinv,
    TauCeti.tsum_mul_inv_eq_orbitalKloostermanSum hχ₁ hχ₂ hsupp₁ hsupp₂ x hs]

/-- *Right-translated orbital integral as a Kloosterman-type sum.* When {lean}`μ` is also
right-invariant and $`s^{-1} \cdot a \cdot b^{-1} \in K` with
{lean}`s ∈ Subgroup.normalizer (K : Set G)`, the translated orbital integral
{lean}`∫ y, χ₁ (y * a⁻¹) * χ₂ (x⁻¹ * y * b⁻¹) ∂μ` equals the same Kloosterman-type sum at {lean}`s`.
-/
theorem integral_mul_inv_mul_inv_eq_measureReal_smul_orbitalKloostermanSum_of_isOpen
    [μ.IsMulRightInvariant] {K U : Subgroup G} [DecidablePred (· ∈ K)] (hK : IsOpen (K : Set G))
    {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y)
    (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (hsupp₁ : Function.support χ₁ ⊆ (U : Set G) * K)
    (hsupp₂ : Function.support χ₂ ⊆ (U : Set G) * K)
    (x : G) {s a b : G} (hs : s ∈ Subgroup.normalizer (K : Set G)) (hab : s⁻¹ * a * b⁻¹ ∈ K) :
    ∫ y : G, χ₁ (y * a⁻¹) * χ₂ (x⁻¹ * y * b⁻¹) ∂μ =
      μ.real K • TauCeti.orbitalKloostermanSum K U χ₁ χ₂ x s := by
  have hshift : ∫ y : G, χ₁ (y * a⁻¹) * χ₂ (x⁻¹ * y * b⁻¹) ∂μ =
      ∫ y : G, χ₁ (y * b * a⁻¹) * χ₂ (x⁻¹ * y) ∂μ := by
    rw [← integral_mul_right_eq_self _ b]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hcongr : ∀ y : G, χ₁ (y * b * a⁻¹) = χ₁ (y * s⁻¹) := fun y ↦ by
    have hk : s * (s⁻¹ * a * b⁻¹)⁻¹ * s⁻¹ ∈ K :=
      (Subgroup.mem_normalizer_iff.mp hs _).mp (K.inv_mem hab)
    simpa [mul_assoc] using hχ₁ (y * s⁻¹) _ hk
  rw [hshift]
  simp_rw [hcongr]
  exact integral_mul_inv_eq_measureReal_smul_orbitalKloostermanSum_of_isOpen hK hχ₁ hχ₂ hsupp₁
    hsupp₂ x hs

end OrbitalKloosterman

end MeasureTheory
