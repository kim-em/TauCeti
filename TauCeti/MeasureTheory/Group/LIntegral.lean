/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Group.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations in lower Lebesgue integrals over groups

For a left and right invariant s-finite measure $`\mu` on a measurable group $`G`, the change of
variables $`x = b(p) y k^{-1}`, averaged over an s-finite measure on the translation parameters
$`(p, k) \in P \times K` with $`K` a subgroup, moves a weight $`g` from the old variable $`y` to the
new variable $`x` ({forward}`MeasureTheory.lintegral_mul_lintegral_translate`). The proof combines
Tonelli's theorem with left and right invariance of $`\mu`.

When the right translates of a set $`K` by a countable family cover $`G`, the integral
over $`G` is at most the integral over $`K` of the sum over the translates
({forward}`MeasureTheory.lintegral_le_setLIntegral_tsum_mul`, additive form
{forward}`MeasureTheory.lintegral_le_setLIntegral_tsum_add`).

For a right-invariant measure, a kernel $`k` of finite integral and a finite function $`g`, the
integral of $`(x, y) \mapsto k(y / x) \cdot g(x)` over $`\Omega \times \Omega` is at most
$`\left(\int k\right) \cdot \int_\Omega g`
({forward}`MeasureTheory.lintegral_prod_kernel_div_mul_le`, additive form
{forward}`MeasureTheory.lintegral_prod_kernel_sub_mul_le` for $`k(y - x)`). Neither $`k` nor $`g` is
assumed measurable.

This file also records {forward}`MeasureTheory.lintegral_inv_eq_self_of_aemeasurable` and
{forward}`MeasureTheory.lintegral_neg_eq_self_of_aemeasurable`: on a
{name}`MeasurableSingletonClass`, an inversion- or negation-invariant measure preserves
{forward_lean (ns := MeasureTheory)}`lintegral` of almost everywhere measurable integrands without
requiring {name}`MeasurableInv` or {name}`MeasurableNeg`.

## References

The statement and proof are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic PBC),
[src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean)
(the Fubini and translation step of the source's Iwasawa unfolding theorem).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- *Change of variables $`x = b(p) y k^{-1}`, averaged over a measure on the translations.* For a
left and right invariant s-finite measure {lean}`μ` on {lean}`G`, a measurable $`b : P \to G`, a
subgroup {lean}`K` and an s-finite measure {lean}`π` on $`P \times K`,
$`\int g(y) \int f(b(p) y k^{-1}) \, d\pi(p, k) \, d\mu(y) = \int \left(\int g(b(p)^{-1} x k) \, d\pi(p, k)\right) f(x) \, d\mu(x)`.
-/
theorem lintegral_mul_lintegral_translate {G P : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace P] {K : Subgroup G} (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] {π : Measure (P × K)} [SFinite π]
    {b : P → G} (hb : Measurable b) {g f : G → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ y, g y * ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π ∂μ =
      ∫⁻ x, (∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π) * f x ∂μ := by
  have : MeasurableInv K := ⟨measurable_subtypeVal.inv.subtype_mk⟩
  calc ∫⁻ y, g y * ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π ∂μ
    _ = ∫⁻ h, ∫⁻ y, g y * f (b h.1 * y * h.2⁻¹) ∂μ ∂π := by
      simp (disch := fun_prop) only [← lintegral_const_mul]
      exact lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ h, ∫⁻ x, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂μ ∂π := by
      congr with ⟨p, k⟩
      rw [← lintegral_mul_left_eq_self _ (b p)⁻¹, ← lintegral_mul_right_eq_self _ (k : G)]
      simp [mul_assoc]
    _ = ∫⁻ x, ∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂π ∂μ :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, (∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π) * f x ∂μ :=
      lintegral_congr fun x ↦ lintegral_mul_const _ (by fun_prop)

/-- For a kernel {lean}`k` of finite integral, a finite function {lean}`g` and a right-invariant
measure {lean}`μ` with restriction $`\nu` to {lean}`Ω`, the integral of
$`(x, y) \mapsto k(y / x) \cdot g(x)` over $`\Omega \times \Omega` against the product measure
$`\nu \otimes \nu` is at most $`\left(\int k \, d\mu\right) \cdot \int_\Omega g \, d\mu`. Neither
function need be measurable. -/
@[to_additive lintegral_prod_kernel_sub_mul_le /-- For a kernel {lean}`k` of finite integral, a
finite function {lean}`g` and a right-invariant measure {lean}`μ` with restriction $`\nu` to
{lean}`Ω`, the integral of $`(x, y) \mapsto k(y - x) \cdot g(x)` over $`\Omega \times \Omega`
against the product measure $`\nu \otimes \nu` is at most
$`\left(\int k \, d\mu\right) \cdot \int_\Omega g \, d\mu`. Neither function need be measurable. -/]
theorem lintegral_prod_kernel_div_mul_le {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulRightInvariant] (Ω : Set G) {k : G → ℝ≥0∞}
    (hk0 : ∫⁻ h, k h ∂μ ≠ ∞) {g : G → ℝ≥0∞} (hg : ∀ x, g x ≠ ∞) :
    ∫⁻ z, k (z.2 / z.1) * g z.1 ∂(μ.restrict Ω).prod (μ.restrict Ω) ≤
      (∫⁻ h, k h ∂μ) * ∫⁻ x in Ω, g x ∂μ :=
  calc _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, k (y / x) * g x ∂μ ∂μ := lintegral_prod_le _
    _ ≤ ∫⁻ x in Ω, (∫⁻ h, k h ∂μ) * g x ∂μ := lintegral_mono fun x ↦ by
        rw [lintegral_mul_const' _ _ (hg x)]
        gcongr ?_ * _
        exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
          (lintegral_div_right_eq_self k x)
    _ = _ := lintegral_const_mul' _ _ hk0

/-- *Integrals over a group covered by translates of a set.* If the right translates $`K \gamma_i`
of a set {lean}`K` by a countable family {lean}`γ` cover {lean}`G`, then for a right invariant
measure {lean}`μ` and a measurable {lean}`g`,
$`\int g \, d\mu \le \int_K \sum_i g(x \gamma_i) \, d\mu(x)`. -/
@[to_additive /-- *Integrals over a group covered by translates of a set.* If the translates
$`K + \gamma_i` of a set {lean}`K` by a countable family {lean}`γ` cover {lean}`G`, then for a right
invariant measure {lean}`μ` and a measurable {lean}`g`,
$`\int g \, d\mu \le \int_K \sum_i g(x + \gamma_i) \, d\mu(x)`. -/]
theorem lintegral_le_setLIntegral_tsum_mul {G ι : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Countable ι] (μ : Measure G) [μ.IsMulRightInvariant] {K : Set G}
    {γ : ι → G} (hγ : ∀ x, ∃ i, x / γ i ∈ K) {g : G → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g x ∂μ ≤ ∫⁻ x in K, ∑' i, g (x * γ i) ∂μ := by
  have hcover : ⋃ i, (· / γ i) ⁻¹' K = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hγ x)
  calc ∫⁻ x, g x ∂μ
    _ ≤ ∑' i, ∫⁻ x in (· / γ i) ⁻¹' K, g x ∂μ := by
      rw [← setLIntegral_univ, ← hcover]
      exact lintegral_iUnion_le _ _
    _ = ∑' i, ∫⁻ x in K, g (x * γ i) ∂μ := by
      -- `x ↦ x γᵢ` preserves `μ` and maps `K` onto `{x | x / γᵢ ∈ K}`
      refine tsum_congr fun i ↦ ?_
      rw [← (measurePreserving_mul_right μ (γ i)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_mulRight (γ i))]
      simp only [Set.preimage_preimage, mul_div_cancel_right, Set.preimage_id']
    _ = ∫⁻ x in K, ∑' i, g (x * γ i) ∂μ :=
      (lintegral_tsum fun i ↦ (hg.comp (measurable_mul_const (γ i))).aemeasurable).symm

/-- For an inversion-invariant measure {lean}`μ` on a {name}`MeasurableSingletonClass`,
{lean}`∫⁻ x, f x⁻¹ ∂μ = ∫⁻ x, f x ∂μ` for any {lean}`μ`-a.e. measurable {lean}`f`, without requiring
{lean}`MeasurableInv G`. -/
@[to_additive /-- For a negation-invariant measure {lean}`μ` on a {name}`MeasurableSingletonClass`,
{lean}`∫⁻ x, f (-x) ∂μ = ∫⁻ x, f x ∂μ` for any {lean}`μ`-a.e. measurable {lean}`f`, without
requiring {lean}`MeasurableNeg G`. -/]
theorem lintegral_inv_eq_self_of_aemeasurable {G : Type*} [Inv G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {μ : Measure G} [μ.IsInvInvariant] {f : G → ℝ≥0∞}
    (hf : AEMeasurable f μ) : ∫⁻ x, f x⁻¹ ∂μ = ∫⁻ x, f x ∂μ := by
  have h := lintegral_map' (μ := μ) (by rwa [Measure.map_inv_eq_self μ]) μ.aemeasurable_inv
  rw [Measure.map_inv_eq_self μ] at h
  exact h.symm

end MeasureTheory
