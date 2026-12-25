/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Periodic
public import TauCeti.Topology.Algebra.InfiniteSum.Automorphize
-- Proof-only: uniqueness of Haar measures on a compact group.
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
-- Proof-only: fundamental domains have finite measure when the quotient is compact.
import TauCeti.MeasureTheory.Group.FundamentalDomain.Compact
-- Proof-only: continuity of parametric integrals over a compact space.
import TauCeti.MeasureTheory.Integral.ContinuousMap
-- Proof-only: a group with a finite Haar measure is compact.
import TauCeti.MeasureTheory.Group.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Weil's formula

Let $`\mu` be a right-invariant measure on a group $`G`, let the right action of a countable
subgroup $`\Gamma` on $`G` have a fundamental domain, and let $`\nu` be the quotient measure on
$`G / \Gamma`. *Weil's formula* unfolds an integral over $`G` into an integral over $`G / \Gamma` of
the sum over each coset:
$`\int f \, d\mu = \int_{G / \Gamma} \sum_{\gamma \in \Gamma} f(g \gamma) \, d\nu(g \Gamma)`.

Mathlib proves this for integrable functions with values in a normed space
({name}`QuotientGroup.integral_eq_integral_automorphize`). This file gives the companion statement
for nonnegative measurable functions with values in $`\mathbb{R}\ge0\infty`, which needs no
integrability hypothesis.

It then normalises the formula when $`G / \Gamma` is a compact group. Let $`\Gamma` be a countable
normal subgroup of a locally compact group $`G`, let $`\mu` be left invariant, invariant under right
multiplication by $`\Gamma` and finite on compact sets, and let $`\mathcal{F}` be a fundamental
domain for the right action of $`\Gamma`. The image of $`\mu` restricted to $`\mathcal{F}` is left
invariant on $`G / \Gamma`, and when $`G / \Gamma` carries a Haar probability measure $`\nu` it is
$`\mu \mathcal{F} \cdot \nu`. So, for $`\mu` also right invariant, the mean over $`G / \Gamma` of
the sum of an integrable function $`f` over the cosets is $`(\mu \mathcal{F})^{-1} \int f \, d\mu`.
For an abelian group $`G` this is the formula for the mean of the periodic function
$`x \mapsto \sum_{\gamma \in \Gamma} f (x + \gamma)`, which turns Fourier coefficients of
periodisations on $`G / \Gamma` into integrals over $`G`.

Finally, for a normal subgroup $`H` of a topological group $`G` with compact quotient, the mean of
a function on $`G` over $`G / H` is defined with the Haar probability measure of $`G / H`, at chosen
coset representatives; for a function invariant under $`H` it is the mean of the induced function.

## Main definitions

* {forward}`Subgroup.quotientMean`: the mean of a function on $`G` over a compact quotient $`G / H`,
  with additive version {forward}`AddSubgroup.quotientMean`.

## Main results

* {forward}`MulAction.lintegral_eq_lintegral_automorphize`: Weil's formula for nonnegative
  measurable functions, for an invariant measure under a countable group action with a fundamental
  domain.
* {forward}`QuotientGroup.lintegral_eq_lintegral_automorphize`: Weil's formula for nonnegative
  measurable functions on a group and its quotient $`G / \Gamma`.
* {forward}`MeasureTheory.IsFundamentalDomain.isMulLeftInvariant_quotientMeasure`: for a normal
  subgroup and a left invariant measure invariant under right multiplication by $`\Gamma`, the
  quotient measure of a fundamental domain is left invariant.
* {forward}`MeasureTheory.IsFundamentalDomain.quotientMeasure_eq_smul`: it is $`\mu \mathcal{F}`
  times any Haar probability measure on $`G / \Gamma`.
* {forward}`MeasureTheory.IsFundamentalDomain.integral_eq_measureReal_smul_integral_automorphize`:
  $`\int f \, d\mu = \mu \mathcal{F} \cdot \int_{G / \Gamma} \sum_{\gamma \in \Gamma} f(g \gamma) \, d\nu`.
* {forward}`MeasureTheory.IsFundamentalDomain.integral_eq_inv_measureReal_smul_integral_of_hasSum`:
  the mean of $`\Phi(g \Gamma) = \sum_{\gamma \in \Gamma} f(g \gamma)` over $`G / \Gamma` is
  $`(\mu \mathcal{F})^{-1} \cdot \int f \, d\mu`.

Each of the last four has an additive version
({forward (full := MeasureTheory.IsAddFundamentalDomain.addQuotientMeasure_eq_smul)}`IsAddFundamentalDomain.addQuotientMeasure_eq_smul`
and so on).

* {forward}`Subgroup.quotientMean_eq_integral_out`: the mean over $`G / H` is the integral at the
  coset representatives against any Haar probability measure of $`G / H`.
* {forward}`Subgroup.quotientMean_eq_integral_lift`: for a function invariant under $`H` it is the
  integral of the induced function; {forward}`Subgroup.quotientMean_comp_mk` is the case of a
  function $`F \circ mk`.
* {forward}`Subgroup.quotientMean_smul`, {forward}`Subgroup.quotientMean_neg`, and, for functions
  integrable at the coset representatives, {forward}`Subgroup.quotientMean_add` and
  {forward}`Subgroup.quotientMean_sub`: linearity;
  {forward}`Subgroup.quotientMean_sub_of_continuous` for continuous invariant functions.
* {forward}`Subgroup.quotientMean_comp_mul_left`: for $`F` invariant under $`H`, the mean of
  $`x \mapsto F(a x)` is the mean of $`F`.
* {forward}`Subgroup.continuous_quotientMean`: for $`F` continuous on $`X \times G` and invariant
  under $`H` in its second variable, $`x \mapsto \text{mean of } F(x)` is continuous.

## Provenance

The mean over a compact quotient is adapted from the source's lemma turning the quotient mean of a
sum over the subgroup into an integral and the source's lemma identifying the average against the
quotient measure with the quotient mean (file src/Lib/Adelic/QuotientMeasure/Basic.lean) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the group is
abelian and the quotient integral is taken against a cutoff weight; here $`\Gamma` is a normal
subgroup with a fundamental domain, and the proofs, through Mathlib's unfolding
{name}`QuotientGroup.integral_eq_integral_automorphize` and uniqueness of Haar measure on the
compact group $`G / \Gamma`, are new. {forward}`AddSubgroup.quotientMean` is the source's quotient
mean of the same file. Translation invariance and continuity in a parameter follow the source's
translation lemma for the quotient mean in src/Lib/Adelic/QuotientMeasure/Basic.lean and the private
continuity lemma for the quotient mean in
[src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean),
both of leanprover-community/riemann-hypothesis at revision
[bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6) (Apache
2.0), which descends from grh-lean.

## References

* N. Bourbaki, _Intégration_, chapitre VII, §2, Hermann, 1963.
* A. Deitmar, S. Echterhoff, _Principles of Harmonic Analysis_, 2nd ed., Springer, 2014, §1.5.
-/

public section

open MeasureTheory

open scoped ENNReal

/-- *Weil's formula* for nonnegative measurable functions on a space with a group action. Let
{lean}`μ` be a measure on {lean}`α` invariant under a countable group {lean}`G` whose action has a
fundamental domain, and let {lean}`ν` be the quotient measure on the orbit space. Then the integral
of {lean}`f` over {lean}`α` is the integral over the orbit space of the sum of {lean}`f` over each
orbit, {name}`MulAction.automorphize` of {lean}`f`. -/
@[to_additive /-- *Weil's formula* for nonnegative measurable functions on a space with an additive
group action. Let {lean}`μ` be a measure on {lean}`α` invariant under a countable additive group
{lean}`G` whose action has a fundamental domain, and let {lean}`ν` be the quotient measure on the
orbit space. Then the integral of {lean}`f` over {lean}`α` is the integral over the orbit space of
the sum of {lean}`f` over each orbit, {name}`AddAction.automorphize` of {lean}`f`. -/]
theorem MulAction.lintegral_eq_lintegral_automorphize {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
    [SMulInvariantMeasure G α μ] [HasFundamentalDomain G α μ]
    (ν : Measure (Quotient (orbitRel G α))) [QuotientMeasureEqMeasurePreimage μ ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂μ = ∫⁻ x, automorphize f x ∂ν := by
  obtain ⟨s, hs⟩ := ‹HasFundamentalDomain G α μ›.ExistsIsFundamentalDomain
  have hmeas : Measurable (automorphize f : Quotient (orbitRel G α) → ℝ≥0∞) := by
    refine measurable_from_quotient.mpr ?_
    simp only [Function.comp_def, Quotient.mk''_eq_mk, automorphize_mk]
    exact Measurable.tsum fun g ↦ hf.comp (measurable_const_smul g)
  rw [← (hs.measurePreserving_quotient_mk ν).lintegral_comp hmeas, hs.lintegral_eq_tsum'' f]
  simp only [automorphize_mk]
  exact (lintegral_tsum fun g ↦ (hf.comp (measurable_const_smul g)).aemeasurable).symm

/-- *Weil's formula* for nonnegative measurable functions. Let {lean}`μ` be a right-invariant
measure on {lean}`G`, let the right action of a countable subgroup {lean}`Γ` on {lean}`G` have a
fundamental domain, and let {lean}`ν` be the quotient measure on $`G / \Gamma`. Then
$`\int f \, d\mu = \int_{G / \Gamma} \sum_{\gamma \in \Gamma} f(g \gamma) \, d\nu(g \Gamma)`; the
inner sum is {lean}`QuotientGroup.automorphize f`, which is constant on each left coset $`g \Gamma`.
This is the nonnegative companion of Mathlib's
{name}`QuotientGroup.integral_eq_integral_automorphize`. -/
@[to_additive /-- *Weil's formula* for nonnegative measurable functions on an additive group. Let
{lean}`μ` be a right-invariant measure on {lean}`G`, let the action of a countable subgroup
{lean}`Γ` on {lean}`G` by right addition have a fundamental domain, and let {lean}`ν` be the
quotient measure on $`G / \Gamma`. Then the integral of {lean}`f` over {lean}`G` is the integral
over $`G / \Gamma` of {lean}`QuotientAddGroup.automorphize f`. This is the nonnegative companion of
Mathlib's {name}`QuotientAddGroup.integral_eq_integral_automorphize`. -/]
theorem QuotientGroup.lintegral_eq_lintegral_automorphize {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableConstSMul Gᵐᵒᵖ G] {Γ : Subgroup G} [Countable Γ]
    {μ : Measure G} [μ.IsMulRightInvariant] [HasFundamentalDomain Γ.op G μ]
    (ν : Measure (G ⧸ Γ)) [QuotientMeasureEqMeasurePreimage μ ν] {f : G → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ g, f g ∂μ = ∫⁻ x, automorphize f x ∂ν := by
  -- `QuotientGroup.automorphize` is by definition `MulAction.automorphize` for the right action
  -- of `Γ.op`, and `G ⧸ Γ` is by definition the orbit quotient of that action.
  exact MulAction.lintegral_eq_lintegral_automorphize (G := Γ.op) ν hf

/-! ### The mean over a compact quotient -/

section CompactQuotient

open Set MeasureTheory.Measure

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {Γ : Subgroup G} [Γ.Normal] [Countable Γ] [MeasurableSpace (G ⧸ Γ)]
  [BorelSpace (G ⧸ Γ)] {μ : Measure G} [μ.IsMulLeftInvariant] {𝓕 : Set G}

namespace MeasureTheory.IsFundamentalDomain

/-- Let {lean}`Γ` be a countable normal subgroup of {lean}`G`, let {lean}`μ` be a left invariant
measure that is invariant under right multiplication by {lean}`Γ`, and let {lean}`𝓕` be a
fundamental domain for the right action of {lean}`Γ`. The image of {lean}`μ` restricted to {lean}`𝓕`
under the projection $`G \to G / \Gamma` is a left invariant measure on the group $`G / \Gamma`. -/
@[to_additive /-- Let {lean}`Γ` be a countable normal subgroup of {lean}`G`, let {lean}`μ` be a left
invariant measure that is invariant under right addition of {lean}`Γ`, and let {lean}`𝓕` be a
fundamental domain for the action of {lean}`Γ` by right addition. The image of {lean}`μ` restricted
to {lean}`𝓕` under the projection $`G \to G / \Gamma` is a left invariant measure on the additive
group $`G / \Gamma`. -/]
theorem isMulLeftInvariant_quotientMeasure [SMulInvariantMeasure Γ.op G μ]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ((μ.restrict 𝓕).map (QuotientGroup.mk : G → G ⧸ Γ)).IsMulLeftInvariant := by
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  refine ⟨QuotientGroup.mk_surjective.forall.2 fun g ↦ ?_⟩
  ext U hU
  set A := (QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' U
  -- the preimage of `U` is invariant under right multiplication by `Γ`
  have hA : ∀ γ : Γ.op, (fun x ↦ γ • x) ⁻¹' A = A := fun γ ↦ by
    ext x
    simp [A, Subgroup.smul_def, MulOpposite.smul_eq_mul_unop,
      QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.1 γ.property)]
  -- left multiplication by `g` moves `𝓕` to another fundamental domain `g • 𝓕`
  have hpre : (QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' ((↑g * ·) ⁻¹' U) ∩ 𝓕 =
      (g * ·) ⁻¹' (A ∩ g • 𝓕) := by
    ext x
    simp [A, mem_smul_set_iff_inv_smul_mem]
  have hU' : MeasurableSet (((g : G ⧸ Γ) * ·) ⁻¹' U) := measurable_const_mul _ hU
  have hleft : ((μ.restrict 𝓕).map QuotientGroup.mk).map ((g : G ⧸ Γ) * ·) U =
      μ ((QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' (((g : G ⧸ Γ) * ·) ⁻¹' U) ∩ 𝓕) := by
    rw [map_apply (measurable_const_mul _) hU, map_apply hmk hU', restrict_apply (hmk hU')]
  have hright : (μ.restrict 𝓕).map QuotientGroup.mk U = μ (A ∩ 𝓕) := by
    rw [map_apply hmk hU, restrict_apply (hmk hU)]
  rw [hleft, hright, hpre, measure_preimage_mul]
  exact (h𝓕.smul_of_comm g).measure_set_eq h𝓕 (hmk hU) hA

variable [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]

/-- Let {lean}`Γ` be a countable normal subgroup of a locally compact group {lean}`G`, let {lean}`μ`
be a left invariant measure on {lean}`G`, finite on compact sets and invariant under right
multiplication by {lean}`Γ`, and let {lean}`𝓕` be a fundamental domain for the right action of
{lean}`Γ`. If {lean}`ν` is a Haar probability measure on $`G / \Gamma`, then the image of {lean}`μ`
restricted to {lean}`𝓕` under the projection is {lean}`μ 𝓕 • ν`. -/
@[to_additive addQuotientMeasure_eq_smul /-- Let {lean}`Γ` be a countable normal subgroup of a
locally compact additive group {lean}`G`, let {lean}`μ` be a left invariant measure on {lean}`G`,
finite on compact sets and invariant under right addition of {lean}`Γ`, and let {lean}`𝓕` be a
fundamental domain for the action of {lean}`Γ` by right addition. If {lean}`ν` is an additive Haar
probability measure on $`G / \Gamma`, then the image of {lean}`μ` restricted to {lean}`𝓕` under the
projection is {lean}`μ 𝓕 • ν`. -/]
theorem quotientMeasure_eq_smul [SMulInvariantMeasure Γ.op G μ]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] :
    (μ.restrict 𝓕).map (QuotientGroup.mk : G → G ⧸ Γ) = μ 𝓕 • ν := by
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  have : CompactSpace (G ⧸ Γ) := ν.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure
  have : IsFiniteMeasure (μ.restrict 𝓕) :=
    isFiniteMeasure_restrict.mpr h𝓕.measure_lt_top_of_compactSpace_quotientGroup.ne
  have := h𝓕.isMulLeftInvariant_quotientMeasure
  have h := isMulInvariant_eq_smul_of_compactSpace ((μ.restrict 𝓕).map QuotientGroup.mk) ν
  have huniv := congrArg (fun m : Measure (G ⧸ Γ) ↦ m univ) h
  rw [map_apply hmk MeasurableSet.univ, preimage_univ, restrict_apply_univ] at huniv
  rw [h, huniv]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Weil's formula over a compact quotient.* Let {lean}`μ` be a left and right invariant measure on
a locally compact group {lean}`G`, finite on compact sets, let {lean}`Γ` be a countable normal
subgroup and {lean}`𝓕` a fundamental domain for the right action of {lean}`Γ`, and let {lean}`ν` be
a Haar probability measure on $`G / \Gamma`. For integrable {lean}`f`,
$`\int f \, d\mu = \mu \mathcal{F} \cdot \int_{G / \Gamma} \sum_{\gamma \in \Gamma} f(g \gamma) \, d\nu(g \Gamma)`.
-/
@[to_additive integral_eq_measureReal_smul_integral_automorphize /-- *Weil's formula over a compact
quotient.* Let {lean}`μ` be a left and right invariant measure on a locally compact additive group
{lean}`G`, finite on compact sets, let {lean}`Γ` be a countable normal subgroup and {lean}`𝓕` a
fundamental domain for the action of {lean}`Γ` by right addition, and let {lean}`ν` be an additive
Haar probability measure on $`G / \Gamma`. For integrable {lean}`f`, the integral of {lean}`f` is
{lean}`μ 𝓕` times the integral of {lean}`QuotientAddGroup.automorphize f` against {lean}`ν`. -/]
theorem integral_eq_measureReal_smul_integral_automorphize [μ.IsMulRightInvariant]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] {f : G → E} (hf : Integrable f μ)
    (hf' : AEStronglyMeasurable (QuotientGroup.automorphize f) ν) :
    ∫ x, f x ∂μ = μ.real 𝓕 • ∫ q, QuotientGroup.automorphize f q ∂ν := by
  have hν := h𝓕.quotientMeasure_eq_smul ν
  rw [QuotientGroup.integral_eq_integral_automorphize h𝓕 hf (hν ▸ hf'.smul_measure _), hν,
    integral_smul_measure, measureReal_def]

/-- *The mean of a periodic function over a compact quotient.* Let {lean}`μ` be a nonzero left and
right invariant measure on a locally compact group {lean}`G`, finite on compact sets, let {lean}`Γ`
be a countable normal subgroup and {lean}`𝓕` a fundamental domain for the right action of {lean}`Γ`,
and let {lean}`ν` be the Haar probability measure on $`G / \Gamma`. If {lean}`f` is integrable and
{lean}`Φ` is an a.e. strongly measurable function on $`G / \Gamma` with
$`\Phi(g \Gamma) = \sum_{\gamma \in \Gamma} f(g \gamma)` for every $`g`, then the mean of {lean}`Φ`
is $`(\mu \mathcal{F})^{-1} \cdot \int f \, d\mu`. -/
@[to_additive integral_eq_inv_measureReal_smul_integral_of_hasSum /-- *The mean of a periodic
function over a compact quotient.* Let {lean}`μ` be a nonzero left and right invariant measure on a
locally compact additive group {lean}`G`, finite on compact sets, let {lean}`Γ` be a countable
normal subgroup and {lean}`𝓕` a fundamental domain for the action of {lean}`Γ` by right addition,
and let {lean}`ν` be the additive Haar probability measure on $`G / \Gamma`. If {lean}`f` is
integrable and {lean}`Φ` is an a.e. strongly measurable function on $`G / \Gamma` with
$`\Phi (g + \Gamma) = \sum_{\gamma \in \Gamma} f (g + \gamma)` for every $`g`, then the mean of
{lean}`Φ` is $`(\mu \mathcal{F})^{-1} \cdot \int f \, d\mu`. -/]
theorem integral_eq_inv_measureReal_smul_integral_of_hasSum [μ.IsMulRightInvariant]
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (hμ : μ ≠ 0) (ν : Measure (G ⧸ Γ)) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] {f : G → E} (hf : Integrable f μ) {Φ : G ⧸ Γ → E}
    (hΦ : AEStronglyMeasurable Φ ν) (hsum : ∀ g : G, HasSum (fun γ : Γ ↦ f (g * γ)) (Φ g)) :
    ∫ q, Φ q ∂ν = (μ.real 𝓕)⁻¹ • ∫ x, f x ∂μ := by
  -- `Φ` is the automorphization of `f`
  have hΦf : QuotientGroup.automorphize f = Φ := funext <| QuotientGroup.mk_surjective.forall.2
    fun g ↦ by
      -- `Subgroup.equivOp Γ` sends `γ : Γ` to `op γ : Γ.op`, which acts on `g` as `g * γ`
      have h : HasSum (fun γ : Γ.op ↦ f (γ • g)) (Φ g) :=
        (Subgroup.equivOp Γ).symm.hasSum_iff.mpr (hsum g)
      rw [QuotientGroup.automorphize_mk, h.tsum_eq]
  have : CompactSpace (G ⧸ Γ) := ν.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure
  have h𝓕₀ : μ.real 𝓕 ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨h𝓕.measure_ne_zero hμ, h𝓕.measure_lt_top_of_compactSpace_quotientGroup.ne⟩
  rw [h𝓕.integral_eq_measureReal_smul_integral_automorphize ν hf (hΦf ▸ hΦ), hΦf,
    inv_smul_smul₀ h𝓕₀]

end MeasureTheory.IsFundamentalDomain

end CompactQuotient

/-! ### The mean over a compact quotient -/

namespace Subgroup

open MeasureTheory.Measure TopologicalSpace

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) [H.Normal] [CompactSpace (G ⧸ H)] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *mean over the compact quotient* $`G / H` of a function {lean}`F` on {lean}`G`: the integral
of {lean}`F` at chosen coset representatives against the Haar probability measure of $`G / H`, for
its Borel sets. For {lean}`F` invariant under {lean}`H` it is the mean of the induced function on
$`G / H` ({forward}`Subgroup.quotientMean_eq_integral_lift`), so it does not depend on the
representatives. -/
@[to_additive /-- The *mean over the compact quotient* $`G / H` of a function {lean}`F` on
{lean}`G`: the integral of {lean}`F` at chosen coset representatives against the Haar probability
measure of $`G / H`, for its Borel sets. For {lean}`F` invariant under {lean}`H` it is the mean of
the induced function on $`G / H` ({forward}`AddSubgroup.quotientMean_eq_integral_lift`), so it does
not depend on the representatives. -/]
noncomputable def quotientMean (F : G → E) : E :=
  letI : MeasurableSpace (G ⧸ H) := borel _
  haveI : BorelSpace (G ⧸ H) := ⟨rfl⟩
  ∫ q : G ⧸ H, F q.out ∂haarMeasure ⊤

/-- The definition of the mean over $`G / H`. -/
@[to_additive /-- The definition of the mean over $`G / H`. -/]
theorem quotientMean_def (F : G → E) :
    H.quotientMean F =
      letI : MeasurableSpace (G ⧸ H) := borel _
      haveI : BorelSpace (G ⧸ H) := ⟨rfl⟩
      ∫ q : G ⧸ H, F q.out ∂haarMeasure ⊤ :=
  (rfl)

variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) [ν.IsHaarMeasure]
  [IsProbabilityMeasure ν]

/-- The mean over $`G / H` is the integral at the chosen coset representatives against any Haar
probability measure of $`G / H`. -/
@[to_additive /-- The mean over $`G / H` is the integral at the chosen coset representatives
against any additive Haar probability measure of $`G / H`. -/]
theorem quotientMean_eq_integral_out (F : G → E) : H.quotientMean F = ∫ q, F q.out ∂ν := by
  obtain ⟨rfl⟩ := ‹BorelSpace (G ⧸ H)›
  let : MeasurableSpace (G ⧸ H) := borel _
  rw [quotientMean_def, isHaarMeasure_eq_of_isProbabilityMeasure ν (haarMeasure ⊤)]

/-- The mean over $`G / H` of a function {lean}`F` invariant under right multiplication by {lean}`H`
is the integral of the induced function on $`G / H` against any Haar probability measure. -/
@[to_additive /-- The mean over $`G / H` of a function {lean}`F` invariant under addition of
elements of {lean}`H` is the integral of the induced function on $`G / H` against any additive Haar
probability measure. -/]
theorem quotientMean_eq_integral_lift {F : G → E} (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) :
    H.quotientMean F = ∫ q, QuotientGroup.liftPeriodic H F hF q ∂ν := by
  rw [quotientMean_eq_integral_out H ν]
  congr with q
  induction q using QuotientGroup.induction_on with | H x => ?_
  obtain ⟨h, hx⟩ := QuotientGroup.mk_out_eq_mul H x
  rw [hx, hF x h h.property, QuotientGroup.liftPeriodic_mk]

/-- The mean over $`G / H` of a function $`F \circ mk` induced from $`G / H` is its integral against
any Haar probability measure of $`G / H`. -/
@[to_additive /-- The mean over $`G / H` of a function $`F \circ mk` induced from $`G / H` is its
integral against any additive Haar probability measure of $`G / H`. -/]
theorem quotientMean_comp_mk (F : G ⧸ H → E) : H.quotientMean (F ∘ (↑)) = ∫ q, F q ∂ν := by
  simp only [quotientMean_eq_integral_out H ν, Function.comp_apply, QuotientGroup.out_eq']

/-- The mean over $`G / H` is additive on functions integrable at the coset representatives. -/
@[to_additive /-- The mean over $`G / H` is additive on functions integrable at the coset
representatives. -/]
theorem quotientMean_add {F₁ F₂ : G → E} (h₁ : Integrable (fun q ↦ F₁ q.out) ν)
    (h₂ : Integrable (fun q ↦ F₂ q.out) ν) :
    H.quotientMean (F₁ + F₂) = H.quotientMean F₁ + H.quotientMean F₂ := by
  simp only [quotientMean_eq_integral_out H ν, Pi.add_apply, integral_add h₁ h₂]

/-- The mean over $`G / H` commutes with subtraction of functions integrable at the coset
representatives. -/
@[to_additive /-- The mean over $`G / H` commutes with subtraction of functions integrable at the
coset representatives. -/]
theorem quotientMean_sub {F₁ F₂ : G → E} (h₁ : Integrable (fun q ↦ F₁ q.out) ν)
    (h₂ : Integrable (fun q ↦ F₂ q.out) ν) :
    H.quotientMean (F₁ - F₂) = H.quotientMean F₁ - H.quotientMean F₂ := by
  simp only [quotientMean_eq_integral_out H ν, Pi.sub_apply, integral_sub h₁ h₂]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean of a constant function is its value. -/
@[to_additive (attr := simp) /-- The mean of a constant function is its value. -/]
theorem quotientMean_const [CompleteSpace E] (c : E) : H.quotientMean (fun _ ↦ c) = c := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  rw [quotientMean_eq_integral_out H (haarMeasure ⊤), integral_const, probReal_univ, one_smul]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over $`G / H` commutes with scalar multiplication. -/
@[to_additive (dont_translate := 𝕜) quotientMean_smul /-- The mean over $`G / H` commutes with
scalar multiplication. -/]
theorem quotientMean_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (F : G → E) :
    H.quotientMean (c • F) = c • H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  simp only [quotientMean_eq_integral_out H (haarMeasure ⊤), Pi.smul_apply, integral_smul]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over $`G / H` commutes with negation. -/
@[to_additive /-- The mean over $`G / H` commutes with negation. -/]
theorem quotientMean_neg (F : G → E) : H.quotientMean (-F) = -H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  simp only [quotientMean_eq_integral_out H (haarMeasure ⊤), Pi.neg_apply, integral_neg]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- *Translation invariance of the mean.* For {lean}`F` invariant under right multiplication by
{lean}`H`, the mean over $`G / H` of {lean}`fun x ↦ F (a * x)` is the mean of {lean}`F`. -/
@[to_additive /-- *Translation invariance of the mean.* For {lean}`F` invariant under addition of
elements of {lean}`H`, the mean over $`G / H` of $`x \mapsto F (a + x)` is the mean of {lean}`F`.
-/]
theorem quotientMean_comp_mul_left {F : G → E} (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) (a : G) :
    H.quotientMean (fun x ↦ F (a * x)) = H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hF' (x : G) (h : G) (hh : h ∈ H) : F (a * (x * h)) = F (a * x) := by
    rw [← mul_assoc, hF _ h hh]
  rw [quotientMean_eq_integral_lift H (haarMeasure ⊤) hF',
    quotientMean_eq_integral_lift H (haarMeasure ⊤) hF]
  conv_rhs => rw [← integral_mul_left_eq_self _ (a : G ⧸ H)]
  congr with q
  induction q using QuotientGroup.induction_on with | H x => ?_
  rw [QuotientGroup.liftPeriodic_mk, ← QuotientGroup.mk_mul, QuotientGroup.liftPeriodic_mk]

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- *Continuity of a mean depending on a parameter.* If {lean}`F` is continuous on $`X \times G` and
each $`F(x)` is invariant under right multiplication by {lean}`H`, then the mean over $`G / H` of
$`F(x)` is continuous in $`x`. -/
@[to_additive /-- *Continuity of a mean depending on a parameter.* If {lean}`F` is continuous on
$`X \times G` and each $`F(x)` is invariant under addition of elements of {lean}`H`, then the mean
over $`G / H` of $`F(x)` is continuous in $`x`. -/]
theorem continuous_quotientMean {X : Type*} [TopologicalSpace X] {F : X → G → E}
    (hF : ∀ x g, ∀ h ∈ H, F x (g * h) = F x g) (hc : Continuous (Function.uncurry F)) :
    Continuous fun x ↦ H.quotientMean (F x) := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  -- the integrand descends to a continuous function on `X × G ⧸ H`
  let Φ : X × G ⧸ H → E := fun q ↦ QuotientGroup.liftPeriodic H (F q.1) (hF q.1) q.2
  have hΦ : Continuous Φ := by
    rw [← (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    refine hc.congr fun ⟨x, g⟩ ↦ ?_
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Function.uncurry_apply_pair, Φ,
      QuotientGroup.liftPeriodic_mk]
  simp only [quotientMean_eq_integral_lift H (haarMeasure ⊤) (hF _)]
  exact TauCeti.continuous_parametric_integral_of_compactSpace (haarMeasure ⊤)
    (f := fun x q ↦ Φ (x, q)) hΦ

omit [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] in
/-- The mean over $`G / H` commutes with subtraction of continuous functions invariant under
right multiplication by {lean}`H`. -/
@[to_additive /-- The mean over $`G / H` commutes with subtraction of continuous functions
invariant under addition of elements of {lean}`H`. -/]
theorem quotientMean_sub_of_continuous {F₁ F₂ : G → E} (hF₁ : ∀ x, ∀ h ∈ H, F₁ (x * h) = F₁ x)
    (hF₂ : ∀ x, ∀ h ∈ H, F₂ (x * h) = F₂ x) (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) :
    H.quotientMean (F₁ - F₂) = H.quotientMean F₁ - H.quotientMean F₂ := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  exact quotientMean_sub H (haarMeasure ⊤)
    (QuotientGroup.continuous_apply_out hc₁ hF₁).integrable_of_compactSpace
    (QuotientGroup.continuous_apply_out hc₂ hF₂).integrable_of_compactSpace

end Subgroup
