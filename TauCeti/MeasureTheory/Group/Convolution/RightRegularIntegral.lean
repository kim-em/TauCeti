/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The right regular representation integrated against a kernel

Let $`G` be a semigroup with a topology in which multiplication is separately continuous, and $`\mu`
a measure on $`G`. An integrable function $`e : G \to \mathbb{C}` acts on the bounded continuous
functions on $`G` by

```
(ρ(e) F)(x) = ∫ g, e g * F (x * g) ∂μ.
```

The integral is taken pointwise: for each $`F` and each $`x` it is the Bochner integral of the
scalar function $`g \mapsto e(g) \cdot F(x \cdot g)`. In this weak sense $`\rho(e)` is the
superposition of the right translations $`(R_g(F))(x) = F(x \cdot g)` weighted by $`e`; it is not an
operator-valued Bochner integral, which need not exist: $`g \mapsto R_g` is in general not strongly
measurable for the operator norm (on $`G = \mathbb{R}`, $`\|R_g - R_h\| = 2` whenever $`g \ne h`).
The operator $`\rho(e)` has norm at most $`\int \|e\|`, commutes with left translations, and depends
linearly on $`e` and only on its class modulo $`\mu`-null sets.

For a group with a left-invariant measure, right translation of $`\rho(e) F` is integration against
a left translate of $`e`, and composition corresponds to convolution: $`\rho(e) \circ \rho(e')` is
$`\rho` of $`h \mapsto \int e(g) \cdot e'(g^{-1} \cdot h) \, d\mu(g)`. In particular $`\rho(e)` is
idempotent when $`e` is idempotent for convolution almost everywhere.

## Main definitions

* {forward}`TauCeti.rightRegularIntegral` e μ: the operator
  $`F \mapsto (x \mapsto \int e(g) \cdot F(x \cdot g) \, d\mu(g))` on bounded continuous functions,
  for integrable $`e`, and $`0` otherwise.

## Main results

* {forward}`TauCeti.rightRegularIntegral_apply`, {forward}`TauCeti.norm_rightRegularIntegral_le`:
  the defining integral and the bound $`\|\rho(e)\| \le \int \|e\|`;
  {forward}`TauCeti.rightRegularIntegral_of_not_integrable`: the operator is $`0` for non-integrable
  $`e`.
* {forward}`TauCeti.rightRegularIntegral_congr_ae`, {forward}`TauCeti.rightRegularIntegral_add`,
  {forward}`TauCeti.rightRegularIntegral_smul`: $`\rho(e)` depends only on the class of $`e` modulo
  null sets, and linearly on integrable $`e`.
* {forward}`TauCeti.rightRegularIntegral_compContinuous_mulLeft`: $`\rho(e)` commutes with left
  translations.
* {forward}`TauCeti.rightRegularIntegral_apply_mul`: right translation of $`\rho(e) F` is
  integration against a left translate of $`e`.
* {forward}`TauCeti.integral_mul_integral_mul_apply_mul`: for an essentially bounded $`f`,
  integrating against $`e'` and then against $`e` is integration against the convolution of $`e` and
  $`e'`; {forward}`TauCeti.rightRegularIntegral_rightRegularIntegral_apply`, its case
  $`f = F(x \cdot \cdot)`: $`\rho(e) \circ \rho(e')` is integration against the convolution of $`e`
  and $`e'`.
* {forward}`TauCeti.isIdempotentElem_rightRegularIntegral`: $`\rho(e)` is idempotent when
  $`e \star e = e` almost everywhere.
* {forward}`TauCeti.stronglyMeasurable_integral_smul_apply_mul`: strong measurability of
  $`y \mapsto \int e(a) \cdot F(y \cdot a) \, d\mu(a)` for integrable $`e` and strongly measurable
  $`F`, without σ-finiteness of $`\mu`.
* {forward}`TauCeti.continuous_integral_smul_apply_mul`: for an integrable $`e : G \to \mathbb{k}`
  and an essentially bounded $`F : G \to E` ($`F \in L^{\infty}(\mu)`), the convolution
  $`g \mapsto \int e(t) \cdot F(g \cdot t) \, d\mu(t)` is continuous.

## Provenance

{forward}`TauCeti.continuous_integral_smul_apply_mul` follows
the source's lemma on continuity of convolution against a bounded measurable function in
[grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean][SchurBound] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[SchurBound]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction ENNReal

namespace TauCeti

variable {G : Type*}

section Semigroup

variable [Semigroup G] [TopologicalSpace G] [SeparatelyContinuousMul G] [MeasurableSpace G]
  [OpensMeasurableSpace G] {e : G → ℂ} {μ : Measure G}

omit [Semigroup G] [SeparatelyContinuousMul G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The pointwise bound {lean}`‖a * F y‖ ≤ ‖a‖ * ‖F‖` for a bounded continuous {lean}`F`. -/
private theorem norm_mul_apply_le (a : ℂ) (F : G →ᵇ ℂ) (y : G) : ‖a * F y‖ ≤ ‖a‖ * ‖F‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)

omit [Semigroup G] in
/-- For integrable {lean}`e` and bounded continuous {lean}`F`, the integrand
{lean}`fun g => e g * F (x * g)` is integrable. -/
private theorem integrable_mul_apply_mul [Mul G] [SeparatelyContinuousMul G]
    (he : Integrable e μ) (F : G →ᵇ ℂ) (x : G) : Integrable (fun g => e g * F (x * g)) μ :=
  he.mul_bdd (F.continuous.comp (continuous_const_mul x)).aestronglyMeasurable
    (Eventually.of_forall fun g => F.norm_coe_le_norm (x * g))

private theorem continuous_integral_mul_apply_mul [FirstCountableTopology G]
    (he : Integrable e μ) (F : G →ᵇ ℂ) : Continuous fun x => ∫ g, e g * F (x * g) ∂μ :=
  continuous_of_dominated (bound := fun g => ‖e g‖ * ‖F‖)
    (fun x => (integrable_mul_apply_mul he F x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun g => norm_mul_apply_le (e g) F (x * g))
    (he.norm.mul_const _)
    (Eventually.of_forall fun g =>
      continuous_const.mul (F.continuous.comp (continuous_mul_const g)))

omit [SeparatelyContinuousMul G] [OpensMeasurableSpace G] in
private theorem norm_integral_mul_apply_mul_le (he : Integrable e μ) (F : G →ᵇ ℂ) (x : G) :
    ‖∫ g, e g * F (x * g) ∂μ‖ ≤ (∫ g, ‖e g‖ ∂μ) * ‖F‖ :=
  norm_integral_smul_le he (Eventually.of_forall fun g => F.norm_coe_le_norm (x * g))

/-- The bounded continuous function {lean}`fun x => ∫ g, e g * F (x * g) ∂μ`, for integrable
{lean}`e`. -/
private def rightRegularIntegralAux [FirstCountableTopology G] (he : Integrable e μ)
    (F : G →ᵇ ℂ) : G →ᵇ ℂ :=
  .ofNormedAddCommGroup _ (continuous_integral_mul_apply_mul he F) _
    (norm_integral_mul_apply_mul_le he F)

variable [FirstCountableTopology G]

/-- The linear map {lean}`fun F : G →ᵇ ℂ => fun x => ∫ g, e g * F (x * g) ∂μ`, for integrable
{lean}`e`. -/
private def rightRegularIntegralₗ (he : Integrable e μ) : (G →ᵇ ℂ) →ₗ[ℂ] G →ᵇ ℂ where
  toFun := rightRegularIntegralAux he
  map_add' F F' := by
    ext x
    simp [rightRegularIntegralAux, mul_add,
      integral_add (integrable_mul_apply_mul he F x) (integrable_mul_apply_mul he F' x)]
  map_smul' c F := by
    ext x
    simp [rightRegularIntegralAux, mul_left_comm _ c, integral_const_mul]

private theorem norm_rightRegularIntegralₗ_apply_le (he : Integrable e μ) (F : G →ᵇ ℂ) :
    ‖rightRegularIntegralₗ he F‖ ≤ (∫ g, ‖e g‖ ∂μ) * ‖F‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))
    (norm_integral_mul_apply_mul_le he F)

open scoped Classical in
variable (e μ) in
/-- *The right regular representation integrated against {lean}`e`*: the operator
{lean}`fun F : G →ᵇ ℂ => fun x => ∫ g, e g * F (x * g) ∂μ` on bounded continuous functions, for
integrable {lean}`e`, and $`0` otherwise. The integral is taken pointwise, for each $`F` and $`x`;
it is not an operator-valued integral. The operator commutes with left translations, and for a
left-invariant measure on a group composition corresponds to convolution
({forward}`TauCeti.rightRegularIntegral_rightRegularIntegral_apply`). -/
def rightRegularIntegral : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ :=
  if he : Integrable e μ then
    (rightRegularIntegralₗ he).mkContinuous (∫ g, ‖e g‖ ∂μ) (norm_rightRegularIntegralₗ_apply_le he)
  else 0

/-- $`\rho(e)` is $`0` when {lean}`e` is not integrable. -/
@[simp]
theorem rightRegularIntegral_of_not_integrable (he : ¬Integrable e μ) :
    rightRegularIntegral e μ = 0 := by
  simp [rightRegularIntegral, he]

/-- The value of $`\rho(e) F` at {lean}`x` is {lean}`∫ g, e g * F (x * g) ∂μ`, for integrable
{lean}`e`. -/
@[simp]
theorem rightRegularIntegral_apply (he : Integrable e μ) (F : G →ᵇ ℂ) (x : G) :
    rightRegularIntegral e μ F x = ∫ g, e g * F (x * g) ∂μ := by
  simp only [rightRegularIntegral, he, ↓reduceDIte, LinearMap.mkContinuous_apply,
    rightRegularIntegralₗ, LinearMap.coe_mk, AddHom.coe_mk, rightRegularIntegralAux,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- The operator norm of $`\rho(e)` is at most $`\int \|e\|`. -/
theorem norm_rightRegularIntegral_le : ‖rightRegularIntegral e μ‖ ≤ ∫ g, ‖e g‖ ∂μ := by
  have h0 : 0 ≤ ∫ g, ‖e g‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  by_cases he : Integrable e μ
  · simp only [rightRegularIntegral, he, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ h0 (norm_rightRegularIntegralₗ_apply_le he)
  · simpa [rightRegularIntegral_of_not_integrable he] using h0

/-- $`\rho(e)` only depends on the class of {lean}`e` modulo {lean}`μ`-null sets. -/
theorem rightRegularIntegral_congr_ae {e' : G → ℂ} (h : e =ᵐ[μ] e') :
    rightRegularIntegral e μ = rightRegularIntegral e' μ := by
  by_cases he : Integrable e μ
  · ext F x
    rw [rightRegularIntegral_apply he, rightRegularIntegral_apply (he.congr h)]
    exact integral_congr_ae (h.mono fun g hg => by simp only [hg])
  · rw [rightRegularIntegral_of_not_integrable he,
      rightRegularIntegral_of_not_integrable fun he' => he (he'.congr h.symm)]

variable (μ) in
/-- $`\rho(0) = 0`. -/
@[simp]
theorem rightRegularIntegral_zero : rightRegularIntegral (0 : G → ℂ) μ = 0 := by
  ext F x
  simp [rightRegularIntegral_apply (integrable_zero G ℂ μ)]

/-- $`\rho(e + e') = \rho(e) + \rho(e')` for integrable {lean}`e` and {lean}`e'`. -/
theorem rightRegularIntegral_add {e' : G → ℂ} (he : Integrable e μ) (he' : Integrable e' μ) :
    rightRegularIntegral (e + e') μ = rightRegularIntegral e μ + rightRegularIntegral e' μ := by
  ext F x
  simp [rightRegularIntegral_apply (he.add he'), rightRegularIntegral_apply he,
    rightRegularIntegral_apply he', add_mul,
    integral_add (integrable_mul_apply_mul he F x) (integrable_mul_apply_mul he' F x)]

variable (e μ) in
/-- $`\rho(c \cdot e) = c \cdot \rho(e)`. -/
@[simp]
theorem rightRegularIntegral_smul (c : ℂ) :
    rightRegularIntegral (c • e) μ = c • rightRegularIntegral e μ := by
  by_cases he : Integrable e μ
  · ext F x
    simp [rightRegularIntegral_apply (he.smul c), rightRegularIntegral_apply he, mul_assoc,
      integral_const_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · ext F x
    simp
  · ext F x
    simp [rightRegularIntegral_of_not_integrable he,
      rightRegularIntegral_of_not_integrable ((integrable_smul_iff hc e).not.2 he)]

variable (e μ) in
/-- $`\rho(-e) = -\rho(e)`. -/
@[simp]
theorem rightRegularIntegral_neg : rightRegularIntegral (-e) μ = -rightRegularIntegral e μ := by
  by_cases he : Integrable e μ
  · ext F x
    simp [rightRegularIntegral_apply he.neg, rightRegularIntegral_apply he, integral_neg]
  · rw [rightRegularIntegral_of_not_integrable he, neg_zero,
      rightRegularIntegral_of_not_integrable (integrable_neg_iff.not.2 he)]

/-- $`\rho(e - e') = \rho(e) - \rho(e')` for integrable {lean}`e` and {lean}`e'`. -/
theorem rightRegularIntegral_sub {e' : G → ℂ} (he : Integrable e μ) (he' : Integrable e' μ) :
    rightRegularIntegral (e - e') μ = rightRegularIntegral e μ - rightRegularIntegral e' μ := by
  rw [sub_eq_add_neg, rightRegularIntegral_add he he'.neg, rightRegularIntegral_neg,
    sub_eq_add_neg]

/-- $`\rho(e)` commutes with left translations. -/
@[simp]
theorem rightRegularIntegral_compContinuous_mulLeft (F : G →ᵇ ℂ) (r : G) :
    rightRegularIntegral e μ (F.compContinuous (ContinuousMap.mulLeft r)) =
      (rightRegularIntegral e μ F).compContinuous (ContinuousMap.mulLeft r) := by
  by_cases he : Integrable e μ
  · ext x
    simp [rightRegularIntegral_apply he, mul_assoc]
  · simp [rightRegularIntegral_of_not_integrable he]

end Semigroup

/-- *Strong measurability of right-regular convolution without σ-finiteness.* For a measurable
multiplication on {lean}`G`, a {lean}`μ`-integrable scalar function $`e : G \to \mathbb{k}`, and a
strongly measurable $`F : G \to E`, {lean}`fun y => ∫ a, e a • F (y * a) ∂μ` is strongly measurable
(restricting {lean}`μ` to the σ-finite support {name}`AEFinStronglyMeasurable.sigmaFiniteSet` of
{lean}`e`). -/
theorem stronglyMeasurable_integral_smul_apply_mul [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    {𝕜 E : Type*} [NormedAddCommGroup 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SMulWithZero 𝕜 E] [ContinuousSMul 𝕜 E] {μ : Measure G} {e : G → 𝕜} {F : G → E}
    (he : Integrable e μ) (hF : StronglyMeasurable F) :
    StronglyMeasurable fun y => ∫ a, e a • F (y * a) ∂μ := by
  let t := he.aefinStronglyMeasurable.sigmaFiniteSet
  have : SigmaFinite (μ.restrict t) := he.aefinStronglyMeasurable.sigmaFinite_restrict
  let e₀ := he.aestronglyMeasurable.mk e
  have heq (y : G) : ∫ a, e a • F (y * a) ∂μ = ∫ a in t, e₀ a • F (y * a) ∂μ := by
    have hzero : ∀ᵐ a ∂μ, a ∉ t → e a • F (y * a) = 0 := by
      filter_upwards [(ae_restrict_iff' he.aefinStronglyMeasurable.measurableSet.compl).mp
        he.aefinStronglyMeasurable.ae_eq_zero_compl] with a ha hat
      simp [ha hat]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero]
    exact integral_congr_ae (ae_restrict_of_ae (he.aestronglyMeasurable.ae_eq_mk.mono
      fun a ha => by simp only [e₀, ha]))
  simp_rw [heq]
  exact StronglyMeasurable.integral_prod_right' (f := fun p : G × G => e₀ p.2 • F (p.1 * p.2))
    ((he.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).smul
      (hF.comp_measurable measurable_mul))

section Group

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {e : G → ℂ} {μ : Measure G}
  [μ.IsMulLeftInvariant]

/-- Right translation of $`\rho(e) F` is left translation of {lean}`e`:
$`(\rho(e) F)(x \cdot b) = \int e(b^{-1} \cdot g) \cdot F(x \cdot g) \, d\mu(g)`. -/
theorem rightRegularIntegral_apply_mul (he : Integrable e μ) (F : G →ᵇ ℂ) (x b : G) :
    rightRegularIntegral e μ F (x * b) = ∫ g, e (b⁻¹ * g) * F (x * g) ∂μ := by
  rw [rightRegularIntegral_apply he,
    ← integral_mul_left_eq_self (fun g => e (b⁻¹ * g) * F (x * g)) b]
  simp [mul_assoc]

omit [FirstCountableTopology G] in
/-- *Right-regular convolution with an integrable kernel is continuous.* For an integrable
$`e : G \to \mathbb{k}` and an essentially bounded $`F : G \to E` ({lean}`MemLp F ∞ μ`),
{lean}`fun g => ∫ t, e t • F (g * t) ∂μ` is continuous:
{lean}`∀ g : G, ∫ t, e t • F (g * t) ∂μ = ∫ u, e (g⁻¹ * u) • F u ∂μ` pairs a left translate of
{lean}`e` in $`L^1` with {lean}`F` in $`L^{\infty}`, and translation is continuous in $`L^1(\mu)`.
-/
theorem continuous_integral_smul_apply_mul [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {e : G → 𝕜} {F : G → E}
    (he : Integrable e μ) (hF : MemLp F ∞ μ) :
    Continuous fun g => ∫ t, e t • F (g * t) ∂μ := by
  have hF_eq : (fun g => ∫ t, e t • F (g * t) ∂μ) =
      fun g => ∫ u, (Lp.leftTranslation μ 1 𝕜 g (he.toL1 e)) u • F u ∂μ := by
    ext g
    rw [← integral_mul_left_eq_self (fun t => e t • F (g * t)) g⁻¹]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := 𝕜) g (he.toL1 e),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae he.coeFn_toL1] with u hu₁ hu₂
    rw [mul_inv_cancel_left, hu₁, hu₂]
  rw [hF_eq]
  exact hF.lipschitzWith_integral_L1_smul.continuous.comp
    (Lp.continuous_leftTranslation_apply (𝕜 := 𝕜) ENNReal.one_ne_top (he.toL1 e))

variable [MeasurableMul₂ G] [SFinite μ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] [BorelSpace G] in
/-- *Iterated integration against {lean}`e` and {lean}`e'` is integration against their
convolution*: for integrable {lean}`e`, {lean}`e'` and an essentially bounded {lean}`f`,
{lean}`∫ g, e g * ∫ h, e' h * f (g * h) ∂μ ∂μ = ∫ h, (∫ g, e g * e' (g⁻¹ * h) ∂μ) * f h ∂μ`. -/
theorem integral_mul_integral_mul_apply_mul [MeasurableInv G] {e' : G → ℂ} (he : Integrable e μ)
    (he' : Integrable e' μ) {f : G → ℂ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∫ g, e g * ∫ h, e' h * f (g * h) ∂μ ∂μ = ∫ h, (∫ g, e g * e' (g⁻¹ * h) ∂μ) * f h ∂μ := by
  have key (g : G) : ∫ h, e' h * f (g * h) ∂μ = ∫ h, e' (g⁻¹ * h) * f h ∂μ := by
    rw [← integral_mul_left_eq_self (fun h => e' (g⁻¹ * h) * f h) g]
    simp
  simp_rw [key, ← integral_const_mul, ← mul_assoc]
  exact integral_integral_mul_comp_inv_mul_swap he he' hf hC

/-- *Composition is convolution*: $`\rho(e) (\rho(e') F)` is integration against the convolution
{lean}`fun h => ∫ g, e g * e' (g⁻¹ * h) ∂μ` of {lean}`e` and {lean}`e'`. -/
theorem rightRegularIntegral_rightRegularIntegral_apply {e' : G → ℂ} (he : Integrable e μ)
    (he' : Integrable e' μ) (F : G →ᵇ ℂ) (x : G) :
    rightRegularIntegral e μ (rightRegularIntegral e' μ F) x =
      ∫ h, (∫ g, e g * e' (g⁻¹ * h) ∂μ) * F (x * h) ∂μ := by
  simp_rw [rightRegularIntegral_apply he, rightRegularIntegral_apply he', mul_assoc]
  exact integral_mul_integral_mul_apply_mul he he'
    (F.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (.of_forall fun _ => F.norm_coe_le_norm _)

/-- *$`\rho(e)` is idempotent when {lean}`e` is idempotent for convolution almost everywhere*,
{lean}`fun y : G => ∫ z, e z * e (z⁻¹ * y) ∂μ = e y` for almost every $`y`. -/
theorem isIdempotentElem_rightRegularIntegral
    (he_idem : (fun y => ∫ z, e z * e (z⁻¹ * y) ∂μ) =ᵐ[μ] e) :
    IsIdempotentElem (rightRegularIntegral e μ) := by
  by_cases he : Integrable e μ
  · ext F x
    rw [mul_apply_eq_comp, rightRegularIntegral_rightRegularIntegral_apply he he,
      rightRegularIntegral_apply he]
    refine integral_congr_ae ?_
    filter_upwards [he_idem] with h hh
    rw [hh]
  · rw [rightRegularIntegral_of_not_integrable he]
    exact IsIdempotentElem.zero

end Group

end TauCeti
