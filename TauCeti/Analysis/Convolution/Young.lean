/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.SchurTest
import scripts.DocRoles

set_option doc.verso true

/-!
# Young's inequality for convolution

This file proves four forms of Young's inequality for convolution.

## $`L^1 \star L^2 \subseteq L^2` for the Lebesgue-integral convolution

Let $`\mu` be an s-finite left-invariant measure on a measurable additive group and let
$`(f \star_{\mu} g)(x) = \int^{-} f(y) \, g(-y + x) \, d\mu(y)` be the convolution of extended
nonnegative functions ({name}`MeasureTheory.lconvolution`). Young's inequality in the case
$`L^1 \star L^2 \subseteq L^2` reads

$`\int^{-} (f \star_{\mu} g)^2 \le \left(\int^{-} f\right)^2 \int^{-} g^2`

({forward}`MeasureTheory.lintegral_lconvolution_sq_le`), the case $`p = 2` of the next form.
Pointwise, the Cauchy–Schwarz inequality for the measure with density $`f` gives

$`(f \star_{\mu} g)(x)^2 \le \left(\int^{-} f\right) \int^{-} f(y) \, g(-y + x)^2 \, d\mu(y)`

({forward}`MeasureTheory.lconvolution_sq_le`). Being stated for extended nonnegative functions,
neither inequality needs any integrability hypothesis; both need $`f` and $`g` to be almost
everywhere measurable.

## $`L^1 \star L^p \subseteq L^p` for the Lebesgue-integral convolution on a group

Let $`\mu` be an s-finite left-invariant measure on a measurable group, not necessarily commutative,
let $`\nu` be an s-finite measure, and let
$`(f \star_{\nu} g)(x) = \int^{-} f(y) \, g(y^{-1} x) \, d\nu(y)`
({name}`MeasureTheory.mlconvolution`). For $`1 \le p \le \infty` and almost everywhere measurable
$`f` and $`g`,

$`\|f \star_{\nu} g\|_{p, \mu} \le \left(\int^{-} f \, d\nu\right) \|g\|_{p, \mu}`

({forward}`MeasureTheory.eLpNorm_mlconvolution_le_lintegral_mul`, with additive form
{forward}`MeasureTheory.eLpNorm_lconvolution_le_lintegral_mul`). It is the weighted form
{name}`TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le` of Minkowski's integral inequality together
with the invariance $`\|g(y^{-1} \, \cdot)\|_p = \|g\|_p` of the $`L^p` norm under left translation.
This is the argument for the bound {forward}`MeasureTheory.eLpNorm_lintegral_convolution_le` of the
next section.

For the convolution $`(f \star_{\nu} g)(x) = \int f(y) \, g(y^{-1} x) \, d\nu(y)` of scalar
functions ({name}`MeasureTheory.mconvolution`), with $`f` and $`g` almost everywhere strongly
measurable, this gives $`\|f \star_{\nu} g\|_{p, \mu} \le \|f\|_{1, \nu} \|g\|_{p, \mu}`
({forward}`MeasureTheory.eLpNorm_mconvolution_le`) and $`L^1 \star L^p \subseteq L^p`
({forward}`MeasureTheory.Integrable.memLp_mconvolution`), as for the Bochner convolution below. If
$`\mu` is moreover invariant under inversion, Hölder's inequality gives the pointwise bound
$`\|(f \star_{\mu} g)(x)\| \le \|f\|_p \|g\|_q` for Hölder conjugate $`p` and $`q`
({forward}`MeasureTheory.eNorm_mconvolution_le_eLpNorm_mul_eLpNorm`).

## $`L^1 \star L^p \subseteq L^p` for the Bochner convolution

Let $`\mu` be an s-finite right-invariant measure on a measurable additive group $`G`, and let $`L`,
a continuous $`\Bbbk`-linear map from $`E` to the continuous $`\Bbbk`-linear maps from $`E'` to
$`F`, be a continuous bilinear map. For $`1 \le p \le \infty`, an integrable $`f` and
$`g \in L^p(\mu)`, the convolution $`(f \star_L g)(x) = \int L(f(t), g(x - t)) \, d\mu(t)` satisfies

$`\|f \star_L g\|_p \le \|L\| \, \|f\|_1 \|g\|_p`.

The statement is in $`\mathbb{R}\ge0\infty` ({forward}`MeasureTheory.eLpNorm_convolution_le`), so it
needs no integrability hypotheses: it is informative exactly when the right side is finite, and then
$`f \star_L g \in L^p` ({forward}`MeasureTheory.Integrable.memLp_convolution`). It follows from the
pointwise bound $`\|(f \star_L g)(x)\|_e \le \|L\|_e \int^{-} \|f(t)\|_e \|g(x - t)\|_e \, d\mu(t)`
and the bound
$`\left\| x \mapsto \int^{-} \|f(t)\|_e \|g(x - t)\|_e \, d\mu(t) \right\|_p \le \|f\|_1 \|g\|_p` on
this lower integral, which after multiplication by $`\|L\|_e` dominates $`\|f \star_L g\|_e`
({forward}`MeasureTheory.eLpNorm_lintegral_convolution_le`). The latter is the weighted form
{name}`TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le` of Minkowski's integral inequality together
with the translation invariance $`\|g (\cdot - t)\|_p = \|g\|_p`. When $`f` is integrable and
$`g \in L^p`, the unscaled lower integral therefore has finite $`L^p` norm, so it is finite almost
everywhere. At each such $`x` the integrand $`t \mapsto L(f(t), g(x - t))` is integrable, that is,
almost everywhere strongly measurable with finite lower integral of its norm
({forward}`MeasureTheory.Integrable.ae_convolution_exists_of_memLp`).

The kernel $`f` and the bilinear map $`L` are arbitrary, so the inequality applies to complex
kernels acting on vector-valued functions through {name}`ContinuousLinearMap.lsmul`, as for the
kernel $`\mathcal{F}^- \sigma` of a Fourier multiplier with Schwartz symbol $`\sigma`.

## $`L^p \star L^r \subseteq L^q` on commutative groups

On a commutative group whose measure is also invariant under negation, the general form of
*Young's convolution inequality* holds: for $`1 \le p, r \le \infty` and $`1/p + 1/r = 1 + 1/q`,

$`\|f \star_{\mu} g\|_q \le \|f\|_p \|g\|_r`

({forward}`MeasureTheory.eLpNorm_lconvolution_le`). For $`q < \infty` this is Young's inequality for
the integral operator with kernel $`(x, y) \mapsto g (x - y)`, whose rows and columns all have the
same $`L^r` norm as $`g` ({name}`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`); for
$`q = \infty` it is Hölder's inequality at each point.

The norm of a convolution of Bochner-integrable functions is bounded pointwise by the convolution of
their norms, so this inequality also bounds the $`L^q` norm of $`f \star_L g`
({forward}`MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq`). For $`f \in L^p` and
$`g \in L^r` the integral defining $`f \star_L g` therefore converges almost everywhere
({forward}`MeasureTheory.MemLp.ae_convolutionExistsAt`), and $`f \star_L g \in L^q`
({forward}`MeasureTheory.MemLp.memLp_convolution`).

## Main declarations

* {forward}`MeasureTheory.lconvolution_sq_le`: pointwise Cauchy–Schwarz for $`f \star_{\mu} g`.
* {forward}`MeasureTheory.lintegral_lconvolution_sq_le`: Young's inequality
  $`L^1 \star L^2 \subseteq L^2`.
* {forward}`MeasureTheory.eLpNorm_mlconvolution_le_lintegral_mul`: Young's inequality
  $`L^1 \star L^p \subseteq L^p` for $`f \star_{\nu} g` on a group, not necessarily commutative.
* {forward}`MeasureTheory.eLpNorm_mconvolution_le`,
  {forward}`MeasureTheory.Integrable.memLp_mconvolution`: the same for the convolution
  $`f \star_{\nu} g` of scalar functions.
* {forward}`MeasureTheory.eNorm_mconvolution_le_eLpNorm_mul_eLpNorm`: the pointwise Young inequality
  $`\|(f \star_{\mu} g)(x)\| \le \|f\|_p \|g\|_q` for Hölder conjugate exponents.
* {forward}`MeasureTheory.enorm_convolution_le_lintegral`: the pointwise bound for
  $`f \star_{L, \mu} g`.
* {forward}`MeasureTheory.convolutionExistsAt_of_lintegral_lt_top`: the integrand of the convolution
  at $`x` is integrable when $`\int^{-} \|f(t)\|_e \|g(x - t)\|_e \, d\mu(t)` is finite.
* {forward}`MeasureTheory.eLpNorm_lintegral_convolution_le`:
  $`\left\| x \mapsto \int^{-} \|f(t)\|_e \|g(x - t)\|_e \, d\mu(t) \right\|_p` is at most
  $`\|f\|_1 \|g\|_p`.
* {forward}`MeasureTheory.eLpNorm_convolution_le`: Young's inequality
  $`\|f \star_L g\|_p \le \|L\| \, \|f\|_1 \|g\|_p`.
* {forward}`MeasureTheory.Integrable.memLp_convolution`: $`L^1 \star L^p \subseteq L^p` along a
  continuous bilinear map.
* {forward}`MeasureTheory.Integrable.ae_convolution_exists_of_memLp`: for an integrable $`f` and
  $`g \in L^p`, the integrand of the convolution is integrable at almost every point.
* {forward}`MeasureTheory.eLpNorm_lconvolution_le`: Young's inequality
  $`L^p \star L^r \subseteq L^q`.
* {forward}`MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq`: the same bound for the
  convolution $`f \star_{L, \mu} g` of vector-valued functions along a continuous bilinear map $`L`.
* {forward}`MeasureTheory.MemLp.memLp_convolution`: $`L^p \star L^r \subseteq L^q` along a
  continuous bilinear map.
* {forward}`MeasureTheory.MemLp.ae_convolutionExistsAt`: for $`f \in L^p` and $`g \in L^r`, the
  integrand of the convolution is integrable at almost every point.
* {forward}`ENNReal.inv_one_add_inv_sub_inv_ne_top`: for $`1 \le p` and $`q < \infty`, the exponent
  of the next item is finite.
* {forward}`ENNReal.inv_one_add_inv_sub_inv_spec`: for $`1 \le p \le q \le \infty`, the exponent
  $`r = (1 + 1/q - 1/p)^{-1}` satisfies $`1 \le r` and $`1/r + 1/p = 1 + 1/q`, so Young's inequality
  maps $`L^p` to $`L^q`.

## References

* E. H. Lieb and M. Loss, _Analysis_, 2nd ed., Graduate Studies in Mathematics 14, AMS, 2001,
  Theorem 4.2.
* G. B. Folland, _Real Analysis: Modern Techniques and Their Applications_, 2nd ed.,
  Propositions 8.7 and 8.9.
-/

public section

open scoped ENNReal

namespace MeasureTheory

section MLConvolution

variable {G : Type*} {mG : MeasurableSpace G} [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ ν : Measure G} [SFinite μ] [SFinite ν] [μ.IsMulLeftInvariant] {f g : G → ℝ≥0∞}

/-- *Young's inequality $`L^1 \star L^p \subseteq L^p`* for the convolution of extended nonnegative
functions on a group: for $`1 \le p \le \infty`, an s-finite measure {lean}`ν` and an s-finite
left-invariant measure {lean}`μ`, and almost everywhere measurable {lean}`f` and {lean}`g`,
$`\|f \star_{\nu} g\|_{p, \mu} \le \left(\int^{-} f \, d\nu\right) \|g\|_{p, \mu}`. The group need
not be commutative, and {lean}`μ` need not be right invariant. The argument is the one of
{forward}`MeasureTheory.eLpNorm_lintegral_convolution_le`. -/
@[to_additive eLpNorm_lconvolution_le_lintegral_mul /-- *Young's inequality
$`L^1 \star L^p \subseteq L^p`* for the convolution of extended nonnegative functions on an additive
group: for $`1 \le p \le \infty`, an s-finite measure {lean}`ν` and an s-finite left-invariant
measure {lean}`μ`, and almost everywhere measurable {lean}`f` and {lean}`g`,
$`\|f \star_{\nu} g\|_{p, \mu} \le \left(\int^{-} f \, d\nu\right) \|g\|_{p, \mu}`. The group need
not be commutative, and {lean}`μ` need not be right invariant. -/]
theorem eLpNorm_mlconvolution_le_lintegral_mul (hf : AEMeasurable f ν) (hg : AEMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆ₘₗ[ν] g) p μ ≤ (∫⁻ y, f y ∂ν) * eLpNorm g p μ := by
  have hconv : f ⋆ₘₗ[ν] g = fun x ↦ ∫⁻ y, f y * g (y⁻¹ * x) ∂ν := funext fun _ ↦ mlconvolution_def
  have htr (y : G) : MeasurePreserving (y⁻¹ * ·) μ μ := measurePreserving_mul_left μ y⁻¹
  rw [hconv]
  exact TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le (K := fun x y ↦ g (y⁻¹ * x)) hf
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_swap μ ν)) hp
    (.of_forall fun y ↦ (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (htr y)).le)

end MLConvolution

section LConvolution

variable {G : Type*} {mG : MeasurableSpace G} [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] {f g : G → ℝ≥0∞}

/-- *Pointwise Cauchy–Schwarz for a convolution.* Cauchy–Schwarz for the measure with density
{lean}`f` gives
$`(f \star_{\mu} g)(x)^2 \le \left(\int^{-} f\right) \int^{-} f(y) \, g(-y + x)^2 \, d\mu(y)`. -/
theorem lconvolution_sq_le (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (x : G) :
    (f ⋆ₗ[μ] g) x ^ 2 ≤ (∫⁻ y, f y ∂μ) * ∫⁻ y, f y * g (-y + x) ^ 2 ∂μ := by
  rw [lconvolution_def]
  refine sq_lintegral_le hf (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  exact le_of_eq (by ring)

/-- *Young's inequality $`L^1 \star L^2 \subseteq L^2`.* For extended nonnegative functions on a
group with a left-invariant measure,
$`\int^{-} (f \star_{\mu} g)^2 \le \left(\int^{-} f\right)^2 \int^{-} g^2`. This is the case
$`p = 2` of {name}`MeasureTheory.eLpNorm_lconvolution_le_lintegral_mul`. -/
theorem lintegral_lconvolution_sq_le (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, (f ⋆ₗ[μ] g) x ^ 2 ∂μ ≤ (∫⁻ y, f y ∂μ) ^ 2 * ∫⁻ x, g x ^ 2 ∂μ := by
  have hsq {u : G → ℝ≥0∞} (hu : AEMeasurable u μ) : ∫⁻ x, u x ^ 2 ∂μ = eLpNorm u 2 μ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hu.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, eNorm_eq_self] at h
    exact h.symm
  rw [hsq (aemeasurable_lconvolution hf hg), hsq hg, ← mul_pow]
  gcongr
  exact eLpNorm_lconvolution_le_lintegral_mul hf hg one_le_two

end LConvolution

section Convolution

open Measure
open scoped Convolution

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}

omit [NormedSpace ℝ F] in
/-- The integrand $`t \mapsto L(f(t), g(x - t))` of the convolution at {lean}`x` has lower Lebesgue
integral of its norm at most $`\|L\| \int \|f(t)\| \, \|g(x - t)\| \, d\mu(t)`. -/
theorem lintegral_enorm_convolution_integrand_le [Sub G] [MeasurableSpace G] (μ : Measure G)
    (x : G) :
    ∫⁻ t, ‖L (f t) (g (x - t))‖ₑ ∂μ ≤ ‖L‖ₑ * ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ := by
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_mono fun _ ↦ (L.le_opENorm₂ _ _).trans_eq (mul_assoc _ _ _)

/-- The pointwise bound behind Young's inequality:
$`\|(f \star_L g)(x)\| \le \|L\| \int \|f(t)\| \, \|g(x - t)\| \, d\mu(t)`, in extended nonnegative
form. -/
theorem enorm_convolution_le_lintegral [Sub G] [MeasurableSpace G] (μ : Measure G) (x : G) :
    ‖(f ⋆[L, μ] g) x‖ₑ ≤ ‖L‖ₑ * ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ :=
  (eNorm_integral_le_lintegral_eNorm _).trans <| lintegral_enorm_convolution_integrand_le L μ x

variable [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [IsAddRightInvariant μ]

omit [NormedSpace ℝ F] in
/-- The integrand $`t \mapsto L(f(t), g(x - t))` of the convolution at {lean}`x` is integrable, that
is, almost everywhere strongly measurable with finite lower integral of its norm, as soon as
{lean}`∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ` is finite. -/
theorem convolutionExistsAt_of_lintegral_lt_top (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {x : G} (h : ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ < ∞) :
    ConvolutionExistsAt f g x L μ :=
  ⟨hf.convolution_integrand_snd L hg x, (lintegral_enorm_convolution_integrand_le L μ x).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top h)⟩

/-- The $`L^p` bound behind Young's inequality for an integrable kernel: for $`1 \le p \le \infty`,
the function {lean}`fun x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ`, which after multiplication by
$`\|L\|_e` dominates the norm of the convolution $`f \star_{L, \mu} g`, has $`L^p` norm at most
$`\|f\|_1 \|g\|_p`. -/
theorem eLpNorm_lintegral_convolution_le (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ) p μ ≤ eLpNorm f 1 μ * eLpNorm g p μ := by
  have htr (t : G) : MeasurePreserving (· - t) μ μ := measurePreserving_sub_right μ t
  rw [eLpNorm_one_eq_lintegral_eNorm hf]
  exact TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le (K := fun x t ↦ ‖g (x - t)‖ₑ) hf.eNorm
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant μ μ)).eNorm hp
    (.of_forall fun t ↦ ((eLpNorm_eNorm _ (hg.comp_measurePreserving (htr t))).trans
      (eLpNorm_comp_measurePreserving hg (htr t))).le)

/-- *Young's inequality* for convolution with an integrable function: for $`1 \le p \le \infty`,
$`\|f \star_L g\|_p \le \|L\| \, \|f\|_1 \|g\|_p`. -/
theorem eLpNorm_convolution_le (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆[L, μ] g) p μ ≤ ‖L‖ₑ * eLpNorm f 1 μ * eLpNorm g p μ := by
  have hpt : ∀ x, ‖(f ⋆[L, μ] g) x‖ₑ ≤ ‖L‖ₑ * ‖∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ‖ₑ := fun x ↦ by
    rw [eNorm_eq_self]
    exact enorm_convolution_le_lintegral L μ x
  calc eLpNorm (f ⋆[L, μ] g) p μ
      ≤ ‖L‖ₑ * eLpNorm (fun x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ) p μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hf.convolution L hg)
          (Filter.Eventually.of_forall hpt)
    _ ≤ ‖L‖ₑ * (eLpNorm f 1 μ * eLpNorm g p μ) := by
        gcongr
        exact eLpNorm_lintegral_convolution_le hf hg hp
    _ = ‖L‖ₑ * eLpNorm f 1 μ * eLpNorm g p μ := (mul_assoc _ _ _).symm

/-- *Young's inequality*, membership form: for $`1 \le p \le \infty`, the convolution along a
continuous bilinear map {lean}`L` of an integrable {lean}`f` and $`g \in L^p` lies in $`L^p`. -/
theorem Integrable.memLp_convolution {p : ℝ≥0∞} (hf : Integrable f μ) (hg : MemLp g p μ)
    (hp : 1 ≤ p) : MemLp (f ⋆[L, μ] g) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
    (eLpNorm_convolution_le L hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
        (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top) hg.eLpNorm_lt_top)

omit [NormedSpace ℝ F] in
/-- For an integrable {lean}`f` and $`g \in L^p` with $`1 \le p \le \infty`, the integrand
$`t \mapsto L(f(t), g(x - t))` of the convolution is integrable at almost every $`x`. -/
theorem Integrable.ae_convolution_exists_of_memLp {p : ℝ≥0∞} (hf : Integrable f μ)
    (hg : MemLp g p μ) (hp : 1 ≤ p) : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
  -- The lower integral `x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ` has finite `Lᵖ` norm, so it is finite
  -- almost everywhere.
  have hfin : eLpNorm (fun x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ) p μ ≠ ∞ :=
    ((eLpNorm_lintegral_convolution_le hf.aestronglyMeasurable hg.aestronglyMeasurable
      hp).trans_lt (ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top
        hg.eLpNorm_lt_top)).ne
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hp).ne' hfin]
    with x hx
  exact convolutionExistsAt_of_lintegral_lt_top L hf.aestronglyMeasurable
    hg.aestronglyMeasurable hx

end Convolution

section MConvolution

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜] {f g : G → 𝕜}

/-- The norm of a convolution is bounded pointwise by the convolution
{name}`MeasureTheory.mlconvolution` of the extended norms. -/
theorem eNorm_mconvolution_le_mlconvolution [Mul G] [Inv G] {μ : Measure G} (x : G) :
    ‖(f ⋆ₘ[μ] g) x‖ₑ ≤ ((fun y ↦ ‖f y‖ₑ) ⋆ₘₗ[μ] fun y ↦ ‖g y‖ₑ) x := by
  rw [mconvolution_def, mlconvolution_def]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp)

variable [Group G] [MeasurableInv G] {μ ν : Measure G}

/-- *The pointwise Young inequality.* For a measure invariant under left translation and inversion,
Hölder conjugate exponents {lean}`p` and {lean}`q`, and almost everywhere strongly measurable
{lean}`f` and {lean}`g`, every value of a convolution satisfies
$`\|(f \star_{\mu} g)(x)\| \le \|f\|_p \|g\|_q`. This is Hölder's inequality, after observing that
$`y \mapsto y^{-1} \cdot x` preserves {lean}`μ`, as in {name}`MeasureTheory.eNorm_convolution_le`.
-/
theorem eNorm_mconvolution_le_eLpNorm_mul_eLpNorm [MeasurableMul G] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] {p q : ℝ≥0∞} [p.HolderConjugate q] (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (x : G) :
    ‖(f ⋆ₘ[μ] g) x‖ₑ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hmp : MeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ := by
    simpa only [mul_inv_rev, inv_inv] using Measure.measurePreserving_mul_right_inv μ x⁻¹
  rw [mconvolution_def]
  calc ‖∫ y, f y * g (y⁻¹ * x) ∂μ‖ₑ ≤ ∫⁻ y, ‖f y * g (y⁻¹ * x)‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm (fun y ↦ f y * g (y⁻¹ * x)) 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ₑ * eLpNorm f p μ * eLpNorm (fun y ↦ g (y⁻¹ * x)) q μ :=
        eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul 𝕜 𝕜) hf
          (hg.comp_measurePreserving hmp)
    _ = eLpNorm f p μ * eLpNorm g q μ := by
        rw [ContinuousLinearMap.opENorm_mul, one_mul]
        exact congrArg _ (eLpNorm_comp_measurePreserving hg hmp)

variable [MeasurableMul₂ G] [SFinite μ] [SFinite ν] [μ.IsMulLeftInvariant]

/-- *Young's inequality $`L^1 \star L^p \subseteq L^p`*: for $`1 \le p \le \infty`, an s-finite
measure {lean}`ν`, an s-finite left-invariant measure {lean}`μ`, and almost everywhere strongly
measurable {lean}`f` and {lean}`g`,
$`\|f \star_{\nu} g\|_{p, \mu} \le \|f\|_{1, \nu} \|g\|_{p, \mu}`. The statement is in
$`\mathbb{R}\ge0\infty`, so it needs no integrability hypotheses. It reduces to
{name}`MeasureTheory.eLpNorm_mlconvolution_le_lintegral_mul`, as
{name}`MeasureTheory.eLpNorm_convolution_le` reduces to
{name}`MeasureTheory.eLpNorm_lintegral_convolution_le`. -/
theorem eLpNorm_mconvolution_le (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆ₘ[ν] g) p μ ≤ eLpNorm f 1 ν * eLpNorm g p μ := by
  calc eLpNorm (f ⋆ₘ[ν] g) p μ
      ≤ eLpNorm ((fun y ↦ ‖f y‖ₑ) ⋆ₘₗ[ν] fun y ↦ ‖g y‖ₑ) p μ :=
        eLpNorm_mono_eNorm (hf.mconvolution hg) fun x ↦
          (eNorm_mconvolution_le_mlconvolution x).trans_eq (eNorm_eq_self _).symm
    _ ≤ (∫⁻ y, ‖f y‖ₑ ∂ν) * eLpNorm (fun y ↦ ‖g y‖ₑ) p μ :=
        eLpNorm_mlconvolution_le_lintegral_mul hf.aemeasurable.eNorm hg.aemeasurable.eNorm hp
    _ = eLpNorm f 1 ν * eLpNorm g p μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hf, eLpNorm_eNorm _ hg]

/-- *Young's inequality*, membership form: for $`1 \le p \le \infty`, an s-finite measure {lean}`ν`
and an s-finite left-invariant measure {lean}`μ`, the convolution {lean}`f ⋆ₘ[ν] g` of a
{lean}`ν`-integrable {lean}`f` with $`g \in L^p(\mu)` lies in $`L^p(\mu)`. This is
{name}`MeasureTheory.Integrable.memLp_convolution` for this convolution. -/
theorem Integrable.memLp_mconvolution {p : ℝ≥0∞} (hf : Integrable f ν) (hg : MemLp g p μ)
    (hp : 1 ≤ p) : MemLp (f ⋆ₘ[ν] g) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
    (eLpNorm_mconvolution_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top hg.eLpNorm_lt_top)

end MConvolution

end MeasureTheory

namespace MeasureTheory

variable {G : Type*} {mG : MeasurableSpace G} [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : G → ℝ≥0∞}

/-- Young's inequality with $`q = \infty`, which is Hölder's inequality at each point. -/
private theorem eLpNorm_lconvolution_top_le {p r : ℝ≥0∞} (hpr : p⁻¹ + r⁻¹ = 1)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    eLpNorm (f ⋆ₗ[μ] g) ∞ μ ≤ eLpNorm f p μ * eLpNorm g r μ := by
  have : ENNReal.HolderTriple p r 1 := ⟨by rw [hpr, inv_one]⟩
  rw [eLpNorm_exponent_top (aemeasurable_lconvolution hf hg).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  have hgx : AEMeasurable (fun y ↦ g (-y + x)) μ := by
    simp_rw [neg_add_eq_sub]
    exact hg.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  calc ‖(f ⋆ₗ[μ] g) x‖ₑ = eLpNorm (fun y ↦ f y * g (-y + x)) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y * g (-y + x))
          (hf.mul hgx).aestronglyMeasurable]
        simp [lconvolution_def]
    _ ≤ 1 * eLpNorm f p μ * eLpNorm (fun y ↦ g (-y + x)) r μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (· * ·) 1
          (fun hf hg ↦ (hf.aemeasurable.mul hg.aemeasurable).aestronglyMeasurable)
          hf.aestronglyMeasurable hgx.aestronglyMeasurable (Filter.Eventually.of_forall
            fun _ ↦ by simp)
    _ = eLpNorm f p μ * eLpNorm g r μ := by
        simp_rw [one_mul, neg_add_eq_sub]
        exact congrArg _ (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
          (Measure.measurePreserving_sub_left μ x))

/-- Young's inequality with finite exponents, in terms of lower Lebesgue integrals: it is Young's
inequality for the integral operator with kernel $`(x, y) \mapsto g (x - y)`, whose rows and columns
are translates of {lean}`g` and of its reflection, so that all have the $`L^r` norm of {lean}`g`. -/
private theorem lintegral_rpow_lconvolution_le {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, (f ⋆ₗ[μ] g) x ^ q ∂μ) ^ (1 / q) ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have hq0 : 0 < q := by linarith
  set N := ∫⁻ x, g x ^ r ∂μ
  have hk : AEMeasurable (Function.uncurry fun x y ↦ g (-y + x)) (μ.prod μ) := by
    have : (Function.uncurry fun x y ↦ g (-y + x)) = g ∘ fun z : G × G ↦ z.1 - z.2 := by
      ext z
      simp [Function.uncurry, neg_add_eq_sub]
    rw [this]
    exact hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)
  have hrow : ∀ x, ∫⁻ y, g (-y + x) ^ r ∂μ = N := fun x ↦ by
    simp_rw [neg_add_eq_sub]
    exact lintegral_sub_left_eq_self (fun z ↦ g z ^ r) x
  have hcol : ∀ y, ∫⁻ x, g (-y + x) ^ r ∂μ = N := fun y ↦
    lintegral_add_left_eq_self (fun z ↦ g z ^ r) (-y)
  have hyoung := TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq hk hf hp hpq hpqr
    (Filter.Eventually.of_forall fun x ↦ (hrow x).le)
    (Filter.Eventually.of_forall fun y ↦ (hcol y).le)
  calc (∫⁻ x, (f ⋆ₗ[μ] g) x ^ q ∂μ) ^ (1 / q)
      ≤ (N ^ (q * (1 - p⁻¹)) * N * (∫⁻ y, f y ^ p ∂μ) ^ (q / p)) ^ (1 / q) := by
        gcongr
        simpa only [lconvolution_def, mul_comm (f _)] using hyoung
    _ = (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * N ^ (1 / r) := by
        have ha : 0 ≤ q * (1 - p⁻¹) :=
          mul_nonneg hq0.le (sub_nonneg.2 (inv_le_one_of_one_le₀ hp))
        have hN : N ^ (q * (1 - p⁻¹)) * N = N ^ (q * (1 - p⁻¹) + 1) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ ha zero_le_one, ENNReal.rpow_one]
        rw [hN, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm]
        have hr : r⁻¹ = 1 + q⁻¹ - p⁻¹ := by linarith
        congr 2
        · field_simp
        · rw [one_div r, hr]
          field_simp
          ring

/-- *Young's convolution inequality.* On a commutative group whose measure is invariant under
translation and negation, for $`1 \le p, r \le \infty` and $`1/p + 1/r = 1 + 1/q`, the convolution
of extended nonnegative functions satisfies $`\|f \star_{\mu} g\|_q \le \|f\|_p \|g\|_r`. -/
theorem eLpNorm_lconvolution_le {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    eLpNorm (f ⋆ₗ[μ] g) q μ ≤ eLpNorm f p μ * eLpNorm g r μ := by
  have hp1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp
  have hr1 : r⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hr
  rcases eq_or_ne q ∞ with rfl | hq
  · exact eLpNorm_lconvolution_top_le (by simpa using hpqr) hf hg
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : p⁻¹ + r⁻¹ ≤ 2 := by simpa [one_add_one_eq_two] using add_le_add hp1 hr1
    simp [hpqr] at this
  -- All three exponents are finite: `q < ∞` forces `p⁻¹, r⁻¹ ≥ q⁻¹ > 0`.
  have hq1 : ¬ 1 + q⁻¹ ≤ 1 :=
    not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 hq))
  have hp_top : p ≠ ∞ := by
    rintro rfl
    exact hq1 (by simpa [← hpqr] using hr1)
  have hr_top : r ≠ ∞ := by
    rintro rfl
    exact hq1 (by simpa [← hpqr] using hp1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hr' : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
  have hpqr' : p.toReal⁻¹ + r.toReal⁻¹ = 1 + q.toReal⁻¹ := by
    have := congrArg ENNReal.toReal hpqr
    rwa [ENNReal.toReal_add (by simpa using hp0) (by simpa using hr0),
      ENNReal.toReal_add ENNReal.one_ne_top (by simpa using hq0), ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
  have hpq' : p.toReal ≤ q.toReal := by
    have : q.toReal⁻¹ ≤ p.toReal⁻¹ := by linarith [inv_le_one_of_one_le₀ hr']
    exact (inv_le_inv₀ (ENNReal.toReal_pos hq0 hq) (by linarith)).1 this
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq
      (aemeasurable_lconvolution hf hg).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  exact lintegral_rpow_lconvolution_le hp' hpq' hpqr' hf hg

open scoped Convolution in
/-- *Young's convolution inequality* for the convolution {lean}`f ⋆[L, μ] g` along a continuous
bilinear map {lean}`L`: for $`1 \le p, r \le \infty` and $`1/p + 1/r = 1 + 1/q`,
$`\|f \star_{L, \mu} g\|_q \le \|L\| \, \|f\|_p \|g\|_r`. Where the integral defining the
convolution does not converge, its value is $`0`, so no integrability hypothesis is needed. -/
theorem eLpNorm_convolution_le_of_inv_add_inv_eq {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] (L : E →L[𝕜] E' →L[𝕜] F)
    {f : G → E} {g : G → E'} {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f ⋆[L, μ] g) q μ ≤ ‖L‖ₑ * eLpNorm f p μ * eLpNorm g r μ := by
  have hpt : ∀ x, ‖(f ⋆[L, μ] g) x‖ₑ ≤
      ‖L‖ₑ * ‖((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) x‖ₑ := fun x ↦ by
    rw [eNorm_eq_self, lconvolution_def]
    simpa only [neg_add_eq_sub] using enorm_convolution_le_lintegral L μ x
  calc eLpNorm (f ⋆[L, μ] g) q μ
      ≤ ‖L‖ₑ * eLpNorm ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) q μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q (hf.convolution L hg)
          (Filter.Eventually.of_forall hpt)
    _ ≤ ‖L‖ₑ * (eLpNorm (fun t ↦ ‖f t‖ₑ) p μ * eLpNorm (fun t ↦ ‖g t‖ₑ) r μ) := by
        gcongr
        exact eLpNorm_lconvolution_le hp hr hpqr hf.eNorm hg.eNorm
    _ = ‖L‖ₑ * eLpNorm f p μ * eLpNorm g r μ := by
        rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg, mul_assoc]

section MemLp

open scoped Convolution

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {p q r : ℝ≥0∞}

/-- *Young's convolution inequality*, membership form: for $`1 \le p, r \le \infty` and
$`1/p + 1/r = 1 + 1/q`, the convolution along a continuous bilinear map {lean}`L` of $`f \in L^p`
and $`g \in L^r` lies in $`L^q`. -/
theorem MemLp.memLp_convolution [NormedSpace ℝ F] (hf : MemLp f p μ) (hg : MemLp g r μ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) : MemLp (f ⋆[L, μ] g) q μ := by
  -- `q = 0` would force `p⁻¹ + r⁻¹ = ∞`, that is `p = 0` or `r = 0`.
  have hq : q ≠ 0 := by
    rintro rfl
    simp only [ENNReal.inv_zero, add_top, ENNReal.add_eq_top, ENNReal.inv_eq_top] at hpqr
    rcases hpqr with rfl | rfl <;> simp_all
  exact (memLp_iff_eLpNorm_of_ne_zero hq).2 <|
    (eLpNorm_convolution_le_of_inv_add_inv_eq L hp hr hpqr hf.aestronglyMeasurable
      hg.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top)

/-- For $`f \in L^p` and $`g \in L^r` with $`1 \le p, r \le \infty` and $`1/p + 1/r = 1 + 1/q`, the
integrand $`t \mapsto L(f(t), g(x - t))` of the convolution is integrable at almost every $`x`. -/
theorem MemLp.ae_convolutionExistsAt (hf : MemLp f p μ) (hg : MemLp g r μ) (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
  have hq : q ≠ 0 := by
    rintro rfl
    have : p⁻¹ + r⁻¹ ≤ 1 + 1 := add_le_add (ENNReal.inv_le_one.2 hp) (ENNReal.inv_le_one.2 hr)
    simp [hpqr, one_add_one_eq_two] at this
  have hfin : eLpNorm ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) q μ ≠ ∞ := by
    refine ((eLpNorm_lconvolution_le hp hr hpqr hf.aestronglyMeasurable.eNorm
      hg.aestronglyMeasurable.eNorm).trans_lt ?_).ne
    rw [eLpNorm_eNorm f hf.aestronglyMeasurable, eLpNorm_eNorm g hg.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hq hfin] with x hx
  refine convolutionExistsAt_of_lintegral_lt_top L hf.aestronglyMeasurable
    hg.aestronglyMeasurable ?_
  simpa only [lconvolution_def, neg_add_eq_sub] using hx

end MemLp

end MeasureTheory

namespace ENNReal

/-- *The exponent of Young's inequality from $`L^p` to $`L^q`.* For $`1 \le p \le q \le \infty`, the
exponent $`r = (1 + 1/q - 1/p)^{-1}` satisfies $`1 \le r` and $`1/r + 1/p = 1 + 1/q`, so that
convolution with an $`L^r` kernel maps $`L^p` to $`L^q`; in real terms, $`1 - 1/r = 1/p - 1/q`. -/
theorem inv_one_add_inv_sub_inv_spec {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    1 ≤ (1 + q⁻¹ - p⁻¹)⁻¹ ∧ (1 + q⁻¹ - p⁻¹)⁻¹⁻¹ + p⁻¹ = 1 + q⁻¹ ∧
      1 - 1 / (1 + q⁻¹ - p⁻¹)⁻¹.toReal = 1 / p.toReal - 1 / q.toReal := by
  have hp1 : p⁻¹ ≤ 1 + q⁻¹ := (ENNReal.inv_le_one.2 hp).trans le_self_add
  have hq1 : q⁻¹ ≠ ∞ := inv_ne_top.2 (zero_lt_one.trans_le (hp.trans hpq)).ne'
  refine ⟨ENNReal.one_le_inv.2 (tsub_le_iff_right.2 ?_), ?_, ?_⟩
  · simpa [add_comm] using add_le_add_left (ENNReal.inv_le_inv.2 hpq) 1
  · rw [inv_inv, tsub_add_cancel_of_le hp1]
  · rw [one_div, ← toReal_inv, inv_inv, toReal_sub_of_le hp1 (add_ne_top.2 ⟨one_ne_top, hq1⟩),
      toReal_add one_ne_top hq1, toReal_inv, toReal_inv, toReal_one]
    ring

/-- For $`1 \le p` and $`q < \infty`, the exponent $`r` of
{name}`ENNReal.inv_one_add_inv_sub_inv_spec`, given by $`1/r = 1 + 1/q - 1/p`, is finite. -/
theorem inv_one_add_inv_sub_inv_ne_top {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : q ≠ ∞) :
    (1 + q⁻¹ - p⁻¹)⁻¹ ≠ ∞ := by
  rw [inv_ne_top, ne_eq, tsub_eq_zero_iff_le, not_le]
  exact (ENNReal.inv_le_one.2 hp).trans_lt (lt_add_right one_ne_top (ENNReal.inv_ne_zero.2 hq))

end ENNReal
