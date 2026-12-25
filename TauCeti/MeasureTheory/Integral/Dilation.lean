/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.CompMul
public import TauCeti.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Dilation scaling of the lower Lebesgue integral

Dilating the variable of a function on a finite-dimensional real normed space $`E` by a nonzero
scalar $`r` rescales its integral against an additive Haar measure by $`|(r^n)^{-1}|`, where $`n` is
the dimension of $`E`. Mathlib records this for the Bochner integral as
{name}`MeasureTheory.Measure.integral_comp_smul`; this file is the lower-Lebesgue-integral
counterpart, proved the same way from {name}`MeasureTheory.Measure.map_addHaar_smul`, and, like the
Bochner version, needing no measurability hypothesis. Unlike the Bochner version, it needs
$`r \ne 0`: for $`r = 0` the left-hand side is $`g(0) \cdot \mu(\operatorname{univ})`, which is
$`\infty` in positive dimension unless $`g(0) = 0`.

Dilating each coordinate of $`\mathbb{R}^{\iota}` by its own nonzero factor $`c_i` rescales an
additive Haar measure by $`|\prod_i c_i|^{-1}`
({forward}`MeasureTheory.Measure.map_mul_pi_addHaar_eq_smul`), by Mathlib's
{name}`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar` for the diagonal matrix of the
factors. The Bochner integral is rescaled by the same factor, for all factors
({forward}`TauCeti.integral_comp_mul_pi`), by the linear change of variables
{name}`MeasureTheory.Measure.integral_comp_linearMap` for the diagonal matrix.

For $`\varepsilon > 0` the dilation
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` of a kernel $`k`, where $`d` is
the dimension of $`E`, has the same integral as $`k`. Substituting $`y = \varepsilon \cdot z` turns
the average of a function $`g` against $`k_{\varepsilon}` into the average of
$`z \mapsto g (\varepsilon \cdot z)` against $`k`. When $`g` is bounded and continuous at $`0`,
these averages converge to $`(\int k) \cdot g(0)` as $`\varepsilon \to 0^+` by dominated
convergence, with no sign, normalization or support condition on the real or complex kernel $`k`.
Applied to the translates of an $`L^p` function, this gives the approximate-identity property of
dilated kernels in {module -checked}`TauCeti.MeasureTheory.Function.Lp.Convolution.Basic`. For an
essentially bounded kernel supported in $`\operatorname{ball}(0, R)`, continuity of $`g` can be
replaced by a Lebesgue point condition at $`0` with a prescribed value $`v`: the averages differ
from $`(\int k) \cdot v` by at most $`K \mu(\operatorname{ball}(0, R))` times the mean oscillation
$`\frac{1}{\mu(\operatorname{ball}(0, \varepsilon R))} \int_{\operatorname{ball}(0, \varepsilon R)} \|g - v\|`.
This gives the convergence of approximate identities at Lebesgue points in
{module -checked}`TauCeti.Analysis.Convolution.LebesguePoint`.

On the plane $`\mathbb{R} \times \mathbb{R}`, the Bochner case
{name}`MeasureTheory.Measure.setIntegral_comp_smul` of a set integral is restated with its Jacobian
computed: substituting $`z = c \cdot z'` contributes the factor $`c \cdot c`. On the complex plane,
the Bochner case {name}`MeasureTheory.Measure.integral_comp_smul` is restated likewise: pulling back
by the real dilation $`z \mapsto t \cdot z` divides the integral by $`t^2`.

## Main declarations

* {forward}`MeasureTheory.Measure.lintegral_comp_smul`:
  $`\int^{-} g(r \cdot x) \, d\mu(x) = |(r^n)^{-1}| \cdot \int^{-} g(x) \, d\mu(x)`.
* {forward}`MeasureTheory.Measure.lintegral_comp_inv_smul`: the same law written for $`r^{-1}`, with
  factor $`|r^n|`.
* {forward}`MeasureTheory.Measure.lintegral_comp_homothety`: the same law for the homothety of ratio
  $`r` about any centre.
* {forward}`MeasureTheory.Measure.integral_comp_homothety`: the Bochner counterpart, for every ratio
  $`r`.
* {forward}`MeasureTheory.Measure.integral_pow_finrank_smul_comp_add_smul_sub`: for $`t > 0`, the
  substitution $`w = x + t \cdot (y - x)`, of Jacobian $`t^n`, preserves the Bochner integral.
* {forward}`MeasureTheory.Measure.map_addHaar_const_add_smul`: the image of an additive Haar measure
  under the affine map $`y \mapsto c + r \cdot y`, $`r \ne 0`, is the measure scaled by
  $`|(r^n)^{-1}|`.
* {forward}`MeasureTheory.Measure.setLIntegral_comp_add_smul`: the
  {forward (full := MeasureTheory.Measure.lintegral_comp_smul)}`lintegral_comp_smul` law for the
  affine map $`y \mapsto c + r \cdot y`, on the preimage of any set.
* {forward}`MeasureTheory.Measure.lintegral_comp_mul_add`: the $`\mathbb{R}` specialization for
  $`t \mapsto a \cdot t + b`, $`a \ne 0`, with factor $`|a^{-1}|`.
* {forward}`MeasureTheory.Measure.setLIntegral_comp_sub_smul`: the same law for
  $`y \mapsto x - r \cdot y`, on any set, and
  {forward}`MeasureTheory.Measure.setLIntegral_ball_comp_sub_smul`: over a ball $`B(0, R)` it gives
  $`\mu (B(0, R))` times the average over $`B(x, r R)`, for $`r > 0`.
* {forward}`MeasureTheory.Measure.setIntegral_comp_add_smul`: the Bochner counterpart of
  {forward (full := MeasureTheory.Measure.setLIntegral_comp_add_smul)}`setLIntegral_comp_add_smul`,
  on any set and for every $`r`, and
  {forward}`MeasureTheory.Measure.setIntegral_ball_comp_add_smul`: the substitution
  $`y = c + R \cdot \zeta` from $`B(0, r)` to $`B(c, R r)`, for $`R > 0`, with factor $`(R^n)^{-1}`.
* {forward}`MeasureTheory.Measure.measure_eq_ofReal_mul_measure_preimage_sub_smul`: the
  corresponding scaling of the measure of a set under $`z \mapsto r^{-1} \cdot (x - z)`.
* {forward}`MeasureTheory.Measure.setIntegral_ball_comp_inv_smul_sub`: for $`R > 0`, the Bochner
  integral over $`B(c, R)` of $`y \mapsto g (R^{-1} \cdot (y - c))` is $`R^n` times the integral of
  $`g` over the unit ball.
* {forward}`MeasureTheory.Measure.map_mul_pi_addHaar_eq_smul`: the image of an additive Haar measure
  on $`\mathbb{R}^{\iota}` under $`x \mapsto (c_i x_i)_i` is the measure scaled by
  $`|\prod_i c_i|^{-1}`.
* {forward}`TauCeti.integral_eq_smul_integral_add_mul`:
  $`\int F(y) \, dy = L \cdot \int F(b + L u) \, du` on $`\mathbb{R}` for $`L > 0`.
* {forward}`TauCeti.integral_comp_mul_pi`:
  $`\int F((c_i x_i)_i) \, dx = |\prod_i c_i|^{-1} \cdot \int F(y) \, dy` on $`\mathbb{R}^{\iota}`.
* {forward}`TauCeti.integral_inv_pow_finrank_smul_comp_inv_smul`: for $`\varepsilon > 0` the
  dilation $`k_{\varepsilon}` has the same integral as $`k`.
* {forward}`TauCeti.setIntegral_inv_pow_finrank_smul_comp_inv_smul`: the integral of
  $`k_{\varepsilon}` over a set $`s` is the integral of $`k` over $`\varepsilon^{-1} \cdot s`.
* {forward}`TauCeti.integral_comp_inv_smul_smul`: the average of a function against the dilation
  $`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` of a kernel is the average of
  its rescaling $`g (\varepsilon \cdot \cdot)` against $`k`.
* {forward}`MeasureTheory.Integrable.inv_pow_finrank_smul_comp_inv_smul`: the dilation
  $`k_{\varepsilon}` of an integrable function is integrable for every real $`\varepsilon`.
* {forward}`TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul`: for $`\varepsilon \ne 0` the
  dilation $`k_{\varepsilon}` has the same $`L^1` norm as $`k`, and
  {forward}`TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul_le` bounds its $`L^1` norm by
  that of $`k` for every real $`\varepsilon`.
* {forward}`TauCeti.tendsto_integral_comp_inv_smul_smul`: for an integrable real or complex kernel
  $`k` and a bounded function $`g` continuous at $`0`, the averages of $`g` against
  $`k_{\varepsilon}` converge to $`(\int k) \cdot g(0)` as $`\varepsilon \to 0^+`.
* {forward}`TauCeti.norm_integral_comp_inv_smul_smul_sub_le`: for a kernel $`k` bounded by $`K` and
  supported in $`\operatorname{ball}(0, R)`, the average of $`g` against $`k_{\varepsilon}` differs
  from $`(\int k) \cdot v` by at most
  $`K \mu(\operatorname{ball}(0, R)) \frac{1}{\mu(\operatorname{ball}(0, \varepsilon R))} \int_{\operatorname{ball}(0, \varepsilon R)} \|g - v\|`.
* {forward}`TauCeti.tendsto_integral_comp_inv_smul_smul_of_tendsto_average_norm_sub`: for an
  essentially bounded, compactly supported kernel $`k` and a function $`g` with Lebesgue value $`v`
  at $`0`, the averages of $`g` against $`k_{\varepsilon}` converge to $`(\int k) \cdot v` as
  $`\varepsilon \to 0^+`.
* {forward}`MeasureTheory.Measure.setIntegral_prod_eq_mul_smul_setIntegral_comp_smul`:
  $`\int_{s} f(z) \, dz = (c \cdot c) \cdot \int_{c^{-1} \cdot s} f(c \cdot z) \, dz` on the plane
  $`\mathbb{R} \times \mathbb{R}`.
* {forward}`MeasureTheory.Measure.integral_comp_real_smul_complex`:
  $`\int g(t \cdot z) \, dz = (t^2)^{-1} \cdot \int g(z) \, dz` on $`\mathbb{C}`, for every real
  $`t`.
-/

public section

namespace MeasureTheory.Measure

open Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- *Dilation scaling of the lower Lebesgue integral.* This is the counterpart, for $`\int^{-}`, of
{name}`MeasureTheory.Measure.integral_comp_smul`; as there, {lean}`g` need not be measurable. -/
theorem lintegral_comp_smul (g : E → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, g (r • x) ∂μ = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ x, g x ∂μ := by
  rw [← (measurableEmbedding_const_smul₀ hr).lintegral_map, map_addHaar_smul μ hr,
    lintegral_smul_measure, smul_eq_mul]

/-- Dilating the variable by $`r^{-1}`, for $`r \ne 0`, multiplies a lower Lebesgue integral by
$`|r^n|`, where $`n` is the dimension of the ambient space. -/
theorem lintegral_comp_inv_smul (g : E → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, g (r⁻¹ • x) ∂μ = ENNReal.ofReal |r ^ finrank ℝ E| * ∫⁻ x, g x ∂μ := by
  rw [lintegral_comp_smul μ g (inv_ne_zero hr), inv_pow, inv_inv]

/-- *Homothety scaling of the lower Lebesgue integral.* Precomposing with the homothety of ratio
$`r \ne 0` about any centre {lean}`x` rescales a lower Lebesgue integral against an additive Haar
measure by $`|(r^n)^{-1}|`, where $`n` is the dimension of the ambient space. -/
theorem lintegral_comp_homothety (g : E → ℝ≥0∞) (x : E) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ y, g (AffineMap.homothety x r y) ∂μ =
      ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ y, g y ∂μ := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  rw [lintegral_sub_right_eq_self (fun z => g (r • z + x)) x,
    lintegral_comp_smul μ (fun z => g (z + x)) hr, lintegral_add_right_eq_self]

/-- *Homothety scaling of the Bochner integral.* Precomposing with the homothety of ratio {lean}`r`
about any centre {lean}`x` rescales a Bochner integral against an additive Haar measure by
$`|(r^n)^{-1}|`, where $`n` is the dimension of the ambient space. As for
{name}`MeasureTheory.Measure.integral_comp_smul`, {lean}`g` need not be integrable and {lean}`r` may
be $`0`. -/
theorem integral_comp_homothety {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : E) (r : ℝ) :
    ∫ y, g (AffineMap.homothety x r y) ∂μ = |(r ^ finrank ℝ E)⁻¹| • ∫ y, g y ∂μ := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  rw [integral_sub_right_eq_self (fun z => g (r • z + x)) x,
    integral_comp_smul μ (fun z => g (z + x)) r, integral_add_right_eq_self]

/-- *Change of variables along segments from a centre.* For $`t > 0`, the substitution
$`w = x + t \cdot (y - x)`, of Jacobian $`t^n` where $`n` is the dimension of the ambient space,
preserves the Bochner integral against an additive Haar measure:
$`\int t^n \cdot g(x + t \cdot (y - x)) \, d\mu(y) = \int g(w) \, d\mu(w)`. -/
theorem integral_pow_finrank_smul_comp_add_smul_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E → F) (x : E) {t : ℝ} (ht : 0 < t) :
    ∫ y, t ^ finrank ℝ E • g (x + t • (y - x)) ∂μ = ∫ w, g w ∂μ := by
  have h y : x + t • (y - x) = AffineMap.homothety x t y := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  simp_rw [h]
  rw [integral_smul, integral_comp_homothety, smul_smul, abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), one_smul]

/-- *The image of an additive Haar measure under an affine dilation.* For $`r \ne 0`, pushing an
additive Haar measure forward along $`y \mapsto c + r \cdot y` multiplies it by $`|(r^n)^{-1}|`,
where $`n` is the dimension of the ambient space. -/
theorem map_addHaar_const_add_smul (c : E) {r : ℝ} (hr : r ≠ 0) :
    μ.map (fun y ↦ c + r • y) = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| • μ := by
  calc μ.map (fun y ↦ c + r • y) = (μ.map (r • ·)).map (c + ·) :=
        (Measure.map_map (measurable_const_add c) (measurable_const_smul r)).symm
    _ = _ := by
        rw [map_addHaar_smul μ hr, Measure.map_smul _ (measurable_const_add c).aemeasurable,
          map_add_left_eq_self]

/-- *Affine scaling of a set lower Lebesgue integral.* Precomposing with $`y \mapsto c + r \cdot y`,
$`r \ne 0`, and integrating over the preimage of a set {lean}`s` gives $`|(r^n)^{-1}|` times the
integral over {lean}`s`, where $`n` is the dimension of the ambient space. Neither {lean}`g` nor
{lean}`s` need be measurable. -/
theorem setLIntegral_comp_add_smul (g : E → ℝ≥0∞) (c : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    ∫⁻ y in (fun y ↦ c + r • y) ⁻¹' s, g (c + r • y) ∂μ =
      ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ z in s, g z ∂μ := by
  have he : MeasurableEmbedding fun y : E ↦ c + r • y :=
    (measurableEmbedding_addLeft c).comp (measurableEmbedding_const_smul₀ hr)
  rw [← he.lintegral_map, ← he.restrict_map, map_addHaar_const_add_smul μ c hr,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- *Affine scaling of the lower Lebesgue integral on $`\mathbb{R}`.* Precomposing with
$`t \mapsto a \cdot t + b`, $`a \ne 0`, rescales a lower Lebesgue integral against an additive Haar
measure on $`\mathbb{R}` by $`|a^{-1}|`. No measurability hypothesis on {lean}`g` is needed. -/
theorem lintegral_comp_mul_add (μ : Measure ℝ) [μ.IsAddHaarMeasure] (g : ℝ → ℝ≥0∞)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫⁻ t, g (a * t + b) ∂μ = ENNReal.ofReal |a⁻¹| * ∫⁻ r, g r ∂μ := by
  have h := setLIntegral_comp_add_smul μ g b ha Set.univ
  simpa only [Set.preimage_univ, Measure.restrict_univ, finrank_self, pow_one, smul_eq_mul,
    add_comm b] using h

/-- *Affine scaling of a set lower Lebesgue integral, subtraction form.* Precomposing with
$`y \mapsto x - r \cdot y`, $`r \ne 0`, and integrating over a set {lean}`s` gives $`|(r^n)^{-1}|`
times the integral over {lean}`{z | r⁻¹ • (x - z) ∈ s}`, where $`n` is the dimension of the ambient
space. Neither {lean}`g` nor {lean}`s` need be measurable. -/
theorem setLIntegral_comp_sub_smul (g : E → ℝ≥0∞) (x : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    ∫⁻ y in s, g (x - r • y) ∂μ = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| *
      ∫⁻ z in (fun z ↦ r⁻¹ • (x - z)) ⁻¹' s, g z ∂μ := by
  have hpre : (fun y ↦ x + (-r) • y) ⁻¹' ((fun z ↦ r⁻¹ • (x - z)) ⁻¹' s) = s := by
    ext y
    simp only [Set.mem_preimage, sub_add_cancel_left, neg_smul, neg_neg, inv_smul_smul₀ hr]
  have h := setLIntegral_comp_add_smul μ g x (neg_ne_zero.2 hr) ((fun z ↦ r⁻¹ • (x - z)) ⁻¹' s)
  rw [hpre] at h
  simpa only [neg_smul, ← sub_eq_add_neg, abs_inv, abs_pow, abs_neg] using h

/-- *Affine scaling of a measure, subtraction form.* For $`r \ne 0`, the measure of a set {lean}`s`
is $`|(r^n)^{-1}|` times the measure of {lean}`{z | r⁻¹ • (x - z) ∈ s}`, where $`n` is the dimension
of the ambient space. The set {lean}`s` need not be measurable. -/
theorem measure_eq_ofReal_mul_measure_preimage_sub_smul (x : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    μ s = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * μ ((fun z ↦ r⁻¹ • (x - z)) ⁻¹' s) := by
  simpa only [setLIntegral_one] using setLIntegral_comp_sub_smul μ (fun _ ↦ 1) x hr s

open Metric in
/-- Over a ball $`B(0, R)`, the integral of $`y \mapsto g (x - r \cdot y)` is $`\mu (B(0, R))` times
the average of {lean}`g` over the ball $`B(x, r R)`, for every $`r > 0`. -/
theorem setLIntegral_ball_comp_sub_smul (g : E → ℝ≥0∞) (x : E) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball 0 R, g (x - r • y) ∂μ = μ (ball 0 R) * ⨍⁻ z in ball x (r * R), g z ∂μ := by
  have hpre : (fun z ↦ r⁻¹ • (x - z)) ⁻¹' ball (0 : E) R = ball x (r * R) := by
    ext z
    simp only [Set.mem_preimage, mem_ball, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, ← dist_eq_norm, dist_comm x, inv_mul_lt_iff₀ hr]
  rw [setLIntegral_comp_sub_smul μ g x hr.ne',
    measure_eq_ofReal_mul_measure_preimage_sub_smul μ x hr.ne', hpre, mul_assoc,
    measure_mul_setLAverage _ measure_ball_lt_top.ne]

/-- *Affine scaling of a set Bochner integral.* Precomposing with $`y \mapsto c + r \cdot y` and
integrating over the preimage of a set {lean}`s` gives $`|(r^n)^{-1}|` times the integral over
{lean}`s`, where $`n` is the dimension of the ambient space. Neither {lean}`f` nor {lean}`s` need be
measurable, {lean}`f` need not be integrable, and, unlike {name}`setLIntegral_comp_add_smul`,
{lean}`r` may be $`0`. This is the scalar case of {name}`LinearMap.integral_preimage_affine`. -/
theorem setIntegral_comp_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : E) (r : ℝ) (s : Set E) :
    ∫ y in (fun y ↦ c + r • y) ⁻¹' s, f (c + r • y) ∂μ =
      |(r ^ finrank ℝ E)⁻¹| • ∫ z in s, f z ∂μ := by
  have h := (r • LinearMap.id : E →ₗ[ℝ] E).integral_preimage_affine c f s μ
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.det_smul, LinearMap.det_id,
    mul_one] at h
  rw [h, abs_inv]

open Metric in
/-- *Affine change of variables on balls.* For $`R > 0`, substituting $`y = c + R \cdot \zeta` turns
the integral over the ball $`B(0, r)` of $`\zeta \mapsto f (c + R \cdot \zeta)` into $`(R^n)^{-1}`
times the integral of {lean}`f` over $`B(c, R r)`, where $`n` is the dimension of the ambient space.
The function {lean}`f` need not be integrable. This is the ball case of
{name}`MeasureTheory.Measure.setIntegral_comp_add_smul`. -/
theorem setIntegral_ball_comp_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : E) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    ∫ ζ in ball 0 r, f (c + R • ζ) ∂μ = (R ^ finrank ℝ E)⁻¹ • ∫ y in ball c (R * r), f y ∂μ := by
  have hpre : (fun ζ ↦ c + R • ζ) ⁻¹' ball c (R * r) = ball 0 r := by
    ext ζ
    simp only [Set.mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_of_nonneg hR.le, mul_lt_mul_iff_right₀ hR]
  rw [← hpre, setIntegral_comp_add_smul μ f c R, abs_of_pos (by positivity)]

open Metric in
/-- *Affine scaling of a Bochner integral over a ball.* For $`R > 0`, the substitution
$`z = R^{-1} \cdot (y - c)` maps the ball $`B(c, R)` onto the unit ball, with Jacobian $`R^{-n}`
where $`n` is the dimension of the ambient space:
$`\int_{B(c, R)} g (R^{-1} \cdot (y - c)) dy = R^n \cdot \int_{B(0, 1)} g(z) dz`. As for
{name}`MeasureTheory.Measure.integral_comp_smul`, {lean}`g` need not be integrable. -/
theorem setIntegral_ball_comp_inv_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (c : E) {R : ℝ} (hR : 0 < R) :
    ∫ y in ball c R, g (R⁻¹ • (y - c)) ∂μ = R ^ finrank ℝ E • ∫ z in ball 0 1, g z ∂μ := by
  have hmem (y : E) : R⁻¹ • (y - c) ∈ ball (0 : E) 1 ↔ y ∈ ball c R := by
    rw [mem_ball_zero_iff, mem_ball_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_lt_iff₀ hR, mul_one]
  have hind : (ball c R).indicator (fun y ↦ g (R⁻¹ • (y - c))) =
      fun y ↦ (ball (0 : E) 1).indicator g (R⁻¹ • (y - c)) := by
    ext y
    by_cases hy : y ∈ ball c R
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmem y).2 hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hmem y).1 hy)]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, hind,
    integral_sub_right_eq_self (fun z ↦ (ball (0 : E) 1).indicator g (R⁻¹ • z)) c,
    integral_comp_inv_smul_of_nonneg μ _ hR.le]

/-- Multiplying the $`i`-th coordinate of $`\mathbb{R}^{\iota}` by $`c_i` is the linear map of the
diagonal matrix of the $`c_i`. -/
private theorem mul_pi_eq_toLin'_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    (fun (x : ι → ℝ) i ↦ c i * x i) = Matrix.toLin' (Matrix.diagonal c) := by
  funext x i
  simp [Matrix.mulVec_diagonal]

/-- The determinant of multiplying the $`i`-th coordinate of $`\mathbb{R}^{\iota}` by $`c_i` is
$`\prod_i c_i`. -/
private theorem det_toLin'_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    LinearMap.det (Matrix.toLin' (Matrix.diagonal c)) = ∏ i, c i := by
  rw [Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_diagonal]

/-- *Rescaling the coordinates of $`\mathbb{R}^{\iota}`.* The image of an additive Haar measure
under the map multiplying the $`i`-th coordinate by $`c_i \ne 0` is the measure scaled by
$`|\prod_i c_i|^{-1}`. -/
theorem map_mul_pi_addHaar_eq_smul {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    [μ.IsAddHaarMeasure] {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    μ.map (fun x i ↦ c i * x i) = ENNReal.ofReal |∏ i, c i|⁻¹ • μ := by
  classical
  rw [mul_pi_eq_toLin'_diagonal, Measure.map_linearMap_addHaar_eq_smul_addHaar μ
    (det_toLin'_diagonal c ▸ Finset.prod_ne_zero_iff.2 fun i _ ↦ hc i), det_toLin'_diagonal,
    abs_inv]

open scoped Pointwise in
/-- *Dilation of a set integral over the plane.* For $`c \ne 0`, substituting $`z = c \cdot z'` in
an integral over a set $`s \subseteq \mathbb{R} \times \mathbb{R}` against a product of additive
Haar measures contributes the Jacobian $`c \cdot c`. This is
{name}`MeasureTheory.Measure.setIntegral_comp_smul` on $`\mathbb{R} \times \mathbb{R}`, where
$`|(c^2)^{-1}|` cancels against $`c \cdot c`. -/
theorem setIntegral_prod_eq_mul_smul_setIntegral_comp_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ ν : Measure ℝ) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (f : ℝ × ℝ → F) {c : ℝ} (hc : c ≠ 0) (s : Set (ℝ × ℝ)) :
    ∫ z in s, f z ∂μ.prod ν = (c * c) • ∫ z in c⁻¹ • s, f (c • z) ∂μ.prod ν := by
  rw [setIntegral_comp_smul (μ.prod ν) f _ hc, smul_inv_smul₀ hc, smul_smul]
  -- `finrank ℝ (ℝ × ℝ) = 2`, so the factor is `(c * c) * |(c ^ 2)⁻¹| = 1`.
  simp [finrank_prod, hc, ← sq]

/-- *The change of area of a real dilation of the complex plane.* For an additive Haar measure on
$`\mathbb{C}`, pulling a function back by $`z \mapsto t \cdot z` divides its integral by $`t^2`.
This is {name}`MeasureTheory.Measure.integral_comp_smul` with {lean}`finrank ℝ ℂ = 2`; it holds for
every {lean}`t`: at $`t = 0` both sides vanish, with the convention $`0^{-1} = 0`. -/
theorem integral_comp_real_smul_complex (μ : Measure ℂ) [μ.IsAddHaarMeasure] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F) (t : ℝ) :
    ∫ z, g (t • z) ∂μ = (t ^ 2)⁻¹ • ∫ z, g z ∂μ := by
  rw [integral_comp_smul, Complex.finrank_real_complex,
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg t))]

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory

/-- Dilation of the argument of a real function by a positive factor $`L^{-1}`
rescales its squared derivative integral by the same factor. -/
theorem integral_deriv_sq_comp_div (φ : ℝ → ℝ) {L : ℝ} (hLp : 0 < L) :
    (∫ x, deriv (fun y ↦ φ (y / L)) x ^ 2) = (∫ x, deriv φ x ^ 2) / L := by
  have hp (x : ℝ) :
      deriv (fun y ↦ φ (y / L)) x ^ 2 = L⁻¹ ^ 2 * deriv φ (x / L) ^ 2 := by
    simp only [div_eq_inv_mul, deriv_comp_mul_left, smul_eq_mul, mul_pow]
  simp_rw [hp]
  rw [integral_const_mul, Measure.integral_comp_div (fun y ↦ deriv φ y ^ 2) L,
    abs_of_pos hLp, smul_eq_mul]
  field_simp

/-- Affine change of variables $`y = b + L u`, $`L > 0`, in a Bochner integral on the line. -/
theorem integral_eq_smul_integral_add_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℝ → X) {L : ℝ} (hL : 0 < L) (b : ℝ) :
    ∫ y, F y = L • ∫ u, F (b + L * u) := by
  rw [Measure.integral_comp_mul_left (fun v ↦ F (b + v)) L, integral_add_left_eq_self,
    abs_of_pos (inv_pos.2 hL), smul_smul, mul_inv_cancel₀ hL.ne', one_smul]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Dilation of the measure by a nonzero scalar rescales the squared derivative energy by the
inverse square of that scalar. -/
theorem integral_sq_norm_fderiv_comp_smul {μ : Measure E} {f : E → ℝ} {a : ℝ} (ha : a ≠ 0) :
    ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ.map (fun x ↦ a • x) =
      (a ^ 2)⁻¹ * ∫ x, ‖fderiv ℝ (fun y ↦ f (a • y)) x‖ ^ 2 ∂μ := by
  rw [(measurableEmbedding_const_smul₀ (α := E) ha).integral_map, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [norm_fderiv_comp_smul a, mul_pow, sq_abs]
  field_simp

/-- Multiplying the $`i`-th coordinate by $`c_i` scales the integral against an additive Haar
measure on $`\mathbb{R}^{\iota}` by $`|\prod_i c_i|^{-1}`. If some $`c_i` is $`0`, both sides are
$`0`. -/
theorem integral_comp_mul_pi {ι G : Type*} [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] (c : ι → ℝ) (F : (ι → ℝ) → G) :
    ∫ x, F (fun i ↦ c i * x i) ∂μ = |∏ i, c i|⁻¹ • ∫ y, F y ∂μ := by
  classical
  -- The coordinatewise dilation is the linear map of the diagonal matrix of the `cᵢ`.
  have h := Measure.integral_comp_linearMap μ F (Matrix.toLin' (Matrix.diagonal c))
  rwa [← Measure.mul_pi_eq_toLin'_diagonal, Measure.det_toLin'_diagonal] at h


section Dilation

open Filter Module
open scoped ENNReal Topology

variable [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [IsScalarTower ℝ 𝕜 V]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- *Dilations preserve integrals.* For $`\varepsilon > 0`, the dilation
$`y \mapsto \varepsilon^{-d} \cdot g (\varepsilon^{-1} \cdot y)` of a function {lean}`g` has the
same integral as {lean}`g`. -/
theorem integral_inv_pow_finrank_smul_comp_inv_smul {ε : ℝ} (hε : 0 < ε) (g : E → V) :
    ∫ y, (ε ^ finrank ℝ E)⁻¹ • g (ε⁻¹ • y) ∂μ = ∫ y, g y ∂μ := by
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg μ g hε.le,
    inv_smul_smul₀ (pow_ne_zero _ hε.ne')]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
open scoped Pointwise in
/-- *Dilations of set integrals.* For $`\varepsilon > 0`, the integral over a set {lean}`s` of the
dilation $`y \mapsto \varepsilon^{-d} \cdot g (\varepsilon^{-1} \cdot y)` of a function {lean}`g` is
the integral of {lean}`g` over $`\varepsilon^{-1} \cdot s`. -/
theorem setIntegral_inv_pow_finrank_smul_comp_inv_smul {ε : ℝ} (hε : 0 < ε) (g : E → V)
    (s : Set E) :
    ∫ y in s, (ε ^ finrank ℝ E)⁻¹ • g (ε⁻¹ • y) ∂μ = ∫ y in ε⁻¹ • s, g y ∂μ := by
  rw [integral_smul, Measure.setIntegral_comp_smul_of_pos μ g s (inv_pos.2 hε), inv_pow, inv_inv,
    inv_smul_smul₀ (pow_ne_zero _ hε.ne')]

/-- *Rescaling an average against a dilated kernel.* For $`\varepsilon > 0`, the average of
{lean}`g` against the dilation $`\varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` of a kernel {lean}`k`
is the average of $`z \mapsto g (\varepsilon \cdot z)` against {lean}`k`. -/
theorem integral_comp_inv_smul_smul {ε : ℝ} (hε : 0 < ε) (k : E → 𝕜) (g : E → V) :
    ∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ = ∫ z, k z • g (ε • z) ∂μ := by
  set G : E → V := fun z ↦ k z • g (ε • z)
  have h (y : E) :
      ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y = (ε ^ finrank ℝ E)⁻¹ • G (ε⁻¹ • y) := by
    simp only [G, smul_assoc, smul_inv_smul₀ hε.ne']
  simp_rw [h]
  exact integral_inv_pow_finrank_smul_comp_inv_smul hε G

omit [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- On a zero-dimensional space every dilation
$`y \mapsto \varepsilon^{-d} \cdot k (\varepsilon^{-1} \cdot y)` of {lean}`k` is {lean}`k` itself.
-/
private theorem inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero
    (hd : finrank ℝ E = 0) (k : E → V) (ε : ℝ) (y : E) :
    (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y) = k y := by
  have : Subsingleton E := Module.finrank_zero_iff.1 hd
  simp only [hd, pow_zero, inv_one, one_smul, Subsingleton.elim (ε⁻¹ • y) y]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- *Dilations of an integrable function are integrable*, at every real scale {lean}`ε`. For
$`\varepsilon \ne 0` this is Mathlib's {name}`MeasureTheory.Integrable.comp_smul`. For
$`\varepsilon = 0` the dilation $`y \mapsto \varepsilon^{-d} \cdot k (\varepsilon^{-1} \cdot y)` is,
by the conventions $`0^{-1} = 0` and $`0^d = 0`, the zero function in positive dimension and
{lean}`k` itself on a zero-dimensional space. So the $`L^1` classes of the dilations of {lean}`k`
form a family indexed by all of $`\mathbb{R}`. -/
theorem _root_.MeasureTheory.Integrable.inv_pow_finrank_smul_comp_inv_smul {k : E → V}
    (hk : Integrable k μ) (ε : ℝ) :
    Integrable (fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) μ := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · exact hk.congr (ae_of_all _ fun y ↦
      (inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero hd k ε y).symm)
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [zero_pow hd]
  · exact (hk.comp_smul (inv_ne_zero hε)).smul _

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- For $`\varepsilon \ne 0`, the dilation
$`y \mapsto \varepsilon^{-d} \cdot k (\varepsilon^{-1} \cdot y)` of a function {lean}`k` has the
same $`L^1` norm $`\int \|k\|` as {lean}`k`. -/
theorem integral_norm_inv_pow_finrank_smul_comp_inv_smul (k : E → V) {ε : ℝ} (hε : ε ≠ 0) :
    ∫ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ ∂μ = ∫ y, ‖k y‖ ∂μ := by
  simp_rw [norm_smul, norm_inv, Real.norm_eq_abs]
  rw [integral_const_mul, Measure.integral_comp_inv_smul μ (fun y ↦ ‖k y‖) ε, smul_eq_mul,
    inv_mul_cancel_left₀ (abs_ne_zero.2 (pow_ne_zero _ hε))]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- At every real scale {lean}`ε`, the dilation
$`y \mapsto \varepsilon^{-d} \cdot k (\varepsilon^{-1} \cdot y)` of a function {lean}`k` has $`L^1`
norm at most $`\int \|k\|`: with equality for $`\varepsilon \ne 0`, while for $`\varepsilon = 0` the
dilation is $`0` in positive dimension and {lean}`k` itself on a zero-dimensional space. -/
theorem integral_norm_inv_pow_finrank_smul_comp_inv_smul_le (k : E → V) (ε : ℝ) :
    ∫ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ ∂μ ≤ ∫ y, ‖k y‖ ∂μ := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · simp only [inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero hd, le_refl]
  rcases eq_or_ne ε 0 with rfl | hε
  · simpa [zero_pow hd] using integral_nonneg fun y ↦ norm_nonneg (k y)
  · exact (integral_norm_inv_pow_finrank_smul_comp_inv_smul k hε).le

/-- *Dilations of an integrable kernel concentrate at the origin.* Let {lean}`k` be an integrable
real or complex kernel and let {lean}`g` be an almost everywhere strongly measurable, essentially
bounded function with values in a Banach space, continuous at $`0`. Then the averages of {lean}`g`
against the dilations $`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` converge
to $`(\int k) \cdot g(0)` as $`\varepsilon \to 0^+`. -/
theorem tendsto_integral_comp_inv_smul_smul [CompleteSpace V] {k : E → 𝕜} (hk : Integrable k μ)
    {g : E → V} (hg : AEStronglyMeasurable g μ) {C : ℝ} (hgC : ∀ᵐ y ∂μ, ‖g y‖ ≤ C)
    (hg₀ : ContinuousAt g 0) :
    Tendsto (fun ε : ℝ ↦ ∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • g 0)) := by
  rw [← integral_smul_const]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
    (integral_comp_inv_smul_smul hε k g).symm) ?_
  -- Dominated convergence: `z ↦ g (ε • z)` is bounded by `C` and tends to `g 0` as `ε → 0`.
  have hqmp {ε : ℝ} (hε : 0 < ε) := Measure.quasiMeasurePreserving_smul μ hε.ne'
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖k z‖ * C)
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      hk.aestronglyMeasurable.smul (hg.comp_quasiMeasurePreserving (hqmp hε)))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ by
      filter_upwards [(hqmp hε).ae hgC] with z hz
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    (hk.norm.mul_const _) (ae_of_all _ fun z ↦ ?_)
  have hz : Tendsto (fun ε : ℝ ↦ ε • z) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ ε • z) (𝓝 0) (𝓝 ((0 : ℝ) • z)) := tendsto_id.smul_const z
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact (hg₀.tendsto.comp hz).const_smul (k z)

omit [IsScalarTower ℝ 𝕜 V] in
/-- *Approximate identities at a Lebesgue value, quantitatively.* Let {lean}`k` be a real or complex
kernel vanishing outside $`\operatorname{ball}(0, R)` with $`\|k\| \le K` almost everywhere, and let
$`\varepsilon > 0`. If {lean}`g` is integrable on $`\operatorname{ball}(0, \varepsilon \cdot R)`,
then for every vector {lean}`v` the average of {lean}`g` against the dilation
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` differs from
$`(\int k) \cdot v` by at most
$`K \mu(\operatorname{ball}(0, R)) \frac{1}{\mu(\operatorname{ball}(0, \varepsilon R))} \int_{\operatorname{ball}(0, \varepsilon R)} \|g - v\|`.
The argument adapts the proof of Mathlib's
{name}`MeasureTheory.tendsto_integral_smul_of_tendsto_average_norm_sub` to non-normalized real or
complex dilated kernels. -/
theorem norm_integral_comp_inv_smul_smul_sub_le [CompleteSpace V] (k : E → 𝕜)
    (hk : AEStronglyMeasurable k μ) {R K : ℝ} (hkR : Function.support k ⊆ Metric.ball 0 R)
    (hkK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {g : E → V} {ε : ℝ} (hε : 0 < ε)
    (hg : IntegrableOn g (Metric.ball 0 (ε * R)) μ) (v : V) :
    ‖∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ - (∫ y, k y ∂μ) • v‖ ≤
      K * μ.real (Metric.ball 0 R) * ⨍ y in Metric.ball 0 (ε * R), ‖g y - v‖ ∂μ := by
  rcases le_or_gt R 0 with hR | hR
  · -- A kernel supported in an empty ball vanishes, and so do both sides.
    have hk0 : k = 0 := Function.support_eq_empty_iff.1
      (Set.subset_empty_iff.1 (hkR.trans (Metric.ball_eq_empty.2 hR).subset))
    simp [hk0, Metric.ball_eq_empty.2 hR]
  set kε : E → 𝕜 := fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y) with hkε_def
  set B := Metric.ball (0 : E) (ε * R)
  have hB : μ B ≠ ∞ := measure_ball_lt_top.ne
  -- `k_ε` vanishes outside `B` and is bounded by `ε⁻ᵈ K` almost everywhere.
  have hsupp : Function.support kε ⊆ B := fun y hy ↦ by
    have hy' := hkR (right_ne_zero_of_smul hy)
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      inv_mul_lt_iff₀ hε] at hy'
    exact mem_ball_zero_iff.2 hy'
  have hqmp := Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')
  have hbound : ∀ᵐ y ∂μ, ‖kε y‖ ≤ (ε ^ finrank ℝ E)⁻¹ * K := by
    filter_upwards [hqmp.ae hkK] with y hy
    rw [hkε_def, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hkε : AEStronglyMeasurable kε μ := (hk.comp_quasiMeasurePreserving hqmp).const_smul _
  have hkε_int : Integrable kε μ := (integrableOn_iff_integrable_of_support_subset hsupp).1
    (Measure.integrableOn_of_bounded hB hkε (ae_restrict_of_ae hbound))
  have hint : Integrable (fun y ↦ kε y • g y) μ :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left kε g).trans hsupp)).1
      (hg.smul_of_top_right (memLp_top_of_bound hkε.restrict _ (ae_restrict_of_ae hbound)))
  have hgv : IntegrableOn (fun y ↦ ‖g y - v‖) B μ := (hg.sub (integrableOn_const hB)).norm
  -- Since `∫ k_ε = ∫ k`, subtracting `(∫ k) • v` replaces `g` by `g - v`, which is integrated
  -- only over `B`.
  have hrw : ∫ y, kε y • g y ∂μ - (∫ y, k y ∂μ) • v = ∫ y in B, kε y • (g y - v) ∂μ := by
    rw [← integral_inv_pow_finrank_smul_comp_inv_smul hε k, ← integral_smul_const,
      ← integral_sub hint (hkε_int.smul_const v),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [Function.notMem_support.1 fun h ↦ hy (hsupp h), zero_smul]]
    simp_rw [smul_sub]
  have hball : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  calc ‖∫ y, kε y • g y ∂μ - (∫ y, k y ∂μ) • v‖
      ≤ ∫ y in B, (ε ^ finrank ℝ E)⁻¹ * K * ‖g y - v‖ ∂μ := by
        rw [hrw]
        refine norm_integral_le_of_norm_le (hgv.const_mul _) (ae_restrict_of_ae ?_)
        filter_upwards [hbound] with y hy
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ = K * μ.real (Metric.ball 0 R) * ⨍ y in B, ‖g y - v‖ ∂μ := by
        rw [integral_const_mul, setAverage_eq, smul_eq_mul,
          Measure.addHaar_real_ball_of_pos μ 0 (mul_pos hε hR),
          Measure.addHaar_real_ball_of_pos μ 0 hR, mul_pow]
        field_simp

omit [IsScalarTower ℝ 𝕜 V] in
/-- *Approximate identities at a Lebesgue value.* Let {lean}`k` be an essentially bounded, compactly
supported real or complex kernel. If the mean oscillation
$`\frac{1}{\mu(\operatorname{ball}(0, r))} \int_{\operatorname{ball}(0, r)} \|g - v\|` of a function
{lean}`g`, integrable near $`0`, around a vector {lean}`v` tends to zero as $`r \to 0^+`, then the
averages of {lean}`g` against the dilations
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` converge to $`(\int k) \cdot v`
as $`\varepsilon \to 0^+`. No continuity of {lean}`g` is required, and {lean}`v` need not equal
{lean}`g 0`: it is the Lebesgue value of {lean}`g` at $`0`. -/
theorem tendsto_integral_comp_inv_smul_smul_of_tendsto_average_norm_sub [CompleteSpace V]
    (k : E → 𝕜) (hk : AEStronglyMeasurable k μ) (hk_supp : HasCompactSupport k) {K : ℝ}
    (hkK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {g : E → V} (hg : IntegrableAtFilter g (𝓝 0) μ) {v : V}
    (hv : Tendsto (fun r ↦ ⨍ y in Metric.ball 0 r, ‖g y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • v)) := by
  obtain ⟨R₀, hR₀⟩ := hk_supp.isCompact.isBounded.subset_ball (0 : E)
  have hR : (0 : ℝ) < max R₀ 1 := one_pos.trans_le (le_max_right _ _)
  have hkR : Function.support k ⊆ Metric.ball 0 (max R₀ 1) :=
    (subset_tsupport k).trans (hR₀.trans (Metric.ball_subset_ball (le_max_left _ _)))
  -- The radii `ε * R` of the balls carrying the dilated kernels shrink to `0` from the right.
  have hεR : Tendsto (fun ε : ℝ ↦ ε * max R₀ 1) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero hR).ge).congr fun _ ↦ mul_comm _ _
  have hint : ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn g (Metric.ball 0 r) μ :=
    (((tendsto_closedBall_smallSets (0 : E)).eventually hg.eventually).filter_mono
      nhdsWithin_le_nhds).mono fun _ hr ↦ hr.mono_set Metric.ball_subset_closedBall
  have hlim := (hv.comp hεR).const_mul (K * μ.real (Metric.ball (0 : E) (max R₀ 1)))
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hεR.eventually hint, self_mem_nhdsWithin] with ε hgε (hε : 0 < ε)
  exact norm_integral_comp_inv_smul_smul_sub_le k hk hkR hkK hε hgε v

end Dilation

end TauCeti
