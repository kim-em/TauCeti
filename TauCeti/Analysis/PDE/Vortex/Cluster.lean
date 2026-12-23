/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Existence
public import TauCeti.Analysis.PDE.Vortex.Flux.Basic
public import TauCeti.Analysis.PDE.Vortex.ModulusBound
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.Analysis.PDE.Vortex.Product
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.NormSq
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.Compactness.SigmaCompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Plane vortices with split divisors

In the coordinates of {name}`TauCeti.Vortex.equation`, a field $`x = (b_1, b_2, p, q)` has
connection $`a = i (b_1 \, ds + b_2 \, dt)` and section $`\alpha = 2 (p + i q)`
({name}`TauCeti.Vortex.sectionValue`). This file compares a plane vortex whose zero divisor splits
as $`D_1 + D_2` with the vortices of the two clusters $`D_1` and $`D_2`.

For vortices $`x`, $`y_1`, $`y_2` with divisors $`D_1 + D_2`, $`D_1`, $`D_2`, the factorization
theorem {name}`TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add` in
{module}`TauCeti.Analysis.PDE.Vortex.Product` gives $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` with
$`h` nowhere vanishing and of class $`C^k` when the connections are $`C^k`, $`1 \le k`, and the
sections are differentiable. For the $`C^2` fields in the comparison below, taking $`k = 2` gives a
$`C^2` factor.

*The pointwise comparison.* Write $`s = |\alpha|^2`. Off the zeros, the scalar equations
$`\Delta \log s = (s - 1) / 4` of the three vortices give, for $`w = \log |h|^2`,

$`4 \Delta w = s_x - s_1 - s_2 + 1 = |h|^2 s_1 s_2 - s_1 - s_2 + 1`,

and by continuity this holds everywhere
({forward}`TauCeti.Vortex.laplacian_log_norm_sq_eq_of_sectionValue_eq_mul`). Where $`w > 0`, that is
$`|h| > 1`, the right side is at least $`s_1 s_2 - s_1 - s_2 + 1 = (1 - s_1) (1 - s_2) \ge 0`,
because $`s_1, s_2 \le 1`. Since $`w \to 0` at infinity, the weak maximum principle gives
$`w \le 0`, that is

$`|\alpha_x| \le |\alpha_{y_1}| |\alpha_{y_2}|`

({forward}`TauCeti.Vortex.norm_sectionValue_le_mul_of_add`). In particular adding zeros decreases
the modulus of a vortex: a vortex with divisor $`D_1 + D_2` satisfies
$`|\alpha_x| \le |\alpha_{y_1}|` for every vortex $`y_1` with divisor $`D_1`
({forward}`TauCeti.Vortex.norm_sectionValue_le_of_add`).

*The overlap identity.* The flux identity $`\int (1 - s) = 16 \pi \deg D`
({name}`TauCeti.Vortex.integral_one_sub_normSq_eq_mul_card`) is additive in the divisor, so
$`\int (s_1 s_2 - s_x) = \int (1 - s_1) (1 - s_2)`. With the pointwise comparison this is an
identity for the $`L^1` distance between $`s_x` and the product $`s_1 s_2`:

$`\int |s_x - s_1 s_2| = \int (1 - s_1) (1 - s_2)`

({forward}`TauCeti.Vortex.integral_abs_sq_norm_sectionValue_sub_mul_eq`). The right side is the
overlap of the two defects $`1 - s_1` and $`1 - s_2`, each concentrated near its own cluster and
decaying exponentially away from it ({name}`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp`). When
the clusters are far apart the overlap is small, and $`|\alpha_x|^2` is close in $`L^1` to the
product $`|\alpha_{y_1}|^2 |\alpha_{y_2}|^2`: if the second cluster is translated by $`-a`, the
$`L^1` distance tends to zero as $`a \to \infty`
({forward}`TauCeti.Vortex.tendsto_integral_abs_sq_norm_sectionValue_sub_mul`).

*Uniform separation estimates.* The overlap is in fact exponentially small in the separation,
uniformly over all divisors of given degrees. A smooth framed vortex of degree $`m` satisfies
$`1 - |\alpha(z)|^2 \le K \exp (-c \rho)` wherever every zero is at distance at least $`\rho` from
$`z`, with $`K` depending only on $`m` and the rate $`0 \le c < 1 / 2`
({name}`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`). By the triangle
inequality the two defects then overlap by $`\exp (-(c \delta))` times radial exponentials about the
zeros of $`D_1`, whenever every zero of $`D_1` is at distance at least $`\delta` from every zero of
$`D_2` ({name}`TauCeti.integral_mul_le_mul_exp_of_forall_le_norm_sub`). Hence, for every rate
$`0 \le c < 1 / 2`,

$`\int (1 - s_1) (1 - s_2) \le K \exp (-(c \delta))`,
$`\int |s_x - s_1 s_2| \le K \exp (-(c \delta))`,

with $`K` depending only on the degrees of $`D_1` and $`D_2` and on $`c`, not on the vortices or on
the positions of the clusters
({forward}`TauCeti.Vortex.exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`,
{forward}`TauCeti.Vortex.exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`). These
estimates apply in the noncompact regime where the clusters move apart, possibly while each cluster
also moves or changes shape, which no compact window of divisors covers.

*The energy of the ratio.* The factor $`h` in $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` measures how
far $`x` is from the product of its clusters, and $`g = |h|^2` satisfies $`0 < g \le 1`. Since
$`\Delta g = g \Delta \log g + \|\nabla g\|^2 / g` and
$`4 \Delta \log g = (1 - s_1) (1 - s_2) - (1 - g) s_1 s_2`, integrating $`\Delta g` and
$`\Delta \log g`, both of integral zero ({name}`TauCeti.integral_laplacian_eq_zero_of_integrable`),
gives the energy identity

$`4 \int \|\nabla g\|^2 / g + \int (1 - g)^2 s_1 s_2 = \int (1 - g) (1 - s_1) (1 - s_2)`

({forward}`TauCeti.Vortex.four_mul_integral_norm_gradient_sq_div_add_integral_eq`),
with an integrable energy density $`\|\nabla g\|^2 / g = 4 \|\nabla |h|\|^2`
({forward}`TauCeti.Vortex.integrable_norm_gradient_sq_div_of_sectionValue_eq_mul`). No bound on $`h`
beyond $`|h| \le 1` and no decay of derivatives at infinity enter. The right side is at most the
overlap, so for clusters at distance at least $`\delta` both terms on the left are at most
$`K \exp (-(c \delta))`, uniformly over all divisors of given degrees
({forward}`TauCeti.Vortex.exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp`).

*Uniform pointwise comparison.* The overlap bound and the $`L^1` comparison above also hold
pointwise, near the zeros included. Write $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` with
$`|h| \le 1`, so that $`u = -\log |h|^2 \ge 0` satisfies
$`4 \Delta u = (1 - |h|^2) s_1 s_2 - (1 - s_1) (1 - s_2)`. The overlap $`(1 - s_1) (1 - s_2)` is at
most $`K \exp (-(c \delta))` at every point, by the triangle inequality between the two clusters
({forward}`TauCeti.Vortex.exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`), so
$`\Delta u` is bounded below by $`-K \exp (-(c \delta)) / 4`, and the mean-value inequality for such
functions bounds $`u` at every point by its average over a ball of fixed radius, up to
$`O(\exp (-(c \delta)))`. Off fixed discs about the zeros, $`s_1 s_2 \ge 9 / 16` and $`u` is
controlled by $`|s_x - s_1 s_2| = (1 - e^{-u}) s_1 s_2`, whose integral is the $`L^1` distance
above; the discs fill at most half of the ball, where $`u` is at most its supremum $`M`. This gives
$`M \le M / 2 + O((1 + M) \exp (-(c \delta)))`, hence $`M = O(\exp (-(c \delta)))`. So, uniformly
over all divisors of given degrees,

$`(1 - K \exp (-(c \delta))) s_1 s_2 \le s_x \le s_1 s_2`,
$`|s_x - s_1 s_2| \le K \exp (-(c \delta))`

({forward}`TauCeti.Vortex.exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue`,
{forward}`TauCeti.Vortex.exists_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`). The first bound is
relative: near the zeros, where both sides vanish, $`|\alpha_x|^2` is still
$`|\alpha_{y_1}|^2 |\alpha_{y_2}|^2` up to a factor exponentially close to one.

## Main results

* {forward}`TauCeti.Vortex.norm_sectionValue_le_mul_of_add`:
  $`|\alpha_x| \le |\alpha_{y_1}| |\alpha_{y_2}|` for vortices with divisors $`D_1 + D_2`, $`D_1`
  and $`D_2`.
* {forward}`TauCeti.Vortex.norm_sectionValue_le_of_add`: $`|\alpha_x| \le |\alpha_{y_1}|` for
  vortices with divisors $`D_1 + D_2` and $`D_1`.
* {forward}`TauCeti.Vortex.integrable_one_sub_sq_norm_sectionValue_mul_one_sub`: the overlap
  $`(1 - s_1) (1 - s_2)` is integrable when $`1 - s_1` is integrable and $`y_2` has continuous
  section with $`s_2 \to 1` at infinity.
* {forward}`TauCeti.Vortex.integrable_sq_norm_sectionValue_sub_mul`: the comparison error
  $`s_x - s_1 s_2` of three vortices is integrable.
* {forward}`TauCeti.Vortex.integral_abs_sq_norm_sectionValue_sub_mul_eq`:
  $`\int |s_x - s_1 s_2| = \int (1 - s_1) (1 - s_2)`.
* {forward}`TauCeti.Vortex.tendsto_integral_abs_sq_norm_sectionValue_sub_mul`: the $`L^1` distance
  between $`|\alpha_x|^2` and $`|\alpha_{y_1}|^2 |\alpha_{y_2}|^2` tends to zero as the two clusters
  separate.
* {forward}`TauCeti.Vortex.exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`,
  {forward}`TauCeti.Vortex.exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`: the overlap
  and the $`L^1` distance are at most $`K \exp (-(c \delta))` for clusters at distance at least
  $`\delta`, uniformly over all divisors of given degrees.
* {forward}`TauCeti.Vortex.integrable_norm_gradient_sq_div_of_sectionValue_eq_mul`,
  {forward}`TauCeti.Vortex.four_mul_integral_norm_gradient_sq_div_add_integral_eq`: for
  $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` and $`g = |h|^2`, the energy density
  $`\|\nabla g\|^2 / g` is integrable and
  $`4 \int \|\nabla g\|^2 / g + \int (1 - g)^2 s_1 s_2 = \int (1 - g) (1 - s_1) (1 - s_2)`.
* {forward}`TauCeti.Vortex.exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp`:
  that energy is at most $`K \exp (-(c \delta))` for clusters at distance at least $`\delta`,
  uniformly over all divisors of given degrees.
* {forward}`TauCeti.Vortex.exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`: the overlap
  $`(1 - s_1) (1 - s_2)` is at most $`K \exp (-(c \delta))` at every point.
* {forward}`TauCeti.Vortex.exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue`: the relative bound
  $`(1 - K \exp (-(c \delta))) |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \le |\alpha_x|^2` at every point.
* {forward}`TauCeti.Vortex.exists_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`: the pointwise
  distance $`\bigl| |\alpha_x|^2 - |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \bigr|` is at most
  $`K \exp (-(c \delta))`, uniformly over all divisors of given degrees.

## References

* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff

namespace TauCeti.Vortex

/-! ### The pointwise comparison -/

section Comparison

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- A component of a $`C^2` field is $`C^2`. -/
private theorem contDiff_apply {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    (i : Fin 4) : ContDiff ℝ 2 fun w ↦ u w i :=
  (contDiff_piLp 2).1 hu i

/-- A component of a $`C^2` field is differentiable. -/
private theorem differentiable_apply {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    (i : Fin 4) : Differentiable ℝ fun w ↦ u w i :=
  (contDiff_apply hu i).differentiable two_ne_zero

/-- The squared modulus $`|\alpha|^2` of a $`C^2` field is continuous. -/
private theorem continuous_sq_norm_sectionValue {u : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ContDiff ℝ 2 u) : Continuous fun z ↦ ‖sectionValue u z‖ ^ 2 :=
  (continuous_sectionValue hu.continuous).norm.pow 2

/-- For two $`C^2` vortices with $`|\alpha| \to 1` at infinity,
$`|\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \le 1`. -/
theorem sq_norm_sectionValue_mul_sq_norm_sectionValue_le_one (hy₁ : ContDiff ℝ 2 y₁)
    (hy₂ : ContDiff ℝ 2 y₂) (hy₁sol : ∀ z, equation y₁ z = 0) (hy₂sol : ∀ z, equation y₂ z = 0)
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (z : ℂ) :
    ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 ≤ 1 :=
  (mul_le_mul (sq_norm_sectionValue_le_one hy₁ hy₁sol hy₁lim z)
    (sq_norm_sectionValue_le_one hy₂ hy₂sol hy₂lim z) (by positivity) zero_le_one).trans_eq
      (one_mul 1)

/-- The logarithm of $`|\alpha|^2 = 4 (p^2 + q^2)` is $`C^2` where the section does not vanish. -/
private theorem contDiffAt_log_normSq {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    {z : ℂ} (hz : sectionValue u z ≠ 0) :
    ContDiffAt ℝ 2 (fun w ↦ Real.log (4 * (u w 2 ^ 2 + u w 3 ^ 2))) z :=
  (contDiff_normSq (contDiff_apply hu 2) (contDiff_apply hu 3)).contDiffAt.log <| by
    rw [← sq_norm_sectionValue]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hz)

/-- The scalar equation of a vortex in terms of $`|\alpha|^2`:
$`\Delta \log |\alpha|^2 = (|\alpha|^2 - 1) / 4` at a point where the section does not vanish. -/
private theorem laplacian_log_normSq_eq {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    (hsol : ∀ z, equation u z = 0) {z : ℂ} (hz : sectionValue u z ≠ 0) :
    Δ (fun w ↦ Real.log (4 * (u w 2 ^ 2 + u w 3 ^ 2))) z = (‖sectionValue u z‖ ^ 2 - 1) / 4 := by
  rw [laplacian_log_normSq_of_equation_eq_zero (contDiff_apply hu 2).contDiffAt
    (contDiff_apply hu 3).contDiffAt (by rwa [Ne, ← sectionValue_eq_zero_iff])
    (.of_forall hsol), sq_norm_sectionValue]

/-- *The scalar equation of the ratio.* If $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for vortices
{lean}`x`, {lean}`y₁`, {lean}`y₂` and a nowhere-vanishing $`C^2` factor {lean}`h`, then off the
zeros of $`\alpha_{y_1} \alpha_{y_2}`,
$`\Delta \log |h|^2 = (|\alpha_x|^2 - |\alpha_{y_1}|^2 - |\alpha_{y_2}|^2 + 1) / 4`. -/
private theorem laplacian_log_norm_sq_eq_of_mul {h : ℂ → ℂ} {z : ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0) (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hz : sectionValue y₁ z * sectionValue y₂ z ≠ 0) :
    Δ (fun w ↦ Real.log (‖h w‖ ^ 2)) z =
      (‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4 := by
  have hz₁ : sectionValue y₁ z ≠ 0 := left_ne_zero_of_mul hz
  have hz₂ : sectionValue y₂ z ≠ 0 := right_ne_zero_of_mul hz
  have hzx : sectionValue x z ≠ 0 := by rw [hα z]; exact mul_ne_zero (hh₀ z) hz
  have hw : ContDiffAt ℝ 2 (fun w ↦ Real.log (‖h w‖ ^ 2)) z :=
    hh.contDiffAt.log_norm_sq ℝ (hh₀ z)
  -- Near `z`, `log |α_x|² = log |h|² + log |α_{y₁}|² + log |α_{y₂}|²`.
  have hev : (fun w ↦ Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2))) =ᶠ[𝓝 z]
      ((fun w ↦ Real.log (‖h w‖ ^ 2)) + fun w ↦ Real.log (4 * (y₁ w 2 ^ 2 + y₁ w 3 ^ 2))) +
        fun w ↦ Real.log (4 * (y₂ w 2 ^ 2 + y₂ w 3 ^ 2)) := by
    filter_upwards [(continuous_sectionValue hy₁.continuous).continuousAt.eventually_ne hz₁,
      (continuous_sectionValue hy₂.continuous).continuousAt.eventually_ne hz₂] with w hw₁ hw₂
    have hn (c : ℂ) (hc : c ≠ 0) : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
    simp only [Pi.add_apply, ← sq_norm_sectionValue, hα w, norm_mul, mul_pow]
    rw [Real.log_mul (hn _ (hh₀ w)) (mul_ne_zero (hn _ hw₁) (hn _ hw₂)),
      Real.log_mul (hn _ hw₁) (hn _ hw₂), add_assoc]
  have hΔ := (laplacian_congr_nhds hev).eq_of_nhds
  have hA : ContDiffAt ℝ 2 ((fun w ↦ Real.log (‖h w‖ ^ 2)) +
      fun w ↦ Real.log (4 * (y₁ w 2 ^ 2 + y₁ w 3 ^ 2))) z :=
    hw.add (contDiffAt_log_normSq hy₁ hz₁)
  rw [hA.laplacian_add (contDiffAt_log_normSq hy₂ hz₂),
    hw.laplacian_add (contDiffAt_log_normSq hy₁ hz₁), laplacian_log_normSq_eq hx hxsol hzx,
    laplacian_log_normSq_eq hy₁ hy₁sol hz₁, laplacian_log_normSq_eq hy₂ hy₂sol hz₂] at hΔ
  linarith

/-- If $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}`, then
$`|\alpha_x|^2 = |h|^2 (|\alpha_{y_1}|^2 |\alpha_{y_2}|^2)`. -/
private theorem sq_norm_sectionValue_eq_mul_of_eq_mul {h : ℂ → ℂ}
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) (z : ℂ) :
    ‖sectionValue x z‖ ^ 2 = ‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
  rw [hα z, norm_mul, norm_mul, mul_pow, mul_pow]

/-- *The scalar equation of the ratio, everywhere.* If $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for
vortices {lean}`x`, {lean}`y₁`, {lean}`y₂` and a nowhere-vanishing $`C^2` factor {lean}`h`, and the
zeros of $`\alpha_{y_1} \alpha_{y_2}` have empty interior, then
$`\Delta \log |h|^2 = (|h|^2 |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 - |\alpha_{y_1}|^2 - |\alpha_{y_2}|^2 + 1) / 4`
everywhere, by continuity from the complement of those zeros. -/
theorem laplacian_log_norm_sq_eq_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0) (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hdense : Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0}) :
    Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) = fun z ↦
      (‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) -
        ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4 := by
  have hw : ContDiff ℝ 2 fun z ↦ Real.log (‖h z‖ ^ 2) := hh.log_norm_sq ℝ hh₀
  exact hw.continuous_laplacian.ext_on hdense
    (((((hh.continuous.norm.pow 2).mul ((continuous_sq_norm_sectionValue hy₁).mul
      (continuous_sq_norm_sectionValue hy₂))).sub (continuous_sq_norm_sectionValue hy₁)).sub
      (continuous_sq_norm_sectionValue hy₂)).add continuous_const |>.div_const 4)
    fun z hz ↦ by
      rw [laplacian_log_norm_sq_eq_of_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh hh₀ hα hz,
        sq_norm_sectionValue_eq_mul_of_eq_mul hα z]

/-- At infinity $`|h|^2 = |\alpha_x|^2 / (|\alpha_{y_1}|^2 |\alpha_{y_2}|^2) \to 1` when
$`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` and the three sections have modulus tending to one. -/
private theorem tendsto_norm_sq_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Tendsto (fun z ↦ ‖h z‖ ^ 2) (cocompact ℂ) (𝓝 1) := by
  simp_rw [← sq_norm_sectionValue] at hxlim hy₁lim hy₂lim
  have hdiv := hxlim.div (hy₁lim.mul hy₂lim) (by norm_num)
  rw [mul_one, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(hy₁lim.mul hy₂lim).eventually_ne (by norm_num : (1 : ℝ) * 1 ≠ 0)] with z hz
  rw [Pi.div_apply, div_eq_iff hz, sq_norm_sectionValue_eq_mul_of_eq_mul hα z]

/-- If $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` and the three sections have modulus tending to one
at infinity, then $`\log |h|^2 \to 0` at infinity. -/
private theorem tendsto_log_norm_sq_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Tendsto (fun z ↦ Real.log (‖h z‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα)
  rwa [Real.log_one] at hlog

/-- *The maximum principle for the ratio.* If $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for vortices
{lean}`x`, {lean}`y₁`, {lean}`y₂` with $`|\alpha| \to 1` at infinity and a nowhere-vanishing $`C^2`
factor {lean}`h`, and the zeros of $`\alpha_{y_1} \alpha_{y_2}` have empty interior, then
$`|h| \le 1`. -/
theorem norm_le_one_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hdense : Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0}) (z : ℂ) :
    ‖h z‖ ≤ 1 := by
  have hw : ContDiff ℝ 2 fun z ↦ Real.log (‖h z‖ ^ 2) := hh.log_norm_sq ℝ hh₀
  have hΔ := laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh
    hh₀ hα hdense
  -- Where `|h| > 1`, the right side is at least `(1 - |α_{y₁}|²) (1 - |α_{y₂}|²) ≥ 0`.
  have hpos (z : ℂ) (hz : 0 < Real.log (‖h z‖ ^ 2)) : 0 ≤ Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) z := by
    have h₁ : 1 < ‖h z‖ ^ 2 := by
      rwa [Real.log_pos_iff (by positivity)] at hz
    have hs₁ := sq_norm_sectionValue_le_one hy₁ hy₁sol hy₁lim z
    have hs₂ := sq_norm_sectionValue_le_one hy₂ hy₂sol hy₂lim z
    have hs : 0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by positivity
    rw [hΔ]
    nlinarith [mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 hs₂)]
  have hw₀ := nonpos_of_tendsto_cocompact_of_laplacian_nonneg hw hpos
    (tendsto_log_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα) z
  rw [Real.log_nonpos_iff (by positivity)] at hw₀
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hw₀

/-- *The zeros of a field with a nowhere-vanishing ratio to two others.* If
$`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for a continuous nowhere-vanishing {lean}`h`, and the
sections of {lean}`y₁` and {lean}`y₂` have zero multiplicities {lean}`m₁` and {lean}`m₂`, then the
section of {lean}`x` has zero multiplicities $`m_1 + m_2`. This is the converse of
{name}`TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`. -/
theorem isZeroMultiplicity_sectionValue_of_eq_mul_mul {m₁ m₂ : ℂ → ℕ} {h : ℂ → ℂ}
    (hh : Continuous h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hm₁ : IsZeroMultiplicity (sectionValue y₁) m₁)
    (hm₂ : IsZeroMultiplicity (sectionValue y₂) m₂) :
    IsZeroMultiplicity (sectionValue x) (m₁ + m₂) := by
  rw [funext hα]
  exact (hm₁.mul hm₂).mul_left_of_continuous hh hh₀

/-- *The product of two sections with finite divisors is nonzero on a dense set.* The zeros of
$`\alpha_{y_1} \alpha_{y_2}` lie in the finite set $`D_1 + D_2`, so they have empty interior. -/
theorem dense_setOf_sectionValue_mul_ne_zero {D₁ D₂ : Multiset ℂ}
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0} := by
  have hsub : {z | sectionValue y₁ z * sectionValue y₂ z = 0} ⊆ ↑(D₁ + D₂).toFinset := by
    intro z hz
    rw [Set.mem_ofPred_eq, ← (hD₁.mul hD₂).pos_iff, Pi.add_apply, ← Multiset.count_add,
      Multiset.count_pos] at hz
    simpa using hz
  exact ((D₁ + D₂).toFinset.finite_toSet.subset hsub).countable.dense_compl ℝ

/-- *The ratio of a vortex to the vortices of its clusters.* Let {lean}`x`, {lean}`y₁`, {lean}`y₂`
be $`C^2` vortices on the plane with $`|\alpha| \to 1` at infinity and zero divisors $`D_1 + D_2`,
{lean}`D₁` and {lean}`D₂`. Then $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for a nowhere-vanishing
$`C^2` function $`h` with $`|h| \le 1`, whose logarithm $`\log |h|^2` tends to zero at infinity and
satisfies the scalar equation
$`\Delta \log |h|^2 = (|h|^2 |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 - |\alpha_{y_1}|^2 - |\alpha_{y_2}|^2 + 1) / 4`
everywhere. -/
private theorem exists_ratio_of_add {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    ∃ h : ℂ → ℂ, ContDiff ℝ 2 h ∧ (∀ z, h z ≠ 0) ∧ (∀ z, ‖h z‖ ≤ 1) ∧
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) ∧
      Tendsto (fun z ↦ Real.log (‖h z‖ ^ 2)) (cocompact ℂ) (𝓝 0) ∧
      Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) = fun z ↦
        (‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) -
          ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4 := by
  have hhol (u : ℂ → EuclideanSpace ℝ (Fin 4)) (hsol : ∀ z, equation u z = 0) (w : ℂ) :
      equation u w 1 = 0 ∧ equation u w 2 = 0 := by
    simp [hsol w]
  have hcount : (Multiset.count · (D₁ + D₂)) = (Multiset.count · D₁) + (Multiset.count · D₂) :=
    funext fun z ↦ Multiset.count_add z D₁ D₂
  obtain ⟨h, hh, hh₀, hα⟩ := exists_contDiff_sectionValue_eq_mul_mul_of_add (k := 2) (by norm_num)
    (contDiff_apply hx 0) (contDiff_apply hx 1) (differentiable_apply hx 2)
    (differentiable_apply hx 3) (hhol x hxsol) (contDiff_apply hy₁ 0) (contDiff_apply hy₁ 1)
    (differentiable_apply hy₁ 2) (differentiable_apply hy₁ 3) (hhol y₁ hy₁sol)
    (contDiff_apply hy₂ 0) (contDiff_apply hy₂ 1) (differentiable_apply hy₂ 2)
    (differentiable_apply hy₂ 3) (hhol y₂ hy₂sol) (hcount ▸ hD) hD₁ hD₂
  have hdense := dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂
  exact ⟨h, hh, hh₀, norm_le_one_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
    hy₁lim hy₂lim hh hh₀ hα hdense, hα,
    tendsto_log_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα,
    laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh hh₀ hα hdense⟩

/-- *A vortex is dominated by the vortices of its clusters.* Let {lean}`x`, {lean}`y₁`, {lean}`y₂`
be $`C^2` vortices on the plane with $`|\alpha| \to 1` at infinity and zero divisors $`D_1 + D_2`,
{lean}`D₁` and {lean}`D₂`. Then $`|\alpha_x| \le |\alpha_{y_1}| |\alpha_{y_2}|` everywhere. -/
theorem norm_sectionValue_le_mul_of_add {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) (z : ℂ) :
    ‖sectionValue x z‖ ≤ ‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖ := by
  obtain ⟨h, -, -, hh₁, hα, -⟩ := exists_ratio_of_add hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim hD hD₁ hD₂
  rw [hα z, norm_mul, ← norm_mul (sectionValue y₁ z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hh₁ z)

/-- *Adding zeros decreases the modulus of a vortex.* Let {lean}`x` and {lean}`y` be $`C^2` vortices
on the plane with $`|\alpha| \to 1` at infinity and zero divisors $`D_1 + D_2` and {lean}`D₁`. Then
$`|\alpha_x| \le |\alpha_y|` everywhere. -/
theorem norm_sectionValue_le_of_add {y : ℂ → EuclideanSpace ℝ (Fin 4)} {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hxsol : ∀ z, equation x z = 0) (hysol : ∀ z, equation y z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hylim : Tendsto (fun z ↦ 4 * (y z 2 ^ 2 + y z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y) (Multiset.count · D₁)) (z : ℂ) :
    ‖sectionValue x z‖ ≤ ‖sectionValue y z‖ := by
  -- A vortex with divisor `D₂` exists by Taubes's existence theorem.
  obtain ⟨y₂, hy₂, hy₂sol, hy₂fr, hD₂⟩ :=
    exists_contDiff_equation_eq_zero_isZeroMultiplicity (⟨D₂, rfl⟩ : Sym ℂ (Multiset.card D₂))
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hy₂fr
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have h₂ : ‖sectionValue y₂ z‖ ≤ 1 := norm_sectionValue_le_one hy₂' hy₂sol hy₂lim z
  calc ‖sectionValue x z‖ ≤ ‖sectionValue y z‖ * ‖sectionValue y₂ z‖ :=
        norm_sectionValue_le_mul_of_add hx hy hy₂' hxsol hysol hy₂sol hxlim hylim hy₂lim hD hD₁
          hD₂ z
    _ ≤ ‖sectionValue y z‖ := mul_le_of_le_one_right (norm_nonneg _) h₂

end Comparison

/-! ### The overlap identity -/

section Overlap

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The defect $`1 - |\alpha|^2` of a field with continuous section and $`|\alpha| \to 1` at
infinity is bounded. -/
private theorem exists_forall_norm_one_sub_sq_norm_sectionValue_le
    {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : Continuous (sectionValue u))
    (hlim : Tendsto (fun z ↦ 4 * (u z 2 ^ 2 + u z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ C, ∀ z, ‖1 - ‖sectionValue u z‖ ^ 2‖ ≤ C := by
  -- The defect is continuous and vanishes at infinity.
  have h₀ : Tendsto (fun z ↦ 1 - ‖sectionValue u z‖ ^ 2) (cocompact ℂ) (𝓝 0) := by
    simpa only [sq_norm_sectionValue, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  let g : ZeroAtInftyContinuousMap ℂ ℝ := ⟨⟨_, continuous_const.sub (hu.norm.pow 2)⟩, h₀⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 g.isBounded_range
  exact ⟨C, fun z ↦ hC _ ⟨z, rfl⟩⟩

/-- The overlap $`(1 - |\alpha_{y_1}|^2) (1 - |\alpha_{y_2}|^2)` is {lean}`μ`-integrable when the
defect $`1 - |\alpha_{y_1}|^2` is {lean}`μ`-integrable and {lean}`y₂` has continuous section with
$`|\alpha_{y_2}| \to 1` at infinity. The defect is integrable, for instance, when {lean}`μ` is an
additive Haar measure and {lean}`y₁` is a $`C^2` vortex with $`|\alpha| \to 1` at infinity
({name}`TauCeti.Vortex.integrable_one_sub_sq_norm_sectionValue`). -/
theorem integrable_one_sub_sq_norm_sectionValue_mul_one_sub {μ : Measure ℂ}
    (h₁ : Integrable (fun z ↦ 1 - ‖sectionValue y₁ z‖ ^ 2) μ) (hy₂ : Continuous (sectionValue y₂))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Integrable (fun z ↦ (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2)) μ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_one_sub_sq_norm_sectionValue_le hy₂ hy₂lim
  exact h₁.mul_bdd (continuous_const.sub (hy₂.norm.pow 2)).aestronglyMeasurable (.of_forall hC)

/-- The comparison error $`|\alpha_x|^2 - |\alpha_{y_1}|^2 |\alpha_{y_2}|^2` of three vortices with
$`|\alpha| \to 1` at infinity is integrable: it is a combination of the three defects and the
overlap. -/
theorem integrable_sq_norm_sectionValue_sub_mul
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Integrable fun z ↦
      ‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by
  have hi₁ := integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim
  refine (((hi₁.add (integrable_one_sub_sq_norm_sectionValue hy₂ hy₂sol hy₂lim)).sub
    (integrable_one_sub_sq_norm_sectionValue hx hxsol hxlim)).sub
    (integrable_one_sub_sq_norm_sectionValue_mul_one_sub hi₁
      (continuous_sectionValue hy₂.continuous) hy₂lim)).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- *The overlap identity.* Let {lean}`x`, {lean}`y₁`, {lean}`y₂` be $`C^2` vortices on the plane
with $`|\alpha| \to 1` at infinity and zero divisors $`D_1 + D_2`, {lean}`D₁` and {lean}`D₂`. The
$`L^1` distance between $`|\alpha_x|^2` and the product $`|\alpha_{y_1}|^2 |\alpha_{y_2}|^2` is the
overlap of the defects of {lean}`y₁` and {lean}`y₂`:

$`\int \bigl| |\alpha_x|^2 - |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \bigr| = \int (1 - |\alpha_{y_1}|^2) (1 - |\alpha_{y_2}|^2)`.
-/
theorem integral_abs_sq_norm_sectionValue_sub_mul_eq {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| =
      ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) := by
  -- Pointwise, `|α_x|² ≤ |α_{y₁}|² |α_{y₂}|²`, so the absolute value is a sum of the three
  -- defects and the overlap.
  have hpt (z : ℂ) :
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| =
        (1 - ‖sectionValue x z‖ ^ 2) - (1 - ‖sectionValue y₁ z‖ ^ 2) -
          (1 - ‖sectionValue y₂ z‖ ^ 2) +
          (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_sectionValue_le_mul_of_add hx hy₁ hy₂
      hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD hD₁ hD₂ z) 2
    rw [mul_pow] at hle
    rw [abs_of_nonpos (sub_nonpos.2 hle)]
    ring
  have hix := integrable_one_sub_sq_norm_sectionValue (μ := volume) hx hxsol hxlim
  have hi₁ := integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim
  have hi₂ := integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₂ hy₂sol hy₂lim
  have hi₃ : Integrable fun z ↦
      (1 - ‖sectionValue x z‖ ^ 2) - (1 - ‖sectionValue y₁ z‖ ^ 2) -
        (1 - ‖sectionValue y₂ z‖ ^ 2) :=
    (hix.sub hi₁).sub hi₂
  have hi₄ : Integrable fun z ↦ (1 - ‖sectionValue x z‖ ^ 2) - (1 - ‖sectionValue y₁ z‖ ^ 2) :=
    hix.sub hi₁
  rw [funext hpt, integral_add hi₃
      (integrable_one_sub_sq_norm_sectionValue_mul_one_sub hi₁
        (continuous_sectionValue hy₂.continuous) hy₂lim),
    integral_sub hi₄ hi₂, integral_sub hix hi₁,
    integral_one_sub_sq_norm_sectionValue_eq_mul_card hx hxsol hxlim hD,
    integral_one_sub_sq_norm_sectionValue_eq_mul_card hy₁ hy₁sol hy₁lim hD₁,
    integral_one_sub_sq_norm_sectionValue_eq_mul_card hy₂ hy₂sol hy₂lim hD₂, Multiset.card_add]
  push_cast
  ring

/-- The overlap of the defect of {lean}`y₁` with the defect of the translate
$`z \mapsto y_2 (z + a)` tends to zero as $`a \to \infty`, by dominated convergence: the absolute
value of the integrand is at most $`C \bigl|1 - |\alpha_{y_1}|^2\bigr|`, where $`C` bounds
$`\bigl|1 - |\alpha_{y_2}|^2\bigr|` and the defect of {lean}`y₁` is {lean}`μ`-integrable, and the
integrand tends to zero pointwise because $`|\alpha_{y_2}| \to 1` at infinity. -/
private theorem tendsto_integral_one_sub_mul_one_sub_comp_add {μ : Measure ℂ}
    (h₁ : Integrable (fun z ↦ 1 - ‖sectionValue y₁ z‖ ^ 2) μ) (hy₂ : Continuous (sectionValue y₂))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Tendsto (fun a ↦ ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2) ∂μ)
      (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_one_sub_sq_norm_sectionValue_le hy₂ hy₂lim
  have hlim₂ : Tendsto (fun z ↦ ‖sectionValue y₂ z‖ ^ 2) (cocompact ℂ) (𝓝 1) := by
    simpa only [sq_norm_sectionValue] using hy₂lim
  have hbound (a z : ℂ) : ‖(1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2)‖ ≤
      C * ‖1 - ‖sectionValue y₁ z‖ ^ 2‖ := by
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (z + a)) (norm_nonneg _)
  have hpt (z : ℂ) : Tendsto (fun a ↦
      (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
    have h₂ : Tendsto (fun a ↦ ‖sectionValue y₂ (z + a)‖ ^ 2) (cocompact ℂ) (𝓝 1) :=
      hlim₂.comp (Homeomorph.addLeft z).isClosedEmbedding.tendsto_cocompact
    have h := (tendsto_const_nhds (x := 1 - ‖sectionValue y₁ z‖ ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h₂)
    rwa [sub_self, mul_zero] at h
  simpa using tendsto_integral_filter_of_dominated_convergence (l := cocompact ℂ) (μ := μ)
    (f := fun _ ↦ (0 : ℝ)) (fun z ↦ C * ‖1 - ‖sectionValue y₁ z‖ ^ 2‖)
    (.of_forall fun a ↦ h₁.aestronglyMeasurable.mul (continuous_const.sub
      ((hy₂.comp (continuous_id.add continuous_const)).norm.pow 2)).aestronglyMeasurable)
    (.of_forall fun a ↦ .of_forall (hbound a)) (h₁.norm.const_mul C) (.of_forall hpt)

/-- *Separated clusters.* Let {lean}`y₁` and {lean}`y₂` be $`C^2` vortices on the plane with
$`|\alpha| \to 1` at infinity and zero divisors {lean}`D₁` and {lean}`D₂`, and for each
$`a \in \mathbb{C}` let $`x(a)` be a $`C^2` vortex with $`|\alpha| \to 1` at infinity whose zero
divisor is {lean}`D₁` together with the translate $`D_2 - a`. As the second cluster moves off to
infinity, $`|\alpha_{x a}|^2` approaches $`|\alpha_{y_1}|^2 |\alpha_{y_2}(\cdot + a)|^2` in $`L^1`:

$`\int \bigl| |\alpha_{x a}(z)|^2 - |\alpha_{y_1}(z)|^2 |\alpha_{y_2}(z + a)|^2 \bigr| \to 0` as
$`a \to \infty`. -/
theorem tendsto_integral_abs_sq_norm_sectionValue_sub_mul {D₁ D₂ : Multiset ℂ}
    {x : ℂ → ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ a, ContDiff ℝ 2 (x a)) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ a z, equation (x a) z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : ∀ a, Tendsto (fun z ↦ 4 * (x a z 2 ^ 2 + x a z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : ∀ a, IsZeroMultiplicity (sectionValue (x a))
      (Multiset.count · (D₁ + D₂.map (· - a))))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    Tendsto (fun a ↦ ∫ z, |‖sectionValue (x a) z‖ ^ 2 -
      ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ (z + a)‖ ^ 2|) (cocompact ℂ) (𝓝 0) := by
  -- The translate `z ↦ y₂ (z + a)` is a vortex with divisor `D₂ - a`, so the overlap identity
  -- applies to it.
  have hover (a : ℂ) : ∫ z, |‖sectionValue (x a) z‖ ^ 2 -
      ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ (z + a)‖ ^ 2| =
        ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2) := by
    simpa only [sectionValue_translateField] using
      integral_abs_sq_norm_sectionValue_sub_mul_eq (hx a) hy₁ (contDiff_translateField a hy₂)
        (hxsol a) hy₁sol (fun z ↦ by rw [equation_translateField]; exact hy₂sol _) (hxlim a)
        hy₁lim (tendsto_comp_translateField (f := fun v ↦ 4 * (v 2 ^ 2 + v 3 ^ 2)) hy₂lim a)
        (hD a) hD₁ (isZeroMultiplicity_sectionValue_translateField hD₂ a)
  simp_rw [hover]
  exact tendsto_integral_one_sub_mul_one_sub_comp_add
    (integrable_one_sub_sq_norm_sectionValue hy₁ hy₁sol hy₁lim)
    (continuous_sectionValue hy₂.continuous) hy₂lim

/-- *A common decay rate for the defects of separated clusters.* For every rate $`0 \le c < 1 / 2`
there is a faster rate $`c < b < 1 / 2` such that, for every degree $`m`, the defect
$`1 - |\alpha|^2` of a smooth plane vortex with the degree-$`m` end framing and zero divisor $`D` is
nonnegative and at most $`K \exp (-(b \rho))` wherever every zero is at distance at least $`\rho`,
with $`K \ge 0` depending only on $`m` and {lean}`c`. The excess $`b - c` is what the overlap of two
such defects leaves over. -/
theorem exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ b, c < b ∧ b < 1 / 2 ∧ ∀ m : ℕ, ∃ K, 0 ≤ K ∧
      ∀ (y : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ),
        ContDiff ℝ ∞ y → (∀ z, equation y z = 0) →
        Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
        IsZeroMultiplicity (sectionValue y) (Multiset.count · D) →
        (∀ z, 0 ≤ 1 - ‖sectionValue y z‖ ^ 2) ∧
          ∀ z ρ, (∀ a ∈ D, ρ ≤ ‖z - a‖) → 1 - ‖sectionValue y z‖ ^ 2 ≤ K * Real.exp (-(b * ρ)) := by
  set b : ℝ := (2 * c + 1) / 4
  have hcb : c < b := by simp only [b]; linarith
  have hb : b < 1 / 2 := by simp only [b]; linarith
  refine ⟨b, hcb, hb, fun m ↦ ?_⟩
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m
    (hc₀.trans hcb.le) hb
  refine ⟨K, hK₀, fun y D hy hsol hframe hD ↦ ⟨one_sub_sq_norm_sectionValue_nonneg
    (hy.of_le (by simp)) hsol (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe),
    fun z ρ hρ ↦ ?_⟩⟩
  simpa only [sq_norm_sectionValue] using hK y D hy hsol hframe hD z ρ hρ

/-- *Uniform overlap of separated clusters.* For all degrees {lean}`m₁` and {lean}`m₂`, every rate
$`0 \le c < 1 / 2` and every additive Haar measure {lean}`μ` on the plane there is a constant $`K`
with the following property. Let $`y_1` and $`y_2` be smooth plane vortices with the
degree-{lean}`m₁` and degree-{lean}`m₂` end framings and zero divisors $`D_1` and $`D_2`, and
suppose every zero of $`D_1` is at distance at least $`\delta` from every zero of $`D_2`. Then

$`\int (1 - |\alpha_{y_1}|^2) (1 - |\alpha_{y_2}|^2) \, d\mu \le K \exp (-(c \delta))`.

The constant depends only on {lean}`m₁`, {lean}`m₂`, {lean}`c` and {lean}`μ`, not on the vortices or
on the positions of their zeros. -/
theorem exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp (μ : Measure ℂ)
    [μ.IsAddHaarMeasure] (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ∂μ ≤
          K * Real.exp (-(c * δ)) := by
  -- Both defects decay at the faster rate `b`; the excess `b - c` pays for the integral in `z`.
  obtain ⟨b, hcb, -, hK⟩ := exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp hc₀ hc
  obtain ⟨K₁, -, hK₁⟩ := hK m₁
  obtain ⟨K₂, -, hK₂⟩ := hK m₂
  refine ⟨K₁ * K₂ * (m₁ * ∫ z, Real.exp (-((b - c) * ‖z‖)) ∂μ),
    fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ ↦ ?_⟩
  obtain ⟨hf₀, hf⟩ := hK₁ y₁ D₁ hy₁ hy₁sol hframe₁ hD₁
  obtain ⟨hg₀, hg⟩ := hK₂ y₂ D₂ hy₂ hy₂sol hframe₂ hD₂
  have h := integral_mul_le_mul_exp_of_forall_le_norm_sub μ hc₀ hcb hf₀ hg₀ hf hg hδ
  rwa [hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁] at h

/-- *Uniform $`L^1` comparison of a vortex with its separated clusters.* For all degrees {lean}`m₁`
and {lean}`m₂` and every rate $`0 \le c < 1 / 2` there is a constant $`K` with the following
property. Let $`y_1` and $`y_2` be smooth plane vortices with the degree-{lean}`m₁` and
degree-{lean}`m₂` end framings and zero divisors $`D_1` and $`D_2`, let $`x` be a $`C^2` vortex with
$`|\alpha| \to 1` at infinity and zero divisor $`D_1 + D_2`, and suppose every zero of $`D_1` is at
distance at least $`\delta` from every zero of $`D_2`. Then

$`\int \bigl| |\alpha_x|^2 - |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \bigr| \le K \exp (-(c \delta))`.

The constant depends only on {lean}`m₁`, {lean}`m₂` and {lean}`c`, not on the vortices or on the
positions of their zeros. -/
theorem exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ :=
    exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp volume m₁ m₂ hc₀ hc
  refine ⟨K, fun x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ
    hδ ↦ ?_⟩
  rw [integral_abs_sq_norm_sectionValue_sub_mul_eq hx (hy₁.of_le (by simp)) (hy₂.of_le (by simp))
    hxsol hy₁sol hy₂sol hxlim (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hD hD₁ hD₂]
  exact hK y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ

end Overlap

/-! ### The energy of the ratio -/

section Energy

open scoped Gradient

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℂ → ℂ}

/-- For $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}`, the function $`g = |h|^2` satisfies the
hypotheses of {name}`TauCeti.integral_norm_gradient_sq_div_eq`: $`0 < g \le 1`, and $`1 - g`,
$`\log g` and $`\Delta \log g = ((1 - s_1) (1 - s_2) + (s_x - s_1 s_2)) / 4` are integrable. Off a
compact set, $`s_1 s_2 \ge 1 / 2`, so $`1 - g \le 2 |s_x - s_1 s_2|` there. -/
private theorem integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul
    {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    (∀ z, ‖h z‖ ^ 2 ≤ 1) ∧ (Integrable fun z ↦ 1 - ‖h z‖ ^ 2) ∧
      (Integrable fun z ↦ Real.log (‖h z‖ ^ 2)) ∧
      Integrable (Δ fun z ↦ Real.log (‖h z‖ ^ 2)) := by
  have hdense := dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂
  have hg₁ (z : ℂ) : ‖h z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (norm_le_one_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hh hh₀
      hα hdense z)
  have hg₀ (z : ℂ) : 0 < ‖h z‖ ^ 2 := pow_pos (norm_pos_iff.2 (hh₀ z)) 2
  have hix := integrable_sq_norm_sectionValue_sub_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim
  have hslim : Tendsto (fun z ↦ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) (cocompact ℂ)
      (𝓝 1) := by
    simpa only [sq_norm_sectionValue, mul_one] using hy₁lim.mul hy₂lim
  have hcont : Continuous fun z ↦ ‖h z‖ ^ 2 := hh.continuous.norm.pow 2
  -- Where `s₁ s₂ ≥ 1 / 2`, which holds off a compact set, `|1 - g| ≤ 2 |s_x - s₁ s₂|`.
  have hgi : Integrable fun z ↦ 1 - ‖h z‖ ^ 2 := by
    refine LocallyIntegrable.integrable_of_isBigO_cocompact
      (continuous_const.sub hcont).locallyIntegrable (Asymptotics.IsBigO.of_bound 2 ?_)
      (hix.integrableAtFilter _)
    filter_upwards [hslim.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with z hs
    set S := ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_norm_sectionValue_eq_mul_of_eq_mul hα z,
      show ‖h z‖ ^ 2 * S - S = -((1 - ‖h z‖ ^ 2) * S) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ S)]
    nlinarith [abs_nonneg (1 - ‖h z‖ ^ 2)]
  refine ⟨hg₁, hgi, integrable_log_of_integrable_one_sub hcont (fun z ↦ (hg₀ z).ne')
    (tendsto_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα) hgi,
    ((integrable_one_sub_sq_norm_sectionValue_mul_one_sub
      (integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim)
      (continuous_sectionValue hy₂.continuous) hy₂lim).add hix).div_const 4 |>.congr
      (.of_forall fun z ↦ ?_)⟩
  rw [congrFun (laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol
    hh hh₀ hα hdense) z]
  simp only [Pi.add_apply]
  rw [sq_norm_sectionValue_eq_mul_of_eq_mul hα z]
  ring

/-- *The energy density of the ratio is integrable.* Let {lean}`x`, {lean}`y₁`, {lean}`y₂` be $`C^2`
vortices on the plane with $`|\alpha| \to 1` at infinity, the zeros of {lean}`y₁` and {lean}`y₂`
given by divisors {lean}`D₁` and {lean}`D₂`, and let $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for a
nowhere-vanishing $`C^2` factor {lean}`h`. Then $`\|\nabla |h|^2\|^2 / |h|^2`, which is
$`4 \|\nabla |h|\|^2`, is integrable. -/
theorem integrable_norm_gradient_sq_div_of_sectionValue_eq_mul {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Integrable fun z ↦ ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ^ 2 / ‖h z‖ ^ 2 := by
  obtain ⟨hg₁, hgi, hwi, hΔwi⟩ :=
    integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol
      hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα
  exact integrable_norm_gradient_sq_div (hh.norm_sq ℝ)
    (fun z ↦ pow_pos (norm_pos_iff.2 (hh₀ z)) 2) hg₁ hgi hwi hΔwi

/-- *Integrability of the section defect against the clusters.* If
$`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for vortices {lean}`x`, {lean}`y₁`, {lean}`y₂` with
$`|\alpha| \to 1` at infinity and a continuous factor with $`|h|^2 \le 1`, then
$`(1 - |h|^2)^2 |\alpha_{y_1}|^2 |\alpha_{y_2}|^2` is integrable: it is at most
$`\bigl| |\alpha_x|^2 - |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \bigr|`.
-/
theorem integrable_one_sub_sq_norm_sq_mul_of_sectionValue_eq_mul
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hh : Continuous h) (hh₁ : ∀ z, ‖h z‖ ^ 2 ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Integrable fun z ↦
      (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
  have hb : AEStronglyMeasurable (fun z ↦ 1 - ‖h z‖ ^ 2) volume :=
    (continuous_const.sub (hh.norm.pow 2)).aestronglyMeasurable
  have hb₁ : ∀ᵐ z ∂volume, ‖1 - ‖h z‖ ^ 2‖ ≤ 1 := .of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hh₁ z))]
    linarith [sq_nonneg ‖h z‖]
  exact ((integrable_sq_norm_sectionValue_sub_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim).neg.bdd_mul hb hb₁).congr (.of_forall fun z ↦ by
      simp only [Pi.neg_apply, sq_norm_sectionValue_eq_mul_of_eq_mul hα z]
      ring)

/-- *The energy identity of a vortex against its clusters.* Let {lean}`x`, {lean}`y₁`, {lean}`y₂` be
$`C^2` vortices on the plane with $`|\alpha| \to 1` at infinity, the zeros of {lean}`y₁` and
{lean}`y₂` given by divisors {lean}`D₁` and {lean}`D₂`, and let
$`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for a nowhere-vanishing $`C^2` factor {lean}`h`, as for a
vortex with divisor $`D_1 + D_2`
({name}`TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`). Write $`g = |h|^2` and
$`s_i = |\alpha_{y_i}|^2`. Then

$`4 \int \|\nabla g\|^2 / g + \int (1 - g)^2 s_1 s_2 = \int (1 - g) (1 - s_1) (1 - s_2)`.

Both terms on the left are nonnegative, and $`\|\nabla g\|^2 / g = 4 \|\nabla |h|\|^2`. Under these
hypotheses $`0 < g \le 1`, by the maximum principle for the ratio {lean}`h`, so the right side is at
most the overlap $`\int (1 - s_1) (1 - s_2)` of the defects of the clusters. -/
theorem four_mul_integral_norm_gradient_sq_div_add_integral_eq
    {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    4 * (∫ z, ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ^ 2 / ‖h z‖ ^ 2) +
        ∫ z, (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) =
      ∫ z, (1 - ‖h z‖ ^ 2) *
        ((1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2)) := by
  obtain ⟨hg₁, hgi, hwi, hΔwi⟩ :=
    integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol
      hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα
  have hEq := integral_norm_gradient_sq_div_eq (μ := volume) (hh.norm_sq ℝ)
    (fun z ↦ pow_pos (norm_pos_iff.2 (hh₀ z)) 2) hg₁ hgi hwi hΔwi
  have hΔw := laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh
    hh₀ hα (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂)
  have hb : AEStronglyMeasurable (fun z ↦ 1 - ‖h z‖ ^ 2) volume :=
    (continuous_const.sub (hh.continuous.norm.pow 2)).aestronglyMeasurable
  have hb₁ : ∀ᵐ z ∂volume, ‖1 - ‖h z‖ ^ 2‖ ≤ 1 := .of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hg₁ z))]
    linarith [sq_nonneg ‖h z‖]
  -- The two terms of `4 (1 - g) Δ log g = (1 - g) (1 - s₁) (1 - s₂) - (1 - g)² s₁ s₂` are
  -- integrable.
  have hA := (integrable_one_sub_sq_norm_sectionValue_mul_one_sub
    (integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim)
    (continuous_sectionValue hy₂.continuous) hy₂lim).bdd_mul hb hb₁
  have hB := integrable_one_sub_sq_norm_sq_mul_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol
    hy₂sol hxlim hy₁lim hy₂lim hh.continuous hg₁ hα
  have key : ∫ z, 4 * ((1 - ‖h z‖ ^ 2) * Δ (fun w ↦ Real.log (‖h w‖ ^ 2)) z) =
      (∫ z, (1 - ‖h z‖ ^ 2) * ((1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2))) -
        ∫ z, (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
    rw [← integral_sub hA hB]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [congrFun hΔw z]
    ring
  rw [hEq, ← integral_const_mul, key]
  ring

/-- *Uniform energy bound for a vortex against its separated clusters.* For all degrees {lean}`m₁`
and {lean}`m₂` and every rate $`0 \le c < 1 / 2` there is a constant $`K` with the following
property. Let $`y_1` and $`y_2` be smooth plane vortices with the degree-{lean}`m₁` and
degree-{lean}`m₂` end framings and zero divisors $`D_1` and $`D_2`, let $`x` be a $`C^2` vortex with
$`|\alpha| \to 1` at infinity, and let $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` for a
nowhere-vanishing $`C^2` factor $`h`. If every zero of $`D_1` is at distance at least $`\delta` from
every zero of $`D_2`, then, with $`g = |h|^2` and $`s_i = |\alpha_{y_i}|^2`,

$`4 \int \|\nabla g\|^2 / g + \int (1 - g)^2 s_1 s_2 \le K \exp (-(c \delta))`.

So $`|h|` is close to one in this energy, exponentially in the separation, uniformly over all
divisors of given degrees. The constant depends only on {lean}`m₁`, {lean}`m₂` and {lean}`c`. -/
theorem exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp (m₁ m₂ : ℕ)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        4 * (∫ z, ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ^ 2 / ‖h z‖ ^ 2) +
            ∫ z, (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ :=
    exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp volume m₁ m₂ hc₀ hc
  refine ⟨K, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hh
    hh₀ hα δ hδ ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hg₁ := (integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul hx hy₁' hy₂'
    hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα).1
  have hov₀ (z : ℂ) : 0 ≤ (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) :=
    mul_nonneg (one_sub_sq_norm_sectionValue_nonneg hy₁' hy₁sol hy₁lim z)
      (one_sub_sq_norm_sectionValue_nonneg hy₂' hy₂sol hy₂lim z)
  rw [four_mul_integral_norm_gradient_sq_div_add_integral_eq hx hy₁'
    hy₂' hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα]
  refine (integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (sub_nonneg.2 (hg₁ z)) (hov₀ z))
    (integrable_one_sub_sq_norm_sectionValue_mul_one_sub
      (integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁' hy₁sol hy₁lim)
      (continuous_sectionValue hy₂'.continuous) hy₂lim)
    (.of_forall fun z ↦ mul_le_of_le_one_left (hov₀ z) (by linarith [sq_nonneg ‖h z‖]))).trans ?_
  exact hK y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ

end Energy

/-! ### Uniform pointwise comparison of separated clusters -/

section Pointwise

open scoped Real

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- *Pointwise overlap of separated clusters.* For all degrees {lean}`m₁` and {lean}`m₂` and every
rate $`0 \le c < 1 / 2` there is a constant $`K` with the following property. Let $`y_1` and $`y_2`
be smooth plane vortices with the degree-{lean}`m₁` and degree-{lean}`m₂` end framings and zero
divisors $`D_1` and $`D_2`, and suppose every zero of $`D_1` is at distance at least $`\delta` from
every zero of $`D_2`. Then at every point

$`(1 - |\alpha_{y_1}|^2) (1 - |\alpha_{y_2}|^2) \le K \exp (-(c \delta))`.

The constant depends only on {lean}`m₁`, {lean}`m₂` and {lean}`c`, not on the vortices or on the
positions of their zeros. -/
theorem exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ≤
          K * Real.exp (-(c * δ)) := by
  -- The excess `b - c` makes each of the `m₁` exponentials about the zeros of `D₁` at most one.
  obtain ⟨b, hcb, -, hK⟩ := exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp hc₀ hc
  obtain ⟨K₁, -, hK₁⟩ := hK m₁
  obtain ⟨K₂, -, hK₂⟩ := hK m₂
  refine ⟨K₁ * K₂ * m₁,
    fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ z ↦ ?_⟩
  obtain ⟨hf₀, hf⟩ := hK₁ y₁ D₁ hy₁ hy₁sol hframe₁ hD₁
  obtain ⟨hg₀, hg⟩ := hK₂ y₂ D₂ hy₂ hy₂sol hframe₂ hD₂
  have h := mul_le_mul_mul_card_mul_exp_of_forall_le_norm_sub hc₀ hcb hf₀ hg₀ hf hg hδ z
  rwa [hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁] at h

/-- Off the discs of radius $`\sqrt{m (16 m + 1) / (1 / 4)}` about its zeros, a smooth plane vortex
with the degree-{lean}`m` end framing has $`|\alpha|^2 > 3 / 4`. -/
private theorem three_div_four_lt_sq_norm_sectionValue {u : ℂ → EuclideanSpace ℝ (Fin 4)} {m : ℕ}
    {D : Multiset ℂ} (hu : ContDiff ℝ ∞ u) (hsol : ∀ z, equation u z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue u z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue u) (Multiset.count · D)) {L : ℝ}
    (hL : √(m * (16 * m + 1) / (1 / 4)) ≤ L) {z : ℂ} (hz : ∀ a ∈ D, L ≤ ‖z - a‖) :
    3 / 4 < ‖sectionValue u z‖ ^ 2 := by
  have h := one_sub_lt_normSq_of_forall_le_norm_sub hu hsol hframe hD
    (C := 16 * m + 1) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4) fun a ha ↦ hL.trans (hz a ha)
  rw [sq_norm_sectionValue]
  linarith

/-- If $`|w| \le 1`, then $`-\log |w|^2 \ge 0`. -/
private theorem neg_log_sq_norm_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ -Real.log (‖w‖ ^ 2) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (norm_nonneg _) hw))

/-- *The ratio against the comparison error.* Let $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` with
$`0 < |h| \le 1`, write $`u = -\log |h|^2 \ge 0` and $`s = |\alpha|^2`, and suppose $`u \le M`. At a
point where $`s_1 s_2 \ge 9 / 16`, $`u \le (16 / 9) (1 + M) |s_x - s_1 s_2|`: with
$`t = |h|^2 = e^{-u}`, $`|s_x - s_1 s_2| = (1 - t) s_1 s_2` and $`u \le (1 + u) (1 - t)`, since
$`1 + u \le e^u`. -/
private theorem neg_log_norm_sq_le_mul_abs {h : ℂ → ℂ} {M : ℝ} {z : ℂ} (hh₀ : h z ≠ 0)
    (hh₁ : ‖h z‖ ≤ 1) (hα : sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hM : -Real.log (‖h z‖ ^ 2) ≤ M)
    (hfar : 9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) :
    -Real.log (‖h z‖ ^ 2) ≤ 16 / 9 * (1 + M) *
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| := by
  have ht₀ : 0 < ‖h z‖ ^ 2 := by positivity
  have ht₁ : ‖h z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hh₁
  have hq : |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| =
      (1 - ‖h z‖ ^ 2) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
    simp only [hα, norm_mul, mul_pow]
    rw [abs_of_nonpos (by nlinarith)]
    ring
  have hexp : Real.exp (-Real.log (‖h z‖ ^ 2)) * ‖h z‖ ^ 2 = 1 := by
    rw [Real.exp_neg, Real.exp_log ht₀]
    exact inv_mul_cancel₀ ht₀.ne'
  have h₁ : -Real.log (‖h z‖ ^ 2) ≤ (1 + -Real.log (‖h z‖ ^ 2)) * (1 - ‖h z‖ ^ 2) := by
    nlinarith [Real.add_one_le_exp (-Real.log (‖h z‖ ^ 2))]
  have h₂ : (1 + -Real.log (‖h z‖ ^ 2)) * (1 - ‖h z‖ ^ 2) ≤ (1 + M) * (1 - ‖h z‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 ht₁)
  have hM₀ : 0 ≤ 1 + M := by linarith [Real.log_nonpos ht₀.le ht₁]
  rw [hq]
  nlinarith [mul_nonneg hM₀ (sub_nonneg.2 ht₁)]

/-- *The integral of the ratio over a ball.* In the setting of
{name}`TauCeti.Vortex.neg_log_norm_sq_le_mul_abs`, suppose $`0 < |h| \le 1` and
$`u = -\log |h|^2 \le M` everywhere, $`u` is continuous, and $`s_1 s_2 \ge 9 / 16` at distance at
least $`L \ge 0` from the $`n` points of {lean}`D`. Then over every ball $`B`,
$`\int_B u \le M n \pi L^2 + (16 / 9) (1 + M) \int |s_x - s_1 s_2|`: on the discs of radius
{lean}`L` about the points of {lean}`D` the integrand is at most {lean}`M`, and off them it is at
most $`(16 / 9) (1 + M) |s_x - s_1 s_2|`. -/
private theorem setIntegral_neg_log_norm_sq_le {D : Multiset ℂ} {h : ℂ → ℂ} {L M : ℝ}
    (hh : Continuous fun z ↦ -Real.log (‖h z‖ ^ 2)) (hh₀ : ∀ z, h z ≠ 0) (hh₁ : ∀ z, ‖h z‖ ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hL : 0 ≤ L) (hfar : ∀ z, (∀ a ∈ D, L ≤ ‖z - a‖) →
      9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)
    (hM : ∀ z, -Real.log (‖h z‖ ^ 2) ≤ M)
    (hq : Integrable fun z ↦
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|)
    (z₀ : ℂ) (R : ℝ) :
    ∫ z in Metric.ball z₀ R, -Real.log (‖h z‖ ^ 2) ≤ M * (Multiset.card D * (π * L ^ 2)) +
      16 / 9 * (1 + M) *
        ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| := by
  set q : ℂ → ℝ := fun z ↦
    |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|
  have hM₀ : 0 ≤ M := (neg_log_sq_norm_nonneg (hh₁ 0)).trans (hM 0)
  set N : Set ℂ := ⋃ a ∈ D.toFinset, Metric.ball a L
  have hNm : MeasurableSet N := (isOpen_biUnion fun a _ ↦ Metric.isOpen_ball).measurableSet
  have hNfin : volume N < ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun a _ ↦ measure_ball_lt_top)
  -- The discs have total area at most `n π L²`.
  have hN : volume.real N ≤ Multiset.card D * (π * L ^ 2) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simp only [Complex.volume_real_ball _ hL, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact Nat.cast_le.2 (Multiset.toFinset_card_le D)
  have hpt (z : ℂ) :
      -Real.log (‖h z‖ ^ 2) ≤ N.indicator (fun _ ↦ M) z + 16 / 9 * (1 + M) * q z := by
    by_cases hz : z ∈ N
    · rw [Set.indicator_of_mem hz]
      linarith [hM z, (by positivity : 0 ≤ 16 / 9 * (1 + M) * q z)]
    rw [Set.indicator_of_notMem hz, zero_add]
    refine neg_log_norm_sq_le_mul_abs (hh₀ z) (hh₁ z) (hα z) (hM z) (hfar z fun a ha ↦ ?_)
    simp only [N, Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hz
    simpa [dist_eq_norm] using hz a (Multiset.mem_toFinset.2 ha)
  have hiN : Integrable (N.indicator fun _ ↦ M) (volume.restrict (Metric.ball z₀ R)) :=
    ((integrableOn_const hNfin.ne).integrable_indicator hNm).restrict
  calc ∫ z in Metric.ball z₀ R, -Real.log (‖h z‖ ^ 2)
      ≤ ∫ z in Metric.ball z₀ R, (N.indicator (fun _ ↦ M) z + 16 / 9 * (1 + M) * q z) :=
        setIntegral_mono ((hh.continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall)
          (hiN.add (hq.const_mul _).restrict) hpt
    _ = volume.real (N ∩ Metric.ball z₀ R) * M +
          16 / 9 * (1 + M) * ∫ z in Metric.ball z₀ R, q z := by
        rw [integral_add hiN (hq.const_mul _).restrict, integral_indicator_const _ hNm,
          measureReal_restrict_apply hNm, smul_eq_mul, integral_const_mul]
    _ ≤ volume.real N * M + 16 / 9 * (1 + M) * ∫ z, q z :=
        add_le_add (mul_le_mul_of_nonneg_right
          (measureReal_mono Set.inter_subset_left hNfin.ne) hM₀)
          (mul_le_mul_of_nonneg_left (setIntegral_le_integral hq
            (.of_forall fun z ↦ abs_nonneg _)) (by positivity))
    _ ≤ M * (Multiset.card D * (π * L ^ 2)) + 16 / 9 * (1 + M) * ∫ z, q z := by
        rw [mul_comm _ M]
        gcongr

/-- *The mean-value step.* Let $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` with $`|h| \le 1` and
$`\Delta \log |h|^2 = (|h|^2 s_1 s_2 - s_1 - s_2 + 1) / 4`, where $`s = |\alpha|^2`, and write
$`u = -\log |h|^2 \ge 0`. Suppose the overlap $`(1 - s_1) (1 - s_2)` is at most {lean}`ε`
everywhere, $`s_1 s_2 \ge 9 / 16` at distance at least $`L \ge 0` from the $`n` points of {lean}`D`,
and $`u \le M`. Then, with $`S = 2 n L^2 + 1`,

$`u(z_0) \le M / 2 + (16 / 9) (1 + M) \int |s_x - s_1 s_2| / (\pi S) + \varepsilon S / 32`

at every point {lean}`z₀`. Indeed $`\Delta u \ge -\varepsilon / 4`, so the mean-value inequality on
the ball of radius $`\sqrt{S}` about {lean}`z₀`, of area $`\pi S`, bounds $`u z_0` by the average of
$`u` plus $`\varepsilon S / 32`. The discs of radius {lean}`L` about the points of {lean}`D` fill at
most half of the ball, so {name}`TauCeti.Vortex.setIntegral_neg_log_norm_sq_le` bounds that average.
-/
private theorem neg_log_norm_sq_le {D : Multiset ℂ} {h : ℂ → ℂ} {L M ε : ℝ}
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0) (hh₁ : ∀ z, ‖h z‖ ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hΔ : Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) = fun z ↦
      (‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) -
        ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4)
    (hover : ∀ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ≤ ε)
    (hL : 0 ≤ L) (hfar : ∀ z, (∀ a ∈ D, L ≤ ‖z - a‖) →
      9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)
    (hM : ∀ z, -Real.log (‖h z‖ ^ 2) ≤ M)
    (hq : Integrable fun z ↦
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|)
    (z₀ : ℂ) :
    -Real.log (‖h z₀‖ ^ 2) ≤ M / 2 + 16 / 9 * (1 + M) *
      (∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|) /
        (π * (2 * Multiset.card D * L ^ 2 + 1)) +
      ε * (2 * Multiset.card D * L ^ 2 + 1) / 32 := by
  set n : ℝ := (Multiset.card D : ℝ)
  set S : ℝ := 2 * n * L ^ 2 + 1
  set u : ℂ → ℝ := -fun z ↦ Real.log (‖h z‖ ^ 2)
  set I : ℝ := ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|
  have hR : √S ^ 2 = S := Real.sq_sqrt (by positivity)
  have hM₀ : 0 ≤ M := (neg_log_sq_norm_nonneg (hh₁ z₀)).trans (hM z₀)
  have hu : ContDiff ℝ 2 u := (hh.log_norm_sq ℝ hh₀).neg
  -- Since `|h| ≤ 1`, `Δ u = ((1 - |h|²) s₁ s₂ - (1 - s₁) (1 - s₂)) / 4 ≥ -ε / 4`.
  have hΔu (z : ℂ) : -(ε / 4) ≤ Δ u z := by
    rw [laplacian_neg, Pi.neg_apply, hΔ]
    have := hover z
    nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg _) (hh₁ z)))
      (by positivity : 0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)]
  have hmv := mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume) (x₀ := z₀) (R := √S)
    hu.contDiffOn hu.continuous.continuousOn fun z _ ↦ hΔu z
  have hball : volume.real (Metric.ball z₀ √S) = π * S := by
    rw [Complex.volume_real_ball z₀ (Real.sqrt_nonneg _), hR]
  have hint : ∫ z in Metric.ball z₀ √S, u z ≤ M * (n * (π * L ^ 2)) + 16 / 9 * (1 + M) * I :=
    setIntegral_neg_log_norm_sq_le hu.continuous hh₀ hh₁ hα hL hfar hM hq z₀ √S
  rw [Complex.finrank_real_complex, hball, hR, Nat.cast_ofNat] at hmv
  -- The discs cover at most half of the ball: `M n π L² ≤ π S M / 2`. Divide by `π S`.
  have hπS : 0 < π * S := by positivity
  have hdisc : M * (n * (π * L ^ 2)) ≤ π * S * (M / 2) := by
    simp only [S]; nlinarith [Real.pi_pos]
  have hX : 16 / 9 * (1 + M) * I / (π * S) * (π * S) = 16 / 9 * (1 + M) * I :=
    div_mul_cancel₀ _ hπS.ne'
  have hkey : π * S * u z₀ ≤ π * S * (M / 2 + 16 / 9 * (1 + M) * I / (π * S) + ε * S / 32) := by
    linarith
  exact le_of_mul_le_mul_left hkey hπS

/-- *Absorbing the supremum.* Let $`\alpha_x = h \alpha_{y_1} \alpha_{y_2}` with {lean}`h`
continuous, $`0 < |h| \le 1` and $`\log |h|^2 \to 0` at infinity, and suppose that every bound $`M`
of $`u = -\log |h|^2` satisfies $`u \le M / 2 + A (1 + M) \varepsilon + B \varepsilon` everywhere,
with $`B \ge 0` and $`\varepsilon > 0`. Then
$`(1 - 4 (A + B) \varepsilon) |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \le |\alpha_x|^2`. Indeed, for the
supremum $`M` of $`u`, the hypothesis gives $`M \le 4 (A + B) \varepsilon` when
$`A \varepsilon \le 1 / 4`, and $`|h|^2 = e^{-u} \ge 1 - M`; when $`A \varepsilon > 1 / 4` the left
side is nonpositive. -/
private theorem one_sub_mul_mul_le_sq_norm_sectionValue {h : ℂ → ℂ} {A B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hh : Continuous h) (hh₀ : ∀ z, h z ≠ 0)
    (hh₁ : ∀ z, ‖h z‖ ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hlim : Tendsto (fun z ↦ Real.log (‖h z‖ ^ 2)) (cocompact ℂ) (𝓝 0))
    (hstep : ∀ M, (∀ z, -Real.log (‖h z‖ ^ 2) ≤ M) →
      ∀ z, -Real.log (‖h z‖ ^ 2) ≤ M / 2 + A * (1 + M) * ε + B * ε) (z : ℂ) :
    (1 - 4 * (A + B) * ε) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
      ‖sectionValue x z‖ ^ 2 := by
  set u : ℂ → ℝ := fun z ↦ -Real.log (‖h z‖ ^ 2)
  have ht₀ (z : ℂ) : 0 < ‖h z‖ ^ 2 := by have := hh₀ z; positivity
  have hu₀ (z : ℂ) : 0 ≤ u z := neg_log_sq_norm_nonneg (hh₁ z)
  -- `u` is continuous and tends to zero at infinity, so it has a finite supremum `M ≥ 0`.
  have hbdd : BddAbove (Set.range u) := by
    let g : ZeroAtInftyContinuousMap ℂ ℝ :=
      ⟨⟨u, ((hh.norm.pow 2).log fun z ↦ (ht₀ z).ne').neg⟩,
        by simpa only [neg_zero] using hlim.neg⟩
    exact g.isBounded_range.bddAbove
  set M : ℝ := ⨆ z, u z
  have hM (z : ℂ) : u z ≤ M := le_ciSup hbdd z
  have hM₀ : 0 ≤ M := (hu₀ z).trans (hM z)
  have hMle : M ≤ M / 2 + A * (1 + M) * ε + B * ε := ciSup_le (hstep M hM)
  have hs : 0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by positivity
  rcases le_or_gt (A * ε) (1 / 4) with hAε | hAε
  · -- Then `M ≤ 4 (A + B) ε`, and `|α_x|² = e^(-u) s₁ s₂ ≥ (1 - M) s₁ s₂` with `s = |α|²`.
    have hMε : M ≤ 4 * (A + B) * ε := by nlinarith
    have ht : 1 - 4 * (A + B) * ε ≤ ‖h z‖ ^ 2 := by
      have h₁ := Real.add_one_le_exp (-u z)
      rw [neg_neg, Real.exp_log (ht₀ z)] at h₁
      linarith [hM z]
    rw [hα z, norm_mul, norm_mul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right ht hs
  · -- Otherwise `1 - 4 (A + B) ε < 0` and the bound is trivial.
    have h₁ : 1 - 4 * (A + B) * ε ≤ 0 := by nlinarith [mul_nonneg hB hε.le]
    exact (mul_nonpos_of_nonpos_of_nonneg h₁ hs).trans (by positivity)

/-- *Uniform relative comparison of a vortex with its separated clusters.* For all degrees
{lean}`m₁` and {lean}`m₂` and every rate $`0 \le c < 1 / 2` there is a constant $`K` with the
following property. Let $`y_1` and $`y_2` be smooth plane vortices with the degree-{lean}`m₁` and
degree-{lean}`m₂` end framings and zero divisors $`D_1` and $`D_2`, let $`x` be a $`C^2` vortex with
$`|\alpha| \to 1` at infinity and zero divisor $`D_1 + D_2`, and suppose every zero of $`D_1` is at
distance at least $`\delta` from every zero of $`D_2`. Then at every point

$`(1 - K \exp (-(c \delta))) |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \le |\alpha_x|^2`.

Together with $`|\alpha_x| \le |\alpha_{y_1}| |\alpha_{y_2}|`
({name}`TauCeti.Vortex.norm_sectionValue_le_mul_of_add`), this says that $`|\alpha_x|^2` is the
product $`|\alpha_{y_1}|^2 |\alpha_{y_2}|^2` up to a factor exponentially close to one, also near
the zeros, where both sides vanish. The constant depends only on {lean}`m₁`, {lean}`m₂` and
{lean}`c`, not on the vortices or on the positions of their zeros. -/
theorem exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        (1 - K * Real.exp (-(c * δ))) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
          ‖sectionValue x z‖ ^ 2 := by
  obtain ⟨KI, hKI⟩ := exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨Kg, hKg⟩ := exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp m₁ m₂ hc₀ hc
  set L : ℝ := max √(m₁ * (16 * m₁ + 1) / (1 / 4)) √(m₂ * (16 * m₂ + 1) / (1 / 4))
  set S : ℝ := 2 * ((m₁ + m₂ : ℕ) : ℝ) * L ^ 2 + 1
  set A : ℝ := 16 / 9 * max KI 0 / (π * S)
  set B : ℝ := max Kg 0 * S / 32
  refine ⟨4 * (A + B), fun x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ δ hδ z ↦ ?_⟩
  set ε : ℝ := Real.exp (-(c * δ))
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  obtain ⟨h, hh, hh₀, hh₁, hα, hlim, hΔ⟩ := exists_ratio_of_add hx hy₁' hy₂' hxsol hy₁sol hy₂sol
    hxlim hy₁lim hy₂lim hD hD₁ hD₂
  -- The inputs of the mean-value step: the pointwise overlap bound, `s₁ s₂ ≥ 9 / 16` away from
  -- the zeros, and the `L¹` bound.
  have hover (z : ℂ) : (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ≤
      max Kg 0 * ε :=
    (hKg y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfar (z : ℂ) (hz : ∀ a ∈ D₁ + D₂, L ≤ ‖z - a‖) :
      9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by
    have h₁ := three_div_four_lt_sq_norm_sectionValue hy₁ hy₁sol hframe₁ hD₁ (le_max_left _ _)
      fun a ha ↦ hz a (Multiset.mem_add.2 (Or.inl ha))
    have h₂ := three_div_four_lt_sq_norm_sectionValue hy₂ hy₂sol hframe₂ hD₂ (le_max_right _ _)
      fun a ha ↦ hz a (Multiset.mem_add.2 (Or.inr ha))
    nlinarith
  have hI : (∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|) ≤
      max KI 0 * ε :=
    (hKI x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ hδ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hcard : (Multiset.card (D₁ + D₂) : ℝ) = ((m₁ + m₂ : ℕ) : ℝ) := by
    rw [Multiset.card_add, hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁,
      hD₂.card_eq_of_tendsto_mul_inv_pow hframe₂]
  -- The mean-value step bounds `u = -log |h|²` by `M / 2 + A (1 + M) ε + B ε` for every bound `M`.
  refine one_sub_mul_mul_le_sq_norm_sectionValue (by positivity) (Real.exp_pos _)
    hh.continuous hh₀ hh₁ hα hlim (fun M hM z₀ ↦ ?_) z
  have hM₀ : 0 ≤ M := (neg_log_sq_norm_nonneg (hh₁ z₀)).trans (hM z₀)
  have h₀ := neg_log_norm_sq_le hh hh₀ hh₁ hα hΔ hover (le_max_of_le_left (Real.sqrt_nonneg _))
    hfar hM (integrable_sq_norm_sectionValue_sub_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hxlim
      hy₁lim hy₂lim).abs z₀
  rw [hcard] at h₀
  calc -Real.log (‖h z₀‖ ^ 2) ≤ _ := h₀
    _ ≤ M / 2 + 16 / 9 * (1 + M) * (max KI 0 * ε) / (π * S) + max Kg 0 * ε * S / 32 := by
        refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hI ?_) (by positivity))) le_rfl
        linarith
    _ = M / 2 + A * (1 + M) * ε + B * ε := by simp only [A, B]; ring

/-- *Uniform pointwise comparison of a vortex with its separated clusters.* For all degrees
{lean}`m₁` and {lean}`m₂` and every rate $`0 \le c < 1 / 2` there is a constant $`K` with the
following property. Let $`y_1` and $`y_2` be smooth plane vortices with the degree-{lean}`m₁` and
degree-{lean}`m₂` end framings and zero divisors $`D_1` and $`D_2`, let $`x` be a $`C^2` vortex with
$`|\alpha| \to 1` at infinity and zero divisor $`D_1 + D_2`, and suppose every zero of $`D_1` is at
distance at least $`\delta` from every zero of $`D_2`. Then at every point

$`\bigl| |\alpha_x|^2 - |\alpha_{y_1}|^2 |\alpha_{y_2}|^2 \bigr| \le K \exp (-(c \delta))`.

This is the uniform counterpart of the $`L^1` comparison
{name}`TauCeti.Vortex.exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`. The constant
depends only on {lean}`m₁`, {lean}`m₂` and {lean}`c`, not on the vortices or on the positions of
their zeros. -/
theorem exists_abs_sq_norm_sectionValue_sub_mul_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ := exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue m₁ m₂ hc₀ hc
  refine ⟨max K 0, fun x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁
    hD₂ δ hδ z ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hlow := hK x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ
    hδ z
  have hup := pow_le_pow_left₀ (norm_nonneg _) (norm_sectionValue_le_mul_of_add hx hy₁' hy₂' hxsol
    hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD hD₁ hD₂ z) 2
  rw [mul_pow] at hup
  -- `|α_{y₁}|² |α_{y₂}|² - |α_x|² ≤ K ε |α_{y₁}|² |α_{y₂}|² ≤ max K 0 ε`, as `|α_{y_i}| ≤ 1`.
  have hs := sq_norm_sectionValue_mul_sq_norm_sectionValue_le_one hy₁' hy₂' hy₁sol hy₂sol hy₁lim
    hy₂lim z
  have hε : 0 ≤ max K 0 * Real.exp (-(c * δ)) := by positivity
  rw [abs_of_nonpos (sub_nonpos.2 hup)]
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos (-(c * δ))).le,
    mul_le_mul_of_nonneg_left hs hε, mul_nonneg hε (by positivity :
      0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)]

end Pointwise

end TauCeti.Vortex
