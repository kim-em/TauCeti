/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Curve.Circle.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Scale
import scripts.DocRoles

set_option doc.verso true

/-!
# The generalized winding number of a circle: $`1` at the centre, $`0` outside

For the counterclockwise circle {forward_lean}`circleMap c R` traversed over $`[0, 2\pi]`, this file
evaluates the generalized winding number {name}`TauCeti.Contour.windingNumber` (Hungerbühler–Wasem
Def 2.1) at two kinds of points:

* at every *interior* point $`w` — one with $`\operatorname{dist}(w, c) < R` — the winding number is
  $`1`
  ({forward (full := TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt)}`windingNumber_circleMap_eq_one_of_dist_lt`),
  in particular at the *centre* $`c`
  ({forward (full := TauCeti.Contour.windingNumber_circleMap_center_eq_one)}`windingNumber_circleMap_center_eq_one`),
  and
* at every *exterior* point $`w` — one with $`R < \operatorname{dist}(w, c)` — it is $`0`
  ({forward (full := TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist)}`windingNumber_circleMap_eq_zero_of_lt_dist`).

Together these are the normalization $`n_c(\text{circle}) = 1` and its companion "$`n` is $`0`
outside". They upgrade the raw index-integral value
{forward (full := TauCeti.Contour.windingNumber_circle)}`windingNumber_circle` to statements about
the {forward_lean (ns := TauCeti.Contour)}`windingNumber` _definition_, connecting the
principal-value packaging to the elementary circle computation and to Mathlib's disc Cauchy theory.

The exterior value rests on a fact Mathlib records as missing: the Cauchy-kernel integral
$`\oint_{C(c,R)} dz/(z - w)` for $`w` _outside_ the closed disc is not among the explicit formulas
{name}`circleIntegral.integral_sub_zpow_of_undef`, {name}`circleIntegral.integral_sub_zpow_of_ne`
and {name}`circleIntegral.integral_sub_inv_of_mem_ball` (Mathlib's module docstring notes the case
$`|w - c| > R` is deferred to Cauchy's theorem). We supply it here as
{forward (full := TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist)}`circleIntegral_sub_inv_eq_zero_of_lt_dist`,
obtained from {name}`DiffContOnCl.circleIntegral_eq_zero`: for $`w` off the closed disc,
$`z \mapsto (z - w)^{-1}` is holomorphic across the whole disc, so its circle integral vanishes.

## Main results

* {forward}`TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist` — the exterior Cauchy-kernel
  circle integral $`\oint_{C(c,R)} (z - w)^{-1} = 0` for $`R < \operatorname{dist}(w, c)`.
* {forward}`TauCeti.Contour.windingNumber_circleMap_eq_circleIntegral` — off the circle, the
  generalized winding number is $`(2\pi i)^{-1}` times the ordinary Cauchy-kernel circle integral.
* {forward}`TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt` — $`n_w(\text{circle}) = 1`
  for any $`w` inside the disc.
* {forward}`TauCeti.Contour.indexIntegral_arc_interval` and
  {forward}`TauCeti.Contour.indexIntegral_arc` — the normalized index integral of a circular arc
  about its centre, $`(b - a) / 2\pi` and $`\alpha / 2\pi`, with the specialization
  {forward (full := TauCeti.Contour.windingNumber_circle)}`windingNumber_circle` (the full circle,
  $`1`). The two values the valence formula names by their points,
  {name (scope := "TauCeti.Analysis.Contour.ModelSector.Winding")}`TauCeti.Contour.windingNumber_at_i`
  and
  {name (scope := "TauCeti.Analysis.Contour.ModelSector.Winding")}`TauCeti.Contour.windingNumber_at_rho`,
  are in {module -checked}`TauCeti.Analysis.Contour.ModelSector.Winding`.
* {forward}`TauCeti.Contour.cauchyPVExistsAt_circleMap_comp_affine` — the index principal value of
  an affinely reparametrised circle exists.
* {forward}`TauCeti.Contour.windingNumber_circleMap_center` — an arc about its own centre has
  winding $`(b - a) / 2\pi`, its angular extent, with the two specializations
  {forward}`TauCeti.Contour.windingNumber_circleMap_center_eq_one` ($`n_c(\text{circle}) = 1`, over
  $`[0, 2\pi]`) and {forward}`TauCeti.Contour.windingNumber_circleMap_center_eq_half`
  ($`n_c(\text{semicircle}) = \tfrac{1}{2}`, over $`[0, \pi]`).
* {forward}`TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist` — $`n_w(\text{circle}) = 0`
  for $`w` outside the disc.
* {forward}`TauCeti.Contour.windingNumber_const_mul_exp` — for $`c \ne 0` and $`k : \mathbb{Z}`, the
  harmonic loop $`t \mapsto c \exp(2\pi i k t)` on $`[0, 1]` has winding number $`k` about $`0`.
* {forward}`TauCeti.Contour.integral_circleMap_index_arcs_eq` and
  {forward}`TauCeti.Contour.integral_circleMap_index_lower_arc` — about a point inside the circle,
  the index integrals over $`[0, \pi]` and $`[\pi, 2\pi]` add up to $`2\pi i`, and the one over the
  lower semicircle, about a point above the centre's horizontal line, is
  $`\log (c + R - s) - \log (c - R - s)`.
* {forward}`TauCeti.Contour.integral_circleMap_index_add_two_pi` — about a point inside the circle,
  the index integral over any interval $`[\alpha, \alpha + 2\pi]` is $`2\pi i`.

## Provenance

The arc index-integral material
({forward (full := TauCeti.Contour.indexIntegral_arc_interval)}`indexIntegral_arc_interval`,
{forward (full := TauCeti.Contour.indexIntegral_arc)}`indexIntegral_arc` and their specialization
{forward (full := TauCeti.Contour.windingNumber_circle)}`windingNumber_circle`) was migrated and
adapted from the AINTLIB LeanModularForms project (file ForMathlib/HungerbuhlerWasem/Crossing.lean),
specialised to the raw-function ($`\gamma : \mathbb{R} \to \mathbb{C}` on $`[a, b]`) design used
here.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

noncomputable section

open Complex Metric MeasureTheory Set

open scoped Interval

namespace TauCeti.Contour

/-- *The circular-arc index integral* (Hungerbühler–Wasem (2.4)), on an arbitrary angular interval.
For the circular arc $`\gamma(\theta) = z_0 + r e^{i\theta}` about its centre {lean}`z₀`, traversed
over $`[a, b]`, the normalized index integral is the signed angular extent over $`2\pi`:
$`(2\pi i)^{-1} \int_a^b \frac{\gamma'}{\gamma - z_0}\, d\theta = (b - a) / 2\pi`. The centre is off
the arc, so the integrand $`\gamma' / (\gamma - z_0)` is constantly $`i` and the value is
elementary. This is the general arbitrary-interval statement; {forward}`indexIntegral_arc`
($`a = 0`) and {forward}`windingNumber_circle` are derived from it. -/
theorem indexIntegral_arc_interval {z₀ : ℂ} {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in a..b, deriv (circleMap z₀ r) θ / (circleMap z₀ r θ - z₀)
      = ((b - a : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) := by
  have hint : ∀ θ : ℝ, deriv (circleMap z₀ r) θ / (circleMap z₀ r θ - z₀) = Complex.I := by
    intro θ
    have hne : circleMap (0 : ℂ) r θ ≠ 0 := circleMap_ne_center hr
    rw [deriv_circleMap, circleMap_sub_center, mul_comm (circleMap 0 r θ) Complex.I,
      mul_div_assoc, div_self hne, mul_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp_rw [hint]
  rw [intervalIntegral.integral_const, Complex.real_smul]
  field_simp

/-- *The normalized index integral of a circular arc* (Hungerbühler–Wasem (2.4)). The arc
$`\gamma(\theta) = z_0 + r e^{i\theta}` about its centre {lean}`z₀`, traversed over $`[0, \alpha]`,
has normalized index integral
$`(2\pi i)^{-1} \int_0^\alpha \frac{\gamma'}{\gamma - z_0}\, d\theta = \alpha / 2\pi`: an arc of
_signed_ angular extent {lean}`α` contributes generalized winding number $`\alpha/2\pi`. For
$`0 \le \alpha` the traversal is counterclockwise; for $`\alpha < 0` the interval $`[0, \alpha]` is
reversed, the arc runs clockwise, and the contribution is negative.

The $`\alpha = 2\pi` specialization is {forward}`windingNumber_circle`; the $`\alpha = \pi` and
$`\alpha = \pi/3` values the valence formula names by their points are
{name (scope := "TauCeti.Analysis.Contour.ModelSector.Winding")}`TauCeti.Contour.windingNumber_at_i`
and
{name (scope := "TauCeti.Analysis.Contour.ModelSector.Winding")}`TauCeti.Contour.windingNumber_at_rho`,
in {module -checked}`TauCeti.Analysis.Contour.ModelSector.Winding`.

This single arc is not the closed model-sector curve, whose winding number is
{name (scope := "TauCeti.Analysis.Contour.ModelSector.Closed")}`TauCeti.Contour.windingNumber_closedModelSector`
in {module -checked}`TauCeti.Analysis.Contour.ModelSector.Closed`. -/
theorem indexIntegral_arc {z₀ : ℂ} {r : ℝ} (hr : r ≠ 0) (α : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..α, deriv (circleMap z₀ r) θ / (circleMap z₀ r θ - z₀)
      = (α : ℂ) / (2 * (Real.pi : ℂ)) := by
  rw [indexIntegral_arc_interval hr]
  push_cast
  ring

/-- *A full circle ($`[0, 2\pi]`) has winding number $`1`* — the closed-curve normalization, the
$`[0, 2\pi]` specialization of {name}`indexIntegral_arc` ($`2\pi / 2\pi = 1`). Its value also
follows from Mathlib's {name}`circleIntegral.integral_sub_center_inv`; this is the
raw-index-integral form of that normalization. -/
theorem windingNumber_circle {c : ℂ} {r : ℝ} (hr : r ≠ 0) : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c r) θ / (circleMap c r θ - c)
      = 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [indexIntegral_arc hr]
  push_cast
  field_simp


/-- *The exterior Cauchy-kernel circle integral vanishes.* For a point {lean}`w` strictly outside
the closed disc of radius $`R \ge 0` about {lean}`c` ({lean}`R < dist w c`), the integral of the
Cauchy kernel $`(z - w)^{-1}` around the circle is $`0`. On the closed disc the kernel is
holomorphic (its only singularity {lean}`w` lies outside), so
{name}`DiffContOnCl.circleIntegral_eq_zero` applies. Mathlib's
{name}`circleIntegral.integral_sub_inv_of_mem_ball` covers the _interior_ case (value $`2\pi i`) but
leaves this exterior case to Cauchy's theorem, which is exactly this argument. -/
theorem circleIntegral_sub_inv_eq_zero_of_lt_dist {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : R < dist w c) : (∮ z in C(c, R), (z - w)⁻¹) = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z => (z - w)⁻¹) ({w}ᶜ) := by
    intro z hz
    have hzw : z ≠ w := by simpa using hz
    exact ((differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr hzw)).differentiableWithinAt
  have hsub : closedBall c R ⊆ ({w}ᶜ) := by
    intro z hz
    have hzc : dist z c ≤ R := mem_closedBall.mp hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact absurd hzc (not_le.mpr hw)
  exact (hdiff.diffContOnCl_ball hsub).circleIntegral_eq_zero hR

/-- Off the circle, the generalized winding number of {lean}`circleMap c R` over $`[0, 2\pi]` about
{lean}`w` is the ordinary Cauchy-kernel circle integral, normalized by $`(2\pi i)^{-1}`. The
avoidance hypothesis ({forward_lean}`circleMap c R θ ≠ w` for all $`\theta`) collapses the principal
value in {name}`windingNumber` to the ordinary integral, which is $`\oint_{C(c,R)} (z - w)^{-1}` up
to the commutativity of the integrand's product. -/
theorem windingNumber_circleMap_eq_circleIntegral {c w : ℂ} {R : ℝ}
    (havoid : ∀ θ, circleMap c R θ ≠ w) :
    windingNumber (circleMap c R) 0 (2 * Real.pi) w
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(c, R), (z - w)⁻¹ := by
  have hcont : ContinuousOn (circleMap c R) (Set.uIcc 0 (2 * Real.pi)) :=
    (continuous_circleMap c R).continuousOn
  have hderiv : Continuous (fun θ => deriv (circleMap c R) θ) :=
    Complex.continuous_deriv_circleMap c R
  have hint : IntervalIntegrable
      (fun t => (circleMap c R t - w)⁻¹ * deriv (circleMap c R) t) MeasureTheory.volume
      0 (2 * Real.pi) :=
    intervalIntegrable_inv_sub_mul_deriv hcont (fun t _ => havoid t)
      (hderiv.intervalIntegrable _ _)
  rw [windingNumber_eq_integral_of_avoidance hcont (fun t _ => havoid t) hint]
  congr 1
  simp only [circleIntegral, smul_eq_mul]
  exact intervalIntegral.integral_congr fun θ _ => mul_comm _ _

/-- *$`n_w(\text{circle}) = 1` inside the disc* — the interior value at an arbitrary point. For a
point {lean}`w` strictly inside the disc ({lean}`dist w c < R`, so $`0 < R`), the generalized
winding number of the counterclockwise circle {lean}`circleMap c R` over $`[0, 2\pi]` about
{lean}`w` is $`1`: the kernel integral $`\oint_{C(c,R)} (z - w)^{-1}` is $`2\pi i` by
{name}`circleIntegral.integral_sub_inv_of_mem_ball`, and the $`(2\pi i)^{-1}` normalization of
{name}`windingNumber_circleMap_eq_circleIntegral` cancels it to $`1`. -/
theorem windingNumber_circleMap_eq_one_of_dist_lt {c w : ℂ} {R : ℝ} (hw : dist w c < R) :
    windingNumber (circleMap c R) 0 (2 * Real.pi) w = 1 := by
  have havoid : ∀ θ, circleMap c R θ ≠ w := fun θ => circleMap_ne_mem_ball (mem_ball.mpr hw) θ
  rw [windingNumber_circleMap_eq_circleIntegral havoid,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr hw)]
  exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero

/-- *The index principal value of an affinely reparametrised circle exists.* The curve
{lean}`fun t : ℝ => circleMap c R (m * t + s)` stays at distance $`|R|` from {lean}`c`, so for
$`R \ne 0` the principal value about {lean}`c` is the ordinary integral. At $`R = 0` the curve is
constant at {lean}`c`, every truncated integrand is identically zero, and the principal value exists
(and is $`0`) for that reason instead. This is the shared construction behind the arc pieces of the
model sector and of the half-disc worked example. -/
theorem cauchyPVExistsAt_circleMap_comp_affine {c : ℂ} {R : ℝ} (m s a b : ℝ) :
    CauchyPVExistsAt (circleMap c R ∘ fun t : ℝ => m * t + s) a b (fun z => (z - c)⁻¹) c := by
  rcases eq_or_ne R 0 with rfl | hR
  · -- The curve never leaves `c`, so `‖γ t - c‖ > ε` fails for every `ε > 0`.
    refine CauchyPVExistsAt.intro (L := 0) (hasCauchyPVAt_iff.mpr ⟨?_, ?_⟩)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : (0 : ℝ) < ε := Set.mem_Ioi.mp hε
      simp [not_lt.mpr hεpos.le]
    · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : (0 : ℝ) < ε := Set.mem_Ioi.mp hε
      simp [not_lt.mpr hεpos.le]
  have havoid : ∀ t ∈ Set.uIcc a b, (circleMap c R ∘ fun t : ℝ => m * t + s) t ≠ c :=
    fun _ _ => circleMap_ne_center hR
  have hcont : ContinuousOn (circleMap c R ∘ fun t : ℝ => m * t + s) (Set.uIcc a b) :=
    ((continuous_circleMap c R).comp (by fun_prop)).continuousOn
  have hderiv_circle : ContinuousOn (deriv (circleMap c R))
      ((fun t : ℝ => m * t + s) '' Set.uIcc a b) :=
    (Complex.continuous_deriv_circleMap c R).continuousOn
  have hderiv : ContinuousOn (deriv (circleMap c R ∘ fun t : ℝ => m * t + s)) (Set.uIcc a b) :=
    continuousOn_deriv_comp_reparam (φ' := fun _ => m)
      (fun t _ => by
        simpa using (_root_.HasDerivAt.const_mul m (hasDerivAt_id t)).add_const s)
      continuousOn_const (fun u _ => differentiable_circleMap c R u) hderiv_circle
  exact cauchyPVExistsAt_of_avoidance hcont havoid
    (intervalIntegrable_inv_sub_mul_deriv hcont havoid hderiv.intervalIntegrable)

/-- *The winding number of a circular arc about its own centre is its angular extent over $`2\pi`.*
For $`R \ne 0`, the generalized winding number of {lean}`circleMap c R` over $`[a, b]` about
{lean}`c` is $`(b - a) / 2\pi`. The curve misses its centre ({name}`circleMap_ne_center`), so the
principal value in {name}`windingNumber` collapses to the ordinary index integral, which is
{name}`indexIntegral_arc_interval`. This is the {name}`windingNumber`-definition form of that raw
index-integral computation. -/
@[simp]
theorem windingNumber_circleMap_center {c : ℂ} {R : ℝ} (hR : R ≠ 0) (a b : ℝ) :
    windingNumber (circleMap c R) a b c = ((b - a : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) := by
  have hcont : ContinuousOn (circleMap c R) (Set.uIcc a b) :=
    (continuous_circleMap c R).continuousOn
  have hderiv : Continuous (fun θ => deriv (circleMap c R) θ) :=
    Complex.continuous_deriv_circleMap c R
  have havoid : ∀ θ, circleMap c R θ ≠ c := fun _ => circleMap_ne_center hR
  have hint : IntervalIntegrable
      (fun t => (circleMap c R t - c)⁻¹ * deriv (circleMap c R) t) MeasureTheory.volume a b :=
    intervalIntegrable_inv_sub_mul_deriv hcont (fun t _ => havoid t)
      (hderiv.intervalIntegrable _ _)
  rw [windingNumber_eq_integral_of_avoidance hcont (fun t _ => havoid t) hint,
    ← indexIntegral_arc_interval (z₀ := c) hR a b]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => inv_mul_eq_div _ _

/-- *$`n_c(\text{circle}) = 1`* — the closed-curve normalization at the centre. The generalized
winding number of the counterclockwise circle {lean}`circleMap c R` ($`R \ne 0`) over $`[0, 2\pi]`
about its centre {lean}`c` is $`1`, the interior value. This is the $`[0, 2\pi]` specialization of
{name}`windingNumber_circleMap_center` ($`2\pi / 2\pi = 1`); it reconciles with
{name}`circleIntegral.integral_sub_center_inv`. Unlike
{name}`windingNumber_circleMap_eq_one_of_dist_lt`, this covers a negative radius {lean}`R` as well.
-/
theorem windingNumber_circleMap_center_eq_one {c : ℂ} {R : ℝ} (hR : R ≠ 0) :
    windingNumber (circleMap c R) 0 (2 * Real.pi) c = 1 := by
  rw [windingNumber_circleMap_center hR]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [sub_zero]
  field_simp
/-- *$`n_c(\text{semicircle}) = \tfrac{1}{2}` at the centre*, the $`[0, \pi]` specialization of
{name}`windingNumber_circleMap_center`.

This is one of the two ingredients of a half-disc contour computation: the arc about the point
supplies $`\tfrac{1}{2}`, and
{name (scope := "TauCeti.Analysis.Contour.Winding.Number.Segment.Basic")}`TauCeti.Contour.windingNumber_eq_zero_segment`
supplies $`0` for a diameter _through_ it. The combined contour, and the additivity argument
assembling the two, are not established here. -/
theorem windingNumber_circleMap_center_eq_half {c : ℂ} {R : ℝ} (hR : R ≠ 0) :
    windingNumber (circleMap c R) 0 Real.pi c = 1 / 2 := by
  rw [windingNumber_circleMap_center hR]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [sub_zero]
  field_simp

/-- *$`n_w(\text{circle}) = 0` outside the disc* — the "$`n` is $`0` outside" companion to the
centre normalization. For a point {lean}`w` strictly outside the closed disc ({lean}`R < dist w c`,
with $`R \ge 0`), the generalized winding number of {lean}`circleMap c R` over $`[0, 2\pi]` about
{lean}`w` vanishes: the kernel is holomorphic across the disc, so the Cauchy-kernel circle integral
is $`0`. -/
theorem windingNumber_circleMap_eq_zero_of_lt_dist {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : R < dist w c) : windingNumber (circleMap c R) 0 (2 * Real.pi) w = 0 := by
  have havoid : ∀ θ, circleMap c R θ ≠ w := fun θ =>
    ne_of_mem_of_not_mem (circleMap_mem_closedBall c hR θ)
      (fun h => absurd (mem_closedBall.mp h) (not_le.mpr hw))
  rw [windingNumber_circleMap_eq_circleIntegral havoid,
    circleIntegral_sub_inv_eq_zero_of_lt_dist hR hw, mul_zero]

/-- For $`c \ne 0` and $`k : \mathbb{Z}`, the harmonic loop $`t \mapsto c \exp(2\pi i k t)` on
$`[0, 1]` has generalized winding number {lean}`k` about $`0`. -/
theorem windingNumber_const_mul_exp {c : ℂ} (hc : c ≠ 0) (k : ℤ) :
    windingNumber (fun t : ℝ => c * Complex.exp (2 * Real.pi * Complex.I * k * t)) 0 1 0 = k := by
  have hcurve :
      (fun t : ℝ => c * Complex.exp (2 * Real.pi * Complex.I * k * t)) =
        fun t : ℝ => c * (circleMap 0 1 ∘ fun s : ℝ => (2 * Real.pi * k) * s + 0) t := by
    ext t
    simp only [Function.comp_apply, circleMap, zero_add, Complex.ofReal_one, one_mul]
    congr 2
    push_cast
    ring
  have hscale :
      windingNumber
          (fun t : ℝ => c * (circleMap 0 1 ∘ fun s : ℝ => (2 * Real.pi * k) * s + 0) t) 0 1 0 =
        windingNumber (circleMap 0 1 ∘ fun s : ℝ => (2 * Real.pi * k) * s + 0) 0 1 0 := by
    simpa only [mul_zero] using
      windingNumber_const_mul (γ := circleMap 0 1 ∘ fun s : ℝ => (2 * Real.pi * k) * s + 0)
        (a := 0) (b := 1) (z₀ := 0) hc
  rw [hcurve, hscale,
    windingNumber_comp_mul_add,
    windingNumber_circleMap_center one_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

section InteriorArcs

variable {c : ℂ} {R : ℝ}

/-- *The two half-arcs of a circle carry the full index integral.* About a point {lean}`s` strictly
inside the circle of radius {lean}`R` centred at {lean}`c`, the index integrals over $`[0, \pi]` and
$`[\pi, 2\pi]` of the circle parametrisation add up to $`2\pi i`: this is the winding number $`1` of
the full circle, split at $`\pi`. -/
theorem integral_circleMap_index_arcs_eq {s : ℂ} (hs : dist s c < R) :
    (∫ θ in (0 : ℝ)..Real.pi, (circleMap c R θ - s)⁻¹ * deriv (circleMap c R) θ) +
      (∫ θ in Real.pi..(2 * Real.pi), (circleMap c R θ - s)⁻¹ * deriv (circleMap c R) θ)
      = 2 * (Real.pi : ℂ) * Complex.I := by
  have hpi := Real.pi_pos
  have hsball : s ∈ Metric.ball c R := Metric.mem_ball.mpr hs
  have havoidC : ∀ θ : ℝ, circleMap c R θ ≠ s := fun θ => circleMap_ne_mem_ball hsball θ
  have hintC : IntervalIntegrable
      (fun θ => (circleMap c R θ - s)⁻¹ * deriv (circleMap c R) θ) volume 0 (2 * Real.pi) :=
    intervalIntegrable_inv_sub_mul_deriv (continuous_circleMap c R).continuousOn
      (fun t _ => havoidC t) ((Complex.continuous_deriv_circleMap c R).intervalIntegrable _ _)
  have hsubC₁ : uIcc (0 : ℝ) Real.pi ⊆ uIcc (0 : ℝ) (2 * Real.pi) := by
    rw [uIcc_of_le hpi.le, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsubC₂ : uIcc Real.pi (2 * Real.pi) ⊆ uIcc (0 : ℝ) (2 * Real.pi) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hpi.le le_rfl
  rw [intervalIntegral.integral_add_adjacent_intervals (hintC.mono_set hsubC₁)
    (hintC.mono_set hsubC₂)]
  have h := circleIntegral.integral_sub_inv_of_mem_ball (c := c) (w := s) (R := R) hsball
  simpa [circleIntegral, smul_eq_mul, mul_comm] using h

/-- *Any full turn carries the full index integral.* About a point {lean}`s` strictly inside the
circle of radius {lean}`R` centred at {lean}`c`, the index integral of the circle parametrisation
over any interval $`[\alpha, \alpha + 2\pi]` is $`2\pi i`. -/
theorem integral_circleMap_index_add_two_pi {s : ℂ} (hs : dist s c < R) (α : ℝ) :
    ∫ θ in α..α + 2 * Real.pi, (circleMap c R θ - s)⁻¹ * deriv (circleMap c R) θ =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hper : Function.Periodic (fun θ => (circleMap c R θ - s)⁻¹ * deriv (circleMap c R) θ)
      (2 * Real.pi) := fun θ => by
    simp only [deriv_circleMap, periodic_circleMap c R θ, periodic_circleMap 0 R θ]
  rw [hper.intervalIntegral_add_eq α 0, zero_add,
    ← circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball.mpr hs), circleIntegral]
  simp only [smul_eq_mul, mul_comm]

/-- The index integral over the lower semicircle about a point strictly above the centre's
horizontal line is {lean}`log (c + R - s) - log (c - R - s)`. -/
theorem integral_circleMap_index_lower_arc {s : ℂ} (hR : 0 ≤ R) (him : c.im < s.im) :
    (∫ θ in Real.pi..(2 * Real.pi), (circleMap c R θ - s)⁻¹ * deriv (circleMap c R) θ)
      = Complex.log (c + (R : ℂ) - s) - Complex.log (c - (R : ℂ) - s) := by
  have hpi := Real.pi_pos
  have hRC : circleMap c R (2 * Real.pi) = c + (R : ℂ) := by
    simp [circleMap, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
  have hnRC : circleMap c R Real.pi = c - (R : ℂ) := by
    simp [circleMap, Complex.exp_pi_mul_I, sub_eq_add_neg]
  rw [integral_index_eq_log_sub_log (h := circleMap c R) (by linarith)
    (continuous_circleMap c R).continuousOn
    (fun t _ => (differentiable_circleMap c R) t)
    (Complex.continuous_deriv_circleMap c R).continuousOn
    (fun θ hθ => Or.inr (ne_of_lt ?_)) (fun _ _ => rfl) rfl rfl, hRC, hnRC]
  rw [Complex.sub_im, circleMap_im]
  have := mul_nonpos_of_nonneg_of_nonpos hR (sin_nonpos_of_pi_le_of_le_two_pi hθ.1 hθ.2)
  linarith

end InteriorArcs

end TauCeti.Contour

end
