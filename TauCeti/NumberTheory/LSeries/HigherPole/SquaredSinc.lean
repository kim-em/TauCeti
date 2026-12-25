/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Hat
import TauCeti.Analysis.SpecialFunctions.Integrals.SincSq
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Fejer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalised squared-sinc kernel

For real $`\lambda` and $`v` this file defines the kernel

$`K_\lambda(v) = \operatorname{squaredSinc}(\lambda, v) = (\lambda / \pi) \operatorname{sinc}(\lambda v)^2`,

with Mathlib's {name}`Real.sinc` (so $`\operatorname{sinc}(0) = 1`). For $`\lambda > 0` it is a
continuous probability density on $`\mathbb{R}`, and it is the inverse Fourier transform, in angular
frequency, of the triangle $`1 - |y| / (2\lambda)` supported on $`[-2\lambda, 2\lambda]`:

$`K_\lambda(v) = \frac{1}{2\pi} \int_{-2\lambda}^{2\lambda} (1 - |y| / (2\lambda)) e^{i y v}\,dy`.

Conversely, the transform of the kernel is the triangle: $`\int e^{i t v} K_\lambda(v)\,dv` is
$`\max(0, 1 - |t| / (2\lambda))`, by Fourier inversion. With $`\lambda = L / 2` the kernel is the
Pólya density $`(1 - \cos(L v)) / (\pi L v^2)` of probability theory, whose characteristic function
is therefore the triangle $`(1 - |t| / L)^+`.

As $`\lambda \to \infty` its mass concentrates at the origin, and the mass of
$`\{v \mid a \le |v|\}` is at most $`2 / (\pi \lambda a)`. These are the properties a Tauberian
argument needs from a smoothing kernel: positivity and concentration let monotonicity remove the
smoothing, while the triangle formula, an integral over the compact frequency range
$`[-2\lambda, 2\lambda]`, means that the smoothed function is controlled by boundary values of a
Laplace transform on a compact segment only.

## Main definitions

* {forward}`TauCeti.HigherPoleTauberian.squaredSinc`: the kernel $`K_\lambda(v)`, total in
  $`\lambda` and $`v`.

## Main results

* {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_nonneg)}`squaredSinc_nonneg`,
  {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_le)}`squaredSinc_le`,
  {forward (full := TauCeti.HigherPoleTauberian.abs_squaredSinc_le)}`abs_squaredSinc_le`,
  {forward (full := TauCeti.HigherPoleTauberian.continuous_squaredSinc)}`continuous_squaredSinc`,
  {forward (full := TauCeti.HigherPoleTauberian.integrable_squaredSinc)}`integrable_squaredSinc`:
  positivity, the bounds $`K_\lambda \le \lambda / \pi` and $`|K_\lambda| \le |\lambda| / \pi`,
  continuity and integrability.
* {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_neg_left)}`squaredSinc_neg_left`,
  {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_abs_left)}`squaredSinc_abs_left`,
  {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_neg_right)}`squaredSinc_neg_right`:
  oddness in the bandwidth, the absolute-bandwidth formula $`K_{|\lambda|} = |K_\lambda|`, and
  evenness in the kernel argument.
* {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_intCast_mul_pi_div)}`squaredSinc_intCast_mul_pi_div`,
  {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_pi_div)}`squaredSinc_pi_div`:
  $`K_\lambda` vanishes at the nonzero multiples of $`\pi / \lambda`.
* {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_eq_one_sub_cos_div)}`squaredSinc_eq_one_sub_cos_div`,
  {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_le_one_div)}`squaredSinc_le_one_div`:
  the form $`(1 - \cos(2\lambda v)) / (2\pi\lambda v^2)` away from the origin, and the bound
  $`1 / (\pi\lambda v^2)` there.
* {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_mass)}`squaredSinc_mass`:
  $`\int K_\lambda(v)\,dv = 1` for $`\lambda > 0`.
* {forward (full := TauCeti.HigherPoleTauberian.squaredSinc_fourier)}`squaredSinc_fourier`: the
  triangle formula above, for $`\lambda \ge 0` and every $`v`.
* {forward (full := TauCeti.HigherPoleTauberian.fourierIntegral_probChar_triangle)}`fourierIntegral_probChar_triangle`:
  the same formula as the {name}`VectorFourier.fourierIntegral` of the triangle for
  {name}`Real.probChar` and the multiplication pairing, which is $`2\pi K_\lambda`.
* {forward (full := TauCeti.HigherPoleTauberian.abs_one_sub_abs_div_le_one)}`abs_one_sub_abs_div_le_one`:
  the triangle $`1 - |y| / (2\lambda)` is bounded by $`1` on $`|y| \le 2\lambda`.
* {forward (full := TauCeti.HigherPoleTauberian.tendsto_intervalIntegral_squaredSinc)}`tendsto_intervalIntegral_squaredSinc`,
  {forward (full := TauCeti.HigherPoleTauberian.tendsto_integral_squaredSinc_tail)}`tendsto_integral_squaredSinc_tail`:
  for $`h > 0`, the mass of $`[-h, h]` tends to $`1` and the mass of $`\{v \mid h \le |v|\}` tends
  to $`0` as $`\lambda \to \infty`.
* {forward (full := TauCeti.HigherPoleTauberian.integral_squaredSinc_tail_le)}`integral_squaredSinc_tail_le`:
  the mass of $`\{v \mid a \le |v|\}` is at most $`2 / (\pi \lambda a)`.
* {forward (full := TauCeti.HigherPoleTauberian.one_sub_le_intervalIntegral_squaredSinc)}`one_sub_le_intervalIntegral_squaredSinc`:
  the mass of $`[-h, h]` is at least $`1 - 2 / (\pi \lambda h)`.
* {forward (full := TauCeti.HigherPoleTauberian.fourier_triangle)}`fourier_triangle`: Mathlib's
  Fourier transform $`\mathcal{F}` of the triangle $`\max(0, 1 - |y| / (2\lambda))` is
  $`2\pi K_\lambda(2\pi \cdot)`.
* {forward (full := TauCeti.HigherPoleTauberian.integral_exp_mul_I_mul_squaredSinc)}`integral_exp_mul_I_mul_squaredSinc`:
  $`\int e^{i t v} K_\lambda(v)\,dv = \max(0, 1 - |t| / (2\lambda))`.

## References

* H. Delange, _Généralisation du théorème de Ikehara_, Ann. Sci. École Norm. Sup. (3) *71* (1954),
  213–242: §3.3.3–3.3.5, pp. 224–226 (a continuous weight on $`[-2\lambda, 2\lambda]`, its Fourier
  transform, and the choice of the triangle), and §3.4, pp. 227–228 (positivity of the kernel, its
  mass near the origin and its tails). Delange's kernel is the unnormalised transform of the same
  triangle, $`\pi K_\lambda`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped FourierTransform
open scoped Topology

namespace TauCeti.HigherPoleTauberian

/-- *The normalised squared-sinc kernel*
$`K_\lambda(v) = (\lambda / \pi) \operatorname{sinc}(\lambda v)^2`, written
{lean}`squaredSinc ell v` with {lean}`ell` standing for $`\lambda`.

The definition is total. For $`\lambda > 0` it is a probability density on $`\mathbb{R}`
({forward}`squaredSinc_mass`), and for $`\lambda \ge 0` it is the inverse Fourier transform, in
angular frequency, of the triangle $`1 - |y| / (2\lambda)` on $`[-2\lambda, 2\lambda]`
({forward}`squaredSinc_fourier`). -/
def squaredSinc (ell v : ℝ) : ℝ :=
  ell / π * sinc (ell * v) ^ 2

variable {ell h : ℝ}

/-- The defining formula of {name}`squaredSinc`. -/
theorem squaredSinc_def (ell v : ℝ) : squaredSinc ell v = ell / π * sinc (ell * v) ^ 2 := (rfl)

/-- The value at the origin is $`\lambda / \pi`. -/
@[simp]
theorem squaredSinc_zero_right (ell : ℝ) : squaredSinc ell 0 = ell / π := by
  simp [squaredSinc_def]

/-- The kernel of bandwidth $`0` vanishes. -/
@[simp]
theorem squaredSinc_zero_left (v : ℝ) : squaredSinc 0 v = 0 := by
  simp [squaredSinc_def]

/-- Reversing the bandwidth negates the squared-sinc kernel. -/
@[simp]
theorem squaredSinc_neg_left (ell v : ℝ) : squaredSinc (-ell) v = -squaredSinc ell v := by
  simp only [squaredSinc_def, neg_mul, Real.sinc_neg, neg_div]

/-- The kernel is even. -/
@[simp]
theorem squaredSinc_neg_right (ell v : ℝ) : squaredSinc ell (-v) = squaredSinc ell v := by
  simp [squaredSinc_def]

/-- The kernel is nonnegative for a nonnegative bandwidth. -/
theorem squaredSinc_nonneg (hell : 0 ≤ ell) (v : ℝ) : 0 ≤ squaredSinc ell v := by
  rw [squaredSinc_def]
  positivity

/-- The kernel is bounded by its value $`\lambda / \pi` at the origin. -/
theorem squaredSinc_le (hell : 0 ≤ ell) (v : ℝ) : squaredSinc ell v ≤ ell / π := by
  rw [squaredSinc_def]
  exact mul_le_of_le_one_right (by positivity)
    ((sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _))

/-- Away from the origin the kernel is $`(1 - \cos(2 \lambda v)) / (2 \pi \lambda v^2)`. -/
theorem squaredSinc_eq_one_sub_cos_div (ell : ℝ) {v : ℝ} (hv : v ≠ 0) :
    squaredSinc ell v = (1 - cos (2 * ell * v)) / (2 * π * ell * v ^ 2) := by
  rcases eq_or_ne ell 0 with rfl | hell
  · simp
  rw [one_sub_cos_eq_sq_div_two_mul_sinc_sq, squaredSinc_def,
    show 2 * ell * v / 2 = ell * v by ring]
  field_simp

/-- Away from the origin the kernel of a nonnegative bandwidth is at most $`1 / (\pi \lambda v^2)`.
-/
theorem squaredSinc_le_one_div (hell : 0 ≤ ell) {v : ℝ} (hv : v ≠ 0) :
    squaredSinc ell v ≤ 1 / (π * ell * v ^ 2) := by
  rw [squaredSinc_eq_one_sub_cos_div ell hv,
    show 1 / (π * ell * v ^ 2) = 2 / (2 * π * ell * v ^ 2) by ring]
  gcongr
  linarith [neg_one_le_cos (2 * ell * v)]

/-- Taking the absolute bandwidth gives the absolute value of the {name}`squaredSinc` kernel. -/
@[simp]
theorem squaredSinc_abs_left (ell v : ℝ) : squaredSinc |ell| v = |squaredSinc ell v| := by
  rcases le_or_gt 0 ell with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (squaredSinc_nonneg h v)]
  · rw [abs_of_neg h, ← abs_neg (squaredSinc ell v), ← squaredSinc_neg_left,
      abs_of_nonneg (squaredSinc_nonneg (neg_nonneg.mpr h.le) v)]

/-- The kernel is bounded in absolute value by $`|\lambda| / \pi` for every bandwidth. -/
theorem abs_squaredSinc_le (ell v : ℝ) : |squaredSinc ell v| ≤ |ell| / π := by
  rw [← squaredSinc_abs_left]
  exact squaredSinc_le (abs_nonneg ell) v

/-- The kernel vanishes at every nonzero integer multiple of $`\pi / \lambda`. -/
theorem squaredSinc_intCast_mul_pi_div (ell : ℝ) {n : ℤ} (hn : n ≠ 0) :
    squaredSinc ell (n * π / ell) = 0 := by
  rcases eq_or_ne ell 0 with rfl | hell
  · simp
  have harg : ell * (n * π / ell) = n * π := by field_simp
  have hne : (n : ℝ) * π ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hn) pi_ne_zero
  simp [squaredSinc_def, harg, sinc_of_ne_zero hne, sin_int_mul_pi]

/-- The kernel vanishes at $`\pi / \lambda`. -/
@[simp]
theorem squaredSinc_pi_div (ell : ℝ) : squaredSinc ell (π / ell) = 0 := by
  simpa using squaredSinc_intCast_mul_pi_div ell one_ne_zero

/-- The kernel is continuous for every bandwidth. -/
@[fun_prop]
theorem continuous_squaredSinc (ell : ℝ) : Continuous (squaredSinc ell) := by
  rw [funext (squaredSinc_def ell)]
  fun_prop

/-- The kernel is Lebesgue integrable on $`\mathbb{R}` for every bandwidth. -/
theorem integrable_squaredSinc (ell : ℝ) : Integrable (squaredSinc ell) := by
  rcases eq_or_ne ell 0 with rfl | hell
  · simp_rw [funext squaredSinc_zero_left]
    exact integrable_zero _ _ _
  rw [funext (squaredSinc_def ell)]
  exact (integrable_sinc_sq.comp_mul_left' hell).const_mul _

/-- *The kernel has total mass one.* -/
theorem squaredSinc_mass (hell : 0 < ell) : ∫ v, squaredSinc ell v = 1 := by
  simp_rw [squaredSinc_def]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun w ↦ sinc w ^ 2) ell,
    integral_sinc_sq, smul_eq_mul, abs_of_pos (inv_pos.2 hell)]
  field_simp

/-! ### Concentration at the origin -/

/-- The mass of $`[-h, h]` is $`\frac{1}{\pi} \int_{-\lambda h}^{\lambda h} \operatorname{sinc}^2`.
-/
private theorem intervalIntegral_squaredSinc (hell : 0 < ell) (h : ℝ) :
    ∫ v in -h..h, squaredSinc ell v = π⁻¹ * ∫ w in -(ell * h)..ell * h, sinc w ^ 2 := by
  simp_rw [squaredSinc_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun w ↦ sinc w ^ 2) hell.ne', smul_eq_mul, mul_neg]
  field_simp

/-- *Concentration*: for $`h > 0`, the mass of $`K_\lambda` on $`[-h, h]` tends to $`1` as
$`\lambda \to \infty`. -/
theorem tendsto_intervalIntegral_squaredSinc (hh : 0 < h) :
    Tendsto (fun ell ↦ ∫ v in -h..h, squaredSinc ell v) atTop (𝓝 1) := by
  have hb : Tendsto (fun ell : ℝ ↦ ell * h) atTop atTop := tendsto_id.atTop_mul_const hh
  have hlim := (intervalIntegral_tendsto_integral integrable_sinc_sq
    (tendsto_neg_atTop_atBot.comp hb) hb).const_mul π⁻¹
  rw [integral_sinc_sq, inv_mul_cancel₀ pi_ne_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ell hell
  exact (intervalIntegral_squaredSinc hell h).symm

/-- For $`\lambda > 0` and $`h > 0`, the masses of {lean}`{v | h ≤ |v|}` and of $`[-h, h]` add up to
$`1`.
-/
private theorem integral_squaredSinc_tail_add_intervalIntegral (hell : 0 < ell) (hh : 0 < h) :
    (∫ v in {v | h ≤ |v|}, squaredSinc ell v) + ∫ v in -h..h, squaredSinc ell v = 1 := by
  have hs : MeasurableSet {v : ℝ | h ≤ |v|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hcompl : {v : ℝ | h ≤ |v|}ᶜ = Ioo (-h) h := by
    ext v
    simp [abs_lt]
  rw [← squaredSinc_mass hell, ← integral_add_compl hs (integrable_squaredSinc ell), hcompl,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- *Tail concentration*: for $`h > 0`, the mass of $`K_\lambda` on {lean}`{v | h ≤ |v|}` tends to
$`0` as $`\lambda \to \infty`. -/
theorem tendsto_integral_squaredSinc_tail (hh : 0 < h) :
    Tendsto (fun ell ↦ ∫ v in {v | h ≤ |v|}, squaredSinc ell v) atTop (𝓝 0) := by
  have hlim := (tendsto_intervalIntegral_squaredSinc hh).const_sub 1
  rw [sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ell hell
  rw [← integral_squaredSinc_tail_add_intervalIntegral hell hh, add_sub_cancel_right]

/-- *Quantitative tail bound*: for $`\lambda \ge 0` and $`a > 0`, the mass of $`K_\lambda` on
{lean}`{v | a ≤ |v|}` is at most $`2 / (\pi \lambda a)`. -/
theorem integral_squaredSinc_tail_le (hell : 0 ≤ ell) {a : ℝ} (ha : 0 < a) :
    ∫ v in {v | a ≤ |v|}, squaredSinc ell v ≤ 2 / (π * ell * a) := by
  have hs : MeasurableSet {v : ℝ | a ≤ |v|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  -- By evenness, the mass of `{v | a ≤ |v|}` is twice the mass of `[a, ∞)`.
  have heven : ∫ v in {v | a ≤ |v|}, squaredSinc ell v =
      2 * ∫ v in Ici a, squaredSinc ell v := by
    have hind : ∀ v, {v : ℝ | a ≤ |v|}.indicator (squaredSinc ell) v =
        (Ici a).indicator (squaredSinc ell) |v| := by
      intro v
      by_cases hv : a ≤ |v|
      · rw [indicator_of_mem (show v ∈ {v : ℝ | a ≤ |v|} from hv),
          indicator_of_mem (show |v| ∈ Ici a from hv)]
        rcases abs_choice v with h | h <;> simp [h]
      · rw [indicator_of_notMem (show v ∉ {v : ℝ | a ≤ |v|} from hv),
          indicator_of_notMem (show |v| ∉ Ici a from hv)]
    rw [← integral_indicator hs, funext hind, integral_comp_abs,
      setIntegral_indicator measurableSet_Ici, inter_eq_right.2 (Ici_subset_Ioi.2 ha)]
  have hbound : ∫ v in Ici a, squaredSinc ell v ≤ ∫ v in Ioi a, (π * ell)⁻¹ * v ^ (-2 : ℝ) := by
    rw [integral_Ici_eq_integral_Ioi]
    refine setIntegral_mono_on (integrable_squaredSinc ell).integrableOn
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul _) measurableSet_Ioi
      fun v hv ↦ ?_
    have hv0 : 0 < v := ha.trans hv
    rw [rpow_neg hv0.le, rpow_two]
    calc squaredSinc ell v ≤ 1 / (π * ell * v ^ 2) := squaredSinc_le_one_div hell hv0.ne'
      _ = (π * ell)⁻¹ * (v ^ 2)⁻¹ := by field_simp
  rw [heven]
  calc 2 * ∫ v in Ici a, squaredSinc ell v
      ≤ 2 * ∫ v in Ioi a, (π * ell)⁻¹ * v ^ (-2 : ℝ) := by gcongr
    _ = 2 / (π * ell * a) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha,
        show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
      field_simp

/-- *Quantitative concentration*: for $`\lambda > 0` and $`h > 0`, the mass of $`K_\lambda` on
$`[-h, h]` is at least $`1 - 2 / (\pi \lambda h)`. -/
theorem one_sub_le_intervalIntegral_squaredSinc (hell : 0 < ell) (hh : 0 < h) :
    1 - 2 / (π * ell * h) ≤ ∫ v in -h..h, squaredSinc ell v := by
  have := integral_squaredSinc_tail_add_intervalIntegral hell hh
  linarith [integral_squaredSinc_tail_le hell.le hh]

/-! ### The triangle formula -/

/-- The triangle $`1 - |y| / (2\lambda)` of {forward}`squaredSinc_fourier` has absolute value at
most $`1` on its support $`|y| \le 2\lambda`. -/
theorem abs_one_sub_abs_div_le_one {ell y : ℝ} (hy : |y| ≤ 2 * ell) :
    |1 - |y| / (2 * ell)| ≤ 1 := by
  have hell : 0 ≤ 2 * ell := (abs_nonneg y).trans hy
  have h0 : 0 ≤ |y| / (2 * ell) := div_nonneg (abs_nonneg y) hell
  rw [abs_of_nonneg (by linarith [div_le_one_of_le₀ hy hell])]
  linarith

/-- *The kernel is the inverse Fourier transform of the triangle.* For $`\lambda \ge 0` and every
{lean}`v`,
$`K_\lambda(v) = \frac{1}{2\pi} \int_{-2\lambda}^{2\lambda} (1 - |y| / (2\lambda)) e^{i y v}\,dy`,
the inverse Fourier transform, in angular frequency, of the triangle $`1 - |y| / (2\lambda)`
supported on $`[-2\lambda, 2\lambda]`. -/
theorem squaredSinc_fourier (hell : 0 ≤ ell) (v : ℝ) :
    (squaredSinc ell v : ℂ) = 1 / (2 * π) *
      ∫ y : ℝ in (-(2 * ell))..(2 * ell),
        ((1 - |y| / (2 * ell) : ℝ) : ℂ) * Complex.exp (Complex.I * y * v) := by
  set L := 2 * ell with hLdef
  have hL : 0 ≤ L := by positivity
  set f : ℝ → ℂ := fun y ↦ ((1 - |y| / L : ℝ) : ℂ) * Complex.exp (Complex.I * y * v) with hf
  have hfc : Continuous f := by fun_prop
  -- Fold the integral over `[-L, 0]` onto `[0, L]` by `y ↦ -y`.
  have hsplit : ∫ y in (-L)..L, f y = ∫ y in 0..L, (f (-y) + f y) := by
    have hneg : IntervalIntegrable (fun y ↦ f (-y)) volume 0 L :=
      (hfc.comp continuous_neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hneg (hfc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg f, neg_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)).symm
  -- On `[0, L]` the even part is the real function `2 (1 - y / L) cos (y v)`.
  have heven : ∫ y in 0..L, (f (-y) + f y) =
      ((2 * ∫ y in 0..L, (1 - y / L) * cos (y * v) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hL] at hy
    have hcos : Complex.exp (Complex.I * (-y : ℝ) * v) + Complex.exp (Complex.I * y * v) =
        2 * (cos (y * v) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.two_cos]
      push_cast
      ring_nf
    simp only [hf, abs_neg, abs_of_nonneg hy.1, ← mul_add, hcos]
    push_cast
    ring
  rw [hsplit, heven, integral_one_sub_div_mul_cos_mul, squaredSinc_def, hLdef]
  have harg : 2 * ell * v / 2 = ell * v := by ring
  rw [harg]
  push_cast
  ring


/-- *The Fourier transform of the triangle.* For $`\lambda \ge 0`, the angular-frequency Fourier
transform $`t \mapsto \int_{(-2\lambda, 2\lambda]} e^{-i y t} (1 - |y| / (2\lambda))\,dy` of the
triangle, written with Mathlib's {name}`VectorFourier.fourierIntegral` for {name}`Real.probChar` and
the multiplication pairing, is $`2\pi K_\lambda(t)`. This is {name}`squaredSinc_fourier` together
with the evenness of $`K_\lambda`. -/
theorem fourierIntegral_probChar_triangle (hell : 0 ≤ ell) (t : ℝ) :
    VectorFourier.fourierIntegral Real.probChar (volume.restrict (Ioc (-(2 * ell)) (2 * ell)))
      (LinearMap.mul ℝ ℝ) (fun y : ℝ ↦ ((1 - |y| / (2 * ell) : ℝ) : ℂ)) t =
      2 * π * squaredSinc ell t := by
  rw [← squaredSinc_neg_right, squaredSinc_fourier hell,
    intervalIntegral.integral_of_le (by linarith), ← mul_assoc,
    mul_one_div_cancel (by exact_mod_cast Real.two_pi_pos.ne'), one_mul,
    VectorFourier.fourierIntegral_probChar]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [LinearMap.mul_apply', smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- *The Fourier transform of the clipped triangle.* For $`\lambda \ge 0`, in Mathlib's
normalisation $`\mathcal{F} f(\xi) = \int e^{-2\pi i y \xi} f(y)\,dy`, the triangle
$`\max(0, 1 - |y| / (2\lambda))` has Fourier transform $`2\pi K_\lambda(2\pi \xi)`. This is
{name}`fourierIntegral_probChar_triangle` at $`t = 2\pi \xi`. At $`\lambda = 0` the triangle is the
constant $`1`, which is not integrable, and both sides are $`0`. -/
theorem fourier_triangle (hell : 0 ≤ ell) (ξ : ℝ) :
    𝓕 (fun y : ℝ ↦ ((max 0 (1 - |y| / (2 * ell)) : ℝ) : ℂ)) ξ =
      ((2 * π * squaredSinc ell (2 * π * ξ) : ℝ) : ℂ) := by
  rcases hell.eq_or_lt with rfl | hell
  · simp only [mul_zero, div_zero, sub_zero, max_eq_right zero_le_one, Complex.ofReal_one,
      squaredSinc_zero_left, Complex.ofReal_zero]
    refine integral_undef fun h ↦ ?_
    have h1 := h.norm
    simp only [Circle.smul_def, smul_eq_mul, mul_one, Circle.norm_coe] at h1
    have := integrable_const_iff.1 h1
    simp only [one_ne_zero, false_or] at this
    exact measure_ne_top (μ := volume) univ Real.volume_univ
  rw [Real.fourier_real_eq_integral_exp_smul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-(2 * ell)) (2 * ell))
      fun y hy ↦ by
        rw [max_zero_one_sub_abs_div_eq_zero_of_le (by positivity)
          (not_lt.1 fun h ↦ hy ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩), Complex.ofReal_zero,
          smul_zero]]
  push_cast
  rw [← fourierIntegral_probChar_triangle hell.le, VectorFourier.fourierIntegral_probChar]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  rw [max_eq_right (sub_nonneg.2 ((div_le_one (by positivity)).2
    (abs_le.2 ⟨hy.1.le, hy.2⟩)))]
  simp only [LinearMap.mul_apply']
  push_cast
  rw [show (-2 * π * y * ξ : ℂ) = -(y * (2 * π * ξ)) by ring]

/-- *The Fourier transform of the kernel is the triangle.* For $`\lambda > 0` and every real
{lean}`t`, $`\int e^{i t v} K_\lambda(v)\,dv = \max(0, 1 - |t| / (2\lambda))`. This inverts
{name}`fourier_triangle`: the triangle is continuous and integrable, with the integrable Fourier
transform $`2\pi K_\lambda(2\pi \cdot)`, so Fourier inversion recovers it from the kernel. -/
theorem integral_exp_mul_I_mul_squaredSinc (hell : 0 < ell) (t : ℝ) :
    ∫ v : ℝ, Complex.exp (t * v * Complex.I) * (squaredSinc ell v : ℂ) =
      ((max 0 (1 - |t| / (2 * ell)) : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y| / (2 * ell)) : ℝ) : ℂ) with hf
  have hfc : Continuous f := by fun_prop
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -(2 * ell)) (b := 2 * ell)) fun y hy ↦ by
      simp only [hf]
      rw [max_zero_one_sub_abs_div_eq_zero_of_le (by positivity)
        (not_le.1 fun h ↦ hy (abs_le.1 h)).le, Complex.ofReal_zero])
  have hFf : 𝓕 f = fun ξ ↦ ((2 * π * squaredSinc ell (2 * π * ξ) : ℝ) : ℂ) :=
    funext (fourier_triangle hell.le)
  have hFi : Integrable (𝓕 f) := by
    rw [hFf]
    exact (((integrable_squaredSinc ell).comp_mul_left'
      Real.two_pi_pos.ne').const_mul (2 * π)).ofReal
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) t
  rw [hFf, Real.fourierInv_eq'] at hinv
  -- Substitute `v = 2π ξ` in the inversion integral.
  set g : ℝ → ℂ := fun v ↦ Complex.exp (t * v * Complex.I) * (squaredSinc ell v : ℂ) with hg
  have hsub : ∫ ξ : ℝ, Complex.exp (↑(2 * π * inner ℝ ξ t) * Complex.I) •
      ((2 * π * squaredSinc ell (2 * π * ξ) : ℝ) : ℂ) = (2 * π : ℝ) • ∫ ξ, g (2 * π * ξ) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [hg, smul_eq_mul, Complex.real_smul, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [show (2 * π * (t * ξ) : ℂ) = t * (2 * π * ξ) by ring]
    ring
  rw [hsub, Measure.integral_comp_mul_left g (2 * π), smul_smul,
    abs_of_pos (inv_pos.2 Real.two_pi_pos), mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul] at hinv
  exact hinv

/-- A cosine at or above the cutoff frequency has zero average against every translate
of the squared-sinc kernel. -/
theorem integral_cos_mul_squaredSinc_sub_eq_zero {ω : ℝ} (hell : 0 < ell)
    (hω : 2 * ell ≤ |ω|) (T : ℝ) : ∫ t : ℝ, cos (ω * t) * squaredSinc ell (t - T) = 0 := by
  -- Translating the kernel only contributes a constant phase to its Fourier transform.
  have hi : Integrable (fun t : ℝ ↦
      Complex.exp (↑(ω * (T + t)) * Complex.I) * (squaredSinc ell t : ℂ)) :=
    (integrable_squaredSinc ell).ofReal.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun t ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have h := integral_re hi
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re] at h
  rw [← integral_add_left_eq_self _ T]
  simp only [add_sub_cancel_left, h]
  simp only [mul_add, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add,
    mul_assoc (Complex.exp _), integral_const_mul, integral_exp_mul_I_mul_squaredSinc hell,
    max_zero_one_sub_abs_div_eq_zero_of_le (by positivity) hω, Complex.ofReal_zero, mul_zero,
    Complex.zero_re]

end TauCeti.HigherPoleTauberian
