/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Duhamel.Basic
import TauCeti.Analysis.Calculus.Taylor.OrderOne
import TauCeti.Analysis.PDE.Wave.DistributionalUniqueness
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.MeasureTheory.Function.ContinuousApproximation
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak solutions of the forced wave equation on $`L^2`

On a finite-dimensional real inner product space $`E`, let $`D = \sqrt{-\Delta}` be the Fourier
multiplier with symbol {name}`TauCeti.sqrtNegLaplacianSymbol`, $`\xi \mapsto 2\pi \|\xi\|`. The
Cauchy problem for the wave equation

$`\partial_t^2 u - \Delta u = G`, $`u(0) = f`, $`\partial_t u(0) = g`

is solved by Duhamel's formula

$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g + \int_0^t D^{-1} \sin((t - s)D) G(s) \, ds`

in terms of the propagators $`\cos(tD)` ({name}`TauCeti.waveCosPropagator`) and $`D^{-1} \sin(tD)`
({name}`TauCeti.waveSinPropagator`). The formula and the representation of strong solutions are in
{module}`TauCeti.Analysis.PDE.Wave.Duhamel.Basic`, together with continuity and norm estimates.

This file shows that {name}`TauCeti.waveDuhamelSolution` applied to $`f`, $`g` and $`G` is a weak
solution of the forced Cauchy problem for all data $`f, g \in L^2` and every continuous forcing
$`G : \mathbb{R} \to L^2`. For continuous forcing and every $`\varphi \in L^2` whose distributional
Laplacian $`\psi = \Delta\varphi` lies in $`L^2`, the scalar function
$`t \mapsto \langle \varphi, u(t) \rangle` is twice differentiable, with

$`\frac{d}{dt} \langle \varphi, u(t) \rangle = \langle \psi, D^{-1} \sin(tD) f \rangle + \langle \varphi, \cos(tD) g + \int_0^t \cos((t - s)D) G(s) \, ds \rangle`,
$`\frac{d^2}{dt^2} \langle \varphi, u(t) \rangle = \langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle`

({forward}`TauCeti.hasDerivAt_inner_waveDuhamelSolution`,
{forward}`TauCeti.hasDerivAt_deriv_inner_waveDuhamelSolution`). At $`t = 0` the first derivative is
$`\langle \varphi, g \rangle`, so $`u` takes the initial velocity $`g` weakly
({forward}`TauCeti.hasDerivAt_inner_waveDuhamelSolution_zero`). Every Schwartz function $`\varphi`
is admissible, with $`\psi = \Delta\varphi`, so $`u` solves the wave equation in the sense of
distributions in space ({forward}`TauCeti.hasDerivAt_deriv_inner_toLp_waveDuhamelSolution`).
Integrating by parts twice in time,
$`\int \theta''(t) \langle \varphi, u(t) \rangle \, dt = \int \theta(t) (\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle) \, dt`
for every compactly supported $`C^2` function $`\theta`
({forward}`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution`), which is the equation
tested against $`\theta(t) \varphi(x)`.

The tested form holds for forcing that is only integrable: if $`a \le 0 \le b`, $`G` is integrable
on $`[a, b]` and $`\theta` vanishes outside $`[a, b]`, then
$`\int \theta''(t) \langle \varphi, u(t) \rangle \, dt = \int \theta(t) \langle \psi, u(t) \rangle \, dt + \int \theta(t) \langle \varphi, G(t) \rangle \, dt`
({forward}`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn`). Continuous
forcings $`G_n` approximate $`G` in $`L^1`, and on $`[a, b]` the solutions depend on the forcing
through the a priori bound $`\|u(t)\| \le \|f\| + |t| \|g\| + |t| \int_{\mathrm{I}(0, t)} \|G\|`
({name}`TauCeti.norm_waveDuhamelSolution_le_mul_setIntegral`), so each term of the identity passes
to the limit.

This tested form passes to limits that need not lie in $`L^2`. Let $`a \le 0 \le b`. If solutions
$`u_i` with data in $`L^2` and forcings $`G_i` integrable on $`[a, b]` converge to
$`U : \mathbb{R} \to L^r` in $`L^r` at almost every time of $`[a, b]` and in the mixed norm
$`L^q([a, b]; L^r_x)`, $`1 \le q`, then for every Schwartz $`\varphi` and every $`\theta` vanishing
outside $`[a, b]` the tested forcings $`\int \theta(t) \langle \varphi, G_i(t) \rangle \, dt`
converge to
$`\int \theta''(t) \int \langle \varphi, U(t) \rangle \, dx \, dt - \int \theta(t) \int \langle \Delta\varphi, U(t) \rangle \, dx \, dt`
({forward}`TauCeti.tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution`), by Hölder's
inequality in space and in time
({name}`TauCeti.tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub`):
$`\partial_t^2 U - \Delta U` is the limit of the forcings on $`(a, b)` in the sense of
distributions. For limits of free waves,
$`\int \theta''(t) \int \langle \varphi, U(t) \rangle \, dx \, dt = \int \theta(t) \int \langle \Delta\varphi, U(t) \rangle \, dx \, dt`
for every compactly supported $`\theta`
({forward}`TauCeti.integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution`). This
identifies the evolutions of data in homogeneous Besov spaces, defined as such limits, as solutions
of the wave equation.

On $`[0, T]`, $`T \ge 0`, the data enter through boundary terms at $`t = 0`. For forcing integrable
on $`[0, T]` and a $`C^2` function $`\theta` vanishing with its derivative at $`T`, but not
necessarily at $`0`, the solution satisfies the *weak formulation of the Cauchy problem*

$`\int_0^T \theta''(t) \langle \varphi, u(t) \rangle \, dt = \theta(0) \langle \varphi, g \rangle - \theta'(0) \langle \varphi, f \rangle + \int_0^T \theta(t) (\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle) \, dt`

({forward}`TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`): integrate by parts twice
on $`[0, T]` for continuous forcing, and approximate in $`L^1(0, T; L^2)`. It passes to limits $`U`
in $`L^q(0, T; L^r_x)`: for Schwartz $`\varphi`, the data and forcing terms converge to
$`\int_0^T \theta''(t) \int \langle \varphi, U(t) \rangle \, dx \, dt - \int_0^T \theta(t) \int \langle \Delta\varphi, U(t) \rangle \, dx \, dt`
({forward}`TauCeti.tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution`), and for sums
of series of solutions, such as the dyadic Duhamel series, the series of these terms has this sum
({forward}`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`); there
convergence of the partial sums in mixed norm suffices, since along every sequence of finite sets
tending to {name}`Filter.atTop` a subsequence of the partial sums converges to $`U` at almost every
time. For $`1 < r \le \infty` such a sum is the only weak solution of its Cauchy problem in
$`L^1(0, T; L^r_x)`
({forward}`TauCeti.ae_eq_of_hasSum_add_setIntegral_smul_inner_of_tendsto_sum_waveDuhamelSolution`),
by the uniqueness theorem of {module}`TauCeti.Analysis.PDE.Wave.DistributionalUniqueness`.

Integrating twice in time, Taylor's formula of order one gives the *weak formulation*: for all
such $`\varphi, \psi` and every time $`t`,

$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + t \langle \varphi, g \rangle + \int_0^t (t - s) (\langle \psi, u(s) \rangle + \langle \varphi, G(s) \rangle) \, ds`

({forward}`TauCeti.inner_waveDuhamelSolution`, and {forward}`TauCeti.inner_toLp_waveDuhamelSolution`
for Schwartz $`\varphi`), which makes sense for every $`u` continuous in time with values in $`L^2`.

By the subtraction formula {name}`TauCeti.waveSinPropagator_sub`, for continuous forcing $`G` the
retarded term is

$`\int_0^t D^{-1} \sin((t - s)D) G(s) \, ds =`
$`D^{-1} \sin(tD) \int_0^t \cos(sD) G(s) \, ds - \cos(tD) \int_0^t D^{-1} \sin(sD) G(s) \, ds`.

The propagators are self-adjoint ({name}`TauCeti.isSelfAdjoint_waveCosPropagator`,
{name}`TauCeti.isSelfAdjoint_waveSinPropagator`), so they can be moved onto the test function
$`\varphi`. There they are differentiated by {name}`TauCeti.hasDerivAt_waveSinPropagator_apply`,
$`\partial_t (D^{-1} \sin(tD) \varphi) = \cos(tD) \varphi` for every $`\varphi \in L^2`, and by
{name}`TauCeti.hasDerivAt_waveCosPropagator_apply`,
$`\partial_t (\cos(tD) \varphi) = D^{-1} \sin(tD) \psi` when $`\Delta\varphi = \psi \in L^2`.

The retarded Duhamel integral $`u(t) = \int_{s < t} D^{-1} \sin ((t - s)D) G(s) ds`, the solution
with zero data at $`t = -\infty`, solves the forced equation for forcing $`G` that is only
integrable, not continuous, provided $`s \mapsto D^{-1} \sin(sD) G(s)` is integrable too:
$`\int \theta''(t) \langle \varphi, u(t) \rangle \, dt = \int \theta(t) (\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle) \, dt`
({forward}`TauCeti.integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub`). Here
Fubini's theorem reduces the claim to integrations by parts against the free waves
$`t \mapsto D^{-1} \sin ((t - s)D) G(s)` started at each time $`s`, which vanish at $`t = s` with
velocity $`G(s)`. The second hypothesis is needed because $`\|D^{-1} \sin(sD)\|` grows like $`|s|`;
it holds for forcing terms frequency-localized away from the origin. Both sides of this identity
pass to limits in a mixed norm $`L^q_t L^r_x`
({name}`TauCeti.tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub`), so a limit of sums
$`\sum_j u_j` of retarded integrals solves $`\partial_t^2 U - \Delta U = \sum_j G_j` in the sense of
distributions
({forward}`TauCeti.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`).

## Main declarations

* {forward}`TauCeti.hasDerivAt_inner_waveDuhamelSolution`,
  {forward}`TauCeti.hasDerivAt_deriv_inner_waveDuhamelSolution`: the weak wave equation;
* {forward}`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution`: the wave equation tested
  against $`\theta(t) \varphi(x)`, and
  {forward}`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn` for
  integrable forcing;
* {forward}`TauCeti.integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution`:
  limits of free waves in a mixed norm $`L^q_t L^r_x` solve the wave equation in the sense of
  distributions;
* {forward}`TauCeti.tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution`: limits of forced
  waves in a mixed norm $`L^q([a, b]; L^r_x)` solve the forced wave equation on $`(a, b)`;
* {forward}`TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`: the weak formulation of
  the Cauchy problem on $`[0, T]` for forcing integrable on $`[0, T]`;
* {forward}`TauCeti.tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution`,
  {forward}`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`: limits and
  sums of series of such solutions in a mixed norm $`L^q(0, T; L^r_x)` are weak solutions of the
  Cauchy problem;
* {forward}`TauCeti.ae_eq_of_hasSum_add_setIntegral_smul_inner_of_tendsto_sum_waveDuhamelSolution`:
  such a sum of a series is the only weak solution of its Cauchy problem in $`L^1(0, T; L^r_x)`,
  $`r \ne 1`;
* {forward}`TauCeti.inner_waveDuhamelSolution`, {forward}`TauCeti.inner_toLp_waveDuhamelSolution`:
  Duhamel's formula satisfies the weak formulation, integrated twice in time.
* {forward}`TauCeti.integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub`: the
  retarded integral of an integrable forcing term solves the forced wave equation, tested against
  $`\theta(t) \varphi(x)`;
* {forward}`TauCeti.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`:
  limits in a mixed norm of sums of retarded integrals solve the wave equation forced by the sum of
  the forcing terms, in the sense of distributions.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Chapter 2 (the Fourier solution of the wave equation and
  Duhamel's formula).
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser, 2011, Section 3.14 (cosine and sine families).
-/

public section

noncomputable section

open scoped FourierTransform ComplexInnerProductSpace Topology ENNReal SchwartzMap Laplacian
open scoped Interval
open MeasureTheory Filter Real FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

section Duhamel

variable {G : ℝ → Lp F 2 (volume : Measure E)}

/-- The integral $`\int_0^t \cos(sD) G(s) \, ds` of the Duhamel splitting. -/
private def duhamelCos (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    Lp F 2 (volume : Measure E) :=
  ∫ s in (0 : ℝ)..t, waveCosPropagator F s (G s)

/-- The integral $`\int_0^t D^{-1} \sin(sD) G(s) \, ds` of the Duhamel splitting. -/
private def duhamelSin (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    Lp F 2 (volume : Measure E) :=
  ∫ s in (0 : ℝ)..t, waveSinPropagator F s (G s)

private theorem hasDerivAt_duhamelCos (hG : Continuous G) (t : ℝ) :
    HasDerivAt (duhamelCos G) (waveCosPropagator F t (G t)) t :=
  (hG.waveCosPropagator_apply.integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem hasDerivAt_duhamelSin (hG : Continuous G) (t : ℝ) :
    HasDerivAt (duhamelSin G) (waveSinPropagator F t (G t)) t :=
  (hG.waveSinPropagator_apply.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- For continuous forcing {lean}`G`, the Duhamel term splits as
$`D^{-1} \sin(tD) \int_0^t \cos(sD) G - \cos(tD) \int_0^t D^{-1} \sin(sD) G`. -/
private theorem integral_waveSinPropagator_sub_apply (hG : Continuous G) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s) =
      waveSinPropagator F t (duhamelCos G t) - waveCosPropagator F t (duhamelSin G t) := by
  have hc₁ : Continuous fun s ↦ waveCosPropagator F s (G s) := hG.waveCosPropagator_apply
  have hc₂ : Continuous fun s ↦ waveSinPropagator F s (G s) := hG.waveSinPropagator_apply
  simp_rw [waveSinPropagator_sub, sub_apply, ContinuousLinearMap.comp_apply]
  have hc₃ : Continuous fun s ↦ waveSinPropagator F t (waveCosPropagator F s (G s)) :=
    (waveSinPropagator F t).continuous.comp hc₁
  have hc₄ : Continuous fun s ↦ waveCosPropagator F t (waveSinPropagator F s (G s)) :=
    (waveCosPropagator F t).continuous.comp hc₂
  rw [intervalIntegral.integral_sub (hc₃.intervalIntegrable 0 t) (hc₄.intervalIntegrable 0 t),
    duhamelCos, duhamelSin,
    (waveSinPropagator F t).intervalIntegral_comp_comm (hc₁.intervalIntegrable 0 t),
    (waveCosPropagator F t).intervalIntegral_comp_comm (hc₂.intervalIntegrable 0 t)]

variable {φ ψ : Lp F 2 (volume : Measure E)}

/-- Against a test function {lean}`φ` with $`\Delta\varphi = \psi`, for continuous forcing
{lean}`G`, the integral $`\int_0^t \cos((t - s)D) G(s) \, ds` splits as
$`\langle \cos(tD) \varphi, \int_0^t \cos(sD) G \rangle - \langle D^{-1} \sin(tD) \psi, \int_0^t D^{-1} \sin(sD) G \rangle`.
-/
private theorem inner_integral_waveCosPropagator_sub_apply
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (hG : Continuous G) (t : ℝ) :
    ⟪φ, ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫ =
      ⟪waveCosPropagator F t φ, duhamelCos G t⟫ -
        ⟪waveSinPropagator F t ψ, duhamelSin G t⟫ := by
  have hc₁ : Continuous fun s ↦ waveCosPropagator F s (G s) := hG.waveCosPropagator_apply
  have hc₂ : Continuous fun s ↦ waveSinPropagator F s (G s) := hG.waveSinPropagator_apply
  have hc₃ : Continuous fun s ↦ waveCosPropagator F (t - s) (G s) := by
    have := (hG.comp (continuous_sub_left t)).waveCosPropagator_apply.comp (continuous_sub_left t)
    simpa [Function.comp_def] using this
  have hinner (y : Lp F 2 (volume : Measure E)) {h : ℝ → Lp F 2 (volume : Measure E)}
      (hh : Continuous h) : ⟪y, ∫ s in (0 : ℝ)..t, h s⟫ = ∫ s in (0 : ℝ)..t, ⟪y, h s⟫ :=
    ((innerSL ℂ y).intervalIntegral_comp_comm (hh.intervalIntegrable 0 t)).symm
  rw [duhamelCos, duhamelSin, hinner _ hc₃, hinner _ hc₁, hinner _ hc₂,
    ← intervalIntegral.integral_sub ((continuous_const.inner hc₁).intervalIntegrable 0 t)
      ((continuous_const.inner hc₂).intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← inner_waveCosPropagator_apply, waveCosPropagator_sub_apply hφψ, inner_sub_left,
    inner_waveCosPropagator_apply, inner_waveSinPropagator_apply]

/-- *The weak velocity of the solution of the wave equation.* For a test function $`\varphi \in L^2`
with $`\Delta\varphi = \psi \in L^2` and continuous forcing {lean}`G`, the pairing
$`t \mapsto \langle \varphi, u(t) \rangle` of the solution
$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g + \int_0^t D^{-1} \sin((t - s)D) G(s) \, ds` is
differentiable, with derivative
$`\langle \psi, D^{-1} \sin(tD) f \rangle + \langle \varphi, \cos(tD) g + \int_0^t \cos((t - s)D) G(s) \, ds \rangle`.
Formally this pairs {lean}`φ` with the velocity
$`D^{-1} \sin(tD) \Delta f + \cos(tD) g + \int_0^t \cos((t - s)D) G(s) \, ds`; as $`\Delta f` need
not lie in $`L^2`, its first term is not an application of the $`L^2` operator
{name}`TauCeti.waveSinPropagator`, and is interpreted by moving the Laplacian onto the test
function. -/
theorem hasDerivAt_inner_waveDuhamelSolution (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫)
      (⟪ψ, waveSinPropagator F t f⟫ +
        ⟪φ, waveCosPropagator F t g + ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫)
      t := by
  -- Move the propagators onto `φ`, so that only `φ` and `ψ` are differentiated in time.
  have hfun : (fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫) = fun t ↦
      ⟪waveCosPropagator F t φ, f⟫ + ⟪φ, waveSinPropagator F t g⟫ +
        (⟪waveSinPropagator F t φ, duhamelCos G t⟫ -
          ⟪waveCosPropagator F t φ, duhamelSin G t⟫) := by
    ext t
    rw [waveDuhamelSolution_def, integral_waveSinPropagator_sub_apply hG]
    simp only [inner_add_right, inner_sub_right, inner_waveSinPropagator_apply,
      inner_waveCosPropagator_apply]
  rw [hfun, inner_add_right, inner_integral_waveCosPropagator_sub_apply hφψ hG]
  have h₁ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_const t f)
  have h₂ := (hasDerivAt_const t φ).inner ℂ (hasDerivAt_waveSinPropagator_apply g t)
  have h₃ := (hasDerivAt_waveSinPropagator_apply φ t).inner ℂ (hasDerivAt_duhamelCos hG t)
  have h₄ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_duhamelSin hG t)
  have hcomm (x : Lp F 2 (volume : Measure E)) :
      waveSinPropagator F t (waveCosPropagator F t x) =
        waveCosPropagator F t (waveSinPropagator F t x) := by
    rw [waveSinPropagator_def]
    exact fourierMultiplierCLM_waveCosPropagator_apply t _ x
  convert (h₁.add h₂).add (h₃.sub h₄) using 1
  simp only [inner_zero_left, inner_zero_right, inner_waveSinPropagator_apply,
    inner_waveCosPropagator_apply, hcomm]
  ring

/-- For continuous forcing {lean}`G`, the weak velocity of
{name}`hasDerivAt_inner_waveDuhamelSolution` has derivative
$`\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle`. -/
private theorem hasDerivAt_inner_waveDuhamelVelocity
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t ↦ ⟪ψ, waveSinPropagator F t f⟫ +
        ⟪φ, waveCosPropagator F t g + ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫)
      (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) t := by
  have hfun : (fun t ↦ ⟪ψ, waveSinPropagator F t f⟫ +
      ⟪φ, waveCosPropagator F t g + ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫) =
      fun t ↦ ⟪ψ, waveSinPropagator F t f⟫ + ⟪waveCosPropagator F t φ, g⟫ +
        (⟪waveCosPropagator F t φ, duhamelCos G t⟫ -
          ⟪waveSinPropagator F t ψ, duhamelSin G t⟫) := by
    ext t
    rw [inner_add_right, inner_integral_waveCosPropagator_sub_apply hφψ hG,
      ← inner_waveCosPropagator_apply, add_assoc]
  -- `cos² (tD) + sin² (tD) = 1`, against `φ`.
  have hφ : ⟪φ, G t⟫ = ⟪φ, waveCosPropagator F t (waveCosPropagator F t (G t))⟫ -
      ⟪ψ, waveSinPropagator F t (waveSinPropagator F t (G t))⟫ := by
    conv_lhs => rw [show φ = waveCosPropagator F (t - t) φ by simp,
      waveCosPropagator_sub_apply hφψ]
    simp only [inner_sub_left, inner_waveCosPropagator_apply, inner_waveSinPropagator_apply]
  rw [hfun, waveDuhamelSolution_def, integral_waveSinPropagator_sub_apply hG]
  have h₁ := (hasDerivAt_const t ψ).inner ℂ (hasDerivAt_waveSinPropagator_apply f t)
  have h₂ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_const t g)
  have h₃ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_duhamelCos hG t)
  have h₄ := (hasDerivAt_waveSinPropagator_apply ψ t).inner ℂ (hasDerivAt_duhamelSin hG t)
  convert (h₁.add h₂).add (h₃.sub h₄) using 1
  simp only [inner_add_right, inner_sub_right, inner_zero_left, inner_zero_right,
    inner_waveSinPropagator_apply, inner_waveCosPropagator_apply]
  linear_combination hφ

/-- *The weak wave equation.* For a test function $`\varphi \in L^2` with
$`\Delta\varphi = \psi \in L^2` and continuous forcing {lean}`G`, the derivative of
$`t \mapsto \langle \varphi, u(t) \rangle` is itself differentiable, with derivative
$`\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle`: the solution satisfies
$`\partial_t^2 u = \Delta u + G` against {lean}`φ`. -/
theorem hasDerivAt_deriv_inner_waveDuhamelSolution (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (deriv fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫)
      (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) t := by
  rw [funext fun t ↦ (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG t).deriv]
  exact hasDerivAt_inner_waveDuhamelVelocity hφψ f g hG t

/-- *The weak initial velocity.* For a test function $`\varphi \in L^2` with
$`\Delta\varphi = \psi \in L^2` and continuous forcing {lean}`G`, the pairing
$`t \mapsto \langle \varphi, u(t) \rangle` has derivative {lean}`⟪φ, g⟫` at $`t = 0`.
-/
theorem hasDerivAt_inner_waveDuhamelSolution_zero (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) :
    HasDerivAt (fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫) ⟪φ, g⟫ 0 := by
  simpa using hasDerivAt_inner_waveDuhamelSolution hφψ f g hG 0

/-- *The wave equation in the sense of distributions.* For every Schwartz function {lean}`φ` and
continuous forcing {lean}`G`, the derivative of $`t \mapsto \langle \varphi, u(t) \rangle` has
derivative $`\langle \Delta\varphi, u(t) \rangle + \langle \varphi, G(t) \rangle`. -/
theorem hasDerivAt_deriv_inner_toLp_waveDuhamelSolution (φ : 𝓢(E, F))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (deriv fun t ↦ ⟪φ.toLp 2, waveDuhamelSolution F f g G t⟫)
      (⟪(Δ φ).toLp 2, waveDuhamelSolution F f g G t⟫ + ⟪φ.toLp 2, G t⟫) t :=
  hasDerivAt_deriv_inner_waveDuhamelSolution (by simp) f g hG t

/-- *Duhamel's formula is a weak solution* of the wave equation $`\partial_t^2 u - \Delta u = G`,
$`u(0) = f`, $`\partial_t u(0) = g`, for continuous forcing {lean}`G`: for all
$`\varphi, \psi \in L^2` with $`\Delta\varphi = \psi` and every time {lean}`t`,

$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + t \langle \varphi, g \rangle + \int_0^t (t - r) (\langle \psi, u(r) \rangle + \langle \varphi, G(r) \rangle) \, dr`.
-/
theorem inner_waveDuhamelSolution (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    ⟪φ, waveDuhamelSolution F f g G t⟫ = ⟪φ, f⟫ + t • ⟪φ, g⟫ +
      ∫ r in (0 : ℝ)..t, (t - r) • (⟪ψ, waveDuhamelSolution F f g G r⟫ + ⟪φ, G r⟫) := by
  have hc : Continuous fun r ↦ ⟪ψ, waveDuhamelSolution F f g G r⟫ + ⟪φ, G r⟫ :=
    (continuous_const.inner (continuous_waveDuhamelSolution f g hG)).add
      (continuous_const.inner hG)
  rw [intervalIntegral.eq_add_sub_smul_add_integral_sub_smul
    (fun τ _ ↦ (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG τ).differentiableAt.hasDerivAt)
    (fun τ _ ↦ hasDerivAt_deriv_inner_waveDuhamelSolution hφψ f g hG τ) hc.continuousOn,
    (hasDerivAt_inner_waveDuhamelSolution_zero hφψ f g hG).deriv, waveDuhamelSolution_zero,
    sub_zero]

/-- *The wave equation in the sense of distributions, integrated in time.* Duhamel's formula
satisfies the weak formulation against every Schwartz function {lean}`φ`:
$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + t \langle \varphi, g \rangle + \int_0^t (t - r) (\langle \Delta\varphi, u(r) \rangle + \langle \varphi, G(r) \rangle) \, dr`.
-/
theorem inner_toLp_waveDuhamelSolution (φ : 𝓢(E, F)) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) (t : ℝ) :
    ⟪φ.toLp 2, waveDuhamelSolution F f g G t⟫ = ⟪φ.toLp 2, f⟫ + t • ⟪φ.toLp 2, g⟫ +
      ∫ r in (0 : ℝ)..t,
        (t - r) • (⟪(Δ φ).toLp 2, waveDuhamelSolution F f g G r⟫ + ⟪φ.toLp 2, G r⟫) :=
  inner_waveDuhamelSolution (by simp) f g hG t

/-- *The wave equation tested in space and time.* For a test function $`\varphi \in L^2` with
$`\Delta\varphi = \psi \in L^2`, continuous forcing {lean}`G` and a compactly supported $`C^2`
function {lean}`θ` of time, the solution
$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g + \int_0^t D^{-1} \sin((t - s)D) G(s) \, ds` satisfies

$`\int \theta''(t) \langle \varphi, u(t) \rangle \, dt = \int \theta(t) (\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle) \, dt`,

that is $`\partial_t^2 u - \Delta u = G` tested against $`\theta(t) \varphi(x)`. -/
theorem integral_deriv_deriv_mul_inner_waveDuhamelSolution
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      ∫ t, θ t * (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) := by
  set a : ℝ → ℂ := fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫
  have ha (t : ℝ) : HasDerivAt a (deriv a t) t :=
    (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG t).differentiableAt.hasDerivAt
  have ha' (t : ℝ) := hasDerivAt_deriv_inner_waveDuhamelSolution hφψ f g hG t
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hθ'' (t : ℝ) : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
    (hθ'.differentiable one_ne_zero t).hasDerivAt
  have hθ₀ (t : ℝ) : HasDerivAt θ (deriv θ t) t := (hθ.differentiable (by norm_num) t).hasDerivAt
  have hint {v w : ℝ → ℂ} (hv : Continuous v) (hw : Continuous w) (hvc : HasCompactSupport v) :
      Integrable (v * w) := (hv.mul hw).integrable_of_hasCompactSupport hvc.mul_right
  have hca : Continuous a := continuous_iff_continuousAt.2 fun t ↦ (ha t).continuousAt
  have hca' : Continuous (deriv a) := continuous_iff_continuousAt.2 fun t ↦ (ha' t).continuousAt
  have hcb : Continuous fun t ↦ ⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫ :=
    (continuous_const.inner (continuous_waveDuhamelSolution f g hG)).add
      (continuous_const.inner hG)
  -- Integrate by parts twice: `∫ θ'' a = -∫ θ' a' = ∫ θ a''`.
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ ↦ hθ'' t) (fun t _ ↦ ha t)
    (hint hθ'.continuous hca' hθc.deriv) (hint (hθ'.continuous_deriv le_rfl) hca hθc.deriv.deriv)
    (hint hθ'.continuous hca hθc.deriv)
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ ↦ hθ₀ t) (fun t _ ↦ ha' t)
    (hint hθ.continuous hcb hθc) (hint hθ'.continuous hca' hθc.deriv)
    (hint hθ.continuous hca' hθc)
  rw [h₂, h₁, neg_neg]

/-- If continuous forcings $`K_n` converge to an integrable forcing {lean}`G` in $`L^1`, the
solutions tested against $`w(t) \chi` converge, for every continuous compactly supported {lean}`w`.
-/
private theorem tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto
    (f g χ : Lp F 2 (volume : Measure E)) {K : ℕ → ℝ → Lp F 2 (volume : Measure E)}
    (hKc : ∀ n, Continuous (K n)) (hK : ∀ n, Integrable (K n)) (hG : Integrable G)
    (hKG : Tendsto (fun n ↦ ∫ s, ‖K n s - G s‖) atTop (𝓝 0)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) :
    Tendsto (fun n ↦ ∫ t, w t * ⟪χ, waveDuhamelSolution F f g (K n) t⟫) atTop
      (𝓝 (∫ t, w t * ⟪χ, waveDuhamelSolution F f g G t⟫)) := by
  have hle {k : ℝ → Lp F 2 (volume : Measure E)} (hk : Integrable k) (t : ℝ) :
      ∫ s in Ι 0 t, ‖k s‖ ≤ ∫ s, ‖k s‖ :=
    setIntegral_le_integral hk.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
  -- At time `t` the solutions are at distance at most `|t| ∫ ‖Kₙ - G‖` from the limit.
  have hdist (n : ℕ) (t : ℝ) :
      ‖waveDuhamelSolution F f g (K n) t - waveDuhamelSolution F f g G t‖ ≤
        |t| * ∫ s, ‖K n s - G s‖ :=
    (norm_waveDuhamelSolution_sub_waveDuhamelSolution_le f g (hK n).intervalIntegrable
      hG.intervalIntegrable).trans
        (mul_le_mul_of_nonneg_left (hle ((hK n).sub hG) t) (abs_nonneg t))
  have hu (t : ℝ) : ‖waveDuhamelSolution F f g G t‖ ≤ ‖f‖ + |t| * ‖g‖ + |t| * ∫ s, ‖G s‖ :=
    (norm_waveDuhamelSolution_le_mul_setIntegral f g hG.norm.intervalIntegrable).trans
      (by linarith [mul_le_mul_of_nonneg_left (hle hG t) (abs_nonneg t)])
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖w t‖ * (‖χ‖ * (‖f‖ + |t| * ‖g‖ + |t| * ((∫ s, ‖G s‖) + 1))))
    (Eventually.of_forall fun n ↦ (hw.mul (continuous_const.inner
      (continuous_waveDuhamelSolution f g (hKc n)))).aestronglyMeasurable) ?_
    ((by fun_prop : Continuous fun t ↦ ‖w t‖ *
      (‖χ‖ * (‖f‖ + |t| * ‖g‖ + |t| * ((∫ s, ‖G s‖) + 1)))).integrable_of_hasCompactSupport
        hwc.norm.mul_right) (Eventually.of_forall fun t ↦ ?_)
  · -- Once `∫ ‖Kₙ - G‖ ≤ 1`, the solutions are bounded by `‖u(t)‖ + |t|`.
    filter_upwards [hKG.eventually (eventually_le_nhds zero_lt_one)] with n hn
    refine Eventually.of_forall fun t ↦ ?_
    rw [norm_mul]
    gcongr
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left hn (abs_nonneg t)
    linarith [norm_le_insert' (waveDuhamelSolution F f g (K n) t)
      (waveDuhamelSolution F f g G t), hdist n t, hu t]
  · refine (tendsto_const_nhds.inner (tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (hdist · t) ?_))).const_mul (w t)
    simpa using hKG.const_mul |t|

/-- {name}`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution` for forcing integrable on
$`\mathbb{R}`. -/
private theorem integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrable
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Integrable G) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) + ∫ t, θ t * ⟪φ, G t⟫ := by
  -- Approximate `G` in `L¹` by continuous forcings `K n`, for which the identity holds.
  choose K _ hKG hKc hK using fun n : ℕ ↦
    hG.exists_hasCompactSupport_integral_sub_le (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  have hKG' : Tendsto (fun n ↦ ∫ s, ‖K n s - G s‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_congr_ae (Eventually.of_forall fun s ↦
        norm_sub_rev (K n s) (G s))).trans_le (hKG n)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hint {k : ℝ → Lp F 2 (volume : Measure E)} (hk : Integrable k) :
      Integrable fun t ↦ θ t * ⟪φ, k t⟫ :=
    (hk.const_inner φ).bdd_mul hθ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  -- The forcing term converges, since `θ` is bounded.
  have hforce : Tendsto (fun n ↦ ∫ t, θ t * ⟪φ, K n t⟫) atTop (𝓝 (∫ t, θ t * ⟪φ, G t⟫)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ C * ‖φ‖ * ∫ s, ‖K n s - G s‖) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using hKG'.const_mul (C * ‖φ‖))
    rw [← integral_sub (hint (hK n)) (hint hG)]
    calc ‖∫ t, (θ t * ⟪φ, K n t⟫ - θ t * ⟪φ, G t⟫)‖
        ≤ ∫ t, C * ‖φ‖ * ‖K n t - G t‖ := by
          refine norm_integral_le_of_norm_le (((hK n).sub hG).norm.const_mul _)
            (Eventually.of_forall fun t ↦ ?_)
          rw [← mul_sub, ← inner_sub_right, norm_mul, mul_assoc]
          exact mul_le_mul (hC t) (norm_inner_le_norm _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (hC t))
      _ = C * ‖φ‖ * ∫ t, ‖K n t - G t‖ := integral_const_mul _ _
  have hn (n : ℕ) : ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g (K n) t⟫ =
      (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g (K n) t⟫) + ∫ t, θ t * ⟪φ, K n t⟫ := by
    have h₁ : Integrable fun t ↦ θ t * ⟪ψ, waveDuhamelSolution F f g (K n) t⟫ :=
      (hθ.continuous.mul (continuous_const.inner
        (continuous_waveDuhamelSolution f g (hKc n)))).integrable_of_hasCompactSupport
          hθc.mul_right
    rw [integral_deriv_deriv_mul_inner_waveDuhamelSolution hφψ f g (hKc n) hθ hθc,
      ← integral_add h₁ (hint (hK n))]
    simp only [mul_add]
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  exact tendsto_nhds_unique
    ((tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto f g φ hKc hK hG hKG'
      (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv).congr hn)
    ((tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto f g ψ hKc hK hG hKG'
      hθ.continuous hθc).add hforce)

/-- A function of time with support in {lean}`s` vanishes outside {lean}`s`, and so does its second
derivative. -/
private theorem eq_zero_and_deriv_deriv_eq_zero_of_tsupport_subset {θ : ℝ → ℂ} {s : Set ℝ}
    (hθs : tsupport θ ⊆ s) : (∀ t ∉ s, θ t = 0) ∧ ∀ t ∉ s, deriv (deriv θ) t = 0 :=
  ⟨fun _ ht ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ht (hθs h),
    fun _ ht ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      ht (hθs (tsupport_deriv_subset (tsupport_deriv_subset h)))⟩

/-- *The wave equation tested in space and time, for integrable forcing.* Let $`a \le 0 \le b`, let
the forcing {lean}`G` be integrable on $`[a, b]`, and let {lean}`θ` be a $`C^2` function of time
vanishing outside $`[a, b]`. For a test function $`\varphi \in L^2` with
$`\Delta\varphi = \psi \in L^2`, the solution
$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g + \int_0^t D^{-1} \sin((t - s)D) G(s) \, ds` satisfies

$`\int \theta''(t) \langle \varphi, u(t) \rangle \, dt = \int \theta(t) \langle \psi, u(t) \rangle \, dt + \int \theta(t) \langle \varphi, G(t) \rangle \, dt`,

that is $`\partial_t^2 u - \Delta u = G` tested against $`\theta(t) \varphi(x)`. For continuous
forcing and every compactly supported {lean}`θ` this is
{name}`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution`. -/
theorem integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E)) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hG : IntegrableOn G (Set.Icc a b)) {θ : ℝ → ℂ}
    (hθ : ContDiff ℝ 2 θ) (hθab : tsupport θ ⊆ Set.Icc a b) :
    ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) + ∫ t, θ t * ⟪φ, G t⟫ := by
  -- Only the values of `G` on `[a, b]` enter, so `G` may be replaced by `H = 1_{[a, b]} G`.
  set H := (Set.Icc a b).indicator G
  have huH {t : ℝ} (ht : t ∈ Set.Icc a b) :
      waveDuhamelSolution F f g G t = waveDuhamelSolution F f g H t :=
    (waveDuhamelSolution_indicator_Icc f g ha hb ht).symm
  obtain ⟨hθ0, hθ''0⟩ := eq_zero_and_deriv_deriv_eq_zero_of_tsupport_subset hθab
  have key {w X Y : ℝ → ℂ} (hw : ∀ t ∉ Set.Icc a b, w t = 0)
      (hXY : ∀ t ∈ Set.Icc a b, X t = Y t) : ∫ t, w t * X t = ∫ t, w t * Y t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc a b
    · simp only [hXY t ht]
    · simp only [hw t ht, zero_mul]
  calc ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫
      = ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g H t⟫ :=
        key hθ''0 fun t ht ↦ by rw [huH ht]
    _ = (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g H t⟫) + ∫ t, θ t * ⟪φ, H t⟫ :=
        integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrable hφψ f g
          (hG.integrable_indicator measurableSet_Icc) hθ
          (isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) hθab)
    _ = (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) + ∫ t, θ t * ⟪φ, G t⟫ := by
        congr 1
        · exact key hθ0 fun t ht ↦ by rw [huH ht]
        · exact key hθ0 fun t ht ↦ by rw [show H t = G t from Set.indicator_of_mem ht G]

/-- On $`[0, T]`, for forcings {lean}`G` and {lean}`K` integrable on $`[0, T]`, the solutions with
the same data differ by at most $`T \int_0^T \|G(s) - K(s)\| \, ds`. -/
private theorem norm_waveDuhamelSolution_sub_waveDuhamelSolution_le_of_integrableOn
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T t : ℝ}
    (hG : IntegrableOn G (Set.Icc 0 T)) (hK : IntegrableOn K (Set.Icc 0 T))
    (ht : t ∈ Set.Icc 0 T) :
    ‖waveDuhamelSolution F f g G t - waveDuhamelSolution F f g K t‖ ≤
      T * ∫ s in Set.Icc 0 T, ‖G s - K s‖ := by
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  refine (norm_waveDuhamelSolution_sub_waveDuhamelSolution_le f g
    (hG.mono_set hsub).intervalIntegrable (hK.mono_set hsub).intervalIntegrable).trans ?_
  rw [abs_of_nonneg ht.1]
  exact mul_le_mul ht.2 (setIntegral_mono_set (hG.sub hK).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun x hx ↦ (Set.uIoc_subset_uIcc.trans hsub) hx))
    (integral_nonneg fun _ ↦ norm_nonneg _) (ht.1.trans ht.2)

/-- On $`[a, b] \ni 0`, for forcing {lean}`K` integrable on $`[a, b]` and {lean}`w` continuous on
$`[a, b]`, the function $`t \mapsto w(t) \langle \chi, u(t) \rangle` is integrable on $`[a, b]`. -/
private theorem integrableOn_mul_inner_waveDuhamelSolution (f g : Lp F 2 (volume : Measure E))
    {K : ℝ → Lp F 2 (volume : Measure E)} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hK : IntegrableOn K (Set.Icc a b)) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc a b))
    (χ : Lp F 2 (volume : Measure E)) :
    IntegrableOn (fun t ↦ w t * ⟪χ, waveDuhamelSolution F f g K t⟫) (Set.Icc a b) :=
  (hw.mul (continuousOn_const.inner
    (continuousOn_waveDuhamelSolution_of_integrableOn f g ha hb hK))).integrableOn_Icc

/-- For forcing {lean}`K` integrable on $`[0, T]` and {lean}`w` continuous on $`[0, T]`, the
right-hand side of the weak formulation splits as
$`\int_0^T w (\langle \xi, u \rangle + \langle \chi, K \rangle) = \int_0^T w \langle \xi, u \rangle + \int_0^T w \langle \chi, K \rangle`.
-/
private theorem setIntegral_mul_inner_waveDuhamelSolution_add_inner
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hT : 0 ≤ T) (hK : IntegrableOn K (Set.Icc 0 T)) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Set.Icc 0 T)) (ξ χ : Lp F 2 (volume : Measure E)) :
    ∫ t in Set.Icc 0 T, w t * (⟪ξ, waveDuhamelSolution F f g K t⟫ + ⟪χ, K t⟫) =
      (∫ t in Set.Icc 0 T, w t * ⟪ξ, waveDuhamelSolution F f g K t⟫) +
        ∫ t in Set.Icc 0 T, w t * ⟪χ, K t⟫ := by
  simp_rw [mul_add]
  exact integral_add (integrableOn_mul_inner_waveDuhamelSolution f g le_rfl hT hK hw ξ)
    (IntegrableOn.continuousOn_mul hw (hK.const_inner χ) isCompact_Icc)

/-- The wave equation for continuous forcing, tested against $`\theta(t) \varphi(x)` on $`[0, T]`
for a $`C^2` function {lean}`θ` vanishing with its derivative at {lean}`T`, by integrating by parts
twice on $`[0, T]`. -/
private theorem setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution_of_continuous
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) {T : ℝ} (hT : 0 ≤ T) (hθT : θ T = 0)
    (hθ'T : deriv θ T = 0) :
    ∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      θ 0 * ⟪φ, g⟫ - deriv θ 0 * ⟪φ, f⟫ +
        ∫ t in Set.Icc 0 T, θ t * (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) := by
  set a : ℝ → ℂ := fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫
  have ha (t : ℝ) : HasDerivAt a (deriv a t) t :=
    (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG t).differentiableAt.hasDerivAt
  have ha' (t : ℝ) := hasDerivAt_deriv_inner_waveDuhamelSolution hφψ f g hG t
  have ha₀ : deriv a 0 = ⟪φ, g⟫ := (hasDerivAt_inner_waveDuhamelSolution_zero hφψ f g hG).deriv
  have ha0 : a 0 = ⟪φ, f⟫ := by simp [a]
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hθ'' (t : ℝ) : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
    (hθ'.differentiable one_ne_zero t).hasDerivAt
  have hθ₀ (t : ℝ) : HasDerivAt θ (deriv θ t) t := (hθ.differentiable (by norm_num) t).hasDerivAt
  have hca' : Continuous (deriv a) := continuous_iff_continuousAt.2 fun t ↦ (ha' t).continuousAt
  have hcb : Continuous fun t ↦ ⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫ :=
    (continuous_const.inner (continuous_waveDuhamelSolution f g hG)).add
      (continuous_const.inner hG)
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  -- Integrate by parts twice: `∫₀ᵀ θ'' a = -θ'(0) a(0) - ∫₀ᵀ θ' a'` and
  -- `∫₀ᵀ θ' a' = -θ(0) a'(0) - ∫₀ᵀ θ a''`, the boundary terms at `T` vanishing.
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (fun t _ ↦ hθ'' t) (fun t _ ↦ ha t)
    ((hθ'.continuous_deriv le_rfl).intervalIntegrable _ _) (hca'.intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (fun t _ ↦ hθ₀ t) (fun t _ ↦ ha' t) (hθ'.continuous.intervalIntegrable _ _)
    (hcb.intervalIntegrable _ _)
  rw [hθ'T, zero_mul, zero_sub, ha0] at h₁
  rw [hθT, zero_mul, zero_sub, ha₀] at h₂
  linear_combination h₁ - h₂

/-- For forcings {lean}`G` and {lean}`K` integrable on $`[0, T]` and a continuous function {lean}`w`
bounded by {lean}`M` on $`[0, T]`, the pairings $`\int_0^T w(t) \langle \chi, u(t) \rangle \, dt` of
the two solutions with the same data differ by at most
$`M \|\chi\| T^2 \int_0^T \|G(s) - K(s)\| \, ds`. -/
private theorem norm_setIntegral_mul_inner_waveDuhamelSolution_sub_le
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hT : 0 ≤ T) (hG : IntegrableOn G (Set.Icc 0 T)) (hK : IntegrableOn K (Set.Icc 0 T))
    {w : ℝ → ℂ} (hw : Continuous w) {M : ℝ} (hM : ∀ t ∈ Set.Icc 0 T, ‖w t‖ ≤ M)
    (χ : Lp F 2 (volume : Measure E)) :
    ‖(∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g G t⟫) -
        ∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g K t⟫‖ ≤
      M * ‖χ‖ * T * (∫ s in Set.Icc 0 T, ‖G s - K s‖) * T := by
  rw [← integral_sub
    (integrableOn_mul_inner_waveDuhamelSolution f g le_rfl hT hG hw.continuousOn χ)
    (integrableOn_mul_inner_waveDuhamelSolution f g le_rfl hT hK hw.continuousOn χ)]
  simp_rw [← mul_sub, ← inner_sub_right]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := M * (‖χ‖ * (T * ∫ s in Set.Icc 0 T, ‖G s - K s‖))) measure_Icc_lt_top
    fun t ht ↦ ?_).trans (le_of_eq (by rw [Real.volume_real_Icc_of_le hT, sub_zero]; ring))
  rw [norm_mul]
  exact mul_le_mul (hM t ht) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_waveDuhamelSolution_sub_waveDuhamelSolution_le_of_integrableOn f g hG hK ht)
    (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans (hM t ht))

/-- For forcings {lean}`G` and {lean}`K` integrable on $`[0, T]` and a continuous function {lean}`w`
bounded by $`M \ge 0` on $`[0, T]`, the right-hand sides
$`\int_0^T w(t) (\langle \chi, u(t) \rangle + \langle \varphi, G(t) \rangle) \, dt` of the weak
formulation for the two solutions with the same data differ by at most
$`(M \|\chi\| T^2 + M \|\varphi\|) \int_0^T \|G(s) - K(s)\| \, ds`. -/
private theorem norm_setIntegral_mul_inner_add_setIntegral_mul_inner_sub_le
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hT : 0 ≤ T) (hG : IntegrableOn G (Set.Icc 0 T)) (hK : IntegrableOn K (Set.Icc 0 T))
    {w : ℝ → ℂ} (hw : Continuous w) {M : ℝ} (hM : ∀ t ∈ Set.Icc 0 T, ‖w t‖ ≤ M) (hM0 : 0 ≤ M)
    (χ : Lp F 2 (volume : Measure E)) :
    ‖((∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g G t⟫) +
          ∫ t in Set.Icc 0 T, w t * ⟪φ, G t⟫) -
        ((∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g K t⟫) +
          ∫ t in Set.Icc 0 T, w t * ⟪φ, K t⟫)‖ ≤
      (M * ‖χ‖ * T * T + M * ‖φ‖) * ∫ s in Set.Icc 0 T, ‖G s - K s‖ := by
  -- The forcing terms differ by at most `M ‖φ‖ ∫₀ᵀ ‖G - K‖`.
  have hf : ‖(∫ t in Set.Icc 0 T, w t * ⟪φ, G t⟫) - ∫ t in Set.Icc 0 T, w t * ⟪φ, K t⟫‖ ≤
      M * ‖φ‖ * ∫ s in Set.Icc 0 T, ‖G s - K s‖ := by
    rw [← integral_sub
      (IntegrableOn.continuousOn_mul hw.continuousOn (hG.const_inner φ) isCompact_Icc)
      (IntegrableOn.continuousOn_mul hw.continuousOn (hK.const_inner φ) isCompact_Icc)]
    simp_rw [← mul_sub, ← inner_sub_right]
    refine (norm_integral_le_of_norm_le (((hG.sub hK).norm.const_mul (M * ‖φ‖)))
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)).trans
        (le_of_eq (by simp only [integral_const_mul, Pi.sub_apply]))
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hM t ht) (norm_inner_le_norm _ _) (norm_nonneg _) hM0
  rw [add_sub_add_comm]
  refine ((norm_add_le _ _).trans (add_le_add
    (norm_setIntegral_mul_inner_waveDuhamelSolution_sub_le f g hT hG hK hw hM χ) hf)).trans
      (le_of_eq (by ring))

/-- *The weak formulation of the Cauchy problem on $`[0, T]`.* Let $`T \ge 0`, let {lean}`G` be
integrable on $`[0, T]`, let $`\varphi \in L^2` have $`\Delta\varphi = \psi \in L^2`, and let
{lean}`θ` be a $`C^2` function of time vanishing with its derivative at {lean}`T`. Then the solution
$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g + \int_0^t D^{-1} \sin((t - s)D) G(s) \, ds` satisfies

$`\int_0^T \theta''(t) \langle \varphi, u(t) \rangle \, dt = \theta(0) \langle \varphi, g \rangle - \theta'(0) \langle \varphi, f \rangle + \int_0^T \theta(t) (\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle) \, dt`.

This is $`\partial_t^2 u - \Delta u = G` on $`(0, T)` tested against $`\theta(t) \varphi(x)`,
together with the initial conditions $`u(0) = f` and $`\partial_t u(0) = g`, which give the boundary
terms at $`t = 0`. -/
theorem setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E)) {T : ℝ}
    (hT : 0 ≤ T) (hG : IntegrableOn G (Set.Icc 0 T)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ)
    (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    ∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      θ 0 * ⟪φ, g⟫ - deriv θ 0 * ⟪φ, f⟫ +
        ∫ t in Set.Icc 0 T, θ t * (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) := by
  have hθ'' : Continuous (deriv (deriv θ)) := (hθ.deriv' (n := 1)).continuous_deriv le_rfl
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hθ''.continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hθ.continuous.continuousOn
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT⟩)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT⟩)
  rw [setIntegral_mul_inner_waveDuhamelSolution_add_inner f g hT hG hθ.continuous.continuousOn]
  set C := M₂ * ‖φ‖ * T * T + (M₀ * ‖ψ‖ * T * T + M₀ * ‖φ‖)
  -- Both sides are Lipschitz in the forcing in `L¹(0, T; L²)`, and the identity holds for the
  -- continuous forcings, which are dense there.
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨H, hHc, hHi, hHG⟩ :=
    hG.exists_continuous_setIntegral_norm_sub_le measure_Icc_lt_top.ne (ε := ε / (C + 1))
      (by positivity)
  have hH := setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution_of_continuous hφψ f g hHc hθ hT
    hθT hθ'T
  rw [setIntegral_mul_inner_waveDuhamelSolution_add_inner f g hT hHi hθ.continuous.continuousOn]
    at hH
  rw [dist_eq_norm]
  calc _ = ‖((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫) -
          ∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g H t⟫) -
        (((∫ t in Set.Icc 0 T, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) +
            ∫ t in Set.Icc 0 T, θ t * ⟪φ, G t⟫) -
          ((∫ t in Set.Icc 0 T, θ t * ⟪ψ, waveDuhamelSolution F f g H t⟫) +
            ∫ t in Set.Icc 0 T, θ t * ⟪φ, H t⟫))‖ := by
        congr 1
        linear_combination hH
    _ ≤ C * ∫ s in Set.Icc 0 T, ‖G s - H s‖ :=
        ((norm_sub_le _ _).trans (add_le_add
          (norm_setIntegral_mul_inner_waveDuhamelSolution_sub_le f g hT hG hHi hθ'' hM₂ φ)
          (norm_setIntegral_mul_inner_add_setIntegral_mul_inner_sub_le f g hT hG hHi
            hθ.continuous hM₀ hM₀0 ψ))).trans (le_of_eq (by ring))
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hHG (by positivity)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The distributional Laplacian of a Schwartz function in $`L^2` is the Laplacian in $`L^2`. -/
private theorem laplacian_toLp_eq_toLp_laplacian (χ : 𝓢(E, F)) :
    Δ ((χ.toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (((Δ χ).toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  simp

/-- On $`[a, b] \ni 0`, against $`\vartheta(t) \chi(x)` with {lean}`ϑ` continuous, the pairings of
solutions with forcings integrable on $`[a, b]` converge to those of their limit {lean}`U` in
$`L^q([a, b]; L^r_x)`, $`1 \le q`. -/
private theorem tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc a b))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc a b))) l (𝓝 0))
    (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) :
    Tendsto (fun i ↦ ∫ t in Set.Icc a b,
        ϑ t * ⟪χ.toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫) l
      (𝓝 (∫ t in Set.Icc a b, ϑ t * ∫ x, ⟪χ x, U t x⟫)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hϑ.continuousOn
  exact tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub hq hae hlim
    (χ.coeFn_toLp (p := 2) two_ne_zero volume)
    (χ.memLp r.conjExponent (by simp [ENNReal.conjExponent]))
    (MemLp.of_bound hϑ.aestronglyMeasurable M (ae_restrict_of_forall_mem measurableSet_Icc hM))
    (fun i ↦ (continuousOn_waveDuhamelSolution_of_integrableOn (f i) (g i) ha hb
      (hG i)).aestronglyMeasurable measurableSet_Icc)
    fun i ↦ integrableOn_mul_inner_waveDuhamelSolution _ _ ha hb (hG i) hϑ.continuousOn _

/-- On $`[a, b] \ni 0`, the pairings of solutions with forcings integrable on $`[a, b]` against
$`\vartheta(t) \chi(x)`, for continuous {lean}`ϑ` vanishing outside $`[a, b]`, converge to those of
their limit {lean}`U` in $`L^q([a, b]; L^r_x)`. -/
private theorem tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto_eLpNorm {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc a b))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc a b))) l (𝓝 0))
    (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) (hϑ0 : ∀ t ∉ Set.Icc a b, ϑ t = 0) :
    Tendsto (fun i ↦ ∫ t, ϑ t * ⟪χ.toLp 2, waveDuhamelSolution F (f i) (g i) (G i) t⟫) l
      (𝓝 (∫ t, ϑ t * ∫ x, ⟪χ x, U t x⟫)) := by
  -- Both sides are integrals over `[a, b]`.
  have hset (X : ℝ → ℂ) : ∫ t in Set.Icc a b, ϑ t * X t = ∫ t, ϑ t * X t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hϑ0 t ht, zero_mul]
  rw [← hset fun t ↦ ∫ x, ⟪χ x, U t x⟫]
  exact (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq ha hb hG hae hlim χ hϑ).congr
    fun i ↦ hset _

open Topology in
/-- *Limits of forced waves in mixed norm solve the forced wave equation.* Let $`a \le 0 \le b` and
let $`u_i(t) = \cos(tD) f_i + D^{-1} \sin(tD) g_i + \int_0^t D^{-1} \sin((t - s)D) G_i(s) \, ds` be
the solutions with data $`f_i, g_i \in L^2` and forcings $`G_i` integrable on $`[a, b]`, indexed
along a countably generated filter, and let $`U : \mathbb{R} \to L^r` with $`u_i(t) \to U(t)` in
$`L^r` for almost every $`t \in [a, b]` and $`u_i \to U` in the mixed norm $`L^q([a, b]; L^r_x)`,
for some $`1 \le q, r \le \infty`. Then for every Schwartz function {lean}`φ` and every $`C^2`
function {lean}`θ` of time vanishing outside $`[a, b]`, the forcings tested against
$`\theta(t) \varphi(x)` converge to {lean}`U` tested against
$`\theta''(t) \varphi(x) - \theta(t) \Delta\varphi(x)`:

$`\int \theta(t) \langle \varphi, G_i(t) \rangle \, dt \to \int \theta''(t) \int \langle \varphi(x), U(t)(x) \rangle \, dx \, dt - \int \theta(t) \int \langle \Delta\varphi(x), U(t)(x) \rangle \, dx \, dt`.

That is, $`\partial_t^2 U - \Delta U` is the limit of the forcings on $`(a, b)` in the sense of
distributions. Neither $`U(t)` nor any limit of the data or the forcings needs to lie in $`L^2`. -/
theorem tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc a b))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc a b))) l (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθab : tsupport θ ⊆ Set.Icc a b) :
    Tendsto (fun i ↦ ∫ t, θ t * ⟪φ.toLp 2, G i t⟫) l
      (𝓝 ((∫ t, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) - ∫ t, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫)) := by
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  obtain ⟨hθ0, hθ''0⟩ := eq_zero_and_deriv_deriv_eq_zero_of_tsupport_subset hθab
  -- Each solution satisfies the equation with its own forcing.
  have heq (i : ι) := integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn
    (laplacian_toLp_eq_toLp_laplacian φ)
    (f i) (g i) ha hb (hG i) hθ hθab
  exact ((tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto_eLpNorm hq ha hb hG hae hlim
      φ (hθ'.continuous_deriv le_rfl) hθ''0).sub
    (tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto_eLpNorm hq ha hb hG hae hlim (Δ φ)
      hθ.continuous hθ0)).congr fun i ↦ by rw [heq i, add_sub_cancel_left]

/-- *Limits of solutions in mixed norm are weak solutions of the Cauchy problem.* Let $`T \ge 0`,
let $`u_i(t) = \cos(tD) f_i + D^{-1} \sin(tD) g_i + \int_0^t D^{-1} \sin((t - s)D) G_i(s) \, ds` be
solutions with data $`f_i, g_i \in L^2` and forcings $`G_i` integrable on $`[0, T]`, indexed along a
countably generated filter, and let $`U : \mathbb{R} \to L^r` with $`u_i(t) \to U(t)` in $`L^r` for
almost every $`t \in [0, T]` and $`u_i \to U` in $`L^q(0, T; L^r_x)`, $`1 \le q`. Then for every
Schwartz function {lean}`φ` and every $`C^2` function {lean}`θ` of time vanishing with its
derivative at {lean}`T`, the terms

$`\theta(0) \langle \varphi, g_i \rangle - \theta'(0) \langle \varphi, f_i \rangle + \int_0^T \theta(t) \langle \varphi, G_i(t) \rangle \, dt`

of the weak formulation ({name}`TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`) that
involve the data and the forcing converge, to
$`\int_0^T \theta''(t) \int \langle \varphi(x), U(t)(x) \rangle \, dx \, dt - \int_0^T \theta(t) \int \langle \Delta\varphi(x), U(t)(x) \rangle \, dx \, dt`.
Neither $`U(t)` nor any limit of the data or of the forcings needs to lie in $`L^2`. -/
theorem tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {T : ℝ}
    (hT : 0 ≤ T) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) l (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    Tendsto (fun i ↦ θ 0 * ⟪φ.toLp 2 volume, g i⟫ - deriv θ 0 * ⟪φ.toLp 2 volume, f i⟫ +
        ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, G i t⟫) l
      (𝓝 ((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) -
        ∫ t in Set.Icc 0 T, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫)) := by
  -- Each solution satisfies the weak formulation of its own Cauchy problem.
  have heq (i : ι) : θ 0 * ⟪φ.toLp 2 volume, g i⟫ - deriv θ 0 * ⟪φ.toLp 2 volume, f i⟫ +
      ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, G i t⟫ =
        (∫ t in Set.Icc 0 T, deriv (deriv θ) t *
          ⟪φ.toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫) -
        ∫ t in Set.Icc 0 T, θ t *
          ⟪(Δ φ).toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫ := by
    rw [setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution
      (laplacian_toLp_eq_toLp_laplacian φ) (f i) (g i) hT (hG i) hθ hθT
      hθ'T, setIntegral_mul_inner_waveDuhamelSolution_add_inner (f i) (g i) hT (hG i)
      hθ.continuous.continuousOn]
    ring
  have hθ'' : Continuous (deriv (deriv θ)) := (hθ.deriv' (n := 1)).continuous_deriv le_rfl
  simp_rw [heq]
  exact (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq le_rfl hT hG hae hlim φ
    hθ'').sub (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq le_rfl hT hG hae hlim
      (Δ φ) hθ.continuous)

/-- *Sums of series of solutions in mixed norm are weak solutions of the Cauchy problem.* Let
$`T \ge 0` and let
$`u_i(t) = \cos(tD) f_i + D^{-1} \sin(tD) g_i + \int_0^t D^{-1} \sin((t - s)D) G_i(s) \, ds`, $`i`
in a countable type, be solutions with data $`f_i, g_i \in L^2` and forcings $`G_i` integrable on
$`[0, T]`, whose series converges to $`U : \mathbb{R} \to L^r` in $`L^q(0, T; L^r_x)`, $`1 \le q`,
as for the dyadic Duhamel series with Besov data and dyadic forcing
({name (scope := "TauCeti.Analysis.PDE.Wave.CauchyProblem")}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block`)
and with $`\dot H^{\gamma}` data and square-summable forcing
({name (scope := "TauCeti.Analysis.PDE.Wave.Sobolev.CauchyProblem")}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block_sq`).
Then for every Schwartz function {lean}`φ` and every $`C^2` function {lean}`θ` of time vanishing
with its derivative at {lean}`T`, the series of the data and forcing terms converges:

$`\sum_i (\theta(0) \langle \varphi, g_i \rangle - \theta'(0) \langle \varphi, f_i \rangle + \int_0^T \theta(t) \langle \varphi, G_i(t) \rangle \, dt)`
$`= \int_0^T \theta''(t) \int \langle \varphi(x), U(t)(x) \rangle \, dx \, dt - \int_0^T \theta(t) \int \langle \Delta\varphi(x), U(t)(x) \rangle \, dx \, dt`.

That is, {lean}`U` satisfies the weak formulation on $`[0, T)` tested against
$`\theta(t) \varphi(x)`, with the data and forcing terms summed jointly over $`i`; the series of the
$`f_i`, $`g_i` and $`G_i` themselves need not converge. Convergence in $`L^r` at almost every $`t`
is not needed: along every sequence of finite sets tending to {name}`atTop`, the partial sums have a
subsequence converging to {lean}`U` in $`L^r` at almost every $`t`
({name}`MeasureTheory.exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm`), along which
{name}`TauCeti.tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution` applies. -/
theorem hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution {ι : Type*}
    [Countable ι] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {T : ℝ} (hT : 0 ≤ T)
    {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    HasSum (fun i ↦ θ 0 * ⟪φ.toLp 2 volume, g i⟫ - deriv θ 0 * ⟪φ.toLp 2 volume, f i⟫ +
        ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, G i t⟫)
      ((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) -
        ∫ t in Set.Icc 0 T, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫) := by
  -- On `[0, T]` the partial sums of the series are the solutions with the summed data.
  have hsum (s : Finset ι) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t =
        waveDuhamelSolution F (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, G i) t := by
    exact (waveDuhamelSolution_sum s f g fun i _ ↦ ((hG i).mono_set
      (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
        |>.waveSinPropagator_sub_apply).symm
  have hlim' : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
      ⇑(waveDuhamelSolution F (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) := by
    refine hlim.congr fun s ↦ eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t htT
    rw [hsum s htT]
  -- Every sequence of finite sets tending to `atTop` has a subsequence along which the solutions
  -- with the summed data converge at almost every `t ∈ [0, T]`, where the limit theorem applies.
  have h : Tendsto (fun s : Finset ι ↦ θ 0 * ⟪φ.toLp 2 volume, ∑ i ∈ s, g i⟫ -
      deriv θ 0 * ⟪φ.toLp 2 volume, ∑ i ∈ s, f i⟫ +
        ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, (∑ i ∈ s, G i) t⟫) atTop
      (𝓝 ((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) -
        ∫ t in Set.Icc 0 T, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫)) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, hms, hae⟩ := exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm
      (zero_lt_one.trans_le hq).ne' (hlim'.comp hns)
    exact ⟨ms, tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution
      (l := atTop) (f := fun k ↦ ∑ i ∈ ns (ms k), f i) (g := fun k ↦ ∑ i ∈ ns (ms k), g i)
      (G := fun k ↦ ∑ i ∈ ns (ms k), G i) hq hT
      (fun k ↦ integrable_finsetSum' _ fun i _ ↦ hG i) hae (hlim'.comp (hns.comp hms)) φ hθ hθT
      hθ'T⟩
  refine h.congr fun s ↦ ?_
  simp only [inner_sum, Finset.mul_sum, Finset.sum_apply]
  rw [integral_finsetSum s fun i _ ↦
      IntegrableOn.continuousOn_mul hθ.continuous.continuousOn ((hG i).const_inner _)
        isCompact_Icc,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- The pairings $`t \mapsto \int \langle \psi(x), U(t)(x) \rangle \, dx` with Schwartz functions of
a limit {lean}`U` in $`L^q(0, T; L^r_x)` of a series of solutions are almost everywhere strongly
measurable on $`[0, T]`: along a sequence of finite sets the partial sums converge in $`L^r` at
almost every $`t` ({name}`MeasureTheory.exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm`), and they
are continuous on $`[0, T]` with values in $`L^2`. -/
private theorem aestronglyMeasurable_integral_inner_of_tendsto_sum_waveDuhamelSolution
    {ι : Type*} [Countable ι] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {T : ℝ} (hT : 0 ≤ T)
    {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (ψ : 𝓢(E, F)) :
    AEStronglyMeasurable (fun t ↦ ∫ x, ⟪ψ x, U t x⟫) (volume.restrict (Set.Icc 0 T)) := by
  have : ((1 - r⁻¹)⁻¹).HolderConjugate r :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  obtain ⟨ns, -, hae⟩ :=
    exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm (zero_lt_one.trans_le hq).ne' hlim
  refine aestronglyMeasurable_integral_inner_of_tendsto_eLpNorm_sub (l := atTop)
    (u := fun k t ↦ ⇑(∑ i ∈ ns k, waveDuhamelSolution F (f i) (g i) (G i) t))
    (U := fun t ↦ ⇑(U t)) (ψ.memLp (1 - r⁻¹)⁻¹ (ENNReal.HolderConjugate.ne_zero _ r) volume)
    (ae_of_all _ fun t ↦ Lp.memLp (U t))
    (ae_of_all _ fun t k ↦ (ψ.memLp 2 two_ne_zero volume).integrable_inner_of_holderConjugate
      (Lp.memLp _)) (fun k ↦ ?_) hae
  -- The partial sums are continuous on `[0, T]` with values in `L²`.
  have hc : ContinuousOn (fun t ↦ ∑ i ∈ ns k, waveDuhamelSolution F (f i) (g i) (G i) t)
      (Set.Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ ↦
      continuousOn_waveDuhamelSolution_of_integrableOn _ _ le_rfl hT (hG i)
  have hm : AEStronglyMeasurable (fun t ↦ ⟪ψ.toLp 2 volume,
      ∑ i ∈ ns k, waveDuhamelSolution F (f i) (g i) (G i) t⟫)
        (volume.restrict (Set.Icc 0 T)) :=
    ((continuous_const.inner continuous_id).comp_continuousOn hc).aestronglyMeasurable
      measurableSet_Icc
  exact hm.congr (ae_of_all _ fun t ↦ (ψ.integral_inner_eq_inner_toLp _).symm)

open scoped ContDiff in
/-- *Sums of series of solutions in mixed norm are the unique weak solutions of the Cauchy problem.*
Let $`1 < r \le \infty`, $`1 \le q` and $`T \ge 0`, and let $`U : \mathbb{R} \to L^r` be the limit
in $`L^q(0, T; L^r_x)`, with $`\|U\|_{L^q(0, T; L^r_x)}` finite, of the series of the solutions
$`u_i(t) = \cos(tD) f_i + D^{-1} \sin(tD) g_i + \int_0^t D^{-1} \sin((t - s)D) G_i(s) \, ds`, $`i`
in a countable type, with data $`f_i, g_i \in L^2` and forcings $`G_i` integrable on $`[0, T]`. Let
$`V : \mathbb{R} \to L^r` have $`t \mapsto \|V(t)\|_r` integrable on $`[0, T]`, with each pairing
$`t \mapsto \int \langle \psi(x), V(t)(x) \rangle \, dx` with a Schwartz function $`\psi` almost
everywhere strongly measurable there, and let {lean}`V` be a weak solution of the same Cauchy
problem on $`[0, T)`, in the sense in which {lean}`U` is one
({name}`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`): for every
Schwartz function $`\psi` and every smooth real $`\theta` with $`\theta(T) = \theta'(T) = 0`,

$`\sum_i (\theta(0) \langle \psi, g_i \rangle - \theta'(0) \langle \psi, f_i \rangle + \int_0^T \theta(t) \langle \psi, G_i(t) \rangle \, dt)`
$`= \int_0^T \theta''(t) \int \langle \psi(x), V(t)(x) \rangle \, dx \, dt - \int_0^T \theta(t) \int \langle \Delta\psi(x), V(t)(x) \rangle \, dx \, dt`.

Then $`V(t) = U(t)` for almost every $`t \in [0, T]`. This is the uniqueness theorem for the wave
equation in $`L^1_t L^r_x`
({name}`TauCeti.ae_eq_of_forall_setIntegral_deriv_deriv_smul_integral_inner_sub_eq`), applied to
{lean}`V` and {lean}`U`; the data and forcing of the problem enter only through the series. -/
theorem ae_eq_of_hasSum_add_setIntegral_smul_inner_of_tendsto_sum_waveDuhamelSolution
    {ι : Type*} [Countable ι] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ 1) (hq : 1 ≤ q) {T : ℝ}
    (hT : 0 ≤ T) {f g : ι → Lp ℂ 2 (volume : Measure E)}
    {G : ι → ℝ → Lp ℂ 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(∑ i ∈ s, waveDuhamelSolution ℂ (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (hU : eLpNorm (fun t ↦ ‖U t‖ₑ) q (volume.restrict (Set.Icc 0 T)) ≠ ⊤)
    {V : ℝ → Lp ℂ r (volume : Measure E)} (hV : IntegrableOn (fun t ↦ ‖V t‖) (Set.Icc 0 T))
    (hVm : ∀ ψ : 𝓢(E, ℂ), AEStronglyMeasurable (fun t ↦ ∫ x, ⟪ψ x, V t x⟫)
      (volume.restrict (Set.Icc 0 T)))
    (hVsol : ∀ (ψ : 𝓢(E, ℂ)) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → θ T = 0 → deriv θ T = 0 →
      HasSum (fun i ↦ θ 0 • ⟪ψ.toLp 2 volume, g i⟫ - deriv θ 0 • ⟪ψ.toLp 2 volume, f i⟫ +
          ∫ t in Set.Icc 0 T, θ t • ⟪ψ.toLp 2 volume, G i t⟫)
        ((∫ t in Set.Icc 0 T, deriv (deriv θ) t • ∫ x, ⟪ψ x, V t x⟫) -
          ∫ t in Set.Icc 0 T, θ t • ∫ x, ⟪(Δ ψ) x, V t x⟫)) :
    V =ᵐ[volume.restrict (Set.Icc 0 T)] U := by
  set ρ := volume.restrict (Set.Icc (0 : ℝ) T)
  -- `t ↦ ‖U t‖_r` lies in `L^q`, hence in `L¹`, on `[0, T]`.
  have hUq : MemLp (fun t ↦ ‖U t‖ₑ) q ρ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').2 (lt_top_iff_ne_top.2 hU)
  have hU1 : IntegrableOn (fun t ↦ ‖U t‖) (Set.Icc 0 T) := by
    have h1 := hUq.mono_exponent hq
    refine (integrable_toReal_of_lintegral_ne_top h1.aestronglyMeasurable.aemeasurable ?_).congr
      (ae_of_all _ fun t ↦ toReal_eNorm _)
    convert h1.eLpNorm_ne_top using 1
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · simp
    · exact h1.aestronglyMeasurable
  refine ae_eq_of_forall_setIntegral_deriv_deriv_smul_integral_inner_sub_eq hr hV hU1 hVm
    (aestronglyMeasurable_integral_inner_of_tendsto_sum_waveDuhamelSolution hq hT hG hlim)
    fun ψ θ hθ hθT hθ'T ↦ ?_
  -- `U` is a weak solution with the same data and forcing, tested against `θ` read in `ℂ`.
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hθd' : Differentiable ℝ (deriv θ) :=
    (contDiff_infty_iff_deriv.1 hθ).2.differentiable (by simp)
  have hd : deriv (fun t ↦ (θ t : ℂ)) = fun t ↦ ((deriv θ t : ℝ) : ℂ) :=
    funext fun t ↦ (hθd t).hasDerivAt.ofReal_comp.deriv
  have hdd : deriv (deriv fun t ↦ (θ t : ℂ)) = fun t ↦ ((deriv (deriv θ) t : ℝ) : ℂ) := by
    rw [hd]
    exact funext fun t ↦ (hθd' t).hasDerivAt.ofReal_comp.deriv
  have hUsol := hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution hq hT hG hlim
    ψ (θ := fun t ↦ (θ t : ℂ)) ((Complex.ofRealCLM.contDiff.comp hθ).of_le (by simp))
    (by simp [hθT]) (by simp [hd, hθ'T])
  rw [hdd, hd] at hUsol
  simp only [← Complex.real_smul] at hUsol
  exact (hVsol ψ θ hθ hθT hθ'T).unique hUsol

open Topology in
/-- *Limits of free waves in mixed norm solve the wave equation.* Let
$`u_i(t) = \cos(tD) f_i + D^{-1} \sin(tD) g_i` be the free waves with data $`f_i, g_i \in L^2`,
indexed along a countably generated filter, and let $`U : \mathbb{R} \to L^r` with
$`u_i(t) \to U(t)` in $`L^r` for almost every $`t` and $`u_i \to U` in the mixed norm
$`L^q_t L^r_x`, for some $`1 \le q, r \le \infty`. Then {lean}`U` solves
$`\partial_t^2 U = \Delta U` in the sense of distributions, tested against $`\theta(t) \varphi(x)`:
for every Schwartz function {lean}`φ` and every compactly supported $`C^2` function {lean}`θ` of
time,

$`\int \theta''(t) \int \langle \varphi(x), U(t)(x) \rangle \, dx \, dt = \int \theta(t) \int \langle \Delta\varphi(x), U(t)(x) \rangle \, dx \, dt`.

Neither $`U(t)` nor any limit of the data needs to lie in $`L^2`. -/
theorem integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q)
    {f g : ι → Lp F 2 (volume : Measure E)} {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t, Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) 0 t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) 0 t)) r volume) q volume) l (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫ = ∫ t, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫ := by
  -- This is the case `G = 0` of the forced limit, on an interval `[a, b]` containing `0` and the
  -- support of `θ`.
  obtain ⟨a, ha⟩ := hθc.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hθc.isCompact.bddAbove
  have h := tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution (G := fun _ ↦ 0) hq
    (min_le_right a 0) (le_max_right b 0) (fun _ ↦ integrableOn_zero) (ae_restrict_of_ae hae)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self) φ hθ
    fun t ht ↦ ⟨min_le_of_left_le (ha ht), le_max_of_le_left (hb ht)⟩
  simp only [Pi.zero_apply, inner_zero_right, mul_zero, integral_zero] at h
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h).symm

/-! ### The retarded integral

The retarded Duhamel integral $`u(t) = \int_{s < t} D^{-1} \sin ((t - s)D) G(s) ds` solves the
forced wave equation with zero data at $`t = -\infty`. For integrable $`G` it need not exist, since
$`\|D^{-1} \sin(sD)\|` grows like $`|s|`; it does when $`s \mapsto D^{-1} \sin(sD) G(s)` is
integrable too, as for forcing terms frequency-localized away from the origin. Tested against
$`\theta(t) \varphi(x)`, the equation follows by Fubini's theorem from the integration by parts
against the free wave started at each time $`s`. -/

/-- *Fubini for the retarded pairing.* For {lean}`ϑ` continuous with compact support and
$`\chi \in L^2`, the pairing $`\int \vartheta(t) \langle \chi, u(t) \rangle \, dt` of the retarded
integral $`u(t) = \int_{s < t} D^{-1} \sin ((t - s)D) G(s) ds` is integrable in $`t` and equals
$`\int \int_{t > s} \vartheta(t) \langle \chi, D^{-1} \sin((t - s)D) G(s) \rangle \, dt \, ds`,
whose inner integral is integrable in $`s`.
-/
private theorem integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ)
    (hϑc : HasCompactSupport ϑ) (χ : Lp F 2 (volume : Measure E)) :
    Integrable (fun t ↦ ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫) ∧
      Integrable (fun s ↦ ∫ t in Set.Ioi s, ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫) ∧
      ∫ t, ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ =
        ∫ s, ∫ t in Set.Ioi s, ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
  set f : ℝ × ℝ → ℂ := {p | p.2 < p.1}.indicator
    fun p ↦ ϑ p.1 * ⟪χ, waveSinPropagator F (p.1 - p.2) (G p.2)⟫
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  -- `‖f(t, s)‖ ≤ ‖χ‖ (‖ϑ(t)‖ |t| ‖G(s)‖ + ‖ϑ(t)‖ ‖D⁻¹ sin (sD) G(s)‖)`, a sum of products.
  have hf : Integrable f (volume.prod volume) := by
    have h₁ : Integrable (fun t ↦ ‖ϑ t‖ * |t|) :=
      (hϑ.norm.mul continuous_abs).integrable_of_hasCompactSupport hϑc.norm.mul_right
    have h₂ : Integrable (fun t ↦ ‖ϑ t‖) := hϑ.norm.integrable_of_hasCompactSupport hϑc.norm
    refine (((h₁.mul_prod hG.norm).add (h₂.mul_prod hSG.norm)).const_mul ‖χ‖).mono' ?_
      (.of_forall fun p ↦ ?_)
    · exact (((hϑ.comp continuous_fst).aestronglyMeasurable).mul
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
          (aestronglyMeasurable_waveSinPropagator_sub_prod hG.aestronglyMeasurable))).indicator
          hmeas
    · simp only [f, Set.indicator_apply]
      split_ifs
      · rw [norm_mul]
        calc ‖ϑ p.1‖ * ‖⟪χ, waveSinPropagator F (p.1 - p.2) (G p.2)⟫‖
            ≤ ‖ϑ p.1‖ * (‖χ‖ * (|p.1| * ‖G p.2‖ + ‖waveSinPropagator F p.2 (G p.2)‖)) := by
              gcongr
              exact (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (norm_waveSinPropagator_sub_apply_le _ _ _)
                  (norm_nonneg _))
          _ = _ := by simp only [Pi.add_apply]; ring
      · rw [norm_zero]
        simp only [Pi.add_apply]
        positivity
  have hslice (t : ℝ) : (fun s ↦ f (t, s)) = (Set.Iio t).indicator
      fun s ↦ ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
    ext s
    simp [f, Set.indicator_apply]
  have hslice' (s : ℝ) : (fun t ↦ f (t, s)) = (Set.Ioi s).indicator
      fun t ↦ ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
    ext t
    simp [f, Set.indicator_apply]
  have hleft (t : ℝ) : ∫ s, f (t, s) =
      ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ := by
    rw [hslice, integral_indicator measurableSet_Iio, integral_const_mul,
      integral_inner ((integrable_waveSinPropagator_sub_apply hG hSG t).integrableOn)]
  have hright (s : ℝ) : ∫ t, f (t, s) =
      ∫ t in Set.Ioi s, ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
    rw [hslice', integral_indicator measurableSet_Ioi]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hleft] using hf.integral_prod_left
  · simpa only [hright] using hf.integral_prod_right
  · simp_rw [← hleft, ← hright]
    exact integral_integral_swap hf

/-- For {lean}`ϑ` continuous with compact support and $`\chi \in L^2`, the pairing
$`t \mapsto \vartheta(t) \langle \chi, u(t) \rangle` with the retarded integral
$`u(t) = \int_{s < t} D^{-1} \sin ((t - s)D) G(s) ds` is integrable, provided {lean}`G` and
$`s \mapsto D^{-1} \sin(sD) G(s)` are. -/
theorem integrable_mul_inner_setIntegral_Iio_waveSinPropagator_sub (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ)
    (hϑc : HasCompactSupport ϑ) (χ : Lp F 2 (volume : Measure E)) :
    Integrable fun t ↦ ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ :=
  (integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG hϑ hϑc χ).1

/-- *Integration by parts against a wave started at time {lean}`s`.* For $`\varphi \in L^2` with
$`\Delta\varphi = \psi \in L^2`, $`g \in L^2` and a compactly supported $`C^2` function {lean}`θ`,
the function $`k(t) = \langle \varphi, D^{-1} \sin((t - s)D) g \rangle` vanishes at $`t = s` with
derivative {lean}`⟪φ, g⟫` there and satisfies
$`k'' = \langle \psi, D^{-1} \sin((t - s)D) g \rangle`, so
$`\int_{t > s} \theta''(t) k(t) \, dt = \theta(s) \langle \varphi, g \rangle + \int_{t > s} \theta(t) \langle \psi, D^{-1} \sin((t - s)D) g \rangle \, dt`.
-/
private theorem setIntegral_Ioi_deriv_deriv_mul_inner_waveSinPropagator_sub
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (g : Lp F 2 (volume : Measure E)) {θ : ℝ → ℂ}
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (s : ℝ) :
    ∫ t in Set.Ioi s, deriv (deriv θ) t * ⟪φ, waveSinPropagator F (t - s) g⟫ =
      θ s * ⟪φ, g⟫ + ∫ t in Set.Ioi s, θ t * ⟪ψ, waveSinPropagator F (t - s) g⟫ := by
  set k : ℝ → ℂ := fun t ↦ ⟪φ, waveSinPropagator F (t - s) g⟫
  set k' : ℝ → ℂ := fun t ↦ ⟪φ, waveCosPropagator F (t - s) g⟫
  set k'' : ℝ → ℂ := fun t ↦ ⟪ψ, waveSinPropagator F (t - s) g⟫
  have hk (t : ℝ) : HasDerivAt k (k' t) t := by
    have h := (hasDerivAt_waveSinPropagator_apply (F := F) (E := E) g (t - s)).comp_sub_const t s
    have := (hasDerivAt_const t φ).inner ℂ h
    rw [inner_zero_left, add_zero] at this
    exact this
  have hk' (t : ℝ) : HasDerivAt k' (k'' t) t := by
    have h := (hasDerivAt_waveCosPropagator_apply hφψ (t - s)).comp_sub_const t s
    have := h.inner ℂ (hasDerivAt_const t g)
    rw [inner_zero_right, zero_add, inner_waveSinPropagator_apply] at this
    refine this.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact (inner_waveCosPropagator_apply _ _ _).symm
  have hck : Continuous k := continuous_iff_continuousAt.2 fun t ↦ (hk t).continuousAt
  have hck' : Continuous k' := continuous_iff_continuousAt.2 fun t ↦ (hk' t).continuousAt
  have hck'' : Continuous k'' :=
    continuous_const.inner ((continuous_waveSinPropagator_apply g).comp (continuous_sub_right s))
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hθ₀ (t : ℝ) : HasDerivAt θ (deriv θ t) t := (hθ.differentiable (by norm_num) t).hasDerivAt
  have hθ'' (t : ℝ) : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
    (hθ'.differentiable one_ne_zero t).hasDerivAt
  have hint {v w : ℝ → ℂ} (hv : Continuous v) (hw : Continuous w) (hc : HasCompactSupport (v * w)) :
      IntegrableOn (v * w) (Set.Ioi s) :=
    ((hv.mul hw).integrable_of_hasCompactSupport hc).integrableOn
  have hs {v w : ℝ → ℂ} (hv : Continuous v) (hw : Continuous w) :
      Tendsto (v * w) (𝓝[>] s) (𝓝 (v s * w s)) :=
    ((hv.mul hw).tendsto s).mono_left nhdsWithin_le_nhds
  have hk0 : k s = 0 := by simp [k]
  have hk'0 : k' s = ⟪φ, g⟫ := by simp [k']
  -- Integrate by parts twice: `∫ θ'' k = -∫ θ' k' = θ(s) k'(s) + ∫ θ k''`, the boundary terms at
  -- infinity vanishing by compact support.
  have h₁ := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ ↦ hθ'' t) (fun t _ ↦ hk t)
    (hint hθ'.continuous hck' hθc.deriv.mul_right)
    (hint (hθ'.continuous_deriv le_rfl) hck hθc.deriv.deriv.mul_right)
    (hs hθ'.continuous hck) (hθc.deriv.mul_right.is_zero_at_infty.mono_left atTop_le_cocompact)
  have h₂ := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ ↦ hθ₀ t) (fun t _ ↦ hk' t)
    (hint hθ.continuous hck'' hθc.mul_right) (hint hθ'.continuous hck' hθc.deriv.mul_right)
    (hs hθ.continuous hck') (hθc.mul_right.is_zero_at_infty.mono_left atTop_le_cocompact)
  simp only [hk0, mul_zero, sub_zero, zero_sub, hk'0] at h₁ h₂
  -- Fold the integrands into `k` and `k''`, the form in which `h₁` and `h₂` are stated.
  change ∫ t in Set.Ioi s, deriv (deriv θ) t * k t = θ s * ⟪φ, g⟫ + ∫ t in Set.Ioi s, θ t * k'' t
  linear_combination h₁ - h₂

/-- *The retarded integral solves the forced wave equation, tested in space and time.* Let
$`G : \mathbb{R} \to L^2` be integrable with $`s \mapsto D^{-1} \sin(sD) G(s)` integrable, and let
$`u(t) = \int_{s < t} D^{-1} \sin ((t - s)D) G(s) ds` be its retarded Duhamel integral, the solution
of $`\partial_t^2 u - \Delta u = G` with zero data at $`t = -\infty`. For a test function
$`\varphi \in L^2` with $`\Delta\varphi = \psi \in L^2` and a compactly supported $`C^2` function
{lean}`θ` of time,

$`\int \theta''(t) \langle \varphi, u(t) \rangle \, dt = \int \theta(t) (\langle \psi, u(t) \rangle + \langle \varphi, G(t) \rangle) \, dt`.

The second hypothesis holds when the values of {lean}`G` are frequency-localized away from the
origin, where the operators $`D^{-1} \sin(sD)` are bounded uniformly in $`s`; without it the
retarded integral need not exist, since $`\|D^{-1} \sin(sD)\|` grows like $`|s|`. -/
theorem integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ)
    (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ⟪φ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ =
      ∫ t, θ t * (⟪ψ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ + ⟪φ, G t⟫) := by
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  obtain ⟨-, -, h₁⟩ := integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG
    (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv φ
  obtain ⟨hi₁, hi₂, h₂⟩ := integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG
    hθ.continuous hθc ψ
  have hθG : Integrable fun t ↦ θ t * ⟪φ, G t⟫ :=
    (hG.const_inner φ).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc
  simp_rw [mul_add]
  rw [integral_add hi₁ hθG, h₁, h₂, ← integral_add hi₂ hθG]
  exact integral_congr_ae (ae_of_all _ fun s ↦
    (setIntegral_Ioi_deriv_deriv_mul_inner_waveSinPropagator_sub hφψ (G s) hθ hθc s).trans
      (add_comm _ _))

/-- The forced wave equation for the retarded integral of {lean}`G`, tested against
$`\theta(t) \psi(x)` for a Schwartz function {lean}`ψ`, with the pairing with {lean}`G` written as
an integral over space. -/
private theorem integral_deriv_deriv_mul_inner_setIntegral_Iio_sub_eq (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) (ψ : 𝓢(E, F)) {θ : ℝ → ℂ}
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    (∫ t, deriv (deriv θ) t *
        ⟪ψ.toLp 2, ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G τ)⟫) -
      ∫ t, θ t * ⟪(Δ ψ).toLp 2, ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G τ)⟫ =
        ∫ t, θ t * ∫ x, ⟪ψ x, G t x⟫ := by
  have hpair (t : ℝ) : ∫ x, ⟪ψ x, G t x⟫ = ⟪ψ.toLp 2, G t⟫ :=
    ψ.integral_inner_eq_inner_toLp (G t)
  refine (congrArg (· - _) (integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub
    (laplacian_toLp_eq_toLp_laplacian ψ) hG hSG hθ hθc)).trans ?_
  have hθG : Integrable fun t ↦ θ t * ⟪ψ.toLp 2, G t⟫ :=
    (hG.const_inner _).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc
  simp_rw [mul_add, hpair]
  rw [integral_add (integrable_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG
    hθ.continuous hθc _) hθG]
  ring

/-- *Limits of sums of retarded integrals solve the forced wave equation.* Let
$`G_j : \mathbb{R} \to L^2`, $`j \in \iota`, be integrable forcing terms with each
$`s \mapsto D^{-1} \sin(sD) G_j(s)` integrable, and let $`U : \mathbb{R} \to L^r` be a limit of the
finite sums of their retarded integrals
$`u_j(t) = \int_{\tau < t} D^{-1} \sin((t - \tau)D) G_j(\tau) \, d\tau`, in $`L^r` for almost every
$`t` and in the mixed norm $`L^q_t L^r_x` for some $`1 \le q`. Then
$`\partial_t^2 U - \Delta U = \sum_j G_j` in the sense of distributions, tested against
$`\theta(t) \psi(x)`: for every Schwartz function {lean}`ψ` and every compactly supported $`C^2`
function {lean}`θ` of time, the series
$`\sum_j \int \theta(t) \int \langle \psi(x), G_j(t)(x) \rangle \, dx \, dt` converges, with sum

$`\int \theta''(t) \int \langle \psi(x), U(t)(x) \rangle \, dx \, dt - \int \theta(t) \int \langle \Delta\psi(x), U(t)(x) \rangle \, dx \, dt`.
-/
theorem hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub
    {ι : Type*} [Countable ι] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q)
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hint : ∀ j, Integrable (G j))
    (hSG : ∀ j, Integrable fun s ↦ waveSinPropagator F s (G j s))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t, Tendsto (fun s : Finset ι ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
      ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G j τ))) r volume) atTop (𝓝 0))
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
      ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G j τ))) r volume) q volume) atTop (𝓝 0))
    (ψ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    HasSum (fun j ↦ ∫ t, θ t * ∫ x, ⟪ψ x, G j t x⟫)
      ((∫ t, deriv (deriv θ) t * ∫ x, ⟪ψ x, U t x⟫) - ∫ t, θ t * ∫ x, ⟪(Δ ψ) x, U t x⟫) := by
  have hum (j : ι) := aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub
    (hint j).aestronglyMeasurable
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hi (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) (hϑc : HasCompactSupport ϑ) (j : ι) :=
    integrable_mul_inner_setIntegral_Iio_waveSinPropagator_sub (hint j) (hSG j) hϑ hϑc (χ.toLp 2)
  -- Against `ϑ(t) χ(x)`, the pairings of the partial sums converge to those of `U`.
  have hconv (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) (hϑc : HasCompactSupport ϑ) :
      Tendsto (fun s : Finset ι ↦ ∫ t, ϑ t * ⟪χ.toLp 2, ∑ j ∈ s,
        ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G j τ)⟫) atTop
        (𝓝 (∫ t, ϑ t * ∫ x, ⟪χ x, U t x⟫)) :=
    tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub hq hae hlim
      (χ.coeFn_toLp (p := 2) two_ne_zero volume)
      (χ.memLp r.conjExponent (by simp [ENNReal.conjExponent])) (hϑ.memLp_of_hasCompactSupport hϑc)
      (fun s ↦ Finset.aestronglyMeasurable_fun_sum s fun j _ ↦ hum j) fun s ↦ by
        simp_rw [inner_sum, Finset.mul_sum]
        exact integrable_finsetSum s fun j _ ↦ hi χ hϑ hϑc j
  -- `HasSum` is by definition the convergence of the partial sums along `atTop`.
  refine ((hconv ψ (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv).sub
    (hconv (Δ ψ) hθ.continuous hθc)).congr fun s ↦ ?_
  simp_rw [inner_sum, Finset.mul_sum]
  rw [integral_finsetSum s fun j _ ↦ hi ψ (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv j,
    integral_finsetSum s fun j _ ↦ hi (Δ ψ) hθ.continuous hθc j, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_deriv_deriv_mul_inner_setIntegral_Iio_sub_eq (hint j) (hSG j) ψ hθ hθc

end Duhamel

end TauCeti
