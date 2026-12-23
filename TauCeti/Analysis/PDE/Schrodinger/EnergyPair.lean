/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Duhamel
public import TauCeti.Analysis.PDE.Schrodinger.Strichartz
import TauCeti.Analysis.PDE.Schrodinger.Endpoint
import TauCeti.Analysis.PDE.Strichartz.EnergyPair
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy pair in the Strichartz estimates for the Schrödinger equation

The Strichartz estimates for the Schrödinger equation $`i \partial_t u + \Delta u = F`, $`u(0) = f`,
include the *energy pair* $`(\infty, 2)`, whose dual exponents are $`(1, 2)`. Along the energy pair
alone the estimate is the energy estimate $`\|u(t)\|_2 \le \|f\|_2 + \int \|F(s)\|_2 \, ds`
({name}`TauCeti.norm_schrodingerDuhamel_le`), with constant $`1`. This file measures the solution
along the energy pair, with forcing in the dual space of any admissible pair $`(q, r)`:
$`2 \le q \le \infty` and $`2 / q + n / r = n / 2` in dimension $`n \ge 1`, with $`n \ge 3` when
$`q = 2`, the endpoint pair of Keel and Tao. Write $`S(t) = \exp(it\Delta)` for the Schrödinger
propagator {name}`TauCeti.schrodingerPropagator`, and $`p`, $`r'` for the Hölder conjugates of $`q`,
$`r`, so that $`L^p_t L^{r'}_x` is the dual Strichartz space of $`(q, r)`. The bound is

$`\left\|\int_I S(t - s) F(s) \, ds\right\|_2 \le C \|F\|_{L^p(I; L^{r'})}`

for every set of times $`I` and every time $`t`, and with it the energy bound
$`\|u(t)\|_2 \le \|f\|_2 + C \|F\|_{L^p(\mathrm{I}(0, t); L^{r'})}` for the solution $`u` given by
Duhamel's formula, with $`C` independent of $`t`. It holds for every unitary group
$`\exp(it\omega(D))` satisfying a dual estimate
({name}`TauCeti.enorm_setIntegral_phasePropagator_sub_le`), and here it is instantiated with the
dual Strichartz estimate at $`(q, r)`
({name}`TauCeti.exists_enorm_integral_schrodingerPropagator_neg_le_of_two_le`).

The converse combination, forcing in $`L^1_t L^2_x` and solution measured along $`(q, r)`, is the
retarded estimate with the energy pair as the forcing pair,
{name}`TauCeti.exists_enorm_integral_setIntegral_Iio_inner_schrodingerPropagator_sub_le_of_integrable`.

## Main declarations

* {forward}`TauCeti.exists_enorm_setIntegral_schrodingerPropagator_sub_le`: the
  $`L^{\infty}_t L^2_x` bound for forcing in a dual Strichartz space.
* {forward}`TauCeti.exists_enorm_schrodingerDuhamel_le`: the energy bound for the solution given by
  Duhamel's formula with forcing in a dual Strichartz space.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.3.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q r r' : ℝ≥0∞} [p.HolderConjugate q]
  [r'.HolderConjugate r]

/-- *The energy bound for the inhomogeneous Schrödinger equation with forcing in a dual Strichartz
space*, in every dimension $`n \ge 1`: solution measured along the energy pair $`(\infty, 2)` and
forcing in the dual space of an admissible pair, $`2 \le q \le \infty` and $`2 / q + n / r = n / 2`,
with $`n \ge 3` when $`q = 2`, where {lean}`p` and {lean}`r'` are the Hölder conjugates of {lean}`q`
and {lean}`r`. There is $`C` such that for every $`F : \mathbb{R} \to L^2(E)`, every measurable set
of times $`I` on which $`F` is almost everywhere strongly measurable and $`s \mapsto S(-s) F(s)` is
integrable, and every time $`t`,

$`\left\|\int_I S(t - s) F(s) \, ds\right\|_2 \le C \|F\|_{L^p(I; L^{r'})}`.

For $`I = (-\infty, t)` this is the retarded estimate
$`\left\|\int_{s < t} S(t - s) F(s) \, ds\right\|_{L^\infty_t L^2_x} \le C \|F\|_{L^p_t L^{r'}_x}`.
For $`q = \infty` the forcing pair is the energy pair as well, $`\|F\|_{L^1(I; L^2)}` is on the
right, and the bound is Minkowski's inequality. -/
theorem exists_enorm_setIntegral_schrodingerPropagator_sub_le (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (F : ℝ → Lp ℂ 2 (volume : Measure E)) {I : Set ℝ}, MeasurableSet I →
      AEStronglyMeasurable F (volume.restrict I) →
      IntegrableOn (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) I →
      ∀ t : ℝ, ‖∫ s in I, schrodingerPropagator ℂ (t - s) (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p (volume.restrict I) := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_schrodingerPropagator_neg_le_of_two_le (E := E) (p := p)
    (r' := r') hE hq hn hqr
  exact ⟨C, fun F I hI hF hSF t ↦
    enorm_setIntegral_phasePropagator_sub_le (fun G hG _ ↦ hC G hG) hI hF hSF t⟩

/-- *The energy bound for Duhamel's formula with forcing in a dual Strichartz space*, in every
dimension $`n \ge 1`, along an admissible pair: $`2 \le q \le \infty` and $`2 / q + n / r = n / 2`,
with $`n \ge 3` when $`q = 2`, where {lean}`p` and {lean}`r'` are the Hölder conjugates of {lean}`q`
and {lean}`r`. There is $`C` such that for every $`f \in L^2(E)`, every $`F : \mathbb{R} \to L^2(E)`
and every time $`t` such that, on $`\mathrm{I}(0, t)`, $`F` is almost everywhere strongly measurable
and $`s \mapsto S(-s) F(s)` is integrable, the solution
$`u(t) = S(t) f - i \int_0^t S(t - s) F(s) ds` of $`i \partial_t u + \Delta u = F`, $`u(0) = f`,
satisfies

$`\|u(t)\|_2 \le \|f\|_2 + C \|F\|_{L^p(\mathrm{I}(0, t); L^{r'})}`,

where $`\mathrm{I}(0, t)` is $`(0, t]` for $`t \ge 0` and $`(t, 0]` for $`t \le 0`. The constant
does not depend on $`t`, so this is the bound
$`\|u\|_{L^\infty(I; L^2)} \le \|f\|_2 + C \|F\|_{L^p(I; L^{r'})}` on every time interval $`I`
containing $`0`. -/
theorem exists_enorm_schrodingerDuhamel_le (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (F : ℝ → Lp ℂ 2 (volume : Measure E)) (t : ℝ),
      AEStronglyMeasurable F (volume.restrict (uIoc 0 t)) →
      IntegrableOn (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) (uIoc 0 t) →
      ‖schrodingerDuhamel f F t‖ₑ ≤
        ‖f‖ₑ + C * eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p (volume.restrict (uIoc 0 t)) := by
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_schrodingerPropagator_sub_le (E := E) (p := p)
    (r' := r') hE hq hn hqr
  refine ⟨C, fun f F t hF hSF ↦ ?_⟩
  have hint : ‖∫ s in (0 : ℝ)..t, schrodingerPropagator ℂ (t - s) (F s)‖ₑ =
      ‖∫ s in uIoc 0 t, schrodingerPropagator ℂ (t - s) (F s)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  rw [schrodingerDuhamel_def]
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · rw [schrodingerPropagator_def, enorm_phasePropagator_apply]
  · rw [← ofReal_norm, norm_smul, Complex.norm_I, one_mul, ofReal_norm, hint]
    exact hC F measurableSet_uIoc hF hSF t

end TauCeti
