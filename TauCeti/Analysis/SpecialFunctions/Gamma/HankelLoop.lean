/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import scripts.DocRoles

set_option doc.verso true

/-!
# Hankel's loop integral for $`1/\Gamma` at a fixed radius

Hankel's integral $`1/\Gamma(z) = (2\pi i)^{-1} \int_{-\infty}^{(0+)} e^t t^{-z}\,dt` (DLMF 5.9.2)
runs along the lower side of the negative real axis ($`ph t = -\pi`) from $`-\infty` to
$`-\varepsilon`, counterclockwise around the circle $`|t| = \varepsilon`, and back to $`-\infty`
along the upper side ($`ph t = \pi`), with $`t^{-z}` principal on the positive axis and continuous
along the path. Written out at a fixed radius $`\varepsilon > 0`, the two banks of the cut combine
into one ray integral and the loop becomes

$`1/\Gamma(z) = (\sin \pi z/\pi) \int_\varepsilon^\infty e^{-r} r^{-z}\,dr + (\varepsilon^{1-z}/2\pi) \int_{-\pi}^{\pi} \exp(\varepsilon e^{i\theta} + i(1 - z)\theta)\,d\theta`,

for every complex $`z` (Mathlib's {forward_lean (ns := Complex)}`(Gamma z)⁻¹`, which vanishes at the
poles $`z = 0, -1, -2, \ldots`) and every $`\varepsilon > 0`. In particular the right side does not
depend on $`\varepsilon`.

## Main results

* {forward}`Complex.inv_Gamma_eq_hankel`: the ray integral converges, and the fixed-radius Hankel
  formula holds, for every $`z \in \mathbb{C}` and every $`\varepsilon > 0`.

## Implementation notes

The ray integral is the upper incomplete Gamma function $`\Gamma(1 - z, \varepsilon)`
({name}`Complex.upperIncompleteGamma_ofReal`). On the circle,
$`\theta \mapsto \Gamma(1 - z, e^{\log \varepsilon + i\theta + i\pi})`, continued to the logarithmic
plane by {name}`Complex.upperIncompleteGammaLog`, is a primitive of the integrand up to a constant
factor (DLMF 8.8.13). The difference of its values at $`\theta = \pm\pi` is evaluated by the jump of
the continuation across the cut, DLMF 8.2.10
({name}`Complex.exp_mul_upperIncompleteGammaLog_add_pi_mul_I_sub`), which contains $`1/\Gamma(z)`
for every $`z`, including the poles of $`\Gamma`.

## References

* F. W. J. Olver, _Asymptotics and Special Functions_, Ch. 2, §1.7, pp. 37–38.
* R. Remmert, _Classical Topics in Complex Function Theory_, Ch. 2, §3.4, pp. 53–55.
* N. M. Temme, _Special Functions_, (3.6), p. 48.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, §12.22, p. 244.
* NIST Digital Library of Mathematical Functions, equation 5.9.2,
  {url}`https://dlmf.nist.gov/5.9.E2`.

The proof is adapted from B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/Gamma/HankelAndPrymConvergence.lean (the source's fixed-radius Hankel theorem, the source's
lemma on the derivative of the incomplete Gamma function on the logarithmic plane along the circle,
the source's lemma evaluating the circle integral via the incomplete Gamma function on the
logarithmic plane).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- On the circle of radius {lean}`ε`,
$`\theta \mapsto \Gamma(1 - z, e^{\log \varepsilon + i\theta + i\pi})` on the logarithmic plane is a
primitive of $`-i e^{i\pi(1 - z)} \varepsilon^{1-z} \exp(\varepsilon e^{i\theta} + i(1 - z)\theta)`.
-/
private theorem hasDerivAt_upperIncompleteGammaLog_hankelCircle (z : ℂ) {ε : ℝ} (hε : 0 < ε)
    (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => upperIncompleteGammaLog (1 - z) (Real.log ε + θ * I + π * I))
      (-(I * cexp (π * I * (1 - z)) * (ε : ℂ) ^ (1 - z) *
        cexp (ε * cexp (θ * I) + I * (1 - z) * θ))) θ := by
  have hw : HasDerivAt (fun u : ℂ => (Real.log ε : ℂ) + u * I + π * I) I θ := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (θ : ℂ)).mul_const I).const_add (Real.log ε : ℂ) |>.add_const (π * I)
  refine ((hasDerivAt_upperIncompleteGammaLog (1 - z) _).comp (θ : ℂ) hw).comp_ofReal
    |>.congr_deriv ?_
  -- `e^{log ε + iθ + iπ} = −ε e^{iθ}` and `ε^{1−z} = e^{(1−z) log ε}`
  have hexp : cexp ((Real.log ε : ℂ) + θ * I + π * I) = -((ε : ℂ) * cexp (θ * I)) := by
    rw [exp_add, exp_pi_mul_I, exp_add, ← ofReal_exp, Real.exp_log hε]
    ring
  rw [hexp, cpow_def_of_ne_zero (ofReal_ne_zero.2 hε.ne'), ← ofReal_log hε.le, mul_assoc I,
    ← exp_add, mul_assoc I, ← exp_add]
  ring_nf

/-- The circle part of the Hankel contour as an increment of {name}`Complex.upperIncompleteGammaLog`
between $`\log \varepsilon - i\pi + i\pi = \log \varepsilon` and $`\log \varepsilon + i\pi + i\pi`.
-/
private theorem cpow_mul_integral_hankelCircle (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ) ^ (1 - z) * ∫ θ in -π..π, cexp (ε * cexp (θ * I) + I * (1 - z) * θ) =
      I * cexp (-(π * I * (1 - z))) *
        (upperIncompleteGammaLog (1 - z) (Real.log ε + π * I + π * I) -
          upperIncompleteGammaLog (1 - z) (Real.log ε)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun θ _ => hasDerivAt_upperIncompleteGammaLog_hankelCircle z hε θ)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
  rw [ofReal_neg, show (Real.log ε : ℂ) + -π * I + π * I = Real.log ε by ring] at h
  have hI : cexp (-(π * I * (1 - z))) * cexp (π * I * (1 - z)) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  set X := ∫ θ in -π..π, cexp (ε * cexp (θ * I) + I * (1 - z) * θ)
  linear_combination I * cexp (-(π * I * (1 - z))) * h + I ^ 2 * (ε : ℂ) ^ (1 - z) * X * hI +
    (ε : ℂ) ^ (1 - z) * X * I_sq

/-- *Hankel's loop integral* (DLMF 5.9.2) at a fixed radius: for every $`z \in \mathbb{C}` and
$`\varepsilon > 0`, $`r \mapsto e^{-r} r^{-z}` is integrable on $`(\varepsilon, \infty)` and
$`1/\Gamma(z) = (\sin \pi z/\pi) \int_\varepsilon^\infty e^{-r} r^{-z}\,dr + (\varepsilon^{1-z}/2\pi) \int_{-\pi}^{\pi} \exp(\varepsilon e^{i\theta} + i(1 - z)\theta)\,d\theta`.
This is $`(2\pi i)^{-1} \int e^t t^{-z}\,dt` along the lower bank of the negative axis from
$`-\infty` to $`-\varepsilon`, counterclockwise around $`|t| = \varepsilon`, and back along the
upper bank. At the poles $`z = 0, -1, \ldots` both sides vanish, Mathlib's {lean}`(Gamma z)⁻¹` being
$`0` there. -/
theorem inv_Gamma_eq_hankel (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ => cexp (-(r : ℂ)) * (r : ℂ) ^ (-z)) (Ioi ε) ∧
    (Gamma z)⁻¹ =
      sin (π * z) / π * (∫ r in Ioi ε, cexp (-(r : ℂ)) * (r : ℂ) ^ (-z)) +
        (ε : ℂ) ^ (1 - z) / (2 * π) *
          ∫ θ in -π..π, cexp (ε * cexp (θ * I) + I * (1 - z) * θ) := by
  refine ⟨?_, ?_⟩
  · -- the integrand of `Γ(1 − z, ε)`, shifted from `(0, ∞)` to `(ε, ∞)`
    have hi := ((measurePreserving_add_left volume ε).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft ε).measurableEmbedding
      (f := fun r : ℝ => (r : ℂ) ^ (-z) * cexp (-(r : ℂ))) (s := Ioi ε)).1 (by
        simpa only [Function.comp_def, ofReal_add, preimage_const_add_Ioi, sub_self,
          sub_sub_cancel_left] using
          integrableOn_upperIncompleteGamma_integrand (1 - z) (ofReal_mem_slitPlane.2 hε))
    exact hi.congr_fun (fun r _ => mul_comm _ _) measurableSet_Ioi
  -- the ray integral is `Γ(1 − z, ε)`
  have hray : ∫ r in Ioi ε, cexp (-(r : ℂ)) * (r : ℂ) ^ (-z) = upperIncompleteGamma (1 - z) ε := by
    rw [upperIncompleteGamma_ofReal, sub_sub_cancel_left]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => mul_comm _ _
  have hU : upperIncompleteGammaLog (1 - z) (Real.log ε) = upperIncompleteGamma (1 - z) ε := by
    rw [upperIncompleteGammaLog_ofReal, ← ofReal_exp, Real.exp_log hε]
  -- the jump of the continuation across the cut, DLMF 8.2.10, at `w = log ε + iπ`
  have hj := exp_mul_upperIncompleteGammaLog_add_pi_mul_I_sub (1 - z) (Real.log ε + π * I)
  rw [add_sub_cancel_right, hU, sub_sub_cancel] at hj
  have hc := cpow_mul_integral_hankelCircle z hε
  rw [hU] at hc
  have he₁ : cexp (π * I * (1 - z)) = -cexp (-(π * z) * I) := by
    rw [show π * I * (1 - z) = π * I + -(π * z) * I by ring, exp_add, exp_pi_mul_I, neg_one_mul]
  have he₂ : cexp (-(π * I * (1 - z))) = -cexp (π * z * I) := by
    rw [show -(π * I * (1 - z)) = -(π * I) + π * z * I by ring, exp_add, exp_neg, exp_pi_mul_I,
      inv_neg_one, neg_one_mul]
  have hπ : (π : ℂ) * (π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [hray]
  linear_combination (-((π : ℂ)⁻¹ / 2)) * hc - (π : ℂ)⁻¹ / 2 * I * hj -
    (π : ℂ)⁻¹ / 2 * I * upperIncompleteGamma (1 - z) ε * he₁ +
    (π : ℂ)⁻¹ / 2 * I * upperIncompleteGamma (1 - z) ε * he₂ -
    (π : ℂ)⁻¹ / 2 * upperIncompleteGamma (1 - z) ε * two_sin (π * z) + (Gamma z)⁻¹ * I_sq +
    (Gamma z)⁻¹ * I ^ 2 * hπ

end Complex
