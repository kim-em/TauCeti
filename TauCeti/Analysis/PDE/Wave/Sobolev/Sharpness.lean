/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Propagator
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.LogLogExample
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The wave Strichartz estimate at $`(\infty, \infty)` fails for $`\dot H^1` data in the plane

On a space of dimension $`n`, the pair $`(q, r) = (\infty, \infty)` is wave-admissible, with
scaling-critical regularity $`\gamma = n / 2`. At the pairs $`(\infty, r)` with $`r < \infty`, the
free wave evolution satisfies $`\|W_+(t) f\|_{L^\infty_t L^r_x} \le C |f|_{\dot H^\gamma}` with the
Fourier-side seminorm $`|f|_{\dot H^\gamma} = \| \|2\pi\xi\|^\gamma \mathcal{F} f \|_{L^2}`
({name (scope := "TauCeti.Analysis.PDE.Wave.Sobolev.Seminorm")}`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`
and its companions). This file proves that the same bound at $`r = \infty` is false in the plane
$`\mathbb{C} = \mathbb{R}^2`, where $`\gamma = 1`: there is no $`C` with

* $`\|W_+(t) f\|_{L^\infty_t L^\infty_x} \le C |f|_{\dot H^1}` for all $`f \in L^2(\mathbb{C})`
  ({forward}`TauCeti.not_exists_eLpNorm_top_eLpNorm_top_halfWavePropagator_le_eHomogeneousSobolevNorm`),
  nor the same for $`W_-(t) = W_+(-t)`
  ({forward}`TauCeti.not_exists_eLpNorm_top_eLpNorm_top_halfWavePropagator_neg_le_eHomogeneousSobolevNorm`);
* $`\|\cos(tD) f + D^{-1} \sin(tD) g\|_{L^\infty_t L^\infty_x} \le C (|f|_{\dot H^1} + |g|_{\dot H^0})`
  for all $`f, g \in L^2(\mathbb{C})`
  ({forward}`TauCeti.not_exists_eLpNorm_top_eLpNorm_top_waveCosPropagator_add_waveSinPropagator_le`).

So at $`(\infty, \infty)` the Strichartz estimate needs the smaller Besov space
$`\dot B^{n/2}_{2,1}` of data, as in
{name (scope := "TauCeti.Analysis.PDE.Wave.Sobolev.Seminorm")}`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum`.

## The argument

Each of these evolutions is continuous in $`L^2` at $`t = 0`, where it equals the datum $`f`. The
$`L^{\infty}` norm is lower semicontinuous on $`L^2`, so $`\|f\|_{\infty}` is at most the essential
supremum over $`t` of $`\|u(t)\|_{\infty}`
({name}`MeasureTheory.eLpNorm_le_eLpNorm_top_eLpNorm_of_continuousAt`). Any of the bounds above
would therefore give $`\|f\|_\infty \le C |f|_{\dot H^1}` on $`L^2(\mathbb{C})`, which fails for the
unbounded function $`\chi(z) \log \log (4 / \|z\|)` of finite $`\dot H^1` seminorm
({name}`TauCeti.not_exists_eLpNorm_top_le_mul_eHomogeneousSobolevNorm`).

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6.
* L. C. Evans, _Partial Differential Equations_, §5.6.3 (the example $`\log \log (1 / |x|)` of an
  unbounded $`W^{1,n}` function).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- An evolution $`\Phi f : \mathbb{R} \to L^2(\mathbb{C})` of data $`f \in L^2(\mathbb{C})`,
continuous at $`t = 0` with value $`f` there, admits no bound
$`\|\Phi f\|_{L^\infty_t L^\infty_x} \le C |f|_{\dot H^1}`. -/
private theorem not_exists_eLpNorm_top_eLpNorm_top_le_of_continuousAt
    {Φ : Lp ℂ 2 (volume : Measure ℂ) → ℝ → Lp ℂ 2 (volume : Measure ℂ)}
    (hΦ : ∀ f, ContinuousAt (Φ f) 0) (hΦ0 : ∀ f, Φ f 0 = f) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (fun t ↦ eLpNorm (Φ f t) ∞ volume) ∞ volume ≤
        C * Lp.eHomogeneousSobolevNorm f 1 := by
  rintro ⟨C, hC⟩
  refine not_exists_eLpNorm_top_le_mul_eHomogeneousSobolevNorm ⟨C, fun f ↦ ?_⟩
  calc eLpNorm f ∞ volume = eLpNorm (Φ f 0) ∞ volume := by rw [hΦ0]
    _ ≤ eLpNorm (fun t ↦ eLpNorm (Φ f t) ∞ volume) ∞ volume :=
        eLpNorm_le_eLpNorm_top_eLpNorm_of_continuousAt .rfl (hΦ f)
          (by simp [Measure.support_eq_univ])
    _ ≤ C * Lp.eHomogeneousSobolevNorm f 1 := hC f

/-- *The half-wave Strichartz estimate at $`(\infty, \infty)` fails for $`\dot H^1(\mathbb{R}^2)`
data.* There is no $`C` such that for every $`f \in L^2(\mathbb{C})`,

$`\|W_+(t) f\|_{L^\infty_t L^\infty_x} \le C |f|_{\dot H^1}`. -/
theorem not_exists_eLpNorm_top_eLpNorm_top_halfWavePropagator_le_eHomogeneousSobolevNorm :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) ∞ volume) ∞ volume ≤
        C * Lp.eHomogeneousSobolevNorm f 1 :=
  not_exists_eLpNorm_top_eLpNorm_top_le_of_continuousAt
    (fun f ↦ (continuous_phasePropagator_apply _ f).continuousAt)
    (fun f ↦ by simp)

/-- *The backward half-wave Strichartz estimate at $`(\infty, \infty)` fails for
$`\dot H^1(\mathbb{R}^2)` data.* There is no $`C` such that for every $`f \in L^2(\mathbb{C})`,

$`\|W_+(-t) f\|_{L^\infty_t L^\infty_x} \le C |f|_{\dot H^1}`. -/
theorem not_exists_eLpNorm_top_eLpNorm_top_halfWavePropagator_neg_le_eHomogeneousSobolevNorm :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) ∞ volume) ∞ volume ≤
        C * Lp.eHomogeneousSobolevNorm f 1 :=
  not_exists_eLpNorm_top_eLpNorm_top_le_of_continuousAt
    (fun f ↦ ((continuous_phasePropagator_apply _ f).comp continuous_neg).continuousAt)
    (fun f ↦ by simp)

/-- *The wave Strichartz estimate at $`(\infty, \infty)` fails for $`\dot H^1 \times \dot H^0` data
in the plane.* There is no $`C` such that for all $`f, g \in L^2(\mathbb{C})`, the solution
$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g` of $`\partial_t^2 u = \Delta u` with $`u(0) = f` and
$`\partial_t u(0) = g` satisfies

$`\|u\|_{L^\infty_t L^\infty_x} \le C (|f|_{\dot H^1} + |g|_{\dot H^0})`. -/
theorem not_exists_eLpNorm_top_eLpNorm_top_waveCosPropagator_add_waveSinPropagator_le :
    ¬ ∃ C : ℝ≥0, ∀ f g : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) ∞ volume) ∞
          volume ≤
        C * (Lp.eHomogeneousSobolevNorm f 1 + Lp.eHomogeneousSobolevNorm g 0) := by
  rintro ⟨C, hC⟩
  refine not_exists_eLpNorm_top_eLpNorm_top_le_of_continuousAt
    (Φ := fun f t ↦ waveCosPropagator ℂ t f)
    (fun f ↦ (continuous_waveCosPropagator_apply f).continuousAt) (fun f ↦ by simp)
    ⟨C, fun f ↦ ?_⟩
  simpa using hC f 0

end TauCeti
