/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Joint approximation in $`L^p \cap \mathcal{F}^{-1}(L^1)` near the origin

On a finite-dimensional real inner product space $`V` and for a complex Banach space $`E`, a
function $`u : V \to E` in the inverse Fourier image of $`L^1` has an integrable datum $`v` with
$`u = \mathcal{F}^- v` almost everywhere, unique up to almost-everywhere equality, and is measured
by the joint norm $`\|u\|_p + \|v\|_1`. This file shows that, for $`E` nonzero, two natural classes
are not jointly dense for this norm: functions continuous at a point and vanishing there (for every
exponent $`p`), and inverse transforms of data vanishing at the origin (for $`p = 1`).

* *Spatial functions vanishing at a point.* If $`u` is continuous at $`x` and almost everywhere
  $`\mathcal{F}^- v` with $`v` integrable, then $`\|u(x) - (\mathcal{F}^- g)(x)\| \le \|v - g\|_1`
  for every $`g` ({name}`ContinuousAt.enorm_sub_fourierInv_apply_le_eLpNorm_sub`). The value at $`x`
  is thus controlled by the $`L^1` distance of the Fourier data alone, and vanishing at $`x` is
  preserved under $`L^1` convergence of the Fourier data: a joint limit of functions continuous at
  $`x` and vanishing there has $`\mathcal{F}^- g x = 0`, whatever the exponent $`p`
  ({name}`TauCeti.fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub`). At the origin
  $`(\mathcal{F}^- g)(0) = \int g`.
* *Inverse transforms of data vanishing at the origin, in $`L^1`.* If $`f` and $`\mathcal{F}^- f`
  are integrable and $`f` is continuous at the origin, Fourier inversion gives
  $`\int \mathcal{F}^- f = f(0)` ({name}`MeasureTheory.Integrable.integral_fourierInv_eq`). So every
  inverse transform of a datum which is continuous at the origin and vanishes there has integral
  zero ({name}`ContinuousAt.integral_fourierInv_eq_zero`), and since the integral is continuous on
  $`L^1`, so does every $`L^1` limit of such inverse transforms
  ({name}`TauCeti.integral_eq_zero_of_tendsto_eLpNorm_fourierInv_sub`).

These general facts live in {module}`TauCeti.Analysis.Fourier.Continuous` and
{module}`TauCeti.Analysis.Fourier.Inversion`. The unit Gaussian
$`\xi \mapsto \exp(-\pi \|\xi\|^2) x_0` lies in every $`L^p`
({name}`TauCeti.memLp_gaussian_pi_smul`) and is its own inverse Fourier transform
({name}`TauCeti.fourierInv_gaussian_pi_smul`). Its value at the origin and its integral both equal
$`x_0`. Hence for $`x_0 \ne 0` it is a joint limit of neither class: not of the first at any
exponent ({forward}`TauCeti.not_tendsto_eLpNorm_sub_gaussian_pi_smul_of_apply_eq_zero`), and not of
the second in $`L^1` ({forward}`TauCeti.not_tendsto_eLpNorm_fourierInv_sub_gaussian_pi_smul`).
-/

public section

open MeasureTheory Filter Topology Complex
open scoped FourierTransform

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

/-- *Functions vanishing at the origin do not jointly approximate the Gaussian.* If $`u(i)` are
continuous at the origin, vanish there and are almost everywhere the inverse Fourier transforms of
$`v(i)`, then the data $`v(i)` do not converge in $`L^1` to the unit Gaussian
$`\xi \mapsto \exp(-\pi \|\xi\|^2) x_0`, $`x_0 \ne 0`. -/
theorem not_tendsto_eLpNorm_sub_gaussian_pi_smul_of_apply_eq_zero [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {u v : ι → V → E} {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hu : ∀ i, ContinuousAt (u i) 0) (hu0 : ∀ i, u i 0 = 0)
    (huv : ∀ i, u i =ᵐ[volume] 𝓕⁻ (v i)) :
    ¬Tendsto (fun i => eLpNorm (v i - fun ξ => cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀) 1 volume) l
      (𝓝 0) := fun h => hx₀ <| by
  have h0 := fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub hu hu0 huv h
  rw [fourierInv_gaussian_pi_smul] at h0
  simpa using h0

/-- *Inverse transforms of data vanishing at the origin do not approximate the Gaussian in $`L^1`.*
If $`\psi i` are continuous at the origin and vanish there, then $`\mathcal{F}^- (\psi i)` does not
converge in $`L^1` to the unit Gaussian $`\xi \mapsto \exp(-\pi \|\xi\|^2) x_0`, $`x_0 \ne 0`. -/
theorem not_tendsto_eLpNorm_fourierInv_sub_gaussian_pi_smul [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {ψ : ι → V → E} {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hc : ∀ i, ContinuousAt (ψ i) 0) (h0 : ∀ i, ψ i 0 = 0) :
    ¬Tendsto (fun i => eLpNorm (𝓕⁻ (ψ i) - fun ξ => cexp (-Real.pi * ‖ξ‖ ^ 2) • x₀) 1 volume)
      l (𝓝 0) := fun h => hx₀ <| by
  rw [← integral_gaussian_pi_smul (V := V) x₀]
  exact integral_eq_zero_of_tendsto_eLpNorm_fourierInv_sub hc h0 h

end TauCeti
