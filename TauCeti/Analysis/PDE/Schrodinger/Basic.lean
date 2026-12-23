/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Laplacian.Symbol
public import TauCeti.Analysis.Fourier.PhaseGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schrödinger propagator on $`L^2`

On a finite-dimensional real inner product space $`E`, the free Schrödinger equation
$`i \partial_t u + \Delta u = 0` is solved by the *Schrödinger propagator* $`S(t) = \exp(it\Delta)`.
In Mathlib's normalization of the Fourier transform,
$`\mathcal{F} f(\xi) = \int e^{-2\pi i\langle x, \xi\rangle} f(x)\, dx`, the Laplacian is the
Fourier multiplier with the real symbol {name}`TauCeti.laplacianSymbol`,
$`\xi \mapsto -4\pi^2 \|\xi\|^2`, so $`S(t)` is the unitary operator $`\exp(it\omega(D))` of
{name}`TauCeti.phasePropagator` with this phase: the Fourier multiplier on $`L^2(E, F)` with the
unimodular symbol

$`\xi \mapsto \exp(-4\pi^2 i t \|\xi\|^2)`.

Its group law, unitarity, strong continuity and commutation with Fourier multipliers are the general
laws of {name}`TauCeti.phasePropagator`, and {name}`TauCeti.phaseGroup` with the phase
{name}`TauCeti.laplacianSymbol`, on $`L^2(E, F)`, is the strongly continuous unitary Schrödinger
group. The dispersive estimate
$`\|S(t) f\|_\infty \le (4\pi|t|)^{-n/2} \|f\|_1` is proved in
{module -checked}`TauCeti.Analysis.PDE.Schrodinger.Dispersive`.

## Main declarations

* {forward}`TauCeti.schrodingerPropagator`: the propagator $`S(t)` on $`L^2(E, F)`.
* {forward}`TauCeti.adjoint_schrodingerPropagator`: the adjoint of $`S(t)` is $`S(-t)`.
* {forward}`TauCeti.inner_schrodingerPropagator_sub_apply`: the Duhamel pairing
  $`\langle S(t - s) f, g \rangle` is $`\langle S(-s) f, S(-t) g \rangle`.
* {forward}`TauCeti.hasTemperateGrowth_phaseSymbol_laplacianSymbol`: its symbol has temperate
  growth.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The *Schrödinger propagator* $`S(t) = \exp(it\Delta)` on $`L^2(E, F)`: the Fourier multiplier
with symbol $`\exp(-4\pi^2 i t \|\xi\|^2)`. -/
abbrev schrodingerPropagator (t : ℝ) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  phasePropagator F laplacianSymbol t

theorem schrodingerPropagator_def (t : ℝ) :
    schrodingerPropagator F t = phasePropagator (E := E) F laplacianSymbol t :=
  (rfl)

/-- The adjoint of $`S(t)` is $`S(-t)`. -/
theorem adjoint_schrodingerPropagator (t : ℝ) :
    ContinuousLinearMap.adjoint (schrodingerPropagator (E := E) F t) =
      schrodingerPropagator F (-t) := by
  rw [schrodingerPropagator_def, schrodingerPropagator_def, adjoint_phasePropagator]

/-- The pairing $`\langle S(t - s) f, g \rangle` of a Duhamel integrand is the pairing
$`\langle S(-s) f, S(-t) g \rangle` of the data pulled back to time zero. -/
theorem inner_schrodingerPropagator_sub_apply (s t : ℝ) (f g : Lp F 2 (volume : Measure E)) :
    ⟪schrodingerPropagator F (t - s) f, g⟫_ℂ =
      ⟪schrodingerPropagator F (-s) f, schrodingerPropagator F (-t) g⟫_ℂ := by
  rw [← adjoint_schrodingerPropagator, ← adjoint_schrodingerPropagator]
  exact inner_phasePropagator_sub_apply laplacianSymbol s t f g

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Schrödinger symbol $`\exp(-4\pi^2 i t \|\xi\|^2)` has temperate growth. -/
theorem hasTemperateGrowth_phaseSymbol_laplacianSymbol (t : ℝ) :
    (phaseSymbol (laplacianSymbol (E := E)) t).HasTemperateGrowth := by
  have h : phaseSymbol (laplacianSymbol (E := E)) t =
      fun ξ ↦ Complex.exp (((t * -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
    ext ξ
    rw [phaseSymbol_apply, laplacianSymbol_apply]
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

end TauCeti
