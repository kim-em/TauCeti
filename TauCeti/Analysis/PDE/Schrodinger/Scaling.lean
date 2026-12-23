/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import scripts.DocRoles

set_option doc.verso true

/-!
# Scaling of the Schrödinger equation

If $`u(x, t)` solves the free Schrödinger equation $`i \partial_t u + \Delta u = 0` on a real inner
product space $`E` of dimension $`n`, then so does $`u(x / \lambda, t / \lambda^2)` for every
$`\lambda > 0`. For the propagator $`S(t) = \exp(it\Delta)` ({name}`TauCeti.schrodingerPropagator`)
and the normalized dilation $`D_\lambda f = \lambda^{-n/2} \cdot f(\lambda^{-1} \cdot \cdot)` of
$`L^2` ({name}`MeasureTheory.Measure.dilateLp`), which preserves the $`L^2` norm, this is the
identity

$`S(t) (D_\lambda f) = D_\lambda (S(t / \lambda^2) f)`

({forward}`TauCeti.schrodingerPropagator_dilateLp`). It is the case $`k = 2` of the scaling law of a
phase propagator whose phase is positively homogeneous of degree $`k`
({name}`TauCeti.phasePropagator_dilateLp`), since the phase $`-4\pi^2 \|\xi\|^2` of $`S(t)` is
homogeneous of degree two.

Taking $`L^r` norms in space and then $`L^q` norms in time, the dilation multiplies the Strichartz
norm $`\|S(t) f\|_{L^q_t L^r_x}` by $`\lambda^{2/q + n/r - n/2}`
({forward}`TauCeti.eLpNorm_eLpNorm_schrodingerPropagator_dilateLp`), while it preserves $`\|f\|_2`.
This is the scaling heuristic behind the admissible line $`2/q + n/r = n/2`: off that line, dilating
a fixed nonzero datum by $`\lambda \to 0` or $`\lambda \to \infty` makes the left side of a
global-in-time estimate $`\|S(t) f\|_{L^q_t L^r_x} \le C \|f\|_2` unbounded while the right side
does not change. The resulting necessity of the admissible line is
{name (scope := "TauCeti.Analysis.PDE.Schrodinger.Gaussian")}`TauCeti.two_mul_inv_add_finrank_mul_inv_eq_of_eLpNorm_schrodingerPropagator_le`,
proved with Gaussian data in {module -checked}`TauCeti.Analysis.PDE.Schrodinger.Gaussian`.

## Main declarations

* {forward}`TauCeti.schrodingerPropagator_dilateLp`: the scaling law
  $`S(t) D_\lambda = D_\lambda S(t / \lambda^2)`.
* {forward}`TauCeti.eLpNorm_schrodingerPropagator_dilateLp`: the scaling of the $`L^r` norms at a
  fixed time.
* {forward}`TauCeti.eLpNorm_eLpNorm_schrodingerPropagator_dilateLp`: the scaling of the mixed norms.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (the scaling heuristic for Strichartz
  estimates).
-/

public section

noncomputable section

open scoped ENNReal
open MeasureTheory MeasureTheory.Measure Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *The scaling law of the Schrödinger equation.* If $`u(x, t)` solves
$`i \partial_t u + \Delta u = 0`, so does $`u(x / r, t / r^2)`. For the propagator
$`S(t) = \exp(it\Delta)` and the normalized dilation
$`D_r f = r^{-n/2} \cdot f (r^{-1} \cdot \cdot)` of $`L^2`, this reads
$`S(t) (D_r f) = D_r (S(t / r^2) f)`. -/
theorem schrodingerPropagator_dilateLp {r : ℝ} (hr : 0 < r) (t : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    schrodingerPropagator F t (dilateLp volume ℝ 2 r hr f) =
      dilateLp volume ℝ 2 r hr (schrodingerPropagator F (t / r ^ 2) f) :=
  phasePropagator_dilateLp (fun c _ ξ ↦ laplacianSymbol_smul c ξ) hr t f

/-- *Scaling of the $`L^r` norms.* At a fixed time, the $`L^r` norm of $`S(t) (D_\lambda f)` is
$`\lambda^{n/r - n/2}` times the $`L^r` norm of $`S(t / \lambda^2) f`, where $`n / r` is $`n`
divided by {lean}`r.toReal`, which is $`0` for $`r = \infty`. -/
theorem eLpNorm_schrodingerPropagator_dilateLp {l : ℝ} (hl : 0 < l) (t : ℝ)
    (f : Lp F 2 (volume : Measure E)) (r : ℝ≥0∞) :
    eLpNorm (schrodingerPropagator F t (dilateLp volume ℝ 2 l hl f)) r volume =
      ENNReal.ofReal (l ^ ((finrank ℝ E : ℝ) / r.toReal - finrank ℝ E / 2)) *
        eLpNorm (schrodingerPropagator F (t / l ^ 2) f) r volume :=
  eLpNorm_phasePropagator_dilateLp (fun c _ ξ ↦ laplacianSymbol_smul c ξ) hl t f r

/-- *Scaling of the Strichartz norms.* For $`q \ne 0`, dilating the datum by $`\lambda` multiplies
the mixed norm $`\|S(t) f\|_{L^q_t L^r_x}`, $`t \in \mathbb{R}`, by $`\lambda^{n/r - n/2 + 2/q}`,
where $`n / r` and $`2 / q` are $`n` divided by {lean}`r.toReal` and {lean}`2 / q.toReal`, which are
$`0` for an infinite exponent. This is the case $`k = 2` of
{name}`TauCeti.eLpNorm_eLpNorm_phasePropagator_dilateLp`. -/
theorem eLpNorm_eLpNorm_schrodingerPropagator_dilateLp {l : ℝ} (hl : 0 < l)
    (f : Lp F 2 (volume : Measure E)) {q : ℝ≥0∞} (hq : q ≠ 0) (r : ℝ≥0∞) :
    eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator F t (dilateLp volume ℝ 2 l hl f)) r volume) q
        volume =
      ENNReal.ofReal (l ^ ((finrank ℝ E : ℝ) / r.toReal - finrank ℝ E / 2 + 2 / q.toReal)) *
        eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator F t f) r volume) q volume := by
  simpa only [Nat.cast_ofNat] using eLpNorm_eLpNorm_phasePropagator_dilateLp (k := 2)
    (fun c _ ξ ↦ laplacianSymbol_smul c ξ) hl f hq r

end TauCeti
