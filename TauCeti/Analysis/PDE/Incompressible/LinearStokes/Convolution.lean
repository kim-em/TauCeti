/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convolution
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.Sobolev.WeakDeriv.Convolution.Lp
public import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Convolutions of weak solutions of the linear Stokes system

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure and let $`k` be an
integrable real kernel. Convolution with $`k` maps $`H^1_{\sigma}(E)` into itself and commutes with
the weak gradient ({forward}`TauCeti.SolenoidalW1p.convolution`, an instance of
{name}`TauCeti.SolenoidalW1p.mapL`). If $`k` is even, $`k(-x) = k(x)`, it is self-adjoint on $`L^2`
({name}`TauCeti.inner_convolutionLp_left`) and, with the Hilbert–Schmidt pairing, on matrix fields
({name}`TauCeti.integral_hilbertSchmidtInner_convolutionLp`). So by
{name}`TauCeti.IsLinearStokesSolution.mapL` the convolution $`k \star u` of a weak solution $`u`
with data $`f` and $`F` is a weak solution with data $`k \star f` and $`k \star F`
({forward}`TauCeti.IsLinearStokesSolution.convolution`).

On the Fourier side convolution with $`k` is the multiplier with symbol $`\mathcal{F} k`, so the
energy equality of $`k \star u` weighs the energy of $`u` at each frequency by $`|\mathcal{F} k|^2`.
This is how {module -checked}`TauCeti.Analysis.PDE.Incompressible.LinearStokes.SobolevEnergy`
derives energy estimates in the Sobolev spaces $`H^s`.

## Main declarations

* {forward}`TauCeti.SolenoidalW1p.convolution`: convolution on $`H^1_{\sigma}(E)`, with
  {forward}`TauCeti.SolenoidalW1p.coe_toLpL_convolution` and
  {forward}`TauCeti.SolenoidalW1p.weakFDerivL_convolution`.
* {forward}`TauCeti.IsLinearStokesSolution.convolution`: the convolution of a weak solution is a
  weak solution.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : E → ℝ}

namespace SolenoidalW1p

variable (E) in
/-- *Convolution on $`H^1_{\sigma}(E)`* with an integrable kernel {lean}`k`: the field $`k \star u`
for $`u \in H^1_{\sigma}(E)`, whose class in $`L^2` is the convolution of the class of $`u`
({forward}`TauCeti.SolenoidalW1p.coe_toLpL_convolution`) and whose weak gradient is the convolution
of the gradient ({forward}`TauCeti.SolenoidalW1p.weakFDerivL_convolution`). -/
def convolution (hk : Integrable k) :
    SolenoidalW1p E 2 (volume : Measure E) →L[ℝ] SolenoidalW1p E 2 (volume : Measure E) :=
  mapL (convolutionLp ENNReal.ofNat_ne_top k volume) (convolutionLp ENNReal.ofNat_ne_top k volume)
    (fun _ ↦ convolutionLp_mem_solenoidalLp ENNReal.ofNat_ne_top k)
    (fun _ _ h ↦ h.convolutionLp ENNReal.ofNat_ne_top hk)

/-- The class in $`L^2` of the convolution on $`H^1_{\sigma}(E)` is the convolution of the class. -/
theorem coe_toLpL_convolution (hk : Integrable k) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    (toLpL E 2 volume (convolution E hk u) : Lp E 2 (volume : Measure E)) =
      convolutionLp ENNReal.ofNat_ne_top k volume (toLpL E 2 volume u : Lp E 2 volume) :=
  coe_toLpL_mapL _ _ u

/-- The weak gradient of the convolution on $`H^1_{\sigma}(E)` is the convolution of the gradient.
-/
theorem weakFDerivL_convolution (hk : Integrable k)
    (u : SolenoidalW1p E 2 (volume : Measure E)) :
    weakFDerivL E 2 volume (convolution E hk u) =
      convolutionLp ENNReal.ofNat_ne_top k volume (weakFDerivL E 2 volume u) :=
  weakFDerivL_mapL _ _ u

end SolenoidalW1p

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- *The convolution of a weak solution of the linear Stokes system.* If {lean}`u` is a weak
solution on $`(a, b)` with data {lean}`f` and {lean}`F`, and {lean}`k` is an even integrable kernel,
then $`k \star u` is a weak solution with data $`k \star f` and $`k \star F`. -/
theorem IsLinearStokesSolution.convolution (h : IsLinearStokesSolution ν f F a b u)
    (hk : Integrable k) (hke : ∀ x, k (-x) = k x) :
    IsLinearStokesSolution ν (fun r ↦ convolutionLp ENNReal.ofNat_ne_top k volume (f r))
      (fun r ↦ convolutionLp ENNReal.ofNat_ne_top k volume (F r)) a b
      (fun r ↦ SolenoidalW1p.convolution E hk (u r)) :=
  h.mapL (inner_convolutionLp_left hke) (integral_hilbertSchmidtInner_convolutionLp hke)

end TauCeti
