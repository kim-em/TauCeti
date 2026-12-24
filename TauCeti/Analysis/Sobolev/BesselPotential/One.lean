/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.MeasureTheory.Function.Lp.One
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# The constant function $`1` in the Bessel-potential spaces $`H^{s,\infty}`

As a tempered distribution, the constant function $`1` on $`E` is the volume, the inverse Fourier
transform $`\mathcal{F}^- \delta_0` of the Dirac mass at the zero frequency. Every Fourier
multiplier with symbol $`g` multiplies it by $`g(0)`, and the Bessel symbol $`(1 + \|\xi\|^2)^{s/2}`
is $`1` at $`\xi = 0`, so $`J^s 1 = 1` for every real $`s`. Hence $`1` lies in $`H^{s,\infty}(E)`
for every $`s`, with $`J^s 1` the constant $`1 \in L^{\infty}` and norm $`1`. This module records
the {name}`One` and {name}`NormOneClass` instances of $`H^{s,\infty}(E)` and their compatibility
with the inclusions $`H^{s,\infty} \subseteq H^{r,\infty}`.

## Main declarations

* {forward}`TemperedDistribution.besselPotential_toTemperedDistribution_volume`: $`J^s 1 = 1`.
* {forward}`BesselPotentialSpace.toDistr_one`, {forward}`BesselPotentialSpace.toLp_one`: the
  tempered distribution of $`1 \in H^{s,\infty}(E)` is the volume, and its Bessel potential $`J^s 1`
  is $`1 \in L^{\infty}`.
* {forward}`BesselPotentialSpace.ofLp_one`: the constructor
  {name (full := BesselPotentialSpace.ofLp)}`ofLp` sends $`1 \in L^{\infty}` to $`1`.
* {name}`NormOneClass` for $`H^{s,\infty}(E)`: the norm of $`1` is $`1`.
* {forward}`BesselPotentialSpace.inclusion_one`, {forward}`BesselPotentialSpace.inclusionLp_one`:
  the inclusions send $`1` to $`1`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

/-- *The Bessel potential of the constant $`1`.* As a tempered distribution, $`1` is the volume, and
$`J^s 1 = 1` for every {lean}`s`: the Bessel symbol $`(1 + \|\xi\|^2)^{s/2}` is $`1` at $`\xi = 0`.
-/
@[simp]
theorem besselPotential_toTemperedDistribution_volume (s : ℝ) :
    besselPotential E ℂ s (volume : Measure E).toTemperedDistribution =
      (volume : Measure E).toTemperedDistribution := by
  rw [← fourierInv_delta_zero, besselPotential, fourierMultiplierCLM_fourierInv_delta (by fun_prop)]
  simp

end TemperedDistribution

namespace BesselPotentialSpace

variable {r s : ℝ}

/-- The constant function $`1`, as an element of $`H^{s,\infty}(E)` for every {lean}`s`. Its
tempered distribution is the volume and its Bessel potential $`J^s 1` is $`1 \in L^{\infty}`. -/
instance instOne : One H^{s, ∞}(E) where
  one := ⟨(volume : Measure E).toTemperedDistribution, 1,
    by rw [besselPotential_toTemperedDistribution_volume, Lp.toTemperedDistribution_one]⟩

@[simp]
theorem toDistr_one : (1 : H^{s, ∞}(E)).toDistr = (volume : Measure E).toTemperedDistribution :=
  rfl

@[simp]
theorem toLp_one : (1 : H^{s, ∞}(E)).toLp = 1 :=
  rfl

/-- The element of $`H^{s,\infty}(E)` with Bessel potential $`1 \in L^{\infty}` is $`1`. -/
@[simp]
theorem ofLp_one : ofLp s (1 : Lp ℂ ∞ (volume : Measure E)) = 1 := by
  rw [← toLp_one (s := s), ofLp_toLp]

/-- The norm of $`1 \in H^{s,\infty}(E)` is $`1`. -/
instance : NormOneClass H^{s, ∞}(E) where
  norm_one := by
    rw [← norm_toLp_eq, toLp_one, Lp.norm_one_of_ne_zero (NeZero.ne (volume : Measure E)),
      norm_one]

/-- The inclusion $`H^{s,\infty} \subseteq H^{r,\infty}` sends $`1` to $`1`. -/
@[simp]
theorem inclusion_one (h : r ≤ s) : inclusion h (1 : H^{s, ∞}(E)) = 1 :=
  ext (by simp)

/-- The inclusion $`H^{s,\infty} \subseteq L^{\infty}`, $`0 \le s`, sends $`1` to $`1`. -/
@[simp]
theorem inclusionLp_one (hs : 0 ≤ s) : inclusionLp hs (1 : H^{s, ∞}(E)) = 1 := by
  rw [← toLp_inclusion, inclusion_one, toLp_one]

end BesselPotentialSpace
