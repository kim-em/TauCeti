/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.Analysis.Calculus.LogDeriv.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.Complex.AppellHumbert.Translation.LogDeriv
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.LogDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithmic derivatives of translated theta

For any period pair $`L` : {name}`PeriodPair`, non-period translate $`t \notin \Lambda`, and point
$`z` with $`z + t \notin \Lambda`:
* {forward}`PeriodPair.logDeriv_translatedTheta`:
  $`(\theta' / \theta)(z) = (\sigma_{\mathrm{red}}' / \sigma_{\mathrm{red}})(z + t) - \pi \operatorname{conj}(t) / \operatorname{area}(\mathbb{C}/\Lambda)`.
* {forward}`PeriodPair.hasDerivAt_logDeriv_translatedTheta`:
  $`(\theta' / \theta)'(z) = -\mathcal{P}(z + t) - s_2`, where $`s_2` is
  {name}`PeriodPair.sigmaCorrection` of $`L`.
* {forward}`PeriodPair.deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta`: for a
  second point $`w` with $`w + t \notin \Lambda`,
  $`(\theta' / \theta)'(w) - (\theta' / \theta)'(z) = \mathcal{P}(z + t) - \mathcal{P}(w + t)`;
  subtracting the two second logarithmic derivatives cancels {name}`PeriodPair.sigmaCorrection` of
  $`L`.

At the basepoint $`0`:
* {forward}`PeriodPair.logDeriv_translatedTheta_zero_of_two_mul_mem`: for any $`t` with
  $`2t \in \Lambda`, $`(\theta' / \theta)(0) = 0`, as $`\theta` is even.
* {forward}`PeriodPair.derivative_taylorSeries_logDeriv_translatedTheta`: for $`t \notin \Lambda`,
  the Taylor series of $`\theta' / \theta` at $`0` satisfies
  $`(\theta' / \theta)' = C(-\mathcal{P}(t) - s_2) - \operatorname{taylorSeries}(\operatorname{translatedX}_L(t), 0)`.
* {forward}`PeriodPair.coeff_one_taylorSeries_logDeriv_translatedTheta`: for $`t \notin \Lambda`,
  the coefficient of $`X` in the Taylor series of $`\theta' / \theta` at $`0` is
  $`-\mathcal{P}(t) - s_2`.

For the formal negative logarithm $`g = -\operatorname{logOf}(\Theta)` of the Taylor series
$`\Theta` of $`\theta` at $`0`, which has constant coefficient one because $`\theta(0) = 1`:
* {forward}`PeriodPair.derivative_derivative_neg_logOf_taylorSeries_translatedTheta`: for
  $`t \notin \Lambda`,
  $`g'' = C(\mathcal{P}(t) + s_2) + \operatorname{taylorSeries}(\operatorname{translatedX}_L(t), 0)`,
  so $`g''(0) = \mathcal{P}(t) + s_2`.
* {forward}`PeriodPair.derivative_derivative_neg_logOf_map_taylorSeries_translatedTheta`: the same
  identity with coefficients read through any ring homomorphism from $`\mathbb{C}` to a
  $`\mathbb{Q}`-algebra, such as an embedding of $`\mathbb{C}` into $`\mathbb{C}_p`.

## Provenance

Adapted and generalized from the source's second-derivative lemma for the negative logarithm of
theta on CM lattices and the source's lemma on the second coefficient of the negative logarithm of
theta on CM lattices in [grh/src/Lib/CM/Integrality/LogTheta.lean][LogTheta] in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from $`\operatorname{CMLattice}(d)` to any {name}`PeriodPair`, any
$`t \notin \Lambda`, and any pair of evaluation points; the basepoint and Taylor-series statements
at $`0` likewise hold for every {name}`PeriodPair`, and the half-period vanishing for every $`t`
with $`2t \in \Lambda`. The formal-logarithm statements are adapted from
TauCetiProject/TauCeti#50982 by sqrt-of-2.

[LogTheta]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/LogTheta.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

private theorem logDeriv_translatedTheta_eq_logDeriv_twistedTranslate {t : ℂ}
    (ht : t ∉ L.lattice) :
    logDeriv (L.translatedTheta t) =
      logDeriv ((ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma) := by
  let D := ZLattice.sigmaSignData L.lattice
  let F := D.twistedTranslate t L.reducedSigma
  have h₀ : F 0 ≠ 0 := by
    simpa only [F, ne_eq, D.twistedTranslate_apply_eq_zero_iff, zero_add,
      L.reducedSigma_eq_zero_iff] using ht
  have heq : F = fun w ↦ F 0 * L.translatedTheta t w := by
    funext w
    simpa only [Pi.smul_apply, smul_eq_mul] using
      congrFun (L.twistedTranslate_reducedSigma_eq_smul_translatedTheta ht) w
  funext z
  calc
    logDeriv (L.translatedTheta t) z = logDeriv (fun w ↦ F 0 * L.translatedTheta t w) z :=
      (logDeriv_const_mul z (F 0) h₀).symm
    _ = logDeriv F z := by rw [← heq]

/-- For $`t \notin \Lambda` and $`z + t \notin \Lambda`, the logarithmic derivative of
{lean}`L.translatedTheta t` at {lean}`z` is that of {lean}`L.reducedSigma` at $`z + t`, shifted by
the constant $`-\pi \operatorname{conj}(t) / \operatorname{area}(\mathbb{C}/\Lambda)` coming from
the exponential factor. -/
theorem logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    logDeriv (L.translatedTheta t) z =
      logDeriv L.reducedSigma (z + t) - ↑π / ↑(ZLattice.covolume L.lattice) * conj t := by
  rw [L.logDeriv_translatedTheta_eq_logDeriv_twistedTranslate ht,
    TauCeti.AppellHumbertData.logDeriv_twistedTranslate _ (L.differentiable_reducedSigma _)
      (mt L.reducedSigma_eq_zero_iff.mp hzt), ZLattice.form_sigmaSignData_apply, mul_one]

/-- For $`t \notin \Lambda` and $`z + t \notin \Lambda`, the second logarithmic derivative of
{lean}`L.translatedTheta t` is {lean}`-℘[L] (z + t) - L.sigmaCorrection`. -/
theorem hasDerivAt_logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice)
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (logDeriv (L.translatedTheta t)) (-℘[L] (z + t) - L.sigmaCorrection) z := by
  rw [L.logDeriv_translatedTheta_eq_logDeriv_twistedTranslate ht]
  exact TauCeti.AppellHumbertData.hasDerivAt_logDeriv_twistedTranslate _
    (Eventually.of_forall L.differentiable_reducedSigma) (mt L.reducedSigma_eq_zero_iff.mp hzt)
    (L.hasDerivAt_logDeriv_reducedSigma hzt)

/-- For $`t \notin \Lambda`, $`w + t \notin \Lambda` and $`z + t \notin \Lambda`,
$`(\theta' / \theta)'(w) - (\theta' / \theta)'(z) = \mathcal{P}(z + t) - \mathcal{P}(w + t)`: the
constant {lean}`L.sigmaCorrection` cancels. -/
theorem deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta {t w z : ℂ}
    (ht : t ∉ L.lattice) (hwt : w + t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    deriv (logDeriv (L.translatedTheta t)) w - deriv (logDeriv (L.translatedTheta t)) z =
      ℘[L] (z + t) - ℘[L] (w + t) := by
  rw [(L.hasDerivAt_logDeriv_translatedTheta ht hwt).deriv,
    (L.hasDerivAt_logDeriv_translatedTheta ht hzt).deriv]
  ring

/-- At a half-period $`2 \cdot t \in \Lambda`, $`(\theta' / \theta)(0) = 0`, since
{lean}`L.translatedTheta t` is even. -/
theorem logDeriv_translatedTheta_zero_of_two_mul_mem {t : ℂ} (h2t : 2 * t ∈ L.lattice) :
    logDeriv (L.translatedTheta t) 0 = 0 := by
  rw [logDeriv_apply, (L.translatedTheta_even h2t).deriv_zero, zero_div]

/-- For $`t \notin \Lambda`, the Taylor series at $`0` of {lean}`logDeriv (L.translatedTheta t)`
satisfies the formal differential equation
$`(\operatorname{logDeriv}(\theta))' = C(-\mathcal{P}(t) - s_2) - \operatorname{taylorSeries}(\operatorname{translatedX}_L(t), 0)`.
-/
theorem derivative_taylorSeries_logDeriv_translatedTheta {t : ℂ} (ht : t ∉ L.lattice) :
    PowerSeries.derivative (TauCeti.taylorSeries (logDeriv (L.translatedTheta t)) 0) =
      PowerSeries.C (-℘[L] t - L.sigmaCorrection) -
        TauCeti.taylorSeries (L.translatedX t) 0 := by
  have hθ_an : AnalyticAt ℂ (L.translatedTheta t) 0 :=
    (L.differentiable_translatedTheta t).analyticAt 0
  have hθ0 : L.translatedTheta t 0 ≠ 0 := by rw [L.translatedTheta_zero ht]; exact one_ne_zero
  have hld_an : AnalyticAt ℂ (logDeriv (L.translatedTheta t)) 0 := hθ_an.logDeriv hθ0
  have hx_an : AnalyticAt ℂ (L.translatedX t) 0 := L.analyticAt_translatedX (by simpa using ht)
  have hev : deriv (logDeriv (L.translatedTheta t)) =ᶠ[𝓝 0]
      (fun _ ↦ -℘[L] t - L.sigmaCorrection) - L.translatedX t := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds (by simpa using ht)] with w hw
    simp only [Pi.sub_apply, (L.hasDerivAt_logDeriv_translatedTheta ht hw).deriv, translatedX_apply]
    ring
  rw [TauCeti.derivative_taylorSeries hld_an, TauCeti.taylorSeries_congr hev,
    TauCeti.taylorSeries_sub analyticAt_const hx_an, TauCeti.taylorSeries_const]

/-- For $`t \notin \Lambda`, the coefficient of $`X` in
{lean}`TauCeti.taylorSeries (logDeriv (L.translatedTheta t)) 0` is
{lean}`-℘[L] t - L.sigmaCorrection`. -/
theorem coeff_one_taylorSeries_logDeriv_translatedTheta {t : ℂ} (ht : t ∉ L.lattice) :
    PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (L.translatedTheta t)) 0) =
      -℘[L] t - L.sigmaCorrection := by
  have h := congrArg (PowerSeries.coeff 0) (L.derivative_taylorSeries_logDeriv_translatedTheta ht)
  simpa [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.constantCoeff_taylorSeries, L.translatedX_zero] using h

/-- For $`t \notin \Lambda`, the formal negative logarithm $`g = -\operatorname{logOf}(\Theta)` of
the Taylor series $`\Theta` at $`0` of {lean}`L.translatedTheta t` satisfies
$`g'' = C(\mathcal{P}(t) + s_2) + \operatorname{taylorSeries}(\operatorname{translatedX}_L(t), 0)`.
-/
theorem derivative_derivative_neg_logOf_taylorSeries_translatedTheta {t : ℂ}
    (ht : t ∉ L.lattice) :
    PowerSeries.derivative (PowerSeries.derivative
        (-PowerSeries.logOf (TauCeti.taylorSeries (L.translatedTheta t) 0))) =
      PowerSeries.C (℘[L] t + L.sigmaCorrection) + TauCeti.taylorSeries (L.translatedX t) 0 := by
  have hθ : AnalyticAt ℂ (L.translatedTheta t) 0 :=
    (L.differentiable_translatedTheta t).analyticAt 0
  rw [map_neg, map_neg, ← PowerSeries.logDeriv_def,
    ← hθ.taylorSeries_logDeriv (L.translatedTheta_zero ht),
    L.derivative_taylorSeries_logDeriv_translatedTheta ht]
  simp only [map_add, map_sub, map_neg]
  ring

/-- The identity
$`g'' = C(\mathcal{P}(t) + s_2) + \operatorname{taylorSeries}(\operatorname{translatedX}_L(t), 0)`
for $`g = -\operatorname{logOf}(\Theta)`, with the coefficients of $`\Theta` read through a ring
homomorphism {lean}`ι` from $`\mathbb{C}` to a $`\mathbb{Q}`-algebra. -/
theorem derivative_derivative_neg_logOf_map_taylorSeries_translatedTheta {B : Type*}
    [CommRing B] [Algebra ℚ B] (ι : ℂ →+* B) {t : ℂ} (ht : t ∉ L.lattice) :
    PowerSeries.derivative (PowerSeries.derivative
        (-PowerSeries.logOf ((TauCeti.taylorSeries (L.translatedTheta t) 0).map ι))) =
      PowerSeries.C (ι (℘[L] t + L.sigmaCorrection)) +
        (TauCeti.taylorSeries (L.translatedX t) 0).map ι := by
  have h₁ : PowerSeries.constantCoeff (TauCeti.taylorSeries (L.translatedTheta t) 0) = 1 := by
    rw [TauCeti.constantCoeff_taylorSeries, L.translatedTheta_zero ht]
  rw [← PowerSeries.map_logOf ι h₁, ← map_neg, PowerSeries.derivative_map,
    PowerSeries.derivative_map, L.derivative_derivative_neg_logOf_taylorSeries_translatedTheta ht,
    map_add, PowerSeries.map_C]

end PeriodPair
