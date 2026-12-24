/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Addition
import scripts.DocRoles

set_option doc.verso true

/-!
# Weierstrass's sigma function at a half-period

Let $`\Lambda` be the lattice of a period pair $`L`, of area $`A`, with Weierstrass sigma function
$`\sigma_W`, zeta function $`\zeta_W` and sigma correction $`s_2`. For $`t \in \mathbb{C}`,
Weierstrass's function at $`t` is
$`\sigma_{W,t} (z) = \exp (-\zeta_W (t) z) \sigma_W (z + t) / \sigma_W (t)`
({name}`PeriodPair.halfPeriodSigma`, with its basic properties in
{module}`TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma`); at the three half-periods
of a lattice these are the classical functions $`\sigma_1`, $`\sigma_2`, $`\sigma_3`.

At a half-period $`t` ($`2 t \in \Lambda`), $`\zeta_W(t) = s_2 t + (\pi / A) \operatorname{conj}(t)`
({name}`PeriodPair.weierstrassZeta_eq_of_two_mul_mem`). Inserting this and the definition
$`\sigma(z) = \sigma_W(z) \exp(-s_2 z^2 / 2)` of the reduced sigma function in that of the
translated theta function gives $`\theta(z) = \sigma_{W,t}(z) \exp(-s_2 z^2 / 2)`
({forward}`PeriodPair.translatedTheta_eq_halfPeriodSigma_mul`). The factor $`\exp(-s_2(z^2) / 2)`
has no zeros, and it contributes the same factor to both sides of each identity between $`\theta`
and $`\sigma` at a half-period. Cancelling it gives the classical identities at a point $`t` of
order two ($`t \notin \Lambda`, $`2 t \in \Lambda`), with $`e = \mathcal{P} (t)` and
$`c = 3 e^2 - g_2 / 4`:

* $`\sigma_{W,t}` is even ({forward}`PeriodPair.halfPeriodSigma_even`);
* $`\sigma_{W,t} (z)^2 = (\mathcal{P} (z) - e) \sigma_W (z)^2` for $`z \notin \Lambda`
  ({forward}`PeriodPair.halfPeriodSigma_sq`) and
  $`(\mathcal{P} (z + t) - e) \sigma_{W,t} (z)^2 = c \sigma_W (z)^2` for $`z + t \notin \Lambda`
  ({forward}`PeriodPair.weierstrassP_add_sub_mul_halfPeriodSigma_sq`);
* the addition formula
  $`\sigma_{W,t} (z + w) \sigma_{W,t} (z - w) = \sigma_{W,t} (z)^2 \sigma_{W,t} (w)^2 - c \sigma_W (z)^2 \sigma_W (w)^2`
  ({forward}`PeriodPair.halfPeriodSigma_add_mul_halfPeriodSigma_sub`) and the duplication formula
  $`\sigma_{W,t} (2 z) = \sigma_{W,t} (z)^4 - c \sigma_W (z)^4`
  ({forward}`PeriodPair.halfPeriodSigma_two_mul`).

## Main results

* {forward}`PeriodPair.translatedTheta_eq_halfPeriodSigma_mul`:
  $`\theta(z) = \sigma_{W,t}(z) \exp(-s_2 z^2 / 2)` for $`2 t \in \Lambda`.
* {forward}`PeriodPair.halfPeriodSigma_sq`,
  {forward}`PeriodPair.halfPeriodSigma_add_mul_halfPeriodSigma_sub`,
  {forward}`PeriodPair.halfPeriodSigma_two_mul`: the classical identities at a half-period
  $`t \notin \Lambda`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, §20.421 (the functions
  $`\sigma_1`, $`\sigma_2`, $`\sigma_3`).
* The theta function $`\theta` compared here with $`\sigma_{W,t}` is that of a lattice with a point
  of order two in the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, which does
  not use $`\sigma_{W,t}`.
-/

public noncomputable section

open Complex
open scoped ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair) {t : ℂ}

/-- *The translated theta function at a half-period.* For $`2 t \in \Lambda`,
$`\theta(z) = \sigma_{W,t}(z) \exp(-s_2 z^2 / 2)`. -/
theorem translatedTheta_eq_halfPeriodSigma_mul (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedTheta t z =
      L.halfPeriodSigma t z * exp (-(L.sigmaCorrection * z ^ 2 / 2)) := by
  -- the reduced sigma function contributes `exp (-s₂ (z + t)² / 2 + s₂ t² / 2)`, and with
  -- `weierstrassZeta_eq_of_two_mul_mem` the exponents add up to `-ζ_W (t) z - s₂ z² / 2`
  have hexp : exp (-(ZLattice.sigmaSignData L.lattice).form t z) *
      (exp (-(L.sigmaCorrection * (z + t) ^ 2 / 2)) / exp (-(L.sigmaCorrection * t ^ 2 / 2))) =
      exp (-(L.weierstrassZeta t * z)) * exp (-(L.sigmaCorrection * z ^ 2 / 2)) := by
    rw [← exp_sub, ← exp_add, ← exp_add, ZLattice.form_sigmaSignData_apply,
      L.weierstrassZeta_eq_of_two_mul_mem h2t]
    congr 1
    push_cast
    ring
  rw [translatedTheta_def, reducedSigma_def, reducedSigma_def, halfPeriodSigma_def,
    mul_div_mul_comm]
  linear_combination (L.weierstrassSigma (z + t) / L.weierstrassSigma t) * hexp

/-- At a half-period, $`\sigma_{W,t}` is even. -/
theorem halfPeriodSigma_even (h2t : 2 * t ∈ L.lattice) : (L.halfPeriodSigma t).Even := by
  intro z
  have h := L.translatedTheta_even h2t z
  rw [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.translatedTheta_eq_halfPeriodSigma_mul h2t,
    neg_sq] at h
  exact mul_right_cancel₀ (exp_ne_zero _) h

/-- *$`\sigma_{W,t}^2 = (\mathcal{P} - \mathcal{P} (t)) \sigma_W^2`.* At a half-period
$`t \notin \Lambda`, $`\sigma_{W,t} (z)^2 = (\mathcal{P} (z) - \mathcal{P} (t)) \sigma_W (z)^2` for
every $`z \notin \Lambda`. -/
theorem halfPeriodSigma_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) {z : ℂ}
    (hz : z ∉ L.lattice) :
    L.halfPeriodSigma t z ^ 2 = (℘[L] z - ℘[L] t) * L.weierstrassSigma z ^ 2 := by
  have h := L.translatedTheta_sq ht h2t hz
  rw [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.reducedSigma_def] at h
  refine mul_right_cancel₀ (pow_ne_zero 2 (exp_ne_zero (-(L.sigmaCorrection * z ^ 2 / 2)))) ?_
  linear_combination h

/-- *Relating $`\sigma_{W,t}^2` to $`\sigma_W^2` at a shifted argument.*
At a half-period $`t \notin \Lambda`,
$`(\mathcal{P} (z + t) - \mathcal{P} (t)) \sigma_{W,t} (z)^2 = (3 \mathcal{P} (t)^2 - g_2 / 4) \sigma_W (z)^2`
for every {lean}`z` with $`z + t \notin \Lambda`. -/
theorem weierstrassP_add_sub_mul_halfPeriodSigma_sq (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (℘[L] (z + t) - ℘[L] t) * L.halfPeriodSigma t z ^ 2 =
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.weierstrassSigma z ^ 2 := by
  have h := L.weierstrassP_add_sub_mul_translatedTheta_sq ht h2t hzt
  rw [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.reducedSigma_def] at h
  refine mul_right_cancel₀ (pow_ne_zero 2 (exp_ne_zero (-(L.sigmaCorrection * z ^ 2 / 2)))) ?_
  linear_combination h

/-- *The addition formula of $`\sigma_{W,t}`.* At a half-period $`t \notin \Lambda`,
$`\sigma_{W,t} (z + w) \sigma_{W,t} (z - w) = \sigma_{W,t} (z)^2 \sigma_{W,t} (w)^2 - c \sigma_W (z)^2 \sigma_W (w)^2`
for all {lean}`z`, {lean}`w`, where $`c = 3 \mathcal{P} (t)^2 - g_2 / 4`. -/
theorem halfPeriodSigma_add_mul_halfPeriodSigma_sub (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (z w : ℂ) :
    L.halfPeriodSigma t (z + w) * L.halfPeriodSigma t (z - w) =
      L.halfPeriodSigma t z ^ 2 * L.halfPeriodSigma t w ^ 2 -
        (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.weierstrassSigma z ^ 2 * L.weierstrassSigma w ^ 2 := by
  have h := L.translatedTheta_add_mul_translatedTheta_sub ht h2t z w
  simp only [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.reducedSigma_def] at h
  -- both sides of the identity for `θ` and `σ` carry the factor `g (z)² g (w)²`, where
  -- `g (z) = exp (-s₂ z² / 2)` and `g (z + w) g (z - w) = g (z)² g (w)²`
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (exp_ne_zero
    (-(L.sigmaCorrection * z ^ 2 / 2)))) (pow_ne_zero 2 (exp_ne_zero
      (-(L.sigmaCorrection * w ^ 2 / 2))))) ?_
  linear_combination h - L.halfPeriodSigma t (z + w) * L.halfPeriodSigma t (z - w) *
    L.exp_sigmaCorrection_add_mul_exp_sigmaCorrection_sub z w

/-- *The duplication formula of $`\sigma_{W,t}`.* At a half-period $`t \notin \Lambda`,
$`\sigma_{W,t} (2 z) = \sigma_{W,t} (z)^4 - (3 \mathcal{P} (t)^2 - g_2 / 4) \sigma_W (z)^4` for
every {lean}`z`. -/
theorem halfPeriodSigma_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.halfPeriodSigma t (2 * z) =
      L.halfPeriodSigma t z ^ 4 - (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.weierstrassSigma z ^ 4 := by
  have h := L.halfPeriodSigma_add_mul_halfPeriodSigma_sub ht h2t z z
  rw [sub_self, L.halfPeriodSigma_zero ht, mul_one, ← two_mul] at h
  linear_combination h

end PeriodPair
