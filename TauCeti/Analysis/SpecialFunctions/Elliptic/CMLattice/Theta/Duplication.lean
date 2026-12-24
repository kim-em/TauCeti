/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Addition
import scripts.DocRoles

set_option doc.verso true

/-!
# Addition and duplication of $`\theta` and $`\sigma` for a normalised pointed lattice

Let $`(\Lambda, t, a_1)` be a normalised pointed lattice ({name}`PeriodPair.IsNormalizedPointed`):
$`t` is a point of order two, $`g_2 = 12 \mathcal{P} (t)^2 - 4` and $`a_1^2 = 12 \mathcal{P} (t)`.
The first normalisation says that the constant
$`3 \mathcal{P} (t)^2 - g_2 / 4 = \mathcal{P}'' (t) / 2` of the addition formulas of the translated
theta function $`\theta` = {name}`PeriodPair.translatedTheta` of $`L` and $`t` is $`1`
({name}`PeriodPair.IsNormalizedPointed.three_mul_weierstrassP_sq_sub_g₂_div_four`), and the second
turns $`12 \mathcal{P} (t)` into $`a_1^2`. So, with $`\sigma` = {name}`PeriodPair.reducedSigma` of
$`L`, $`c_0 = (T_t \sigma) (0)` and $`x (z) = \mathcal{P} (z + t) - \mathcal{P} (t)`:

* $`c_0^4 = 1`
  ({forward}`PeriodPair.IsNormalizedPointed.twistedTranslate_reducedSigma_zero_pow_four`);
* $`\sigma (z)^2 = x (z) \theta (z)^2` for $`z + t \notin \Lambda`
  ({forward}`PeriodPair.IsNormalizedPointed.reducedSigma_sq_eq_mul_translatedTheta_sq`);
* $`\theta (z + w) \theta (z - w) = \theta (z)^2 \theta (w)^2 - \sigma (z)^2 \sigma (w)^2`
  ({forward}`PeriodPair.IsNormalizedPointed.translatedTheta_add_mul_translatedTheta_sub`);
* $`\theta (2 z) = \theta (z)^4 - \sigma (z)^4`
  ({forward}`PeriodPair.IsNormalizedPointed.translatedTheta_two_mul`);
* $`\sigma (2 z)^2 = \theta (z)^2 \sigma (z)^2 (4 \theta (z)^4 + a_1^2 \theta (z)^2 \sigma (z)^2 + 4 \sigma (z)^4)`
  ({forward}`PeriodPair.IsNormalizedPointed.reducedSigma_two_mul_sq`);
* $`\sigma (2 z) = \mathcal{P}' (z + t) \theta (z)^4`
  ({forward}`PeriodPair.IsNormalizedPointed.reducedSigma_two_mul`), that is
  $`\sigma (2 z) = x' (z) \theta (z)^4` for $`z + t \notin \Lambda`
  ({forward}`PeriodPair.IsNormalizedPointed.reducedSigma_two_mul_eq_deriv_translatedX_mul`).

The formulas for $`\theta (2 z)` and $`\sigma (2 z)^2` say that doubling maps
$`(\theta (z)^2, \sigma (z)^2)` to $`(\theta (2 z)^2, \sigma (2 z)^2)` through the binary quartic
forms $`((w_0^2 - w_1^2)^2, w_0 w_1 (4 w_0^2 + a_1^2 w_0 w_1 + 4 w_1^2))`, the homogenised
duplication formulas of the curve $`y^2 + a_1 x y = x^3 + x`.

## References

* The statements follow the source's lemma on the fourth power of the twisted translate of sigma at
  zero, [theta_add_mul_theta_sub][ThetaSections-266], the source's theta doubling lemma, the
  source's lemma on the square of sigma at a double point and the source's sigma doubling identity
  in [Lib/CM/Sigma/ThetaSections.lean][ThetaSections] and
  [Lib/CM/Integrality/Doubling.lean][Doubling] of the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.

[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
[Doubling]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/Doubling.lean
[ThetaSections-266]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean#L266
-/

public section

namespace PeriodPair

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For a normalised pointed lattice, $`c_0 = (T_t \sigma) (0)` satisfies $`c_0^4 = 1`. -/
theorem twistedTranslate_reducedSigma_zero_pow_four (h : L.IsNormalizedPointed t a₁) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ^ 4 = 1 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one h.notMem h.two_mul_mem

/-- For a normalised pointed lattice,
$`\sigma (z)^2 = (\mathcal{P} (z + t) - \mathcal{P} (t)) \theta (z)^2` for $`z + t \notin \Lambda`.
-/
theorem reducedSigma_sq_eq_mul_translatedTheta_sq (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    L.reducedSigma z ^ 2 = (℘[L] (z + t) - ℘[L] t) * L.translatedTheta t z ^ 2 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    (L.weierstrassP_add_sub_mul_translatedTheta_sq h.notMem h.two_mul_mem hzt).symm

/-- *Addition formula* for a normalised pointed lattice:
$`\theta (z + w) \theta (z - w) = \theta (z)^2 \theta (w)^2 - \sigma (z)^2 \sigma (w)^2`. -/
theorem translatedTheta_add_mul_translatedTheta_sub (h : L.IsNormalizedPointed t a₁) (z w : ℂ) :
    L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
      L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
        L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four, mul_assoc] using
    L.translatedTheta_add_mul_translatedTheta_sub h.notMem h.two_mul_mem z w

/-- *Duplication formula for $`\theta`* for a normalised pointed lattice:
$`\theta (2 z) = \theta (z)^4 - \sigma (z)^4`. -/
theorem translatedTheta_two_mul (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.translatedTheta t (2 * z) = L.translatedTheta t z ^ 4 - L.reducedSigma z ^ 4 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.translatedTheta_two_mul h.notMem h.two_mul_mem z

/-- *Duplication formula for $`\sigma`* for a normalised pointed lattice:
$`\sigma (2 z)^2 = \theta (z)^2 \sigma (z)^2 (4 \theta (z)^4 + a_1^2 \theta (z)^2 \sigma (z)^2 + 4 \sigma (z)^4)`.
-/
theorem reducedSigma_two_mul_sq (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.reducedSigma (2 * z) ^ 2 =
      L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 *
        (4 * L.translatedTheta t z ^ 4 + a₁ ^ 2 * L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 +
          4 * L.reducedSigma z ^ 4) := by
  rw [L.reducedSigma_two_mul_sq h.notMem h.two_mul_mem z,
    h.three_mul_weierstrassP_sq_sub_g₂_div_four, h.a₁_sq]
  ring

/-- *Duplication formula for $`\sigma`* for a normalised pointed lattice:
$`\sigma (2 z) = \mathcal{P}' (z + t) \theta (z)^4` for every {lean}`z`. -/
theorem reducedSigma_two_mul (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.reducedSigma (2 * z) = ℘'[L] (z + t) * L.translatedTheta t z ^ 4 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.mul_reducedSigma_two_mul h.notMem h.two_mul_mem z

/-- *Duplication formula for $`\sigma` through $`x'`* for a normalised pointed lattice:
$`\sigma (2 z) = x' (z) \theta (z)^4` for $`z \notin t + \Lambda`, where
$`x (z) = \mathcal{P} (z + t) - \mathcal{P} (t)`. -/
theorem reducedSigma_two_mul_eq_deriv_translatedX_mul (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    L.reducedSigma (2 * z) = deriv (L.translatedX t) z * L.translatedTheta t z ^ 4 := by
  have hx : L.translatedX t = fun w ↦ ℘[L] (w + t) - ℘[L] t := funext (L.translatedX_apply t)
  rw [h.reducedSigma_two_mul, hx, (L.hasDerivAt_weierstrassP_add_sub hzt).deriv]

end IsNormalizedPointed

end PeriodPair
