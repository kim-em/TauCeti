/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.Doubling
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Duplication
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
import scripts.DocRoles

set_option doc.verso true

/-!
# Quartic doubling forms on $`\theta^2` and $`\sigma^2` for a normalised pointed lattice

For a normalised pointed lattice $`(\Lambda, t, a_1)` ({name}`PeriodPair.IsNormalizedPointed`), the
duplication formulas of
{module}`TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Duplication` express doubling on
$`(\theta (z)^2, \sigma (z)^2)` as the binary quartic form
{name}`WeierstrassCurve.orderTwoFormDoubling` at $`a_1`
({forward (full := PeriodPair.IsNormalizedPointed.orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq)}`orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq`,
{forward (full := PeriodPair.IsNormalizedPointed.iterate_orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq)}`iterate_orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq`).
By degree-$`4` homogeneity and $`\exp (-(H (2 z, 2 z))) = \exp (-(H (z, z)))^4`, the same identities
hold for the Gaussian-normalised values $`((T_z \theta) (0)^2, (T_z \sigma) (0)^2)`
({forward (full := PeriodPair.IsNormalizedPointed.orderTwoFormDoubling_twistedTranslate_zero_sq)}`orderTwoFormDoubling_twistedTranslate_zero_sq`,
{forward (full := PeriodPair.IsNormalizedPointed.iterate_orderTwoFormDoubling_twistedTranslate_zero_sq)}`iterate_orderTwoFormDoubling_twistedTranslate_zero_sq`).

Combining these doubling identities with the translated Weierstrass model of
{module}`TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel` expresses the
translated coordinate $`x(z)` and its derivative $`x'(z)` in terms of the Gaussian-normalised
$`\theta` and $`\sigma` values
({forward (full := PeriodPair.IsNormalizedPointed.twistedTranslate_reducedSigma_zero_sq_eq_mul_translatedX)}`twistedTranslate_reducedSigma_zero_sq_eq_mul_translatedX`,
{forward (full := PeriodPair.IsNormalizedPointed.twistedTranslate_reducedSigma_two_mul_zero_sq_eq_mul_deriv_translatedX_sq)}`twistedTranslate_reducedSigma_two_mul_zero_sq_eq_mul_deriv_translatedX_sq`),
which {module -checked}`TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm` uses
to derive ultrametric integrality and derivative-unit bounds.

## Provenance

Adapted from the source's theta–sigma doubling-forms lemma, the source's iterated theta–sigma
doubling-forms lemma, and the normalised twisted-translate doubling identities in
[grh/src/Lib/CM/Integrality/Doubling.lean][Doubling], and from the source's lemma on the second
component of the square pair in
[grh/src/Lib/CM/Integrality/IntegralSections.lean][IntegralSections], of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), stated directly for {name}`PeriodPair.IsNormalizedPointed` and
{name}`WeierstrassCurve.orderTwoFormDoubling`.

[Doubling]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/Doubling.lean
[IntegralSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Complex WeierstrassCurve

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For a normalised pointed lattice, {lean}`orderTwoFormDoubling a₁` maps
$`(\theta (z)^2, \sigma (z)^2)` to $`(\theta (2 z)^2, \sigma (2 z)^2)`. -/
theorem orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq
    (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    orderTwoFormDoubling a₁ (L.translatedTheta t z ^ 2, L.reducedSigma z ^ 2) =
      (L.translatedTheta t (2 * z) ^ 2, L.reducedSigma (2 * z) ^ 2) := by
  ext
  · simp only [orderTwoFormDoubling_fst, h.translatedTheta_two_mul]
    ring
  · simp only [orderTwoFormDoubling_snd, h.reducedSigma_two_mul_sq]
    ring

/-- Iterating {lean}`orderTwoFormDoubling a₁` {lean}`k` times sends $`(\theta (z)^2, \sigma (z)^2)`
to $`(\theta (2^k \cdot z)^2, \sigma (2^k \cdot z)^2)`. -/
theorem iterate_orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq
    (h : L.IsNormalizedPointed t a₁) (k : ℕ) (z : ℂ) :
    (orderTwoFormDoubling a₁)^[k] (L.translatedTheta t z ^ 2, L.reducedSigma z ^ 2) =
      (L.translatedTheta t (2 ^ k * z) ^ 2, L.reducedSigma (2 ^ k * z) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, h.orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq,
      ← mul_assoc, ← pow_succ']

/-- For a normalised pointed lattice, {lean}`orderTwoFormDoubling a₁` maps
$`((T_z \theta) (0)^2, (T_z \sigma) (0)^2)` to $`((T_{2 z} \theta) (0)^2, (T_{2 z} \sigma) (0)^2)`.
-/
theorem orderTwoFormDoubling_twistedTranslate_zero_sq
    (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    orderTwoFormDoubling a₁
        ((ZLattice.sigmaSignData L.lattice).twistedTranslate z (L.translatedTheta t) 0 ^ 2,
          (ZLattice.sigmaSignData L.lattice).twistedTranslate z L.reducedSigma 0 ^ 2) =
      ((ZLattice.sigmaSignData L.lattice).twistedTranslate (2 * z) (L.translatedTheta t) 0 ^ 2,
        (ZLattice.sigmaSignData L.lattice).twistedTranslate (2 * z) L.reducedSigma 0 ^ 2) := by
  set D := ZLattice.sigmaSignData L.lattice
  have hsq (f : ℂ → ℂ) (w : ℂ) :
      D.twistedTranslate w f 0 ^ 2 = exp (-(D.form w w)) * f w ^ 2 := by
    rw [TauCeti.AppellHumbertData.twistedTranslate_apply, map_zero, zero_add, zero_add, mul_pow,
      ← exp_natCast_mul]
    congr 2; push_cast; ring
  have h4 : exp (-(D.form z z)) ^ 4 = exp (-(D.form (2 * z) (2 * z))) := by
    simp only [← exp_natCast_mul, two_mul, map_add, add_apply]
    congr 1; push_cast; ring
  -- Package the common Gaussian factor as a scalar on the pair to apply degree-`4` homogeneity.
  have hpair (c a b : ℂ) : (c * a, c * b) = c • (a, b) := by
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  rw [hsq, hsq, hsq, hsq, hpair, hpair, orderTwoFormDoubling_smul,
    h.orderTwoFormDoubling_translatedTheta_sq_reducedSigma_sq, h4]

/-- Iterating {lean}`orderTwoFormDoubling a₁` {lean}`k` times sends
$`((T_z \theta) (0)^2, (T_z \sigma) (0)^2)` to
$`((T_{2^k \cdot z} \theta) (0)^2, (T_{2^k \cdot z} \sigma) (0)^2)`. -/
theorem iterate_orderTwoFormDoubling_twistedTranslate_zero_sq
    (h : L.IsNormalizedPointed t a₁) (k : ℕ) (z : ℂ) :
    (orderTwoFormDoubling a₁)^[k]
        ((ZLattice.sigmaSignData L.lattice).twistedTranslate z (L.translatedTheta t) 0 ^ 2,
          (ZLattice.sigmaSignData L.lattice).twistedTranslate z L.reducedSigma 0 ^ 2) =
      ((ZLattice.sigmaSignData L.lattice).twistedTranslate (2 ^ k * z) (L.translatedTheta t) 0 ^ 2,
        (ZLattice.sigmaSignData L.lattice).twistedTranslate (2 ^ k * z) L.reducedSigma 0 ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, h.orderTwoFormDoubling_twistedTranslate_zero_sq,
      ← mul_assoc, ← pow_succ']

/-- For $`z + t \notin \Lambda`, $`(T_z \sigma)(0)^2 = (T_z \theta)(0)^2 \cdot x(z)`. -/
theorem twistedTranslate_reducedSigma_zero_sq_eq_mul_translatedX
    (h : L.IsNormalizedPointed t a₁) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate z L.reducedSigma 0 ^ 2 =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate z (L.translatedTheta t) 0 ^ 2 *
        L.translatedX t z := by
  simp only [TauCeti.AppellHumbertData.twistedTranslate_apply, map_zero, zero_add, mul_pow,
    h.reducedSigma_sq_eq_mul_translatedTheta_sq hzt, PeriodPair.translatedX_apply]
  ring

/-- For $`z + t \notin \Lambda`, $`(T_{2 \cdot z} \sigma)(0)^2 = (T_z \theta)(0)^8 \cdot x'(z)^2`.
-/
theorem twistedTranslate_reducedSigma_two_mul_zero_sq_eq_mul_deriv_translatedX_sq
    (h : L.IsNormalizedPointed t a₁) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate (2 * z) L.reducedSigma 0 ^ 2 =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate z (L.translatedTheta t) 0 ^ 8 *
        deriv (L.translatedX t) z ^ 2 := by
  have hsnd := congrArg Prod.snd (h.orderTwoFormDoubling_twistedTranslate_zero_sq z)
  simp only [orderTwoFormDoubling_snd,
    h.twistedTranslate_reducedSigma_zero_sq_eq_mul_translatedX hzt] at hsnd
  rw [← hsnd, h.deriv_translatedX_sq hzt]
  ring

end PeriodPair.IsNormalizedPointed
