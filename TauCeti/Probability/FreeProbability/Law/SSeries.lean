/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Probability.FreeProbability.Cumulant.S.Series
public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import TauCeti.Probability.Moments.Determinacy
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.Probability.Moments.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal S-series of a measure

For a measure $`\mu` on $`\mathbb{R}` with nonzero mean, the *formal S-series* $`S_{\mu}` is the
formal S-series {name}`TauCeti.sSeries` of the variable $`x` for the moment functional
$`p \mapsto \int p \, d\mu` on real polynomials. Writing
$`\psi_{\mu}(z) = \sum_{n \ge 1} m_n(\mu) z^n` for the reduced moment series, where
$`m_n(\mu) = \int x^n \, d\mu`,

$`S_{\mu}(z) = (1 + z) \psi_{\mu}^{-1}(z) / z`,

where $`\psi_{\mu}^{-1}` is the compositional inverse of $`\psi_{\mu}`. The definition only uses the
Bochner integrals $`\int x^n \, d\mu`, which are $`0` for nonintegrable powers, so $`S_{\mu}` has
this moment interpretation only when $`\mu` has finite moments of all orders. When $`\mu` is
compactly supported, $`\psi_{\mu}` is the Taylor series at $`0` of
$`z \mapsto \int z x / (1 - z x) \, d\mu(x)`, and $`S_{\mu}` is the Taylor series at $`0` of the
S-transform of $`\mu`. This file treats the formal series only: no convergence is asserted.

For an element $`a` of a C⋆-algebra with a positive functional $`\varphi`, whose law $`\mu_a` has
nonzero mean, the S-series of $`\mu_a` is the S-series of $`a` for $`\varphi`. So, when $`\varphi`
is a state ($`\varphi 1 = 1`), multiplicativity of S-series on free variables shows that the
S-series of a product $`a b` of free elements whose laws have nonzero means is the product
$`S_{\mu_a} S_{\mu_b}`. For a state, freeness also makes the moments of $`a b a` those of $`a^2 b`,
so the law of $`a b a` has S-series $`S_{\mu_{a^2}} S_{\mu_b}`: for $`a = p^{1/2}` with $`p \ge 0`
this is the multiplicativity $`S_{\mu \boxtimes \nu} = S_{\mu} S_{\nu}` of S-series under free
multiplicative convolution. Among probability measures with nonzero mean the S-series determines
every moment-determinate measure, for instance every compactly supported one. It is computed for
point masses, $`S_{\delta_c} = c^{-1}`, and for dilations,
$`S_{\mu \circ (c \cdot)^{-1}} = c^{-1} S_{\mu}`. The S-series of the Marchenko–Pastur laws is
computed in {module -checked}`TauCeti.Probability.Distributions.MarchenkoPastur.SSeries`.

## Main definitions

* {forward}`MeasureTheory.Measure.sSeries`: the formal S-series $`S_{\mu}` of a measure $`\mu` on
  $`\mathbb{R}` with nonzero mean.

## Main results

* {forward}`MeasureTheory.Measure.sSeries_eq_one_add_X_mul_boxedSSeries`: the moment expression
  $`S_{\mu} = (1 + X)` times the {name}`PowerSeries.boxedSSeries` of $`M_{\mu}` for the moment
  series $`M_{\mu} = \sum m_n(\mu) X^n`.
* {forward}`MeasureTheory.Measure.eq_sSeries_iff`: $`X S_{\mu}` is the compositional inverse of the
  reduced free cumulant series $`\sum_{n \ge 1} \kappa_n(\mu) X^n`.
* {forward}`MeasureTheory.Measure.ext_of_sSeries_eq`: a measure with nonzero mean, the same total
  mass and the same S-series as a moment-determinate measure $`\nu` is $`\nu`.
* {forward}`PositiveLinearMap.map_ofReal_sSeries_law`: the S-series of the law $`\mu_a` is that of
  $`a`.
* {forward}`TauCeti.IsFreelyIndependentElements.sSeries_mul_eq_map_sSeries_law_mul`: for $`a` and
  $`b` free for a state $`\varphi` ($`\varphi 1 = 1`), whose laws have nonzero means,
  $`S_{ab} = S_{\mu_a} S_{\mu_b}`.
* {forward}`TauCeti.IsFreelyIndependentElements.sSeries_law_mul_mul`: for $`a` and $`b` free for a
  state $`\varphi`, with $`a` selfadjoint, $`S_{\mu_{a b a}} = S_{\mu_{a^2}} S_{\mu_b}`.
* {forward}`MeasureTheory.Measure.sSeries_dirac` and
  {forward}`MeasureTheory.Measure.sSeries_map_const_mul`: $`S_{\delta_c} = c^{-1}` and
  $`S_{\mu \circ (c \cdot)^{-1}} = c^{-1} S_{\mu}`.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lecture 18.
* D. V. Voiculescu, K. J. Dykema, A. Nica, _Free Random Variables_, §3.6.
-/

public section

noncomputable section

open MeasureTheory PowerSeries PositiveLinearMap
open scoped Polynomial ComplexOrder

namespace MeasureTheory.Measure

variable (μ : Measure ℝ)

/-- The *formal S-series* $`S_{\mu}` of a measure {lean}`μ` on $`\mathbb{R}` with nonzero mean: the
formal S-series {name}`TauCeti.sSeries` of the variable $`x` for the moment functional
$`p \mapsto \int p \, d\mu` on real polynomials, that is
$`S_{\mu}(z) = (1 + z) \psi_{\mu}^{-1}(z) / z` for the reduced moment series
$`\psi_{\mu}(z) = \sum_{n \ge 1} \left(\int x^n \, d\mu\right) z^n` and its compositional inverse
$`\psi_{\mu}^{-1}`. A nonintegrable power $`x^n` contributes the Bochner integral $`0`, so this is
the S-series of the moments of {lean}`μ` only when {lean}`μ` has finite moments of all orders. -/
def sSeries (hμ : ∫ x, x ∂μ ≠ 0) : ℝ⟦X⟧ :=
  TauCeti.sSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X (by simpa using hμ.isUnit)

theorem sSeries_def (hμ : ∫ x, x ∂μ ≠ 0) :
    μ.sSeries hμ = TauCeti.sSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X
      (by simpa using hμ.isUnit) := (rfl)

/-- The constant coefficient of the S-series is the inverse of the mean. -/
@[simp]
theorem constantCoeff_sSeries (hμ : ∫ x, x ∂μ ≠ 0) :
    constantCoeff (μ.sSeries hμ) = (∫ x, x ∂μ)⁻¹ := by
  simp [sSeries_def, Ring.inverse_eq_inv']

/-- The S-series of a measure with nonzero mean is a unit of {lean}`ℝ⟦X⟧`. -/
@[simp]
theorem isUnit_sSeries (hμ : ∫ x, x ∂μ ≠ 0) : IsUnit (μ.sSeries hμ) :=
  TauCeti.isUnit_sSeries _ _ _

/-- *Moment expression of the S-series.* For a measure {lean}`μ` with nonzero mean,
$`S_{\mu} = (1 + X)` times the {name}`PowerSeries.boxedSSeries` of $`M_{\mu}`, where
$`M_{\mu} = \sum_n m_n(\mu) X^n` is the moment series of {lean}`μ` and $`X` times the
{name}`PowerSeries.boxedSSeries` of $`M_{\mu}` is the compositional inverse of
$`M_{\mu} - m_0(\mu)`. -/
theorem sSeries_eq_one_add_X_mul_boxedSSeries (hμ : ∫ x, x ∂μ ≠ 0) :
    μ.sSeries hμ =
      (1 + X) * (PowerSeries.mk fun n => ∫ x, x ^ n ∂μ).boxedSSeries
        (by simpa using hμ.isUnit) := by
  rw [sSeries_def, TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries]
  congr 1
  exact boxedSSeries_congr _ _ fun k _ => by rw [momentSeries_eq_mk]

/-- *Free cumulant characterization of the S-series.* For a measure {lean}`μ` with nonzero mean, a
series {lean}`S` is the S-series of {lean}`μ` exactly when {lean}`X * S` is a right compositional
inverse of the reduced free cumulant series $`\sum_{n \ge 1} \kappa_n(\mu) X^n`. -/
theorem eq_sSeries_iff (hμ : ∫ x, x ∂μ ≠ 0) {S : ℝ⟦X⟧} :
    S = μ.sSeries hμ ↔ (PowerSeries.mk (μ.freeCumulant ·) - 1).subst (X * S) = X := by
  -- Both sides only involve the moments of positive degree, so we may pass to the moment
  -- functional normalised at degree `0`.
  let φ : ℝ[X] → ℝ := fun p => if p.natDegree = 0 then 1 else ∫ x, p.eval x ∂μ
  have hφ (n : ℕ) (hn : n ≠ 0) : φ (Polynomial.X ^ n) = ∫ x, x ^ n ∂μ := by simp [φ, hn]
  have h1 : IsUnit (φ Polynomial.X) := by simpa [φ] using hμ.isUnit
  have hS : μ.sSeries hμ = TauCeti.sSeries φ Polynomial.X h1 := by
    rw [sSeries_eq_one_add_X_mul_boxedSSeries,
      TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries]
    congr 1
    exact boxedSSeries_congr _ _ fun k hk => by simp [TauCeti.coeff_momentSeries, hφ k hk]
  -- Free cumulants also ignore the moment of degree `0`.
  have hC : TauCeti.freeCumulantSeries φ Polynomial.X = PowerSeries.mk (μ.freeCumulant ·) := by
    rw [TauCeti.freeCumulantSeries_congr _ _ (ψ := fun p : ℝ[X] => ∫ x, p.eval x ∂μ)
      (b := Polynomial.X) fun k hk => by simp [TauCeti.coeff_momentSeries, hφ k hk]]
    ext n
    rw [coeff_mk, coeff_freeCumulantSeries_eq_freeCumulant]
  rw [hS, TauCeti.eq_sSeries_iff _ (by simp [φ]), hC]

/-- *The S-series determines moment-determinate laws.* A measure on $`\mathbb{R}` with nonzero mean,
the same total mass as a moment-determinate measure {lean}`ν`, for instance a compactly supported
probability measure, and the same S-series as {lean}`ν`, is {lean}`ν`. The S-series only sees the
moments of positive degree, and the total mass supplies the moment of degree $`0`. The moments are
then those of {lean}`ν`, and in particular finite: a nonintegrable even power would have Bochner
integral $`0`, whereas the even moments of {lean}`ν` are positive. -/
theorem ext_of_sSeries_eq {μ ν : Measure ℝ} (hν : ν.IsMomentDeterminate)
    (hmass : μ Set.univ = ν Set.univ) (hμ₀ : ∫ x, x ∂μ ≠ 0) (hν₀ : ∫ x, x ∂ν ≠ 0)
    (h : μ.sSeries hμ₀ = ν.sSeries hν₀) : μ = ν := by
  rw [sSeries_eq_one_add_X_mul_boxedSSeries, sSeries_eq_one_add_X_mul_boxedSSeries] at h
  -- Cancel the unit `1 + X`, then compare the moment series coefficientwise.
  have hM := eq_of_constantCoeff_eq_of_boxedSSeries_eq _ _ (by simp [measureReal_def, hmass])
    ((PowerSeries.isUnit_iff_constantCoeff.2 (by simp)).mul_left_cancel h)
  have hmom (n : ℕ) : ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν := by simpa using congrArg (coeff n) hM
  exact hν.eq_of_forall_integral_pow_eq (TauCeti.integrable_pow_of_forall_integral_pow_eq
    hν.integrable_pow (fun h0 => hν₀ (integral_eq_zero_of_ae h0)) hmom) hmom

/-- *The S-series of a point mass.* For $`c \ne 0`, $`S_{\delta_c} = c^{-1}`. -/
@[simp]
theorem sSeries_dirac {c : ℝ} (hc : ∫ x, x ∂(dirac c) ≠ 0) : (dirac c).sSeries hc = C c⁻¹ := by
  have hc' : IsUnit c := by simpa using hc
  rw [sSeries_def, TauCeti.sSeries_congr _ _ (by simpa using hc') (momentSeries_dirac c),
    TauCeti.sSeries_algebraMap (by simp) c hc', Ring.inverse_eq_inv']

/-- *The S-series of a dilation.* Dilating a measure of nonzero mean by a scalar $`c \ne 0`
divides its S-series by {lean}`c`: $`S_{\mu \circ (c \cdot)^{-1}} = c^{-1} S_{\mu}`. -/
theorem sSeries_map_const_mul (hμ : ∫ x, x ∂μ ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    (μ.map (c * ·)).sSeries (by
      simpa using (integral_pow_map_const_mul μ c 1).trans_ne (by simpa using mul_ne_zero hc hμ)) =
      C c⁻¹ * μ.sSeries hμ := by
  have hM : (PowerSeries.mk fun n => ∫ x, x ^ n ∂(μ.map (c * ·))) =
      rescale c (PowerSeries.mk fun n => ∫ x, x ^ n ∂μ) := by
    simp_rw [integral_pow_map_const_mul, rescale_mk]
  rw [sSeries_eq_one_add_X_mul_boxedSSeries, sSeries_eq_one_add_X_mul_boxedSSeries,
    boxedSSeries_congr _ (by simpa [coeff_rescale] using hc.isUnit.mul hμ.isUnit)
      fun k _ => congrArg (coeff k) hM,
    boxedSSeries_rescale hc.isUnit, Ring.inverse_eq_inv', smul_eq_C_mul, mul_left_comm]

end MeasureTheory.Measure

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ)
  {a : A}

/-- *The S-series of a law is the S-series of its realizations.* For an element {lean}`a` of a
C⋆-algebra with a positive functional {lean}`φ`, whose law $`\mu_a` has nonzero mean (so that
{lean}`a` is selfadjoint), the S-series of $`\mu_a`, with coefficients taken in $`\mathbb{C}`, is
the S-series of {lean}`a` for {lean}`φ`. -/
theorem map_ofReal_sSeries_law (h : ∫ x, x ∂(law φ a) ≠ 0) :
    ((law φ a).sSeries h).map Complex.ofRealHom = TauCeti.sSeries φ.toLinearMap a
      (by simpa using isUnit_apply_of_integral_id_law_ne_zero φ h) := by
  rw [Measure.sSeries_eq_one_add_X_mul_boxedSSeries,
    TauCeti.sSeries_eq_one_add_X_mul_boxedSSeries_momentSeries, map_mul, map_boxedSSeries]
  congr 1
  · simp
  · exact boxedSSeries_congr _ _ fun k _ => by
      simp [TauCeti.coeff_momentSeries,
        ofReal_integral_pow_law φ (isSelfAdjoint_of_integral_id_law_ne_zero φ h)]

end PositiveLinearMap

namespace TauCeti.IsFreelyIndependentElements

/-- *The S-series of a product of free elements.* If {lean}`c i` and {lean}`c j`, for $`i \ne j`,
are members of a freely independent family for a state {lean}`φ` on a C⋆-algebra, and their laws
have nonzero means (so that they are selfadjoint), then the S-series of {lean}`c i * c j` is the
product $`S_{\mu_{c(i)}} S_{\mu_{c(j)}}` of the S-series of their laws. -/
theorem sSeries_mul_eq_map_sSeries_law_mul {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hmi : ∫ x, x ∂(law φ (c i)) ≠ 0) (hmj : ∫ x, x ∂(law φ (c j)) ≠ 0) :
    sSeries φ.toLinearMap (c i * c j) (h.isUnit_apply_mul_of_ne (by simpa using hφ) hij
      (by simpa using isUnit_apply_of_integral_id_law_ne_zero φ hmi)
      (by simpa using isUnit_apply_of_integral_id_law_ne_zero φ hmj)) =
      ((law φ (c i)).sSeries hmi * (law φ (c j)).sSeries hmj).map Complex.ofRealHom := by
  rw [map_mul, map_ofReal_sSeries_law φ hmi, map_ofReal_sSeries_law φ hmj]
  exact h.sSeries_mul (by simpa using hφ) hij _ _

/-- *The S-series of a free multiplicative convolution.* If {lean}`c i` and {lean}`c j`, for
$`i \ne j`, are members of a freely independent family for a state {lean}`φ` on a C⋆-algebra,
{lean}`c i` is selfadjoint, and the laws of {lean}`c i ^ 2` and {lean}`c j` have nonzero means, then
$`S_{\mu_{c(i) c(j) c(i)}} = S_{\mu_{c(i)^2}} S_{\mu_{c(j)}}`. When $`c i = a^{1 / 2}` for some
$`a \ge 0`, the law of {lean}`c i * c j * c i` is the free multiplicative convolution
$`\mu_a \boxtimes \mu_{c j}`, so this is the multiplicativity
$`S_{\mu \boxtimes \nu} = S_{\mu} S_{\nu}` of S-series. -/
theorem sSeries_law_mul_mul {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hi : IsSelfAdjoint (c i)) (hmi : ∫ x, x ∂(law φ (c i ^ 2)) ≠ 0)
    (hmj : ∫ x, x ∂(law φ (c j)) ≠ 0) :
    (law φ (c i * c j * c i)).sSeries (by
        rw [h.integral_id_law_mul_mul hφ hij hi (isSelfAdjoint_of_integral_id_law_ne_zero φ hmj)]
        exact mul_ne_zero hmi hmj) =
      (law φ (c i ^ 2)).sSeries hmi * (law φ (c j)).sSeries hmj := by
  have hφ' : φ.toLinearMap 1 = 1 := by simpa using hφ
  apply PowerSeries.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_mul, map_ofReal_sSeries_law φ, map_ofReal_sSeries_law φ, map_ofReal_sSeries_law φ,
    ← (isFreelyIndependentElements_iff.mp h).sSeries_mul hφ' hij
      (pow_mem (Algebra.self_mem_adjoin_singleton ℂ _) 2) (Algebra.self_mem_adjoin_singleton ℂ _)]
  exact TauCeti.sSeries_congr _ _ _ (by
    ext n
    simp only [TauCeti.coeff_momentSeries, h.apply_pow_mul_mul_eq hφ' i j n])

end TauCeti.IsFreelyIndependentElements
