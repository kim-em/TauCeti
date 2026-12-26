/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MoorePenrose
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.RandomMatrices.Ginibre.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Moments of the pseudoinverse of a real Ginibre matrix

Let $`\Gamma` be a real Ginibre $`k \times l` matrix, with independent standard Gaussian entries.
When $`k \le l`, the Gram matrix $`\Gamma \Gamma^T` is the Gram sum of the $`l` columns of
$`\Gamma`, so it has the Wishart law with $`l` degrees of freedom and identity scale; in particular
it is almost surely positive definite and $`\Gamma` has full row rank
({name}`TauCeti.Probability.ae_posDef_mul_transpose_self_ginibreReal`). Its Moore–Penrose inverse is
then $`\Gamma^\dagger = \Gamma^T (\Gamma \Gamma^T)^{-1}`, whose squared Frobenius norm is
$`tr (\Gamma \Gamma^T)^{-1}`. The inverse of $`\Gamma \Gamma^T` has the inverse-Wishart law, of mean
$`(l - k - 1)^{-1} I` when $`k + 2 \le l`, so

$`\mathbb{E} \|\Gamma^\dagger\|_F^2 = k / (l - k - 1)`.

Since the spectral norm is at most the Frobenius norm, Jensen's inequality then gives
$`\mathbb{E} \|\Gamma^\dagger\| \le \sqrt{k / (l - k - 1)}`. These are the moments through which a
Gaussian test matrix enters the expected error of the randomized range finder.

The second moment is also stated as a lower Lebesgue integral in $`\mathbb{R}\ge0\infty`.

## Main results

* {forward}`TauCeti.Probability.moorePenroseInverse_ae_eq_transpose_mul_inv_ginibreReal`: for
  $`k \le l`, almost surely $`\Gamma^\dagger = \Gamma^T (\Gamma \Gamma^T)^{-1}`.
* {forward}`TauCeti.Probability.integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal` and
  {forward}`TauCeti.Probability.lintegral_frobenius_norm_moorePenroseInverse_sq_ginibreReal`: for
  $`k + 2 \le l`, $`\mathbb{E} \|\Gamma^\dagger\|_F^2 = k / (l - k - 1)`.
* {forward}`TauCeti.Probability.integral_l2_opNorm_moorePenroseInverse_ginibreReal_le`: for
  $`k + 2 \le l`, $`\mathbb{E} \|\Gamma^\dagger\| \le \sqrt{k / (l - k - 1)}` in the spectral norm.

## References

* N. Halko, P.-G. Martinsson, J. A. Tropp, *Finding structure with randomness: probabilistic
  algorithms for constructing approximate matrix decompositions*, SIAM Review 53 (2011),
  Proposition 10.2.
* R. J. Muirhead, _Aspects of Multivariate Statistical Theory_, Wiley (1982), §3.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable {k l : ℕ}

/-- Almost surely, the Moore–Penrose inverse of a real Ginibre matrix with $`k \le l` is the right
inverse $`X^T (X X^T)^{-1}`. -/
theorem moorePenroseInverse_ae_eq_transpose_mul_inv_ginibreReal (hkl : k ≤ l) :
    (fun X : Matrix (Fin k) (Fin l) ℝ ↦ X.moorePenroseInverse) =ᵐ[ginibreReal k l]
      fun X ↦ Xᵀ * (X * Xᵀ)⁻¹ := by
  filter_upwards [ae_posDef_mul_transpose_self_ginibreReal hkl] with X hX
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hX ⊢
  exact Matrix.moorePenroseInverse_eq_conjTranspose_mul_inv hX.isUnit

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_moorePenroseInverse_sq_ae_eq_trace_inv (hkl : k ≤ l) :
    (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖ ^ 2) =ᵐ[ginibreReal k l]
      fun X ↦ (X * Xᵀ)⁻¹.trace := by
  filter_upwards [ae_posDef_mul_transpose_self_ginibreReal hkl] with X hX
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hX ⊢
  simpa using Matrix.frobenius_norm_moorePenroseInverse_sq hX.isUnit

/-- For $`k + 2 \le l`, the squared Frobenius norm of the Moore–Penrose inverse of a real Ginibre
$`k \times l` matrix is integrable. -/
theorem integrable_frobenius_norm_moorePenroseInverse_sq_ginibreReal (hkl : k + 2 ≤ l) :
    Integrable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖ ^ 2)
      (ginibreReal k l) :=
  (integrable_trace_inv_mul_transpose_self_ginibreReal hkl).congr
    (frobenius_norm_moorePenroseInverse_sq_ae_eq_trace_inv (by omega)).symm

/-- *The second moment of the pseudoinverse of a Gaussian matrix.* For a real Ginibre $`k \times l`
matrix $`\Gamma` with $`k + 2 \le l`, $`\mathbb{E} \|\Gamma^\dagger\|_F^2 = k / (l - k - 1)`. -/
theorem integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal (hkl : k + 2 ≤ l) :
    ∫ X, ‖X.moorePenroseInverse‖ ^ 2 ∂ginibreReal k l = k / (l - k - 1) := by
  rw [integral_congr_ae (frobenius_norm_moorePenroseInverse_sq_ae_eq_trace_inv (by omega)),
    integral_trace_inv_mul_transpose_self_ginibreReal hkl]

/-- *The second moment of the pseudoinverse of a Gaussian matrix*, as a lower Lebesgue integral: for
a real Ginibre $`k \times l` matrix $`\Gamma` with $`k + 2 \le l`,
$`\mathbb{E} \|\Gamma^\dagger\|_F^2 = k / (l - k - 1)` in $`\mathbb{R}\ge0\infty`. -/
theorem lintegral_frobenius_norm_moorePenroseInverse_sq_ginibreReal (hkl : k + 2 ≤ l) :
    ∫⁻ X, ENNReal.ofReal (‖X.moorePenroseInverse‖ ^ 2) ∂ginibreReal k l =
      ENNReal.ofReal (k / (l - k - 1)) := by
  rw [← integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal hkl,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_frobenius_norm_moorePenroseInverse_sq_ginibreReal hkl)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]

end Frobenius

section L2

open scoped Matrix.Norms.L2Operator

/-- Almost surely, the squared spectral norm of the Moore–Penrose inverse of a real Ginibre
matrix is at most its squared Frobenius norm $`tr (X X^T)^{-1}`. -/
private theorem l2_opNorm_moorePenroseInverse_sq_le_ginibreReal (hkl : k ≤ l) :
    ∀ᵐ X ∂ginibreReal k l, ‖X.moorePenroseInverse‖ ^ 2 ≤ (X * Xᵀ)⁻¹.trace := by
  filter_upwards [frobenius_norm_moorePenroseInverse_sq_ae_eq_trace_inv hkl] with X hX
  rw [← hX, Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  exact X.moorePenroseInverse.l2_opNorm_sq_le_sum_sum_norm_sq

private theorem memLp_two_l2_opNorm_moorePenroseInverse_ginibreReal (hkl : k + 2 ≤ l) :
    MemLp (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖) 2 (ginibreReal k l) := by
  have hf : AEStronglyMeasurable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖)
      (ginibreReal k l) :=
    (continuous_norm.measurable.comp Matrix.measurable_moorePenroseInverse).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hf).2
    ((integrable_trace_inv_mul_transpose_self_ginibreReal hkl).mono' (hf.pow 2) ?_)
  filter_upwards [l2_opNorm_moorePenroseInverse_sq_le_ginibreReal (k := k) (l := l) (by omega)]
    with X hX
  rwa [Real.norm_of_nonneg (by positivity)]

/-- For $`k + 2 \le l`, the spectral norm of the Moore–Penrose inverse of a real Ginibre
$`k \times l` matrix is integrable. -/
theorem integrable_l2_opNorm_moorePenroseInverse_ginibreReal (hkl : k + 2 ≤ l) :
    Integrable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖) (ginibreReal k l) :=
  (memLp_two_l2_opNorm_moorePenroseInverse_ginibreReal hkl).integrable one_le_two

/-- *The first moment of the pseudoinverse of a Gaussian matrix.* For a real Ginibre $`k \times l`
matrix $`\Gamma` with $`k + 2 \le l`, $`\mathbb{E} \|\Gamma^\dagger\| \le \sqrt{k / (l - k - 1)}` in
the spectral norm. -/
theorem integral_l2_opNorm_moorePenroseInverse_ginibreReal_le (hkl : k + 2 ≤ l) :
    ∫ X, ‖X.moorePenroseInverse‖ ∂ginibreReal k l ≤ √(k / (l - k - 1)) := by
  have hmem := memLp_two_l2_opNorm_moorePenroseInverse_ginibreReal hkl
  have hvar := variance_nonneg (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖)
    (ginibreReal k l)
  rw [variance_eq_sub hmem, sub_nonneg] at hvar
  have hsq : ∫ X, ‖X.moorePenroseInverse‖ ^ 2 ∂ginibreReal k l ≤ k / (l - k - 1) :=
    integral_trace_inv_mul_transpose_self_ginibreReal hkl ▸
      integral_mono_ae hmem.integrable_sq (integrable_trace_inv_mul_transpose_self_ginibreReal hkl)
        (l2_opNorm_moorePenroseInverse_sq_le_ginibreReal (by omega))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (hvar.trans (by simpa using hsq)))

end L2

end TauCeti.Probability
