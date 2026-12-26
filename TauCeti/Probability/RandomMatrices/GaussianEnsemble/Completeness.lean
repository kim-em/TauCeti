/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Covariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The contracted completeness relation for the coordinate matrices of the Gaussian ensembles

The Gaussian ensemble {forward_lean}`TauCeti.Probability.gaussianEnsemble β n g` is real-linear in
the array $`g`, so it is the combination $`\sum_p g(p) \cdot E(p)` of its coordinate matrices
$`E(p)`, where $`E(p)` is
{forward_lean (ns := TauCeti.Probability)}`gaussianEnsemble β n (Pi.single p 1)`
({name}`TauCeti.Probability.gaussianEnsemble_eq_sum_smul_single` in
{module}`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic`). Matrix Brownian motion driven
by real coordinates $`B(p)` is therefore $`H_0 + \sum_p B(p, t) \cdot E(p)`, and the Itô correction
of a smooth function $`F` of the matrix is $`\tfrac{1}{2} \sum_p D^2F(H)[E(p), E(p)]`. The entry
covariances $`\sum_p E(p)(a, b) \cdot E(p)(c, d)` and the scalar pairings derived from them are in
{module}`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Covariance`. This file contracts the
entry covariances into the matrix sum

* $`\sum_p E(p) M E(p) = (n^{-1} \operatorname{tr} M) \cdot 1` for $`\beta \ne 1`, and
  $`\sum_p E(p) M E(p) = n^{-1} \cdot (M^T + \operatorname{tr} M \cdot 1)` for $`\beta = 1`.

This is the sum that evaluates the Itô drift of an eigenvalue in its projector form. When $`H` has
distinct eigenvalues $`\lambda_j` with spectral projectors $`P_j`, write
$`R_i = \sum_{j \ne i} (\lambda_i - \lambda_j)^{-1} P_j` for the reduced resolvent at $`\lambda_i`;
the second derivative is $`D^2\lambda_i(H)[A, A] = 2 \operatorname{tr}(P_i A R_i A)`. The drift of
$`\lambda_i` is therefore $`\operatorname{tr}(P_i \sum_p E(p) R_i E(p))`. For $`\beta \ne 1` it
equals $`n^{-1} \operatorname{tr} R_i = n^{-1} \sum_{j \ne i} (\lambda_i - \lambda_j)^{-1}`. For
$`\beta = 1` the extra term is $`n^{-1} \operatorname{tr}(P_i R_i^T)`, which vanishes for real
symmetric $`H`, so the drift has the same value. This is the drift of Dyson's equation
(Anderson–Guionnet–Zeitouni, Theorem 4.3.2), computed without choosing eigenvectors. For $`M = 1`
and $`\beta \in \{1, 2\}` the trace $`\sum_p \operatorname{tr}(E(p)^2) = n - 1 + 2 / \beta` is the
Itô drift of $`tr H^2`.

## Main results

* {forward}`TauCeti.Probability.sum_gaussianEnsemble_single_mul_mul_gaussianEnsemble_single_of_ne_one`
  and
  {forward}`TauCeti.Probability.sum_gaussianEnsemble_one_single_mul_mul_gaussianEnsemble_one_single`:
  the sum $`\sum_p E(p) M E(p)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press (2010), §4.3.1 (proof of Theorem 4.3.2).
* T. Tao, _Topics in Random Matrix Theory_, Graduate Studies in Mathematics 132, AMS (2012),
  §3.1.
-/

public section

open Matrix

namespace TauCeti

namespace Probability

variable {β n : ℕ}

/-- *The sum $`\sum_p E(p) M E(p)` for $`\beta \ne 1`* is the scalar matrix
$`(n^{-1} tr M) \cdot 1`.
-/
theorem sum_gaussianEnsemble_single_mul_mul_gaussianEnsemble_single_of_ne_one (hβ : β ≠ 1)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ p, gaussianEnsemble β n (Pi.single p 1) * M * gaussianEnsemble β n (Pi.single p 1) =
      ((n : ℂ)⁻¹ * trace M) • 1 := by
  ext a d
  rw [sum_mul_mul_apply]
  simp_rw [sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one hβ]
  simp [Matrix.one_apply, ite_and, trace, Finset.mul_sum, mul_comm]

/-- *The sum $`\sum_p E(p) M E(p)` for $`\beta = 1`* is $`n^{-1} \cdot (M^T + tr M \cdot 1)`. -/
theorem sum_gaussianEnsemble_one_single_mul_mul_gaussianEnsemble_one_single
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ p, gaussianEnsemble 1 n (Pi.single p 1) * M * gaussianEnsemble 1 n (Pi.single p 1) =
      (n : ℂ)⁻¹ • (Mᵀ + trace M • 1) := by
  ext a d
  rw [sum_mul_mul_apply]
  simp_rw [sum_gaussianEnsemble_one_single_apply_mul_apply]
  simp [Matrix.one_apply, ite_and, trace, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, mul_comm, add_comm]

end Probability

end TauCeti
