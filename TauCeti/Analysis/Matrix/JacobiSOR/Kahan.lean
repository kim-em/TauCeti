/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Enumeration
import scripts.DocRoles

set_option doc.verso true

/-!
# Kahan's bound for the SOR iteration

Let $`A` be a square matrix of size $`n \ge 1` over a normed field whose diagonal entries are all
nonzero, and $`\omega` a relaxation parameter such that the characteristic polynomial of the
successive over-relaxation (SOR) matrix $`\operatorname{sorMatrix}(A, \omega)` splits, for example
over $`\mathbb{C}`. Then the spectral radius of $`\operatorname{sorMatrix}(A, \omega)` is at least
$`\|1 - \omega\|`. In particular, for a complex matrix and a real $`\omega`, it is at least
$`|\omega - 1|`, so a spectral radius less than one forces $`0 < \omega < 2`. The bound is due to
Kahan (1958).

The proof uses $`\det(\operatorname{sorMatrix}(A, \omega)) = (1 - \omega)^n`
({name}`Matrix.det_sorMatrix`). The determinant is the product of the $`n` eigenvalues counted with
multiplicity, so its norm is at most the $`n`-th power of the spectral radius
({name}`Matrix.eNorm_det_le_spectralRadius_pow`).

The hypotheses on the diagonal and on the size are needed. For $`A = [[0, 1], [1, 0]]` the SOR
matrix is $`0`, with spectral radius $`0 < 1 = |\omega - 1|` at $`\omega = 0`. For an empty index
type the spectral radius is $`0`, while $`|\omega - 1|` is positive for $`\omega \ne 1`.

## Main statements

* {forward}`Matrix.eNorm_one_sub_le_spectralRadius_sorMatrix`: over a normed field, if the
  characteristic polynomial of $`\operatorname{sorMatrix}(A, \omega)` splits, then
  $`\|1 - \omega\|_e \le \operatorname{spectralRadius}(K, \operatorname{sorMatrix}(A, \omega))`.
* {forward}`Matrix.ofReal_abs_sub_one_le_spectralRadius_sorMatrix`: for a complex matrix and a real
  $`\omega`,
  $`\operatorname{ENNReal.ofReal}(|\omega - 1|) \le \operatorname{spectralRadius}(\mathbb{C}, \operatorname{sorMatrix}(A, \omega))`.

## References

* W. Kahan, _Gauss-Seidel methods of solving large systems of linear equations_, doctoral
  thesis, University of Toronto, 1958: the source of the bound.
* R. S. Varga, _Matrix Iterative Analysis_, Theorem 3.5: the bound
  $`\rho(L_{\omega}) \ge |\omega - 1|` for the SOR matrix $`L_{\omega}`.
* Yousef Saad, _Iterative Methods for Sparse Linear Systems_, second edition, SIAM, 2003:
  the definition of the SOR iteration, which is one of the iterations (4.5), (4.8) and (4.12),
  pp. 106–107, with $`E = -L` and $`F = -U`.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- Kahan's bound over a normed field: if {lean}`A` has size at least one and nonzero diagonal
entries, and the characteristic polynomial of the SOR matrix {lean}`sorMatrix A ω` splits, then the
spectral radius of {lean}`sorMatrix A ω` is at least $`\|1 - \omega\|`. -/
theorem eNorm_one_sub_le_spectralRadius_sorMatrix {K : Type*} [NormedField K]
    {A : Matrix ι ι K} (hA : ∀ i, A i i ≠ 0) {ω : K} (hs : (sorMatrix A ω).charpoly.Splits) :
    ‖1 - ω‖ₑ ≤ spectralRadius K (sorMatrix A ω) := by
  have h := eNorm_det_le_spectralRadius_pow hs
  rwa [det_sorMatrix (fun i ↦ (hA i).isUnit), eNorm_pow,
    ENNReal.pow_le_pow_left_iff Fintype.card_ne_zero] at h

/-- Kahan's bound: if a complex matrix {lean}`A` has size at least one and nonzero diagonal entries,
then the spectral radius of the SOR matrix {lean}`sorMatrix A ω` is at least $`|\omega - 1|`, for
every real relaxation parameter {lean}`ω`. -/
theorem ofReal_abs_sub_one_le_spectralRadius_sorMatrix {A : Matrix ι ι ℂ}
    (hA : ∀ i, A i i ≠ 0) (ω : ℝ) :
    ENNReal.ofReal |ω - 1| ≤ spectralRadius ℂ (sorMatrix A ω) := by
  have h := eNorm_one_sub_le_spectralRadius_sorMatrix hA
    (IsAlgClosed.splits (sorMatrix A (ω : ℂ)).charpoly)
  rwa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm] at h

end Matrix
