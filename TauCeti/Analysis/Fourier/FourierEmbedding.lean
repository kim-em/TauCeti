/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The polynomials in $`z` of degree $`< n` as a copy of $`\mathbb{C}^n`

The Fourier monomials $`z^0, \ldots, z^{n-1}` are orthonormal in
$`L^2(\operatorname{AddCircle}(T))`, so sending the $`j`-th basis vector of $`\mathbb{C}^n` to
$`z^j` is an isometric embedding $`V_n : \mathbb{C}^n \to L^2(\operatorname{AddCircle}(T))` onto
$`\operatorname{span}\{z^0, \ldots, z^{n-1}\}` ({forward}`TauCeti.fourierEmbedding`), the synthesis
isometry {name}`Orthonormal.synthesisMapIsometry` of $`z^0, \ldots, z^{n-1}`. Its adjoint takes the
first $`n` Fourier coefficients ({name}`Orthonormal.adjoint_synthesisMapIsometry_apply`), so it
sends $`z^k` to $`e_k` for $`0 \le k < n` and to $`0` otherwise
({forward}`TauCeti.adjoint_fourierEmbedding_fourierLp`).

The multiplication representation of $`C(\operatorname{AddCircle}(T), \mathbb{C})` on $`L^2` sends
the Fourier monomial $`z^m` to the shift $`z^k \mapsto z^{m+k}`
({forward}`TauCeti.continuousMapMultiplication_fourier_fourierLp`).
-/

public section

open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

/-- The Fourier monomials $`z^0, \ldots, z^{n-1}` are orthonormal in
$`L^2(\operatorname{AddCircle}(T))`. -/
theorem orthonormal_fourierLp_fin (n : ℕ) :
    Orthonormal ℂ fun j : Fin n ↦ AddCircle.fourierLp (T := T) 2 (j : ℤ) :=
  AddCircle.orthonormal_fourier.comp _ fun i j h ↦ Fin.ext (by exact_mod_cast h)

/-- The isometric embedding of $`\mathbb{C}^n` onto the polynomials in $`z` of degree $`< n`,
$`\operatorname{span}\{z^0, \ldots, z^{n-1}\}`, in $`L^2(\operatorname{AddCircle}(T))`: the
synthesis isometry of the orthonormal family $`z^0, \ldots, z^{n-1}`, sending the basis vector
$`e_j` to the Fourier monomial $`z^j`. -/
noncomputable abbrev fourierEmbedding (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  (orthonormal_fourierLp_fin n).synthesisMapIsometry.toContinuousLinearMap

/-- The adjoint of {lean}`fourierEmbedding (T := T) n` sends the Fourier monomial $`z^k` to the
basis vector $`e_k` when $`0 \le k < n`, and to $`0` otherwise. -/
theorem adjoint_fourierEmbedding_fourierLp (n : ℕ) (k : ℤ) :
    (fourierEmbedding (T := T) n).adjoint (AddCircle.fourierLp (T := T) 2 k) =
      if h : 0 ≤ k ∧ k < n then EuclideanSpace.single ⟨k.toNat, by omega⟩ 1 else 0 := by
  ext j
  rw [Orthonormal.adjoint_synthesisMapIsometry_apply,
      orthonormal_iff_ite.mp AddCircle.orthonormal_fourier]
  split_ifs with hjk h h
  · simp [← hjk]
  · omega
  · have hj : j ≠ ⟨k.toNat, by omega⟩ := by
      rintro rfl
      exact hjk (by simp [h.1])
    simp [hj]
  · simp

/-- Multiplication by the Fourier monomial $`z^m` sends $`z^k` to $`z^{m+k}`. -/
@[simp]
theorem continuousMapMultiplication_fourier_fourierLp (m k : ℤ) :
    continuousMapMultiplication haarAddCircle (AddCircle.fourier m) (AddCircle.fourierLp (T := T) 2
        k) =
      AddCircle.fourierLp (T := T) 2 (m + k) := by
  rw [continuousMapMultiplication_apply, Lp.multiplicationOperator_apply]
  exact fourierLp_smul_fourierLp m k

end TauCeti
