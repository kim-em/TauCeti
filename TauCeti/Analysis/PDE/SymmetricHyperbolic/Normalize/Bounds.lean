/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Normalize.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Matrix.Rpow.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded coefficients of the normalized system

Let the time coefficient of $`S` satisfy $`\lambda \cdot 1 \le A^0` for some $`0 < \lambda`, as it
does when $`S` is symmetric hyperbolic, and let its coefficients be smooth with bounded derivatives
of every order (the class $`C_b^{\infty}`), each matrix coefficient being differentiated and bounded
entrywise as a map into {forward_lean}`Fin N → Fin N → ℝ`. Then the coefficients
$`A^{j\prime} = P A^j P` and $`B' = P (A^0 \partial_t P + \sum_j A^j \partial_j P + B P)` of the
normalized system {name}`TauCeti.SymmetricHyperbolic.LinearSystem.normalize` of $`S`, where
$`P = (A^0)^{-1/2}`, are again smooth with bounded derivatives of every order. The time coefficient
of $`\operatorname{normalize}(S)` is the constant $`1`.

The inverse square root $`P` has bounded derivatives by
{name}`ContDiff.exists_bound_iteratedFDeriv_sqrt_comp`, with the lower bound
$`\lambda \cdot 1 \le A^0` assumed and the upper bound given by the bound on the values of $`A^0`.
The derivatives $`\partial_t P` and $`\partial_j P` are the derivative of $`P` applied to fixed
vectors ({name}`TauCeti.SymmetricHyperbolic.matDt_eq_fderiv_apply` and
{name}`TauCeti.SymmetricHyperbolic.matDx_eq_fderiv_apply`), and products and sums of matrix fields
preserve bounded derivatives ({name}`TauCeti.matrix_mul_mem_smoothBoundedDerivatives`), so each step
stays in the subspace {name}`TauCeti.smoothBoundedDerivatives`.

## Main results

* {forward (full := TauCeti.SymmetricHyperbolic.LinearSystem.contDiff_and_exists_bound_iteratedFDeriv_normalize_A)}`LinearSystem.contDiff_and_exists_bound_iteratedFDeriv_normalize_A`:
  the spatial coefficients of $`\operatorname{normalize}(S)` are $`C_b^{\infty}`.
* {forward (full := TauCeti.SymmetricHyperbolic.LinearSystem.contDiff_and_exists_bound_iteratedFDeriv_normalize_B)}`LinearSystem.contDiff_and_exists_bound_iteratedFDeriv_normalize_B`:
  the zeroth-order coefficient of $`\operatorname{normalize}(S)` is $`C_b^{\infty}`.
-/

public section

open Function Matrix
open scoped ContDiff MatrixOrder

namespace TauCeti.SymmetricHyperbolic

namespace LinearSystem

variable {n N : ℕ} {lowerBound : ℝ}

/-- If $`\lambda \cdot 1 \le A^0` for some $`0 < \lambda` and $`A^0` is $`C_b^{\infty}`, then so is
$`P = (A^0)^{-1/2}`.
-/
private theorem invSqrtA0_mem_smoothBoundedDerivatives (S : LinearSystem n N)
    (hc : 0 < lowerBound)
    (hlower : ∀ t x, lowerBound • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ S.A0 t x)
    (hA0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA0b : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) p‖ ≤
        C) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.invSqrtA0 p.1 p.2)) ∈
      smoothBoundedDerivatives ℝ (ℝ × EuclideanSpace ℝ (Fin n)) (Fin N → Fin N → ℝ) := by
  have hpos (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (S.A0 t x).PosDef :=
    (Matrix.PosDef.one.smul hc).of_le (hlower t x)
  refine (mem_smoothBoundedDerivatives _ _ _).2
    ⟨contDiff_pi.2 fun a ↦ contDiff_pi.2 fun b ↦ ?_, fun m ↦ ?_⟩
  · simpa [LinearSystem.invSqrtA0_def] using
      S.contDiff_invSqrtA0_apply hpos hA0 a b
  · obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_exists (N := m)
      fun i _ ↦ hA0b i
    obtain ⟨C', hC'⟩ := ContDiff.exists_bound_iteratedFDeriv_sqrt_comp
      (contDiff_infty.1 hA0 m) hc (fun p ↦ hlower p.1 p.2) hC
    refine ⟨C', fun p ↦ ?_⟩
    simpa only [LinearSystem.invSqrtA0_def] using (hC' m le_rfl p).2

/-- *The spatial coefficients of the normalized system are $`C_b^{\infty}`.* If
$`\lambda \cdot 1 \le A^0` for some $`0 < \lambda` (as under symmetric hyperbolicity) and the
coefficients $`A^0` and $`A^j` are smooth with bounded derivatives of every order, entrywise, then
so is the coefficient $`P A^j P` of {lean}`S.normalize`, where $`P = (A^0)^{-1/2}`. -/
theorem contDiff_and_exists_bound_iteratedFDeriv_normalize_A
    (S : LinearSystem n N) (hc : 0 < lowerBound)
    (hlower : ∀ t x, lowerBound • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ S.A0 t x)
    (hA0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA0b : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) p‖ ≤
        C)
    (j : Fin n)
    (hA : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hAb : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2)) p‖ ≤
        C) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.A j p.1 p.2)) ∧
      ∀ m : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ m
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.A j p.1 p.2)) p‖ ≤ C := by
  have hP := S.invSqrtA0_mem_smoothBoundedDerivatives hc hlower hA0 hA0b
  have hA' : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2)) ∈
      smoothBoundedDerivatives ℝ (ℝ × EuclideanSpace ℝ (Fin n)) (Fin N → Fin N → ℝ) :=
    (mem_smoothBoundedDerivatives _ _ _).2 ⟨hA, hAb⟩
  simp only [LinearSystem.normalize_A]
  exact (mem_smoothBoundedDerivatives _ _ _).1 <|
    matrix_mul_mem_smoothBoundedDerivatives (matrix_mul_mem_smoothBoundedDerivatives hP hA') hP

/-- *The zeroth-order coefficient of the normalized system is $`C_b^{\infty}`.* If
$`\lambda \cdot 1 \le A^0` for some $`0 < \lambda` (as under symmetric hyperbolicity) and the
coefficients $`A^0`, $`A^j` and {name}`B` are smooth with bounded derivatives of every order,
entrywise, then so is the coefficient $`P (A^0 \partial_t P + \sum_j A^j \partial_j P + B P)` of
{lean}`S.normalize`, where $`P = (A^0)^{-1/2}`. -/
theorem contDiff_and_exists_bound_iteratedFDeriv_normalize_B
    (S : LinearSystem n N) (hc : 0 < lowerBound)
    (hlower : ∀ t x, lowerBound • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ S.A0 t x)
    (hA0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA0b : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) p‖ ≤
        C)
    (hA : ∀ j, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hAb : ∀ j (m : ℕ), ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2)) p‖ ≤
        C)
    (hB : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.B p.1 p.2))
    (hBb : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.B p.1 p.2)) p‖ ≤
        C) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.B p.1 p.2)) ∧
      ∀ m : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ m
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.B p.1 p.2)) p‖ ≤ C := by
  set V := smoothBoundedDerivatives ℝ (ℝ × EuclideanSpace ℝ (Fin n)) (Fin N → Fin N → ℝ)
  have hP := S.invSqrtA0_mem_smoothBoundedDerivatives hc hlower hA0 hA0b
  have hPd : Differentiable ℝ
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.invSqrtA0 p.1 p.2) :=
    ((mem_smoothBoundedDerivatives _ _ _).1 hP).1.differentiable (by simp)
  have hDt : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (matDt S.invSqrtA0 p.1 p.2)) ∈ V := by
    simpa only [matDt_eq_fderiv_apply (hPd _), Equiv.symm_apply_apply] using
      fderiv_apply_mem_smoothBoundedDerivatives hP (1, 0)
  have hDx (j : Fin n) :
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (matDx S.invSqrtA0 j p.1 p.2)) ∈ V := by
    simpa only [matDx_eq_fderiv_apply (hPd _), Equiv.symm_apply_apply] using
      fderiv_apply_mem_smoothBoundedDerivatives hP (0, EuclideanSpace.single j 1)
  have hA0' : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) ∈ V :=
    (mem_smoothBoundedDerivatives _ _ _).2 ⟨hA0, hA0b⟩
  have hA' (j : Fin n) : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2)) ∈ V :=
    (mem_smoothBoundedDerivatives _ _ _).2 ⟨hA j, hAb j⟩
  have hB' : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.B p.1 p.2)) ∈ V :=
    (mem_smoothBoundedDerivatives _ _ _).2 ⟨hB, hBb⟩
  have hsum : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      of.symm (∑ j, S.A j p.1 p.2 * matDx S.invSqrtA0 j p.1 p.2)) ∈ V := by
    convert V.sum_mem (t := Finset.univ) fun j _ ↦
      matrix_mul_mem_smoothBoundedDerivatives (hA' j) (hDx j) using 1
    ext p a b
    simp [Finset.sum_apply]
  simp only [LinearSystem.normalize_B]
  refine (mem_smoothBoundedDerivatives _ _ _).1 <| matrix_mul_mem_smoothBoundedDerivatives hP ?_
  -- `of.symm` is the identity, so the entries of a sum of matrix fields are the sum of the entries.
  exact V.add_mem (V.add_mem (matrix_mul_mem_smoothBoundedDerivatives hA0' hDt) hsum)
    (matrix_mul_mem_smoothBoundedDerivatives hB' hP)

end LinearSystem

end TauCeti.SymmetricHyperbolic
