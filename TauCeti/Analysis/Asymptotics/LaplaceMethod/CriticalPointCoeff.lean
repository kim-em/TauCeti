/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.HessianMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficients of Laplace's method and stationary phase at a critical point

For a complex matrix $`B`, {forward_lean}`TauCeti.quadDiffOp B` is the constant-coefficient
second-order operator $`F \mapsto \sum_{i,j} B_{ij} \partial_i \partial_j F` on complex-valued
functions on $`\mathbb{R}^m = \operatorname{Fin}(m) \to \mathbb{R}`. With $`H` the Hessian matrix
{forward_lean}`TauCeti.hessianMatrix φ x₀` of $`\varphi` at $`x_0`,
{forward_lean (ns := TauCeti)}`Q = quadDiffOp (H⁻¹)` and
$`g(x) = \varphi(x) - \varphi(x_0) - \tfrac{1}{2} (x - x_0)^T H (x - x_0)`, the coefficients
{forward_lean}`TauCeti.criticalPointCoeff ζ φ A x₀ j` are

$`(-\zeta)^{-j} \sum_{\mu=0}^{2j} (-1)^{\mu} (2^{j+\mu} \mu! (j+\mu)!)^{-1} \cdot Q^{j+\mu}(g^{\mu} A)(x_0)`,

the operators $`L_j` of Hörmander, Theorem 7.7.5, for the phase $`-i\zeta\varphi`: $`\zeta = -1`
gives the coefficients of Laplace's method and $`\zeta = i` those of stationary phase.

## Main declarations

* {forward}`TauCeti.quadDiffOp`, {forward}`TauCeti.criticalPointCoeff`: the definitions, with their
  defining formulas {forward}`TauCeti.quadDiffOp_apply` and
  {forward}`TauCeti.criticalPointCoeff_def`.
* {forward}`TauCeti.criticalPointCoeff_zero`: the coefficient of order zero is $`A(x_0)`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, 2nd ed., Springer,
  1990, Theorem 7.7.5, p. 220.
-/

public section

open Finset Matrix

open scoped Nat

namespace TauCeti

variable {m : ℕ}

/-- The constant-coefficient second-order operator
$`F \mapsto \sum_{i,j} B_{ij} \partial_i \partial_j F`, with the second derivatives taken in the
standard basis of {lean}`Fin m → ℝ`. -/
noncomputable def quadDiffOp (B : Matrix (Fin m) (Fin m) ℂ) (F : (Fin m → ℝ) → ℂ)
    (x : Fin m → ℝ) : ℂ :=
  ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)

/-- The coefficients of Laplace's method ($`\zeta = -1`) and of stationary phase ($`\zeta = i`) at a
nondegenerate critical point {lean}`x₀` of {lean}`phi` (Hörmander's operator $`L_j` of Theorem
7.7.5, with $`f = -i\zeta \operatorname{phi}`): with $`H` the Hessian matrix,
$`Q = \sum_{i,j} (H^{-1})_{ij} \partial_i \partial_j` and
$`g(x) = \operatorname{phi}(x) - \operatorname{phi}(x_0) - (x - x_0)^T H (x - x_0) / 2`,
$`c_j = (-\zeta)^{-j} \sum_{\mu \le 2j} (-1)^{\mu} Q^{j+\mu}(g^{\mu} A)(x_0) / (2^{j+\mu} \mu! (j+\mu)!)`.
-/
noncomputable def criticalPointCoeff (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) (j : ℕ) : ℂ :=
  (-ζ)⁻¹ ^ j * ∑ μ ∈ range (2 * j + 1),
    (-1) ^ μ / ((2 : ℂ) ^ (j + μ) * (μ ! : ℂ) * ((j + μ)! : ℂ)) *
      (quadDiffOp ((hessianMatrix phi x₀)⁻¹.map ((↑) : ℝ → ℂ)))^[j + μ]
        (fun x => (((phi x - phi x₀ - (x - x₀) ⬝ᵥ (hessianMatrix phi x₀ *ᵥ (x - x₀)) / 2 : ℝ))
          : ℂ) ^ μ * A x) x₀

/-- The defining formula of {name}`quadDiffOp`: $`\sum_{i,j} B_{ij} \partial_i \partial_j F(x)`. -/
theorem quadDiffOp_apply (B : Matrix (Fin m) (Fin m) ℂ) (F : (Fin m → ℝ) → ℂ) (x : Fin m → ℝ) :
    quadDiffOp B F x =
      ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) :=
  (rfl)

/-- The defining formula of {name}`criticalPointCoeff`. -/
theorem criticalPointCoeff_def (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) (j : ℕ) :
    criticalPointCoeff ζ phi A x₀ j = (-ζ)⁻¹ ^ j * ∑ μ ∈ range (2 * j + 1),
      (-1) ^ μ / ((2 : ℂ) ^ (j + μ) * (μ ! : ℂ) * ((j + μ)! : ℂ)) *
        (quadDiffOp ((hessianMatrix phi x₀)⁻¹.map ((↑) : ℝ → ℂ)))^[j + μ]
          (fun x => (((phi x - phi x₀ - (x - x₀) ⬝ᵥ (hessianMatrix phi x₀ *ᵥ (x - x₀)) / 2 : ℝ))
            : ℂ) ^ μ * A x) x₀ :=
  (rfl)

/-- The coefficient of order zero is the value of the amplitude at the critical point. -/
@[simp]
theorem criticalPointCoeff_zero (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) : criticalPointCoeff ζ phi A x₀ 0 = A x₀ := by
  simp [criticalPointCoeff]

end TauCeti
