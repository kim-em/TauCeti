/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Nahm.Clearing
public import TauCeti.NumberTheory.Real.GoldenRatio

set_option doc.verso true

/-!
# Checks for the clearing polynomials of the Nahm equations

The clearing polynomial of an integral matrix $`M = d A`,
$`P_i(Y) = (1 - Y_i^d) \prod_j Y_j^{\max(-M_{ij}, 0)} - \varepsilon_i \prod_j Y_j^{\max(M_{ij}, 0)}`,
clears the negative powers in the coherent Nahm equations
$`1 - y_i^d = \varepsilon_i \prod_j y_j^{M_{ij}}`, so that on tuples of units its zeros are exactly
the solutions. The checks compute it in small cases with $`\varepsilon = 1` and show what the
clearing preserves and what it does not.

* For $`M = 2` and $`d = 1` it is $`1 - Y - Y^2`, with derivative $`-1 - 2Y`. Its zero
  $`\varphi^{-1}` is the positive solution of the equation of $`A = 2`, and the derivative there is
  $`-\sqrt{5}`. At this zero $`y P'(y) = -B_m` for the cleared matrix
  $`B_m = (1 - y) M + d y = 2 - y`; this is the identity
  $`P'(y) = -c \left(d A + \frac{d x}{1 - x}\right) / y`, with $`c = 1 - x`, that turns the
  nondegeneracy of a solution into the invertibility of the Jacobian.
* For $`M = -1` and $`d = 1` it is $`(1 - Y) Y - 1`: the negative exponent is cleared by the factor
  $`Y`, so the value at $`0` is $`-1`.
* For $`M = ((-1, 1), (1, -1))` and $`d = 1` both polynomials vanish at the origin, which is not a
  tuple of units: zeros of the clearing polynomials solve the equations only on the torus.
* For $`d = 0` the polynomial of $`M = 2` is the monomial $`-Y^2`, which vanishes nowhere on the
  torus, so it encodes no root lift.
* For $`A = 1 / 2`, $`d = 2` and $`M = 1` it is $`1 - Y^2 - Y`. Its zero
  $`y = \varphi^{-1} = (\sqrt{5} - 1) / 2` gives the coordinate $`x = y^2 = (3 - \sqrt{5}) / 2`,
  with $`1 - x = y`; at the other square root $`-y` of $`x` the polynomial takes the value $`2y`, so
  $`-y` is not a zero.
* With no coordinates the cleared matrix is empty, with determinant $`1`, and the coordinates
  generate $`\mathbb{Q}` itself.

## References

* D. Zagier, _The dilogarithm function_, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §3A, equation (25).
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, _The Habiro ring of a number field_,
  arXiv:2412.04241, equation (36).
-/

public section

open MvPolynomial Matrix
open scoped goldenRatio

namespace TauCeti.Examples

/-- _test\_two_: for $`M = 2` and $`d = 1` the clearing polynomial is $`1 - Y - Y^2`. -/
theorem nahmClearingPolynomial_two :
    nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0 = 1 - X 0 - X 0 ^ 2 := by
  simp [nahmClearingPolynomial_def]

/-- _test_two_pderiv_: the derivative of $`1 - Y - Y^2` is $`-1 - 2Y`. -/
theorem pderiv_nahmClearingPolynomial_two :
    pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = -1 - 2 * X 0 := by
  rw [nahmClearingPolynomial_two]
  simp [Derivation.leibniz_pow]

/-- _test\_golden_: the inverse golden ratio $`\varphi^{-1}` is a zero of $`1 - Y - Y^2`. -/
theorem aeval_inv_goldenRatio_nahmClearingPolynomial_two :
    aeval (fun _ : Fin 1 ↦ φ⁻¹) (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = 0 := by
  rw [nahmClearingPolynomial_two]
  simp only [map_sub, map_one, map_pow, aeval_X]
  linear_combination -inv_goldenRatio_sq

/-- _test_golden_pderiv_: the derivative `-1 - 2Y` takes the value `-√5` at `φ⁻¹`. -/
example : aeval (fun _ : Fin 1 ↦ φ⁻¹)
    (pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0)) = -√5 := by
  rw [pderiv_nahmClearingPolynomial_two, inv_goldenRatio_eq_goldenRatio_sub_one]
  simp [Real.goldenRatio]
  ring

/-- _test_golden_cleared_: at the zero `y = φ⁻¹` the product `y P'(y)` is minus the cleared
matrix `Bₘ = (1 - y) 2 + y = 2 - y`. -/
example : φ⁻¹ * aeval (fun _ : Fin 1 ↦ φ⁻¹)
    (pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0)) = -(2 - φ⁻¹) := by
  rw [mul_aeval_pderiv_nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) (i := 0)
    aeval_inv_goldenRatio_nahmClearingPolynomial_two]
  simp
  ring

/-- _test_neg_one_: for $`M = -1` and $`d = 1` the clearing polynomial is $`(1 - Y) Y - 1`. -/
theorem nahmClearingPolynomial_neg_one :
    nahmClearingPolynomial !![(-1 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0 = (1 - X 0) * X 0 - 1 := by
  simp [nahmClearingPolynomial_def]

/-- _test_neg_one_zero_: the polynomial `(1 - Y) Y - 1` takes the value `-1` at `0`. -/
example : eval 0 (nahmClearingPolynomial !![(-1 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = -1 := by
  simp [nahmClearingPolynomial_neg_one]

/-- _test_origin_: for `M = ((-1, 1), (1, -1))` and `d = 1` both clearing polynomials vanish at
the origin. -/
example (i : Fin 2) :
    eval 0 (nahmClearingPolynomial !![(-1 : ℤ), 1; 1, -1] 1 (fun _ ↦ (1 : ℚ)) i) = 0 := by
  fin_cases i <;> simp [nahmClearingPolynomial_def, Fin.prod_univ_two]

/-- _test_d_zero_: for $`d = 0` the clearing polynomial of $`M = 2` is $`-Y^2`. -/
theorem nahmClearingPolynomial_two_zero :
    nahmClearingPolynomial !![(2 : ℤ)] 0 (fun _ ↦ (1 : ℚ)) 0 = -X 0 ^ 2 := by
  simp [nahmClearingPolynomial_def]

/-- _test_d_zero_torus_: the polynomial `-Y²` vanishes at no point with a nonzero coordinate. -/
example (y : Fin 1 → ℚ) (hy : y 0 ≠ 0) :
    eval y (nahmClearingPolynomial !![(2 : ℤ)] 0 (fun _ ↦ (1 : ℚ)) 0) ≠ 0 := by
  simp [nahmClearingPolynomial_two_zero, hy]

/-- _test\_half_: for $`A = 1 / 2`, $`d = 2` and $`M = d A = 1` the clearing polynomial is
$`1 - Y^2 - Y`. -/
theorem nahmClearingPolynomial_half :
    nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0 = 1 - X 0 ^ 2 - X 0 := by
  simp [nahmClearingPolynomial_def]

/-- _test_half_zero_: the inverse golden ratio `φ⁻¹` is a zero of `1 - Y² - Y`. -/
example :
    aeval (fun _ : Fin 1 ↦ φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) = 0 := by
  rw [nahmClearingPolynomial_half]
  simp only [map_sub, map_one, map_pow, aeval_X]
  linear_combination -inv_goldenRatio_sq

/-- _test_half_neg_: the polynomial $`1 - Y^2 - Y` takes the value $`2\varphi^{-1}` at
$`-\varphi^{-1}`. -/
theorem aeval_neg_inv_goldenRatio_nahmClearingPolynomial_half :
    aeval (fun _ : Fin 1 ↦ -φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) =
      2 * φ⁻¹ := by
  rw [nahmClearingPolynomial_half]
  simp only [map_sub, map_one, map_pow, aeval_X]
  linear_combination -inv_goldenRatio_sq

/-- _test_half_neg_ne_zero_: the point `-φ⁻¹` is not a zero of `1 - Y² - Y`. -/
example :
    aeval (fun _ : Fin 1 ↦ -φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) ≠
      0 := by
  rw [aeval_neg_inv_goldenRatio_nahmClearingPolynomial_half]
  exact (mul_pos two_pos (inv_pos.2 Real.goldenRatio_pos)).ne'

/-- _test_rank_zero_: with no coordinates the cleared matrix is empty, with determinant `1`. -/
example (d : ℕ) (y : Fin 0 → ℂ) :
    (nahmClearedMatrix (0 : Matrix (Fin 0) (Fin 0) ℤ) d y).det = 1 :=
  det_isEmpty

/-- _test_rank_zero_field_: no coordinates generate the bottom intermediate field `ℚ`. -/
example (y : Fin 0 → ℂ) : IntermediateField.adjoin ℚ (Set.range y) = ⊥ := by
  simp [Set.range_eq_empty]

end TauCeti.Examples
