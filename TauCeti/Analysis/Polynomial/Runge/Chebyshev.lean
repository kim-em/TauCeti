/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Polynomial.Runge.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ImaginaryAxis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal
import TauCeti.LinearAlgebra.Lagrange
import scripts.DocRoles

set_option doc.verso true

/-!
# Interpolation of Runge's function at the Chebyshev points

The interpolant of Runge's function $`f(x) = 1 / (1 + 25 x^2)` at the $`n + 1` Chebyshev points
{forward_lean (ns := TauCeti)}`chebyshevRoot (n + 1) i`, $`i \le n`, is within
$`1 / \sinh((n + 1) \operatorname{arsinh}(1 / 5))` of $`f` on all of $`[-1, 1]`. With
$`\rho = (1 + \sqrt{26}) / 5`, so that $`\operatorname{arsinh}(1 / 5) = \log \rho`, the bound is
$`2 / (\rho^{n + 1} - \rho^{-(n + 1)})`, and the error decays geometrically with ratio $`1 / \rho`.
This is the convergent half of Runge's example: at equally spaced points the interpolants of the
same function diverge near $`\pm1`.

The error at real nodes is at most $`|\omega(x)| / |\omega(i / 5)|` for the node polynomial
$`\omega` ({name}`TauCeti.abs_rungeFunction_sub_eval_interpolate_le`). For the Chebyshev points
$`\omega = T_{n + 1} / 2^n`, so the quotient is $`|T_{n + 1}(x)| / |T_{n + 1}(i / 5)|`. The
numerator is at most $`1` on $`[-1, 1]`, and as
$`i / 5 = \operatorname{sinh}(\operatorname{arsinh}(1 / 5), i)`, the denominator is at least
$`\sinh((n + 1) \operatorname{arsinh}(1 / 5))`
({name}`Polynomial.Chebyshev.abs_sinh_mul_le_norm_T_complex_sinh_mul_I`).

## Main declarations

* {forward}`TauCeti.abs_rungeFunction_sub_interpolate_chebyshevRoot_le`: on $`[-1, 1]` the
  interpolant of Runge's function at the $`n + 1` Chebyshev points errs by at most
  $`1 / \sinh((n + 1) \operatorname{arsinh}(1 / 5))`.

## References

* C. Runge, _Über empirische Funktionen und die Interpolation zwischen äquidistanten Ordinaten_,
  Z. Math. Phys. 46 (1901), 224–243.
* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, J. Approx. Theory 65 (1991), 247–260, p. 247 (Runge's phenomenon).
-/

public section

namespace TauCeti

open Complex Polynomial Polynomial.Chebyshev

/-- Convergence of Chebyshev interpolation for Runge's function: on $`[-1, 1]` the interpolant of
{name}`rungeFunction` at the $`n + 1` Chebyshev points {forward_lean}`chebyshevRoot (n + 1) i`,
$`i \le n`, errs by at most $`1 / \sinh((n + 1) \operatorname{arsinh}(1 / 5))`, which tends to $`0`
geometrically.
-/
theorem abs_rungeFunction_sub_interpolate_chebyshevRoot_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |rungeFunction x -
        (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
          fun i ↦ rungeFunction (chebyshevRoot (n + 1) i)).eval x| ≤
      1 / Real.sinh ((n + 1) * Real.arsinh (1 / 5)) := by
  set y := Real.arsinh (1 / 5)
  have hsinh : 0 < Real.sinh ((n + 1) * y) :=
    Real.sinh_pos_iff.mpr (mul_pos (by positivity) (Real.arsinh_pos_iff.mpr (by norm_num)))
  have hnodal : (Lagrange.nodal (Finset.range (n + 1)) fun i ↦ (chebyshevRoot (n + 1) i : ℂ)) =
      C ((2 : ℂ) ^ n)⁻¹ * T ℂ ((n : ℤ) + 1) := by
    simp only [← ofRealHom_eq_coe]
    rw [← Lagrange.map_nodal, nodal_chebyshevRoot, Polynomial.map_mul, Polynomial.map_C, map_T]
    simp
  have hT : Real.sinh ((n + 1) * y) ≤ ‖(T ℂ ((n : ℤ) + 1)).eval (I / 5)‖ := by
    have h := abs_sinh_mul_le_norm_T_complex_sinh_mul_I ((n : ℤ) + 1) y
    rw [Real.sinh_arsinh] at h
    push_cast at h
    rwa [abs_of_pos hsinh, one_div, inv_mul_eq_div] at h
  refine (abs_rungeFunction_sub_eval_interpolate_le (chebyshevRoot_injOn (n + 1)) x).trans ?_
  rw [hnodal, eval_mul, eval_C, norm_mul, norm_inv, norm_pow, RCLike.norm_ofNat]
  calc |(Lagrange.nodal (Finset.range (n + 1)) (chebyshevRoot (n + 1))).eval x| /
        ((2 ^ n)⁻¹ * ‖(T ℂ ((n : ℤ) + 1)).eval (I / 5)‖)
      ≤ (2 ^ n)⁻¹ / ((2 ^ n)⁻¹ * Real.sinh ((n + 1) * y)) := by
        gcongr
        exact abs_eval_nodal_chebyshevRoot_le n hx
    _ = 1 / Real.sinh ((n + 1) * y) := by
        field_simp

end TauCeti
