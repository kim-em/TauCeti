/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Trigonometric.RootsOfUnity
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete orthogonality of the Chebyshev polynomials at the extrema nodes

At the Chebyshev extrema nodes $`x_j = \cos(j\pi/n)` (Mathlib's
{forward_lean}`Polynomial.Chebyshev.node n j`), the Chebyshev polynomial $`T_k` takes the value
$`\cos(kj\pi/n)`, and the nodes are symmetric about $`0`. With the weights $`c_k = 1` for
$`k = 0, n` and $`c_k = 2` for $`0 < k < n`, the polynomials $`T_0, \ldots, T_n` are orthogonal for
the weighted sum over the nodes,

$`\sum_{k=0}^n c_k T_k(x_i) T_k(x_j) = [i = j] \cdot 2n / c_j`

for $`n \ne 0` and $`i, j \le n`, a consequence of the discrete orthogonality of cosines over a half
period ({name}`Real.sum_range_ite_mul_cos_mul_pi_div`). These are the relations behind the discrete
cosine transform of type I and the Clenshaw–Curtis quadrature weights.

## Main results

* {forward}`Polynomial.Chebyshev.eval_T_real_node_eq_cos`: $`T_k(\cos(j\pi/n)) = \cos(kj\pi/n)`.
* {forward}`Polynomial.Chebyshev.node_sub`: $`x_{n-j} = -x_j` for $`j \le n`, $`n \ne 0`.
* {forward}`Polynomial.Chebyshev.sum_range_ite_mul_eval_T_node_mul_eval_T_node`: discrete
  orthogonality at the extrema nodes.

## References

* L. N. Trefethen, _Approximation Theory and Approximation Practice_, SIAM, 2013, Chapter 3 and
  Chapter 19.
* J. C. Mason, D. C. Handscomb, _Chebyshev Polynomials_, Chapman & Hall/CRC, 2003, §4.6.
-/

public section

open Finset Polynomial Real

namespace Polynomial.Chebyshev

/-- At the Chebyshev extrema node $`\cos(j\pi/n)`, the Chebyshev polynomial $`T_k` takes the value
$`\cos(kj\pi/n)`. -/
theorem eval_T_real_node_eq_cos (k n j : ℕ) : (T ℝ k).eval (node n j) = cos (k * j * π / n) := by
  rw [node, T_real_cos]
  congr 1
  push_cast
  ring

/-- The extrema nodes are symmetric about $`0`: $`x_{n-j} = -x_j` for $`j \le n`, if $`n \ne 0`. -/
theorem node_sub {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ n) : node n (n - j) = -node n j := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [node, node, Nat.cast_sub hj, ← cos_pi_sub]
  congr 1
  field_simp

/-- *Discrete orthogonality of the Chebyshev polynomials at the extrema nodes.* For $`n \ne 0` and
$`i, j \le n`, $`\sum_{k=0}^n c_k T_k(x_i) T_k(x_j)` is $`0` for $`i \ne j`, $`2n` for
$`i = j \in \{0, n\}` and {lean}`n` for $`0 < i = j < n`, where $`x_i = \cos(i\pi/n)`, $`c_k = 1`
for $`k = 0, n` and $`c_k = 2` otherwise. -/
theorem sum_range_ite_mul_eval_T_node_mul_eval_T_node {n : ℕ} (hn : n ≠ 0) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ range (n + 1), (if k = 0 ∨ k = n then (1 : ℝ) else 2) *
        (T ℝ k).eval (node n i) * (T ℝ k).eval (node n j) =
      if i = j then (if j = 0 ∨ j = n then 2 * (n : ℝ) else n) else 0 := by
  -- The product formula `2 cos a cos b = cos (a + b) + cos (a - b)` at `a = kiπ/n`, `b = kjπ/n`.
  have hprod (k : ℕ) : (if k = 0 ∨ k = n then (1 : ℝ) else 2) *
      (T ℝ k).eval (node n i) * (T ℝ k).eval (node n j) =
      ((if k = 0 ∨ k = n then (1 : ℝ) else 2) * cos (((i + j : ℤ) : ℝ) * k * π / n) +
        (if k = 0 ∨ k = n then (1 : ℝ) else 2) * cos (((i - j : ℤ) : ℝ) * k * π / n)) / 2 := by
    have hsum : ((i + j : ℤ) : ℝ) * k * π / n = k * i * π / n + k * j * π / n := by
      push_cast
      ring
    have hdiff : ((i - j : ℤ) : ℝ) * k * π / n = k * i * π / n - k * j * π / n := by
      push_cast
      ring
    rw [eval_T_real_node_eq_cos, eval_T_real_node_eq_cos, hsum, hdiff, ← mul_add,
      add_comm (cos _), ← two_mul_cos_mul_cos]
    ring
  simp only [hprod, ← sum_div, sum_add_distrib, Real.sum_range_ite_mul_cos_mul_pi_div hn]
  -- Divisibility by `2n` of `i + j` and of `i - j` for `i, j ≤ n`.
  have hplus : (2 * n : ℤ) ∣ (i + j : ℤ) ↔ i + j = 0 ∨ i + j = 2 * n := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases eq_or_ne (i + j) (2 * n) with h' | h'
      · exact Or.inr h'
      · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h
        omega
    · rintro (h | h) <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩]
  have hminus : (2 * n : ℤ) ∣ (i - j : ℤ) ↔ i = j := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    · rintro rfl
      simp
  simp only [hplus, hminus]
  split_ifs <;> first | (exfalso; omega) | ring

end Polynomial.Chebyshev
