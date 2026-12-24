/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chebyshev points of the first kind

The Chebyshev points of the first kind are
$`\operatorname{chebyshevRoot}(n, i) = \cos((2 i + 1) \pi / (2 n))`. For $`i < n` they are the $`n`
zeros of the Chebyshev polynomial $`T_n`, they are distinct, and they lie in $`[-1, 1]`.

These points are not Mathlib's
{name (scope := "Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal")}`Polynomial.Chebyshev.node`
points $`\operatorname{node}(n, i) = \cos(i \pi / n)`, which are the extreme points of $`T_n` on
$`[-1, 1]`.

## Main declarations

* {forward}`TauCeti.chebyshevRoot`: the Chebyshev points of the first kind.
* {forward}`TauCeti.eval_T_real_chebyshevRoot`: for $`n \ne 0`, every
  {forward_lean (ns := TauCeti)}`chebyshevRoot n i` is a zero of $`T_n`.
* {forward}`TauCeti.chebyshevRoot_injOn`: the points
  {forward_lean (ns := TauCeti)}`chebyshevRoot n i`, $`i < n`, are distinct.
* {forward}`TauCeti.chebyshevRoot_mem_Icc`: every {forward_lean (ns := TauCeti)}`chebyshevRoot n i`
  lies in $`[-1, 1]`.
* {forward}`TauCeti.two_mul_add_one_mul_pi_div_four_mul_mem_Ioo`: for $`i < n`, the half angle
  $`(2 i + 1) \pi / (4 n)` lies in $`(0, \pi / 2)`.
* {forward}`TauCeti.roots_T_real_eq_map_chebyshevRoot`: the roots of $`T_n` over $`\mathbb{R}` are
  the points {forward_lean (ns := TauCeti)}`chebyshevRoot n i`, $`i < n`, each with multiplicity
  one.
* {forward}`TauCeti.sum_range_eval_T_real_chebyshevRoot`: discrete orthogonality, $`T_k` sums to
  zero over the points {forward_lean (ns := TauCeti)}`chebyshevRoot n i`, $`i < n`, for
  $`0 < k < 2 n`.

## References

The identification of the points with the roots of $`T_n` comes from Mathlib's
{name}`Polynomial.Chebyshev.roots_T_real` and {name}`Polynomial.Chebyshev.roots_T_real_nodup` in
{module}`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema` (Yuval Filmus).
-/

public section

noncomputable section

namespace TauCeti

open Polynomial Polynomial.Chebyshev Real

/-- The Chebyshev points of the first kind:
$`\operatorname{chebyshevRoot}(n, i) = \cos((2 i + 1) \pi / (2 n))`. For $`i < n` these are the
{lean}`n` zeros of $`T_n`. -/
def chebyshevRoot (n i : ℕ) : ℝ :=
  cos ((2 * i + 1) * π / (2 * n))

/-- The defining formula of {name}`chebyshevRoot`. -/
@[simp]
theorem chebyshevRoot_def (n i : ℕ) :
    chebyshevRoot n i = cos ((2 * i + 1) * π / (2 * n)) :=
  (rfl)

/-- Every Chebyshev point lies in $`[-1, 1]`. -/
theorem chebyshevRoot_mem_Icc (n i : ℕ) : chebyshevRoot n i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [chebyshevRoot_def]
  exact cos_mem_Icc _

/-- For $`i < n`, the angle $`(2 i + 1) \pi / (4 n)`, half the angle of the Chebyshev point
{lean}`chebyshevRoot n i`, lies in $`(0, \pi / 2)`. -/
theorem two_mul_add_one_mul_pi_div_four_mul_mem_Ioo {n i : ℕ} (hi : i < n) :
    (2 * i + 1) * π / (4 * n) ∈ Set.Ioo 0 (π / 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hin : (2 * i + 1 : ℝ) < 2 * n := by exact_mod_cast (by omega : 2 * i + 1 < 2 * n)
  refine ⟨div_pos (by positivity) (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (by linarith) two_pos]
  nlinarith [pi_pos]

/-- The Chebyshev points {forward_lean}`chebyshevRoot n i`, $`i < n`, are distinct. -/
theorem chebyshevRoot_injOn (n : ℕ) : Set.InjOn (chebyshevRoot n) (Finset.range n) := by
  rw [funext (chebyshevRoot_def n)]
  exact (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)

/-- The roots of $`T_n` over $`\mathbb{R}` are the Chebyshev points
{forward_lean}`chebyshevRoot n i`, $`i < n`, each with multiplicity one. -/
theorem roots_T_real_eq_map_chebyshevRoot (n : ℕ) :
    (T ℝ n).roots = (Multiset.range n).map (chebyshevRoot n) := by
  rw [roots_T_real, ← funext (chebyshevRoot_def n),
    Finset.image_val_of_injOn (chebyshevRoot_injOn n), Finset.range_val]

/-- For $`n \ne 0`, every Chebyshev point {lean}`chebyshevRoot n i` is a zero of $`T_n`. -/
theorem eval_T_real_chebyshevRoot {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    (T ℝ n).eval (chebyshevRoot n i) = 0 := by
  rw [chebyshevRoot_def, T_real_cos, cos_eq_zero_iff]
  refine ⟨i, ?_⟩
  field_simp
  push_cast
  ring

/-- *Discrete orthogonality of the Chebyshev polynomials.* For $`0 < k < 2 n`, the values of $`T_k`
at the {lean}`n` Chebyshev points {forward_lean}`chebyshevRoot n i`, $`i < n`, sum to zero. -/
theorem sum_range_eval_T_real_chebyshevRoot {n k : ℕ} (hk₀ : k ≠ 0) (hk : k < 2 * n) :
    ∑ i ∈ Finset.range n, (T ℝ k).eval (chebyshevRoot n i) = 0 := by
  -- With `θ = k π / (2 n)`, `2 sin θ · T k (chebyshevRoot n i) = sin ((2 i + 2) θ) - sin (2 i θ)`
  -- telescopes to `sin (k π) = 0`, and `sin θ ≠ 0` since `0 < θ < π`.
  set θ := k * π / (2 * n) with hθ
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsin : sin θ ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [hθ, div_lt_iff₀ (by positivity)]
    have : (k : ℝ) < 2 * n := by exact_mod_cast hk
    nlinarith [pi_pos]
  have hterm (i : ℕ) : 2 * sin θ * (T ℝ k).eval (chebyshevRoot n i) =
      sin ((2 * (i + 1 : ℕ)) * θ) - sin ((2 * i) * θ) := by
    rw [chebyshevRoot_def, T_real_cos, two_mul_sin_mul_cos, sub_eq_neg_add _ (sin _),
      ← sin_neg]
    congr 2 <;> · rw [hθ]; push_cast; field_simp; ring
  refine (mul_eq_zero_iff_left (mul_ne_zero two_ne_zero hsin)).mp ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_range_sub (fun i : ℕ ↦ sin ((2 * i) * θ)), hθ]
  push_cast
  rw [show 2 * n * (k * π / (2 * n)) = (k : ℕ) * π by field_simp, sin_nat_mul_pi]
  simp

end TauCeti
