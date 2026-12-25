/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Trace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Complex

set_option doc.verso true

/-!
# Trace-form diagonalisation for square-root bases

The effective discriminant bound $`|d_K| \le |\operatorname{disc}(b)|` (already in
{module -checked}`TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic`) is only useful once one
can _evaluate_ $`\operatorname{disc}(b)` on a concrete basis. The cheapest bases of a quadratic
field are the square-root bases $`\{1, x\}` with $`x^2 \in K`, and on those the trace form is
diagonal when $`x \notin K`: the off-diagonal entry
$`\operatorname{Tr}(1 \cdot x) = \operatorname{Tr} x` vanishes because a non-base-field element
whose square lies in the base field has trace zero.

This file declares no new results: it records two square-root worked examples. The discriminant
example reuses {name}`TauCeti.Algebra.discr_one_elem_eq_of_sq_algebraMap` from
{module}`TauCeti.FieldTheory.Trace` (which in turn evaluates the off-diagonal trace via the
trace-vanishing criterion); the trace example computes
$`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} I` directly via {name}`Algebra.trace_complex_apply`.

## Worked examples

The two examples below exercise that API on $`\mathbb{C} / \mathbb{R}` (degree two):
$`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} I = 0` and
$`\operatorname{disc}_{\mathbb{R}}\{1, I\} = -4`, the same value as the discriminant of the basis
$`\{1, i\}` of $`\mathbb{Q}(i)` (compare
{name (scope := "TauCeti.NumberTheory.EffectiveBounds.WorkedExamples")}`NumberField.WorkedExamples.discr_cyclotomicField_four`).

## Provenance

The trace-vanishing criterion migrates
{name (full := NumberField.trace_eq_zero_of_sq_ratCast)}`trace_eq_zero_of_sq_ratCast` from
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), the formalization of L.
Alpöge's disproof of the uniform-constant Erdős unit-distance conjecture, where it diagonalises the
trace form on square-root bases. The reusable criterion and discriminant formula live in
{module}`TauCeti.FieldTheory.Trace`; this file keeps the worked examples next to the effective
bounds.
-/

public section

open Polynomial

namespace TauCeti

namespace Algebra

/-- `Complex.I` squares to the real number `-1`, so its trace over `ℝ` vanishes. -/
example : Algebra.trace ℝ ℂ Complex.I = 0 := by
  rw [Algebra.trace_complex_apply, Complex.I_re]
  norm_num

/-- The trace-form discriminant of the basis `{1, I}` of `ℂ` over `ℝ` is `-4`, recovering
`|disc {1, i}| = 4` for `ℚ(i)`. -/
example : Algebra.discr ℝ ![1, Complex.I] = -4 := by
  rw [discr_one_elem_eq_of_sq_algebraMap (a := -1) Complex.finrank_real_complex]
  · norm_num
  · rw [Complex.I_sq]; simp
  · rintro ⟨r, hr⟩
    simpa [Complex.ext_iff, Complex.I_im] using congrArg Complex.im hr

end Algebra

end TauCeti
