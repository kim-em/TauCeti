/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The probabilists' Hermite polynomials over $`\mathbb{R}`

Mathlib defines the probabilists' Hermite polynomials {forward_lean}`Polynomial.hermite n` in
$`\mathbb{Z}[X]`. Analytic statements about them (Hermite functions, Gaussian $`L^2` bases) need the
same family as real polynomials. This file names the image of $`H_n` in $`\mathbb{R}[X]` and records
how it evaluates and that it keeps degree $`n`. Nothing here involves a measure or an inner product.

## Main definitions

* {forward}`TauCeti.hermiteℝ` — $`H_n` mapped into $`\mathbb{R}[X]`.

## Main statements

* {forward}`TauCeti.eval_hermiteℝ` — evaluating {forward_lean (ns := TauCeti)}`hermiteℝ n` at $`x`
  is {forward_lean (ns := TauCeti)}`Polynomial.aeval (x : ℝ) (Polynomial.hermite n)`.
* {forward}`TauCeti.degree_hermiteℝ` — {forward_lean (ns := TauCeti)}`hermiteℝ n` has degree exactly
  $`n`.
-/

public section

namespace TauCeti

open Polynomial

/-- The probabilists' Hermite polynomial $`H_n` as a real polynomial: the image of Mathlib's
{lean}`(Polynomial.hermite n : ℤ[X])` under the cast $`\mathbb{Z} \to \mathbb{R}`. -/
noncomputable def hermiteℝ (n : ℕ) : Polynomial ℝ := (hermite n).map (Int.castRingHom ℝ)

/-- Evaluating {lean}`hermiteℝ n` at a real {lean}`x` is evaluating the integer polynomial $`H_n` at
{lean}`x`. -/
@[simp]
theorem eval_hermiteℝ (n : ℕ) (x : ℝ) : (hermiteℝ n).eval x = aeval x (hermite n) := by
  rw [hermiteℝ, ← algebraMap_int_eq, eval_map_algebraMap]

/-- {lean}`hermiteℝ n` has degree exactly {lean}`n`, as $`H_n` does in $`\mathbb{Z}[X]`. -/
@[simp]
theorem degree_hermiteℝ (n : ℕ) : (hermiteℝ n).degree = (n : WithBot ℕ) := by
  rw [hermiteℝ, degree_map_eq_of_injective Int.cast_injective, degree_hermite]

end TauCeti
