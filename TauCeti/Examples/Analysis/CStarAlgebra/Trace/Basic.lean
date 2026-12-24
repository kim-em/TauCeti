/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Trace.Basic

set_option doc.verso true

/-!
# Checks for traces on C⋆-algebras

On $`M_2(\mathbb{C})` the positive functional $`x \mapsto x_{11}` is not a trace. With
$`x = e_{12}`, $`x^\star x = e_{22}` has $`(1, 1)` entry $`0` while $`x x^\star = e_{11}` has
$`(1, 1)` entry $`1`, so the trace identity $`\tau(x^\star x) = \tau(x x^\star)` fails.
-/

public section

open scoped ENNReal ComplexOrder

namespace TauCeti.TraceExamples

/-- The corner functional $`x \mapsto \operatorname{Re} x_{11}` on $`M_2(\mathbb{C})`, as a map to
$`\mathbb{R}\ge0\infty`. -/
noncomputable def corner : CStarMatrix (Fin 2) (Fin 2) ℂ → ℝ≥0∞ :=
  fun x ↦ ENNReal.ofReal (x 0 0).re

/-- The corner functional $`x \mapsto x_{11}` on $`M_2(\mathbb{C})` is not a trace. -/
theorem not_isTrace_corner : ¬ IsTrace corner := fun h ↦ by
  have := h.map_star_mul_self (CStarMatrix.ofMatrix (Matrix.single 0 1 1))
  simp [corner, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    CStarMatrix.ofMatrix_apply, Matrix.single_apply] at this

end TauCeti.TraceExamples
