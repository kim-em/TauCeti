/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.RatFunc.Transcendental

set_option doc.verso true

/-!
# The constants of $`\mathbb{C}(x)` over $`\mathbb{R}`

The rational function field $`\mathbb{C}(x)` is a function field over $`\mathbb{R}`, but its full
constant field is $`\mathbb{C}`. Consequently its zero-divisor Riemann–Roch space has real dimension
two. This concrete example shows why the equality $`\mathcal{l}(0) = 1` requires the exact-constants
hypothesis.
-/

public section

namespace TauCeti

open AlgebraicGeometry

namespace Divisor

/-- The zero-divisor Riemann–Roch space of $`\mathbb{C}(x)` has real dimension two. -/
@[simp]
theorem dim_zero_real_ratFunc_complex :
    dim (0 : Divisor ℝ (RatFunc ℂ)) = 2 := by
  have hF : IsFunctionField ℝ (RatFunc ℂ) :=
    (IsFunctionField.ratFunc ℂ).of_finiteDimensional
  rw [dim_zero_eq_finrank_of_isIntegrallyClosedIn hF (IsFunctionField.ratFunc ℂ)
    isIntegrallyClosedIn_ratFunc, Complex.finrank_real_complex]

end Divisor

end TauCeti
