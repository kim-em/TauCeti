/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import scripts.DocRoles

set_option doc.verso true

/-!
# The generator of the two-state chain

{forward_lean}`TauCeti.twoStateGenerator a b` is the real matrix {forward_lean}`!![-a, a; b, -b]` on
{lean}`Fin 2`. For nonnegative real rates $`a` and $`b`, it is the rate matrix of the
continuous-time chain that jumps from state $`0` to state $`1` at rate $`a` and from $`1` to $`0` at
rate $`b`. Rows index the starting state. The rates are arbitrary real numbers; no sign condition is
built in. Nonnegative rates in $`\mathbb{R}\ge0` enter through the coercion to $`\mathbb{R}`.

The square of the matrix is $`-(a + b)` times itself
({forward}`TauCeti.twoStateGenerator_mul_self`). The matrix is the birth-death generator on
{lean}`Fin (1 + 1)` with the constant birth rate $`a` and the constant death rate $`b`
({name (scope := "TauCeti.LinearAlgebra.Matrix.BirthDeath")}`TauCeti.twoStateGenerator_eq_birthDeathGenerator`
in {module -checked}`TauCeti.LinearAlgebra.Matrix.BirthDeath`), so the results on birth-death
generators apply to it.

## Main definitions

* {forward_lean}`TauCeti.twoStateGenerator a b`: the matrix {forward_lean}`!![-a, a; b, -b]`.

## Main statements

* {forward}`TauCeti.twoStateGenerator_mul_self`: $`Q \cdot Q = -(a + b) \cdot Q` for
  {forward_lean (ns := TauCeti)}`Q = twoStateGenerator a b`.

## References

* Rick Durrett, _Essentials of Stochastic Processes_, version 3.9 (May 2021), author's page,
  https://sites.math.duke.edu/~rtd/EOSP/EOSP2021.pdf, Section 4.2, Example 4.8 (two-state
  chains), p. 132.
-/

public section

namespace TauCeti

/-- The matrix {lean}`!![-a, a; b, -b]` on {lean}`Fin 2`. For nonnegative real rates {lean}`a` and
{lean}`b`, it is the generator of the chain that jumps from $`0` to $`1` at rate {lean}`a` and from
$`1` to $`0` at rate {lean}`b`. -/
def twoStateGenerator (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a, a; b, -b]

section Entries

variable (a b : ℝ)

/-- The two-state generator as a matrix literal. -/
theorem twoStateGenerator_def : twoStateGenerator a b = !![-a, a; b, -b] :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_zero_zero : twoStateGenerator a b 0 0 = -a :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_zero_one : twoStateGenerator a b 0 1 = a :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_one_zero : twoStateGenerator a b 1 0 = b :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_one_one : twoStateGenerator a b 1 1 = -b :=
  (rfl)

end Entries

/-- With both rates zero, the two-state generator is the zero matrix. -/
@[simp]
theorem twoStateGenerator_zero : twoStateGenerator 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The square of the two-state generator is $`-(a + b)` times the generator. -/
theorem twoStateGenerator_mul_self (a b : ℝ) :
    twoStateGenerator a b * twoStateGenerator a b = -(a + b) • twoStateGenerator a b := by
  rw [twoStateGenerator_def, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_mul, mul_comm b a, add_comm]

end TauCeti
