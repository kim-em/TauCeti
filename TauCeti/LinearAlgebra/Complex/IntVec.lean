/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer vectors as complex vectors

{forward_lean}`TauCeti.intVec m` is the integer vector $`m : \iota \to \mathbb{Z}` regarded as a
complex vector, that is the coordinatewise integer cast
$`\mathbb{Z}^{\iota} \to \mathbb{C}^{\iota}`. It is additive, and the dot product of two integer
vectors is the cast of their integer dot product.

## Main definitions

* {forward_lean}`TauCeti.intVec m`: the integer vector $`m` as a complex vector.

## Main results

* {forward}`TauCeti.intVec_apply`, {forward}`TauCeti.intVec_zero`, {forward}`TauCeti.intVec_add`,
  {forward}`TauCeti.intVec_neg`, {forward}`TauCeti.intVec_sub`: the coordinates of
  {forward_lean (ns := TauCeti)}`intVec m` and its additivity.
* {forward}`TauCeti.intVec_dotProduct_intVec`: the dot product of integer vectors.
-/

public section

open scoped Matrix

namespace TauCeti

variable {ι : Type*}

/-- The integer vector {lean}`m` as a complex vector: the coordinatewise integer cast. -/
noncomputable def intVec (m : ι → ℤ) : ι → ℂ := (Int.castAddHom ℂ).toIntLinearMap.compLeft ι m

/-- The {lean}`i`-th entry of {lean}`intVec m` is {lean}`m i`. -/
@[simp]
theorem intVec_apply (m : ι → ℤ) (i : ι) : intVec m i = (m i : ℂ) := (rfl)

/-- {name}`intVec` of the zero vector is zero. -/
@[simp]
theorem intVec_zero : intVec (0 : ι → ℤ) = 0 := map_zero _

/-- {name}`intVec` is additive. -/
@[simp]
theorem intVec_add (n m : ι → ℤ) : intVec (n + m) = intVec n + intVec m := map_add _ n m

/-- {name}`intVec` preserves negation. -/
@[simp]
theorem intVec_neg (n : ι → ℤ) : intVec (-n) = -intVec n := map_neg _ n

/-- {name}`intVec` preserves subtraction. -/
@[simp]
theorem intVec_sub (n m : ι → ℤ) : intVec (n - m) = intVec n - intVec m := map_sub _ n m

/-- The dot product of integer vectors agrees with their integer dot product cast to $`\mathbb{C}`.
-/
@[simp]
theorem intVec_dotProduct_intVec [Fintype ι] (n m : ι → ℤ) :
    intVec n ⬝ᵥ intVec m = ((n ⬝ᵥ m : ℤ) : ℂ) := by
  have h (k : ι → ℤ) : intVec k = fun i ↦ (k i : ℂ) := funext (intVec_apply k)
  rw [h, h, Matrix.intCast_dotProduct]

end TauCeti
