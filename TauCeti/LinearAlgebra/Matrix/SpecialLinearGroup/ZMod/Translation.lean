/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugate powers of the standard translation of $`\operatorname{SL}_2(\mathbb{Z}/n)`

The standard translation {lean}`!![1, 1; 0, 1]` of $`\operatorname{SL}_2(\mathbb{Z}/n)` is the
transvection with parameter $`1`, so its $`m`-th power is the transvection
{forward_lean}`!![1, m; 0, 1]`. For a unit $`u` modulo $`n`, conjugation by
$`\operatorname{diag}(u, u^{-1})` multiplies the parameter of an upper transvection by $`u^2`. So
the translation is conjugate to its $`u^2`-th power, and in every representation of
$`\operatorname{SL}_2(\mathbb{Z}/n)` the two act with the same eigenvalues and multiplicities. This
holds for every transvection with parameter $`1` in $`\operatorname{SL}_N(\mathbb{Z}/n)`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.isConj_transvection_one_pow_val_sq`: the transvection with
  parameter $`1` is conjugate to its $`u^2`-th power for every unit $`u` modulo $`n`.
-/

public section

namespace Matrix.SpecialLinearGroup

/-- *The transvection with parameter $`1` is conjugate to its $`u^2`-th power* for every unit
{lean}`u` modulo {lean}`n`. For the upper transvection of $`\operatorname{SL}_2(\mathbb{Z}/n)` this
is the translation {lean}`!![1, 1; 0, 1]`. -/
theorem isConj_transvection_one_pow_val_sq {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {i j : N} (hij : i ≠ j) (u : (ZMod n)ˣ) :
    IsConj (transvection hij (1 : ZMod n))
      (transvection hij 1 ^ ((u ^ 2 : (ZMod n)ˣ) : ZMod n).val) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- Over `ZMod 0 = ℤ` every unit has square `1`.
    have hu : u ^ 2 = 1 := Int.units_sq u
    have h1 : (1 : ZMod 0).val = 1 := ZMod.val_one'' zero_ne_one
    rw [hu, Units.val_one, h1, pow_one]
  have : NeZero n := ⟨hn⟩
  rw [transvection_pow, nsmul_one, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  simpa only [mul_one] using isConj_transvection_units_sq_mul hij u 1

end Matrix.SpecialLinearGroup
