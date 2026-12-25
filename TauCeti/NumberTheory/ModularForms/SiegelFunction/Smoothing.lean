/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational smoothing for Siegel units

The expression {forward (full := TauCeti.ModularForm.rationalSmoothing)}`rationalSmoothing` applied
to $`c`, $`g` and $`gc` is the additive formula used for rationalized Siegel units in Kazuya Kato,
_p-adic Hodge theory and values of zeta functions of modular forms_, Astérisque 295 (2004),
§§1.4–1.5, pp. 122–123. The lemma
{forward (full := TauCeti.ModularForm.rationalSmoothing_eq)}`rationalSmoothing_eq` gives the formula
on arbitrary inputs. The lemmas
{forward (full := TauCeti.ModularForm.rationalSmoothing_add)}`rationalSmoothing_add`,
{forward (full := TauCeti.ModularForm.rationalSmoothing_sub)}`rationalSmoothing_sub`,
{forward (full := TauCeti.ModularForm.rationalSmoothing_neg)}`rationalSmoothing_neg`, and
{forward (full := TauCeti.ModularForm.rationalSmoothing_smul)}`rationalSmoothing_smul` give its
linearity laws on pairs. The lemmas
{forward (full := TauCeti.ModularForm.rationalSmoothing_zero_right)}`rationalSmoothing_zero_right`
and {forward (full := TauCeti.ModularForm.rationalSmoothing_zero_left)}`rationalSmoothing_zero_left`
evaluate its restrictions to the two coordinate axes. For equal inputs,
{forward (full := TauCeti.ModularForm.rationalSmoothing_self)}`rationalSmoothing_self` gives the
scalar $`c^2 - 1`.
-/

public section

namespace TauCeti.ModularForm

variable {M : Type*}

/-- The algebraic smoothing expression $`c^2 \cdot g - gc`, where {lean}`g` represents the original
class and {lean}`gc` the class at the index multiplied by {lean}`c`. -/
def rationalSmoothing [Sub M] [SMul ℚ M] (c : ℚ) (g gc : M) : M :=
  c ^ 2 • g - gc

/-- Smoothing is the difference of the original class scaled by $`c^2` and the class
at the index multiplied by {lean}`c`. -/
theorem rationalSmoothing_eq [Sub M] [SMul ℚ M] (c : ℚ) (g gc : M) :
    rationalSmoothing c g gc = c ^ 2 • g - gc := rationalSmoothing.eq_def ..

/-- With zero as the second input, {name}`rationalSmoothing` scales the first input by $`c^2`. -/
@[simp]
theorem rationalSmoothing_zero_right [SubNegZeroMonoid M] [SMul ℚ M] (c : ℚ) (g : M) :
    rationalSmoothing c g 0 = c ^ 2 • g := by
  rw [rationalSmoothing_eq, sub_zero]

/-- With zero as the first input, {name}`rationalSmoothing` negates the second input. -/
@[simp]
theorem rationalSmoothing_zero_left [SubNegMonoid M] [SMulZeroClass ℚ M] (c : ℚ) (gc : M) :
    rationalSmoothing c 0 gc = -gc := by
  rw [rationalSmoothing_eq, smul_zero, zero_sub]

/-- At fixed {lean}`c`, {name}`rationalSmoothing` sends componentwise addition of input pairs to
addition. -/
theorem rationalSmoothing_add [AddCommGroup M] [DistribSMul ℚ M] (c : ℚ) (g gc h hc : M) :
    rationalSmoothing c (g + h) (gc + hc) =
      rationalSmoothing c g gc + rationalSmoothing c h hc := by
  simp only [rationalSmoothing_eq, smul_add, add_sub_add_comm]

/-- At fixed {lean}`c`, {name}`rationalSmoothing` sends componentwise subtraction of pairs to
subtraction. -/
theorem rationalSmoothing_sub [AddCommGroup M] [DistribSMul ℚ M] (c : ℚ) (g gc h hc : M) :
    rationalSmoothing c (g - h) (gc - hc) =
      rationalSmoothing c g gc - rationalSmoothing c h hc := by
  simp only [rationalSmoothing_eq, smul_sub, sub_sub_sub_comm]

/-- Smoothing commutes with componentwise negation. -/
theorem rationalSmoothing_neg [AddCommGroup M] [DistribSMul ℚ M] (c : ℚ) (g gc : M) :
    rationalSmoothing c (-g) (-gc) = -rationalSmoothing c g gc := by
  rw [rationalSmoothing_eq, rationalSmoothing_eq, smul_neg, neg_sub_neg, neg_sub]

/-- Smoothing commutes with scaling both inputs by a rational scalar. -/
theorem rationalSmoothing_smul [AddGroup M] [DistribSMul ℚ M] [SMulCommClass ℚ ℚ M]
    (c r : ℚ) (g gc : M) :
    rationalSmoothing c (r • g) (r • gc) = r • rationalSmoothing c g gc := by
  rw [rationalSmoothing_eq, rationalSmoothing_eq, smul_sub, smul_comm (c ^ 2) r]

/-- For equal inputs, smoothing acts by the scalar $`c^2 - 1`, so at $`c = 5` the result
is $`24 \cdot g`. -/
@[simp]
theorem rationalSmoothing_self [AddCommGroup M] [Module ℚ M] (c : ℚ) (g : M) :
    rationalSmoothing c g g = (c ^ 2 - 1) • g := by
  rw [rationalSmoothing_eq, sub_smul, one_smul]

end TauCeti.ModularForm
