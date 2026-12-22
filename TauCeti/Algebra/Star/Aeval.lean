/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial evaluation in a star algebra

Let $`A` be a star algebra over a commutative semiring $`R`. This file relates
{name}`Polynomial.aeval` to the star operation and to conjugation by unitaries.

## Main results

* {forward}`Polynomial.commute_star_aeval_aeval`: if $`x` is normal,
  $`\operatorname{star}(\operatorname{aeval}(x, z))` commutes with $`\operatorname{aeval}(x, w)`.
* {forward}`Polynomial.aeval_eq_mul_mul_star_of_mul_eq_mul`: if $`x \cdot c = c \cdot y` for a
  unitary $`c`, then
  $`\operatorname{aeval}(x, z) = c \cdot \operatorname{aeval}(y, z) \cdot \operatorname{star}(c)`.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]

/-- At a normal element {lean}`x`, the adjoint of {lean}`aeval x z` commutes with {lean}`aeval x w`.
-/
theorem commute_star_aeval_aeval (x : A) [IsStarNormal x] (z w : R[X]) :
    Commute (star (aeval x z)) (aeval x w) := by
  have h : Commute (star x) (aeval x z) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton R x) (star_comm_self' x)
  have h' : Commute (star (aeval x z)) x := by simpa using h.star_star.symm
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R x) h'

/-- If $`x \cdot c = c \cdot y` for a unitary {lean}`c`, then
{lean}`aeval x z = c * aeval y z * star c`. -/
theorem aeval_eq_mul_mul_star_of_mul_eq_mul {x y : A} {c : unitary A} (hc : x * c = c * y)
    (z : R[X]) : aeval x z = c * aeval y z * star (c : A) := by
  have hx : x = Unitary.conjStarAlgAut R A c y := by
    simp [← hc, mul_assoc]
  rw [hx, aeval_algHom_apply (Unitary.conjStarAlgAut R A c), Unitary.conjStarAlgAut_apply]

end Polynomial
