/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import TauCeti.Algebra.Polynomial.Reverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Annihilating polynomials of units with integral inverses

If $`y` is a unit of a (possibly noncommutative) $`K`-algebra $`A` whose inverse is integral over
the commutative ring $`K`, reversing a monic polynomial annihilating $`y^{-1}` produces a polynomial
$`p : K[X]` with constant term $`\operatorname{coeff}(p, 0) = 1` and
$`\operatorname{aeval}(y, p) = 0` ({forward}`IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero`).

## Main results

* {forward}`IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero`: a unit $`y` with $`y^{-1}` integral
  over $`K` (see {name}`IsIntegral`) is annihilated by a polynomial $`p : K[X]` with
  $`\operatorname{coeff}(p, 0) = 1`.
-/

public section

open Polynomial

/-- If {lean}`y` is a unit of an algebra {lean}`A` over a commutative ring {lean}`K` and its inverse
is integral over {lean}`K`, then {lean}`y` is annihilated by a polynomial $`p : K[X]` with constant
term $`\operatorname{coeff}(p, 0) = 1`. -/
theorem IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {y : A} (hy : IsUnit y) (hy_int : IsIntegral K (↑hy.unit⁻¹ : A)) :
    ∃ p : K[X], p.coeff 0 = 1 ∧ aeval y p = 0 := by
  obtain ⟨r, hr_monic, hr⟩ := hy_int
  refine ⟨r.reverse, ?_, ?_⟩
  · rw [coeff_zero_reverse, hr_monic.leadingCoeff]
  · let : Invertible (↑hy.unit⁻¹ : A) := hy.unit⁻¹.invertible
    have hinv : ⅟(↑hy.unit⁻¹ : A) = y := by simp
    rw [aeval_def, ← hinv, eval₂_reverse_eq_zero_iff']
    exact hr
