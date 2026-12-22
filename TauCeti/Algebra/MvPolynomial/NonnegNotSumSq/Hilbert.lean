/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.ChoiLam
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.Algebra.MvPolynomial.NonnegNotSumSq.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonnegative forms that are not sums of squares

This file proves the negative half of Hilbert's 1888 theorem
({forward}`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq`): if $`n \ge 3` and $`2d \ge 6`, or
$`n \ge 4` and $`2d \ge 4`, some form of degree $`2d` in $`n` variables is nonnegative and not a sum
of squares. The coefficients lie in any commutative ring with a compatible strict linear order, such
as $`\mathbb{R}`.

The two base cases are the Motzkin form $`x^4y^2 + x^2y^4 + z^6 - 3x^2y^2z^2`
({name}`TauCeti.motzkinForm`), of degree $`6` in three variables, and the Choi–Lam quartic
$`x^2y^2 + x^2z^2 + y^2z^2 + w^4 - 4xyzw` ({name}`TauCeti.choiLamQ`), of degree $`4` in four
variables. A nonnegative form of degree $`2e` in $`m` variables that is not a sum of squares yields
one of degree $`2d` in $`n` variables for all $`d \ge e` and $`n \ge m`
({name}`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq_of_le`), which raises these base cases to
every degree and number of variables of the theorem.

## Main results

* {forward}`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq`: the negative half of Hilbert's
  theorem.

## References

* D. Hilbert, _Über die Darstellung definiter Formen als Summe von Formenquadraten_, Math. Ann. 32
  (1888), 342–350.
* B. Reznick, _Some concrete aspects of Hilbert's 17th problem_, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §3a.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- *Hilbert's 1888 theorem, the negative half.* If $`n \ge 3` and $`d \ge 3`, or $`n \ge 4` and
$`d \ge 2`, some form of degree $`2d` in {lean}`n` variables is nonnegative and not a sum of squares
(Hilbert 1888; Reznick 2000, §3a). The coefficients lie in any commutative ring with a compatible
strict linear order, such as $`\mathbb{R}`. -/
theorem exists_nonneg_isHomogeneous_not_isSumSq [IsStrictOrderedRing R] {n d : ℕ}
    (h : (3 ≤ n ∧ 3 ≤ d) ∨ (4 ≤ n ∧ 2 ≤ d)) :
    ∃ f : MvPolynomial (Fin n) R,
      f.IsHomogeneous (2 * d) ∧ (∀ x : Fin n → R, 0 ≤ eval x f) ∧ ¬ IsSumSq f := by
  rcases h with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact exists_nonneg_isHomogeneous_not_isSumSq_of_le (e := 3) (isHomogeneous_motzkinForm R)
      eval_motzkinForm_nonneg not_isSumSq_motzkinForm hn hd ⟨0, by omega⟩
  · exact exists_nonneg_isHomogeneous_not_isSumSq_of_le (e := 2) (isHomogeneous_choiLamQ R)
      eval_choiLamQ_nonneg not_isSumSq_choiLamQ hn hd ⟨0, by omega⟩

end TauCeti
