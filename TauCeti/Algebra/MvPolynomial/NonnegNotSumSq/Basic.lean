/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.Rename
import scripts.DocRoles

set_option doc.verso true

/-!
# Raising the degree and the number of variables of a nonnegative form that is not a sum of squares

Over a formally real commutative ring with a compatible linear order, such as $`\mathbb{R}`, a
nonnegative form of degree $`2e` in $`m` variables that is not a sum of squares yields one of degree
$`2d` in $`n` variables, for all $`d \ge e` and $`n \ge m` with $`n \ge 1`
({forward}`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq_of_le`). Two reductions give it:

* renaming the variables into a larger set of variables keeps a form nonnegative and of the same
  degree, and it does not make it a sum of squares ({name}`MvPolynomial.isSumSq_rename_iff`);
* multiplying by the square of a monomial keeps a form nonnegative and raises its degree, and it
  does not make it a sum of squares ({name}`MvPolynomial.isSumSq_monomial_sq_mul_iff`, which rests
  on Reznick's theorem on Newton polytopes,
  {name}`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`).

## Main results

* {forward}`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq_of_le`: a nonnegative form of degree
  $`2e` in $`m` variables that is not a sum of squares yields one of degree $`2d` in $`n` variables,
  for $`d \ge e` and $`n \ge m`, given a variable of the target.

## References

* B. Reznick, _Some concrete aspects of Hilbert's 17th problem_, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §2, §3a.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Over a formally real commutative ring with a compatible linear order, from a nonnegative form
{lean}`g` of degree $`2e` in {lean}`m` variables that is not a sum of squares, $`(x_i^{d - e})^2`
times the renaming of {lean}`g` into $`n \ge m` variables is a nonnegative form of degree
$`2d \ge 2e` that is not a sum of squares, for every variable $`x_i` of the target. -/
theorem exists_nonneg_isHomogeneous_not_isSumSq_of_le [IsOrderedRing R] [IsFormallyReal R]
    {m e : ℕ} {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous (2 * e))
    (hnn : ∀ x, 0 ≤ eval x g) (hns : ¬ IsSumSq g) {n d : ℕ} (hn : m ≤ n) (hd : e ≤ d)
    (i : Fin n) :
    ∃ f : MvPolynomial (Fin n) R,
      f.IsHomogeneous (2 * d) ∧ (∀ x : Fin n → R, 0 ≤ eval x f) ∧ ¬ IsSumSq f := by
  refine ⟨(X i ^ (d - e)) ^ 2 * rename (Fin.castLE hn) g, ?_, fun x ↦ ?_, ?_⟩
  · convert ((isHomogeneous_X_pow i (d - e)).pow 2).mul hg.rename_isHomogeneous using 1
    omega
  · rw [eval_mul, eval_pow, eval_rename]
    exact mul_nonneg (sq_nonneg _) (hnn _)
  · rwa [X_pow_eq_monomial, isSumSq_monomial_sq_mul_iff,
      isSumSq_rename_iff (Fin.castLE_injective hn)]

end TauCeti
