/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.FieldTheory.IsRealClosed.Basic
import TauCeti.Algebra.Ring.Semireal
import scripts.DocRoles

set_option doc.verso true

/-!
# Expansion by an even exponent: sums of squares and positivity

{name}`MvPolynomial.expand` applied to $`p` and $`f` substitutes $`X i^p` for every variable
{name}`MvPolynomial.X` $`i` of $`f`. For even $`p` it links polynomials on the nonnegative orthant
to even polynomials on the whole space:

* if every coefficient of $`f` is a sum of squares, then $`\operatorname{expand}(p, f)` is a sum of
  squares, because the monomial $`c x^{\alpha}` becomes $`c (x^{(p / 2) \alpha})^2`
  ({forward}`MvPolynomial.isSumSq_expand`);
* over a real closed field such as $`\mathbb{R}`, $`\operatorname{expand}(p, f)` is positive at
  every nonzero point exactly when $`f` is positive at every nonzero point of the nonnegative
  orthant, because the $`p`-th powers are exactly the nonnegative elements
  ({forward}`MvPolynomial.forall_pos_eval_expand_iff`).

For $`p = 2` these are the two steps that pass between an even form
$`g(x) = f(x_1^2, \ldots, x_n^2)` and the form $`f` on the standard simplex. The second turns
positivity of $`g` away from the origin into positivity of $`f` on the simplex, the hypothesis of
Pólya's theorem. The first turns its conclusion, that $`(y_1 + \cdots + y_n)^N f` has nonnegative
coefficients, into a representation of
$`\operatorname{expand}(2, (y_1 + \cdots + y_n)^N f) = (x_1^2 + \cdots + x_n^2)^N g` as a sum of
squares, since nonnegative elements of a real closed field are squares.

## Main results

* {forward}`MvPolynomial.isSumSq_expand`: for even $`p`, $`\operatorname{expand}(p, f)` is a sum of
  squares when every coefficient of $`f` is.
* {forward}`MvPolynomial.forall_pos_eval_expand_iff`: over a real closed field and for even
  $`p \ne 0`, $`\operatorname{expand}(p, f)` is positive away from the origin iff $`f` is positive
  at the nonzero points with nonnegative coordinates.

## References

* B. Reznick, _Some concrete aspects of Hilbert's 17th problem_, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §6.
-/

public section

namespace MvPolynomial

variable {σ R : Type*}

/-- For even {lean}`p`, if every coefficient of {lean}`f` is a sum of squares, then so is
{lean}`expand p f`: the monomial $`c x^{\alpha}` of {lean}`f` becomes $`c (x^{(p / 2) \alpha})^2`.
-/
theorem isSumSq_expand [CommSemiring R] {p : ℕ} (hp : Even p) {f : MvPolynomial σ R}
    (hf : ∀ α, IsSumSq (f.coeff α)) : IsSumSq (expand p f) := by
  obtain ⟨k, rfl⟩ := hp
  rw [f.as_sum, map_sum]
  refine IsSumSq.sum fun α _ => ?_
  have h : monomial ((k + k) • α) (f.coeff α) = C (f.coeff α) * monomial (k • α) 1 ^ 2 := by
    rw [sq, monomial_mul_monomial, C_mul_monomial, add_smul, mul_one, mul_one]
  rw [expand_monomial, h]
  exact ((hf α).map C).mul (IsSquare.sq _).isSumSq

/-- Over a real closed field and for even $`p \ne 0`, {lean}`expand p f` is positive at every
nonzero point exactly when {lean}`f` is positive at every nonzero point with nonnegative
coordinates: the {lean}`p`-th powers $`x^p` of the nonzero points $`x` are exactly these points. -/
theorem forall_pos_eval_expand_iff [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {p : ℕ} (hp : Even p) (hp0 : p ≠ 0) {f : MvPolynomial σ R} :
    (∀ x : σ → R, x ≠ 0 → 0 < eval x (expand p f)) ↔
      ∀ y : σ → R, 0 ≤ y → y ≠ 0 → 0 < eval y f := by
  simp only [eval_expand]
  refine ⟨fun h y hy0 hy => ?_, fun h x hx => h _ (fun i => hp.pow_nonneg (x i)) fun h0 => ?_⟩
  · choose r hr using fun i => IsRealClosed.exists_eq_pow_of_nonneg (hy0 i) hp0
    obtain rfl : y = r ^ p := funext fun i => by simp [hr i]
    exact h r fun hr0 => hy (by simp [hr0, zero_pow hp0])
  · exact hx (funext fun i => pow_eq_zero_iff hp0 |>.1 (by simpa using congr_fun h0 i))

end MvPolynomial
