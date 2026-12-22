/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.Ring.SumsOfSquares
public import TauCeti.Algebra.MvPolynomial.Polya
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.MvPolynomial.Expand
import scripts.DocRoles

set_option doc.verso true

/-!
# Pólya's certificate for even positive definite forms

Let $`f` be a real form of degree $`d` in the variables $`x_i`, $`i \in \sigma`, and let $`p` be a
positive even exponent. If the even form $`f(x_1^p, \ldots, x_n^p)` ($`\operatorname{expand}(p, f)`,
which is $`\operatorname{aeval}(i \mapsto X_i^p, f)`) is positive away from the origin, then for
every large $`N` the form $`(x_1^p + \cdots + x_n^p)^N f(x_1^p, \ldots, x_n^p)` is a sum of squares
({forward}`MvPolynomial.IsHomogeneous.eventually_isSumSq_sum_X_pow_pow_mul_expand`). For $`p = 2`
this is Pólya's certificate for even positive definite forms.

Positivity of $`\operatorname{expand}(p, f)` away from the origin is positivity of $`f` at every
nonzero point with nonnegative coordinates ({name}`MvPolynomial.forall_pos_eval_expand_iff`), in
particular on the standard simplex $`\{x \mid x_i \ge 0, \sum x_i = 1\}`. By Pólya's theorem
({name}`MvPolynomial.IsHomogeneous.eventually_coeff_sum_X_pow_mul_pos`), for every large $`N` the
form $`(\sum x_i)^N f` has nonnegative coefficients. Its expansion
$`(\sum x_i^p)^N \operatorname{expand}(p, f)` is then a sum of squares, because the expansion by an
even exponent of a polynomial whose coefficients are sums of squares is a sum of squares
({name}`MvPolynomial.isSumSq_expand`).

Positivity of $`\operatorname{expand}(p, f)` away from the origin is what makes $`f` positive on the
simplex. The even nonnegative Motzkin form
$`x^4y^2 + x^2y^4 - 3x^2y^2z^2 + z^6 = \operatorname{expand}(2, f)` vanishes at $`(1, 1, 1)`, so
$`f = u^2v + uv^2 - 3uvw + w^3` vanishes at the point $`(1/3, 1/3, 1/3)` of the simplex, and no
$`(u + v + w)^N f` has all its coefficients of degree $`N + 3` positive.

## Main results

* {forward}`MvPolynomial.IsHomogeneous.eventually_isSumSq_sum_X_pow_pow_mul_expand`: if, for a
  positive even $`p`, the even real form $`f(x_1^p, \ldots, x_n^p)` is positive away from the
  origin, then $`(x_1^p + \cdots + x_n^p)^N f(x_1^p, \ldots, x_n^p)` is a sum of squares for every
  large $`N`.

## References

* G. Pólya, _Über positive Darstellung von Polynomen_, Vierteljschr. Naturforsch. Ges. Zürich 73
  (1928), 141–145.
* B. Reznick, _Some concrete aspects of Hilbert's 17th problem_, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §6.
-/

public section

open Filter

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- *Pólya's certificate for even positive definite forms.* Let {lean}`f` be a real form and
{lean}`p` a positive even exponent. If the even form
$`\operatorname{expand}(p, f) = f(X_1^p, \ldots, X_n^p)` is positive at every nonzero point, then
for every large $`N` the form $`(\sum_i X_i^p)^N \operatorname{expand}(p, f)` is a sum of squares.
-/
theorem IsHomogeneous.eventually_isSumSq_sum_X_pow_pow_mul_expand {f : MvPolynomial σ ℝ}
    {d p : ℕ} (hf : f.IsHomogeneous d) (hp : Even p) (hp0 : p ≠ 0)
    (hpos : ∀ x : σ → ℝ, x ≠ 0 → 0 < eval x (expand p f)) :
    ∀ᶠ N in atTop, IsSumSq ((∑ i, X i ^ p) ^ N * expand p f) := by
  rw [forall_pos_eval_expand_iff hp hp0] at hpos
  have hsimplex (x : σ → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) : 0 < eval x f :=
    hpos x hx0 fun h ↦ by simp [h] at hx1
  filter_upwards [hf.eventually_coeff_sum_X_pow_mul_pos hsimplex] with N hN
  have hexp : (∑ i, X i ^ p : MvPolynomial σ ℝ) ^ N * expand p f =
      expand p ((∑ i, X i) ^ N * f) := by
    simp [map_sum]
  rw [hexp]
  refine isSumSq_expand hp fun β ↦ (IsSquare.of_nonneg ?_).isSumSq
  by_cases hβ : β.degree = N + d
  · exact (hN β hβ).le
  · have hhom : ((∑ i, X i : MvPolynomial σ ℝ) ^ N * f).IsHomogeneous (1 * N + d) :=
      ((IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_X ℝ i).pow N).mul hf
    rw [hhom.coeff_eq_zero (by rwa [one_mul])]

end MvPolynomial
