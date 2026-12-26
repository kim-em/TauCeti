/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing of resultants under specialization

For polynomials $`f` and $`g` over a commutative ring $`A`, of degrees at most $`m` and $`n` with
$`m + n \ge 1`, and a ring homomorphism $`\varphi` from $`A` to $`K` into an algebraically closed
field, $`\varphi (\operatorname{Res}_{m,n}(f, g)) = 0` exactly when either the coefficients of $`f`
at $`m` and of $`g` at $`n` both vanish under $`\varphi`, or the specialized polynomials $`f` mapped
along $`\varphi` by {name}`Polynomial.map` and $`g` mapped along $`\varphi` by
{name}`Polynomial.map` have a common root in $`K`. At the actual degrees $`m = \deg f` and
$`n = \deg g` the two coefficients are the leading coefficients. This is the form in which
resultants eliminate a variable: with $`\varphi` the evaluation of the remaining variables at a
point, it is the extension theorem for two polynomials.

## Main results

* {forward}`Polynomial.resultant_eq_zero_iff_of_isAlgClosed`: over an algebraically closed field,
  $`\operatorname{Res}_{m,n}(f, g) = 0` if and only if
  $`\operatorname{coeff}(f, m) = \operatorname{coeff}(g, n) = 0` or $`f` and $`g` have a common
  root.
* {forward}`Polynomial.map_resultant_eq_zero_iff`: the same criterion after a specialization
  $`\varphi` from $`A` to $`K` into an algebraically closed field.
* {forward}`MvPolynomial.eval_resultant_finSuccEquiv_eq_zero_iff`: the extension theorem. For
  multivariate polynomials $`f`, $`g` over an algebraically closed field, viewed as polynomials in
  the variable $`x_0` by {name}`MvPolynomial.finSuccEquiv`, one of them of positive degree in
  $`x_0`, their resultant in $`x_0` vanishes at a point $`c` exactly when both leading coefficients
  in $`x_0` vanish at $`c` or $`f` and $`g` have a common zero $`(a, c)`.

The formal degrees matter in two ways. Without $`\deg f \le m` the criterion fails, because
$`\operatorname{Res}_{m,n}` only reads the coefficients of $`f` up to index $`m`. And at
$`m = n = 0` the resultant is $`1`, while both coefficients at $`0` may vanish.

Over an algebraically closed field the criterion is the one for binary forms,
{name}`MvPolynomial.IsHomogeneous.binaryResultant_eq_zero_iff`, applied to the homogenizations of
$`f` and $`g` in degrees $`m` and $`n` through {name}`Polynomial.binaryResultant_homogenize`: the
common zero at infinity $`[1 : 0]` is the vanishing of both coefficients at the formal degrees, and
a common zero $`[a : 1]` is a common root $`a`.

## References

* D. Cox, J. Little, D. O'Shea, _Ideals, Varieties, and Algorithms_, 4th ed., Springer, 2015,
  Chapter 3, §6, Proposition 6, p. 167, and Corollary 7, p. 168.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, for $`\deg f \le m` and $`\deg g \le n` with $`m + n \ge 1`,
the resultant $`\operatorname{Res}_{m,n}(f, g)` vanishes if and only if the coefficients of
{lean}`f` at {lean}`m` and of {lean}`g` at {lean}`n` both vanish, or {lean}`f` and {lean}`g` have a
common root. -/
theorem resultant_eq_zero_iff_of_isAlgClosed {f g : K[X]} {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : 0 < m ∨ 0 < n) :
    resultant f g m n = 0 ↔
      (f.coeff m = 0 ∧ g.coeff n = 0) ∨ ∃ a : K, f.eval a = 0 ∧ g.eval a = 0 := by
  -- Homogenize and apply the criterion for binary forms: a common zero with second coordinate
  -- `0` is the vanishing of both coefficients, any other one is a common root.
  rw [← binaryResultant_homogenize, (isHomogeneous_homogenize f).binaryResultant_eq_zero_iff K
    (isHomogeneous_homogenize g) (by lia)]
  constructor
  · rintro ⟨x, hx, hfx, hgx⟩
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h0 ↦ hx <| by ext i; fin_cases i <;> simp [h0, h1]
      rw [aeval_homogenize_of_eq_zero _ _ _ h1] at hfx hgx
      exact Or.inl ⟨by simpa [h0] using hfx, by simpa [h0] using hgx⟩
    · rw [aeval_homogenize hf _ h1] at hfx
      rw [aeval_homogenize hg _ h1] at hgx
      exact Or.inr ⟨x 0 / x 1, by simpa [h1] using hfx, by simpa [h1] using hgx⟩
  · rintro (⟨hfm, hgn⟩ | ⟨a, hfa, hga⟩)
    · exact ⟨![1, 0], by simp [funext_iff], by simp [hfm], by simp [hgn]⟩
    · refine ⟨![a, 1], by simp [funext_iff], ?_, ?_⟩
      · rw [aeval_homogenize hf _ (by simp)]
        simp [hfa]
      · rw [aeval_homogenize hg _ (by simp)]
        simp [hga]

/-- *Resultants under specialization.* For $`f, g` over a commutative ring {lean}`A` with
$`\deg f \le m` and $`\deg g \le n`, $`m + n \ge 1`, and a ring homomorphism {lean}`φ : A →+* K`
into an algebraically closed field, $`\varphi (\operatorname{Res}_{m,n}(f, g)) = 0` if and only if
the coefficients of {lean}`f` at {lean}`m` and of {lean}`g` at {lean}`n` both vanish under
{lean}`φ`, or the specialized polynomials have a common root in {lean}`K`. -/
theorem map_resultant_eq_zero_iff {A : Type*} [CommRing A] (φ : A →+* K) {f g : A[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hmn : 0 < m ∨ 0 < n) :
    φ (resultant f g m n) = 0 ↔
      (φ (f.coeff m) = 0 ∧ φ (g.coeff n) = 0) ∨
        ∃ a : K, (f.map φ).eval a = 0 ∧ (g.map φ).eval a = 0 := by
  rw [← resultant_map_map, resultant_eq_zero_iff_of_isAlgClosed (natDegree_map_le.trans hf)
    (natDegree_map_le.trans hg) hmn, coeff_map, coeff_map]

end Polynomial

namespace MvPolynomial

open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- *The extension theorem for two polynomials.* Over an algebraically closed field, view
$`f, g \in K[x_0, \ldots, x_n]` as polynomials in $`x_0` by {name}`MvPolynomial.finSuccEquiv`, and
suppose one of them has positive degree in $`x_0`. Their resultant in $`x_0` vanishes at
$`c \in K^n` if and only if both leading coefficients in $`x_0` vanish at {lean}`c`, or {lean}`f`
and {lean}`g` have a common zero $`(a, c)`. -/
theorem eval_resultant_finSuccEquiv_eq_zero_iff {f g : MvPolynomial (Fin (n + 1)) K}
    (hfg : 0 < f.degreeOf 0 ∨ 0 < g.degreeOf 0) (c : Fin n → K) :
    eval c (resultant (finSuccEquiv K n f) (finSuccEquiv K n g)) = 0 ↔
      (eval c (finSuccEquiv K n f).leadingCoeff = 0 ∧
          eval c (finSuccEquiv K n g).leadingCoeff = 0) ∨
        ∃ a : K, eval (Fin.cons a c) f = 0 ∧ eval (Fin.cons a c) g = 0 := by
  rw [map_resultant_eq_zero_iff (eval c) le_rfl le_rfl (by simpa [natDegree_finSuccEquiv])]
  simp [eval_eq_eval_mv_eval']

end MvPolynomial
