/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.IsIntegral
import TauCeti.Analysis.Complex.AlgebraicReIm
import TauCeti.NumberTheory.Height.FiniteOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights of the real and imaginary parts of an algebraic number

The real and imaginary parts of an algebraic complex number $`x` are real algebraic numbers
({name}`Complex.isAlgebraic_re`, {name}`Complex.isAlgebraic_im`, in
{module}`TauCeti.Analysis.Complex.AlgebraicReIm`). Their absolute logarithmic heights are controlled
by that of $`x`: $`h(\operatorname{Re} x) \le 2 h(x) + 2 \log 2` and
$`h(\operatorname{Im} x) \le 2 h(x) + 2 \log 2`. Together with the degree bounds
{name}`Complex.natDegree_minpoly_re_le` and {name}`Complex.natDegree_minpoly_im_le` of the same
file, these let a point of $`\mathbb{C}^n` with algebraic coordinates be measured through the real
point of $`\mathbb{R}^{2n}` formed by the real and imaginary parts of its coordinates, at the cost
of a bounded change of height and degree, as in counting arguments for algebraic points on definable
sets.

The height bounds come from $`\operatorname{Re} x = (x + \operatorname{conj}(x)) / 2` and
$`\operatorname{Im} x = (x - \operatorname{conj}(x)) / (2 i)`, since complex conjugation preserves
absolute heights, together with the absolute bounds {name}`NumberField.absLogHeight₁_add_le` and
{name}`NumberField.absLogHeight₁_mul_le`.

## Main results

* {forward}`Complex.absLogHeight₁_re_le`, {forward}`Complex.absLogHeight₁_im_le`: the height bounds.

## References

* B. Conrad, _Chow's K/k-image and K/k-trace, and the Lang–Néron theorem_, Enseign. Math. 52
  (2006), §9, for the height inequalities.
* J. Tsimerman, _The André–Oort conjecture for $`A_g`_, Ann. of Math. 187 (2018), §6.2, for the
  passage to real and imaginary parts in point counting.
-/

public section

open ComplexConjugate NumberField

namespace Complex

/-- *Height of the real part.* The real part of an algebraic complex number {lean}`x` has absolute
logarithmic height at most $`2 h(x) + 2 \log 2`. -/
theorem absLogHeight₁_re_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    absLogHeight₁ x.re ≤ 2 * absLogHeight₁ x + 2 * Real.log 2 := by
  have hc : IsAlgebraic ℚ (conj x) := isAlgebraic_conj hx
  have h2 : IsAlgebraic ℚ (2 : ℂ) := isAlgebraic_algebraMap (2 : ℚ)
  have h₁ := absLogHeight₁_add_le hx hc
  have h₂ := absLogHeight₁_mul_le (hx.add hc) h2.inv
  rw [← absLogHeight₁_map ofRealHom, ofRealHom_eq_coe, re_eq_add_conj, div_eq_mul_inv]
  rw [absLogHeight₁_inv, absLogHeight₁_ofNat] at h₂
  rw [absLogHeight₁_map] at h₁
  linarith

/-- *Height of the imaginary part.* The imaginary part of an algebraic complex number {lean}`x` has
absolute logarithmic height at most $`2 h(x) + 2 \log 2`. -/
theorem absLogHeight₁_im_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    absLogHeight₁ x.im ≤ 2 * absLogHeight₁ x + 2 * Real.log 2 := by
  have hc : IsAlgebraic ℚ (conj x) := isAlgebraic_conj hx
  have h2 : IsAlgebraic ℚ (2 : ℂ) := isAlgebraic_algebraMap (2 : ℚ)
  have hI : IsAlgebraic ℚ I := (isIntegral_I ℚ).isAlgebraic
  -- `i` is a root of unity, so it has height zero by Kronecker's criterion.
  have hI₀ : absLogHeight₁ I = 0 := (absLogHeight₁_eq_zero_iff (isIntegral_I ℚ)).mpr
    (.inr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, I_pow_four⟩))
  have h₁ := absLogHeight₁_sub_le hx hc
  have h₂ := absLogHeight₁_mul_le (hx.sub hc) (h2.mul hI).inv
  have h₃ := absLogHeight₁_mul_le h2 hI
  rw [← absLogHeight₁_map ofRealHom, ofRealHom_eq_coe, im_eq_sub_conj, div_eq_mul_inv]
  rw [absLogHeight₁_inv] at h₂
  rw [absLogHeight₁_map] at h₁
  rw [absLogHeight₁_ofNat, hI₀] at h₃
  linarith

end Complex
