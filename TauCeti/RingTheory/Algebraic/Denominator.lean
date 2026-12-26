/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Denominator
public import Mathlib.RingTheory.Localization.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Denominators of integral elements

The _denominator_ {name}`Algebra.natDenominator` $`x` of an element $`x` of a commutative ring is
the absolute value of a generator of the ideal of integers $`n` with $`n \cdot x` integral over
$`\mathbb{Z}` ({name}`Algebra.natDenominator_dvd_iff`); it is $`0` when $`x` is transcendental over
$`\mathbb{Z}`. The denominator of $`x` is $`1` exactly when $`x` is itself integral over
$`\mathbb{Z}` ({forward}`Algebra.natDenominator_eq_one_iff`), that is, when every integer multiple
of $`x` is integral over $`\mathbb{Z}`. In a $`\mathbb{Q}`-algebra, an element algebraic over
$`\mathbb{Q}` is algebraic over $`\mathbb{Z}`, so it has a nonzero denominator
({forward}`Algebra.natDenominator_ne_zero_of_isAlgebraic_rat`), and the denominator of a
transcendental element is $`0`: over any commutative ring the denominator is nonzero exactly for
elements algebraic over $`\mathbb{Z}` ({forward}`Algebra.natDenominator_ne_zero_iff_isAlgebraic`),
and in a $`\mathbb{Q}`-algebra exactly for elements algebraic over $`\mathbb{Q}`
({forward}`Algebra.natDenominator_ne_zero_iff_isAlgebraic_rat`).

## Main results

* {forward}`Algebra.natDenominator_eq_one_iff`: $`\operatorname{natDenominator}(x) = 1` iff $`x` is
  integral over $`\mathbb{Z}`.
* {forward}`Algebra.natDenominator_ne_zero_of_isAlgebraic_rat`: the denominator of an element of a
  $`\mathbb{Q}`-algebra that is algebraic over $`\mathbb{Q}` is nonzero.
* {forward}`Algebra.natDenominator_ne_zero_iff_isAlgebraic`: the denominator of $`x` is nonzero
  exactly when $`x` is algebraic over $`\mathbb{Z}`.
* {forward}`Algebra.natDenominator_ne_zero_iff_isAlgebraic_rat`: in a $`\mathbb{Q}`-algebra, the
  denominator of $`x` is nonzero exactly when $`x` is algebraic over $`\mathbb{Q}`.
* {forward}`Algebra.exists_pos_nat_mul_isIntegral`: a finite set of elements algebraic over
  $`\mathbb{Q}` admits a common positive natural-number denominator making all products integral
  over $`\mathbb{Z}`.
-/

public section

namespace Algebra

/-- The denominator of {lean}`x` is one exactly when {lean}`x` is integral over $`\mathbb{Z}`: then
every integer multiple of {lean}`x` is integral over $`\mathbb{Z}`. -/
@[simp]
theorem natDenominator_eq_one_iff {S : Type*} [CommRing S] {x : S} :
    natDenominator x = 1 ↔ IsIntegral ℤ x := by
  rw [← Nat.dvd_one, natDenominator_dvd_iff, one_smul]

/-- The denominator of {lean}`x` is nonzero when {lean}`x` is algebraic over $`\mathbb{Q}`: in a
$`\mathbb{Q}`-algebra, being algebraic over $`\mathbb{Q}` and being algebraic over $`\mathbb{Z}` are
equivalent. -/
theorem natDenominator_ne_zero_of_isAlgebraic_rat {S : Type*} [CommRing S] [Algebra ℚ S] {x : S}
    (hx : IsAlgebraic ℚ x) : natDenominator x ≠ 0 :=
  IsAlgebraic.natDenominator_ne_zero ((IsFractionRing.isAlgebraic_iff ℤ ℚ S).2 hx)

/-- The denominator of {lean}`x` is nonzero exactly when {lean}`x` is algebraic over $`\mathbb{Z}`;
a transcendental element has denominator $`0`. -/
theorem natDenominator_ne_zero_iff_isAlgebraic {S : Type*} [CommRing S] {x : S} :
    natDenominator x ≠ 0 ↔ IsAlgebraic ℤ x := by
  refine ⟨fun h ↦ ?_, IsAlgebraic.natDenominator_ne_zero⟩
  have hint : IsIntegral ℤ ((natDenominator x : ℤ) • x) := by
    simpa only [natCast_zsmul] using isIntegral_natDenominator_smul x
  exact hint.isAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast h))

/-- In a $`\mathbb{Q}`-algebra, the denominator of {lean}`x` is nonzero exactly when {lean}`x` is
algebraic over $`\mathbb{Q}`. -/
theorem natDenominator_ne_zero_iff_isAlgebraic_rat {S : Type*} [CommRing S] [Algebra ℚ S] {x : S} :
    natDenominator x ≠ 0 ↔ IsAlgebraic ℚ x :=
  natDenominator_ne_zero_iff_isAlgebraic.trans (IsFractionRing.isAlgebraic_iff ℤ ℚ S)

/-- Given a finite subset {lean}`T` of a $`\mathbb{Q}`-algebra whose elements are algebraic over
$`\mathbb{Q}`, there exists a positive natural number $`M` such that $`M \cdot x` is integral over
$`\mathbb{Z}` for every $`x \in T`. -/
theorem exists_pos_nat_mul_isIntegral {S : Type*} [CommRing S] [Algebra ℚ S] (T : Finset S)
    (hT : ∀ x ∈ T, IsAlgebraic ℚ x) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ T, IsIntegral ℤ ((M : S) * x) := by
  refine ⟨∏ x ∈ T, natDenominator x, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun x hx ↦
    natDenominator_ne_zero_of_isAlgebraic_rat (hT x hx)), fun x hx ↦ ?_⟩
  simpa [nsmul_eq_mul] using natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ hx)

end Algebra
