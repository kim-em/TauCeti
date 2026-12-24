/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Different.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.AlmostEverywhere
import scripts.DocRoles

set_option doc.verso true

/-!
# The different divisor of a finite separable extension

Let $`F' / k'` be an extension of the algebraic function field $`F / k` with $`F' / F` finite and
separable.  The different exponent $`d(P' \mid P)` of
{module}`TauCeti.FieldTheory.FunctionField.Different.Basic` vanishes at all but finitely many places
of $`F'`, so the formal sum

$`\operatorname{Diff}(F'/F) = \sum_{P'} d(P' \mid P) \cdot P'`

is a divisor of $`F' / k'` — the *different divisor* (Stichtenoth, Definition 3.4.3 and
Remark 3.4.4).  It is effective, its support is exactly the set of ramified places, and Dedekind's
different theorem reads on it as $`e(P' \mid P) \le \operatorname{Diff}(F'/F)(P') + 1`.

## The finiteness

Fix once and for all an $`F`-basis $`b` of $`F'`. At a place $`P` of $`F / k` at which every $`b_i`
is integral and at which the discriminant $`\operatorname{disc}(b) \in F` is a unit, the
complementary module of the local model $`\mathcal{O}_P \subseteq \mathcal{O}'_P` is
$`\mathcal{O}'_P` itself: Mathlib's {name}`isIntegral_discr_mul_of_mem_traceDual` makes
$`\operatorname{disc}(b) \cdot x` integral for every $`x` of the trace dual, and dividing by the
unit $`\operatorname{disc}(b)` puts $`x` back in $`\mathcal{O}'_P`. So the different ideal of the
local model is the unit ideal and $`d(P' \mid P) = 0` for every $`P'` over $`P`.

Both exceptional conditions hold at only finitely many $`P`: the first because a fixed element of
$`F'` is integral at almost every place ({name}`TauCeti.Place.finite_setOf_not_isIntegral`), the
second because $`\operatorname{disc}(b)` is a nonzero element of $`F` and so has finitely many zeros
and poles ({name}`TauCeti.Place.finite_setOf_ord_ne_zero`). Each of the finitely many exceptional
places carries finitely many places of $`F'` ({name}`TauCeti.Place.finite_setOf_restrict_eq`), which
bounds the support.

No local integral basis is needed for this, only integrality of the vectors of one fixed global
basis: the discriminant estimate bounds the trace dual of $`\mathcal{O}'_P` by
$`\operatorname{disc}(b)^{-1} \cdot \mathcal{O}'_P` for any integral spanning family, and once
$`\operatorname{disc}(b)` is a unit at $`P` that bound already forces equality, whether or not $`b`
happens to be an $`\mathcal{O}_P`-basis of $`\mathcal{O}'_P`.

## Main definitions

* {forward}`TauCeti.Divisor.different`: the different divisor $`\operatorname{Diff}(F'/F)`.

## Main results

* {forward}`TauCeti.Place.finite_setOf_differentExponent_ne_zero` and
  {forward}`TauCeti.Place.finite_setOf_exists_differentExponent_ne_zero`: the different exponent
  vanishes at all but finitely many places of $`F'`, and only finitely many places of $`F` ramify.
* {forward}`TauCeti.Place.finite_setOf_ramificationIdx_ne_one`: only finitely many places of $`F'`
  have ramification index other than one.
* {forward}`TauCeti.Divisor.different_nonneg`: the different divisor is effective (Stichtenoth,
  Remark 3.4.4).
* {forward}`TauCeti.Divisor.mem_support_different_iff_not_isUnramifiedAt`: its support is the set of
  ramified places (Stichtenoth, Corollary 3.5.5).

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Definition 3.4.3, Remark 3.4.4 and Corollary 3.5.5.
-/

public section

open Module

open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace TauCeti

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [FiniteDimensional F F'] [Algebra.IsSeparable F F']

namespace Place

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

section Finiteness

variable (k F)

/-- *The different exponent vanishes at all but finitely many places* of $`F' / k'`
(Stichtenoth, Proposition 3.4.2 and Definition 3.4.3).  This is what makes the different divisor
a divisor. -/
theorem finite_setOf_differentExponent_ne_zero (hF : IsFunctionField k F) :
    {P' : Place k' F' | differentExponent k F P' ≠ 0}.Finite := by
  classical
  set b : Basis (Fin (finrank F F')) F F' := finBasis F F'
  set bad : Set (Place k F) :=
    {P | P.ord (Algebra.discr F b) ≠ 0} ∪ ⋃ i, {P | ¬ IsIntegral P.integers (b i)} with hbaddef
  have hbad : bad.Finite :=
    (finite_setOf_ord_ne_zero hF _).union (Set.finite_iUnion fun i ↦
      finite_setOf_not_isIntegral hF (b i) (IsIntegral.of_finite F (b i)))
  refine (hbad.biUnion fun P _ ↦ finite_setOf_restrict_eq (k' := k') (F' := F') k F P).subset ?_
  intro Q hQ
  rw [Set.mem_iUnion₂]
  refine ⟨Q.restrict k F, ?_, rfl⟩
  by_contra hmem
  simp only [hbaddef, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not,
    not_exists] at hmem
  exact hQ (differentExponent_eq_zero_of_ord_discr_eq_zero k F Q hmem.2 hmem.1)

/-- *Almost every place of {lean}`F` is unramified in {lean}`F'`*: only finitely many places of
$`F / k` carry an extension with nonzero different exponent. This is the downstairs form of the
finiteness, the one a sum over the ramified places of {lean}`F` runs on. -/
theorem finite_setOf_exists_differentExponent_ne_zero (hF : IsFunctionField k F) :
    {P : Place k F | ∃ P' : Place k' F',
      P'.restrict k F = P ∧ differentExponent k F P' ≠ 0}.Finite := by
  have himg := (finite_setOf_differentExponent_ne_zero (k' := k') (F' := F') k F hF).image
    (fun P' : Place k' F' ↦ P'.restrict k F)
  have hsub : {P : Place k F | ∃ P' : Place k' F',
      P'.restrict k F = P ∧ differentExponent k F P' ≠ 0}
      ⊆ (fun P' : Place k' F' ↦ P'.restrict k F) '' {P' | differentExponent k F P' ≠ 0} := by
    rintro P ⟨P', hres, hne⟩
    exact ⟨P', hne, hres⟩
  exact himg.subset hsub

/-- *Almost every place of {lean}`F'` is unramified over {lean}`F`*: only finitely many places of
{lean}`F'` have ramification index other than one, since $`e(P' \mid P) \le d(P' \mid P) + 1` by
Dedekind's different theorem. -/
theorem finite_setOf_ramificationIdx_ne_one (hF : IsFunctionField k F) :
    {P' : Place k' F' | ramificationIdx F P' ≠ 1}.Finite :=
  (finite_setOf_differentExponent_ne_zero k F hF).subset fun P' hP' hd ↦ hP' <| by
    have := ramificationIdx_le_differentExponent_add_one k F P'
    have := ramificationIdx_pos F P'
    omega

end Finiteness

end Place

namespace Divisor

open AlgebraicGeometry

variable (k' F') (hF : IsFunctionField k F)

/-- *The different divisor* $`\operatorname{Diff}(F'/F) = \sum_{P'} d(P' \mid P) \cdot P'` of a
finite separable extension $`F' / F` of an algebraic function field (Stichtenoth, Definition 3.4.3).
-/
noncomputable def different : Divisor k' F' :=
  Finsupp.ofSupportFinite (fun P' ↦ (Place.differentExponent k F P' : ℤ))
    ((Place.finite_setOf_differentExponent_ne_zero (k' := k') (F' := F') k F hF).subset
      fun _ hP' ↦ by simpa using hP')

/-- The coefficient of {lean}`P'` in the different divisor is the different exponent
$`d(P' \mid P)`. -/
@[simp]
theorem coeff_different (P' : Place k' F') :
    (different k' F' hF).coeff P' = Place.differentExponent k F P' :=
  (rfl)

/-- A place lies in the support of the different divisor exactly when its different exponent is
nonzero. -/
theorem mem_support_different_iff {P' : Place k' F'} :
    P' ∈ (different k' F' hF).support ↔ Place.differentExponent k F P' ≠ 0 := by
  rw [WeilDivisor.mem_support_iff, coeff_different, ne_eq, Nat.cast_eq_zero]

/-- *The different divisor is effective* (Stichtenoth, Remark 3.4.4). -/
theorem different_nonneg : 0 ≤ different k' F' hF := by
  refine (WeilDivisor.nonneg_iff _).mpr fun P' ↦ ?_
  rw [coeff_different]
  exact Int.natCast_nonneg _

/-- The different divisor has nonnegative degree, the input the Hurwitz genus formula reads it
through. -/
theorem degree_different_nonneg : 0 ≤ degree (different k' F' hF) :=
  degree_nonneg (different_nonneg k' F' hF)

/-- *The support of the different divisor is the set of ramified places* (Stichtenoth,
Corollary 3.5.5), ramification being read in Mathlib's {name}`Algebra.IsUnramifiedAt` sense at the
centre of {lean}`P'` on the local model, which asks for a separable residue extension as well as
$`e(P' \mid P) = 1`. -/
theorem mem_support_different_iff_not_isUnramifiedAt {P' : Place k' F'} :
    P' ∈ (different k' F' hF).support ↔ ¬ Algebra.IsUnramifiedAt ((P'.restrict k F).integers)
      (Place.centerIntegralClosure k F P').asIdeal := by
  rw [mem_support_different_iff, ne_eq, Place.differentExponent_eq_zero_iff]

/-- *A ramified place lies in the support of the different divisor*, with no hypothesis on the
residue extension (Stichtenoth, Corollary 3.5.5). -/
theorem mem_support_different_of_one_lt_ramificationIdx {P' : Place k' F'}
    (h : 1 < Place.ramificationIdx F P') : P' ∈ (different k' F' hF).support :=
  (mem_support_different_iff k' F' hF).mpr
    (Place.differentExponent_pos_of_one_lt_ramificationIdx k F P' h).ne'

/-- *Dedekind's different theorem* (Stichtenoth, Theorem 3.5.1(a)) at the level of divisors: the
coefficient of {lean}`P'` in $`\operatorname{Diff}(F'/F)` is at least $`e(P' \mid P) - 1`, stated
without subtraction. -/
theorem ramificationIdx_le_coeff_different_add_one (P' : Place k' F') :
    (Place.ramificationIdx F P' : ℤ) ≤ (different k' F' hF).coeff P' + 1 := by
  rw [coeff_different]
  exact_mod_cast Place.ramificationIdx_le_differentExponent_add_one k F P'

/-- *The different divisor vanishes exactly when no place of {lean}`F'` ramifies.* -/
theorem different_eq_zero_iff :
    different k' F' hF = 0 ↔ ∀ P' : Place k' F', Place.differentExponent k F P' = 0 := by
  refine ⟨fun h P' ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (fun D ↦ WeilDivisor.coeff D P') h
  · ext P'
    simpa using h P'

end Divisor

end TauCeti
