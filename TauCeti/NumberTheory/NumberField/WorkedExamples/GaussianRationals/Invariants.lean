/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Index.Basic
public import TauCeti.NumberTheory.NumberField.IntrinsicLabel
public import TauCeti.NumberTheory.NumberField.Monogenic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of $`\mathbb{Q}(i)`

For $`K` generated over $`\mathbb{Q}` by an algebraic integer $`\theta` with
$`\operatorname{minpoly}(\mathbb{Z}, \theta) = X^2 + 1`: the radicand $`-1` is $`3` modulo $`4`, so
the quadratic-field theory of the radicand presentation applies directly:
$`\mathcal{O} K = \mathbb{Z}[\theta]`, the field is monogenic with index $`1`, and
$`\operatorname{discr}(K) = 4 \cdot (-1) = -4`. The negative radicand rules out real places, so the
signature is $`(0, 1)` and the intrinsic label prefix is $`2.0.4`. The discriminant is below the
quadratic Minkowski threshold, so $`\mathcal{O} K` is a principal ideal domain and the class number
is $`1`.

## Main results

* {forward}`TauCeti.NumberField.GaussianRationals.adjoin_eq_top`:
  $`\mathcal{O} K = \mathbb{Z}[\theta]`, with
  {forward (full := TauCeti.NumberField.GaussianRationals.index_eq_one)}`index_eq_one` and
  {forward (full := TauCeti.NumberField.GaussianRationals.isMonogenic)}`isMonogenic`.
* {forward}`TauCeti.NumberField.GaussianRationals.discr_eq_neg_four`:
  $`\operatorname{discr}(K) = -4`.
* {forward}`TauCeti.NumberField.GaussianRationals.isTotallyComplex`,
  {forward (full := TauCeti.NumberField.GaussianRationals.nrRealPlaces_eq_zero)}`nrRealPlaces_eq_zero`,
  {forward (full := TauCeti.NumberField.GaussianRationals.nrComplexPlaces_eq_one)}`nrComplexPlaces_eq_one`:
  the field is totally complex, of signature $`(0, 1)`;
  {forward (full := TauCeti.NumberField.GaussianRationals.hasLMFDBIntrinsicLabel)}`hasLMFDBIntrinsicLabel`:
  the intrinsic label prefix is $`2.0.4`.
* {forward}`TauCeti.NumberField.GaussianRationals.isPrincipalIdealRing`,
  {forward (full := TauCeti.NumberField.GaussianRationals.classNumber_eq_one)}`classNumber_eq_one`:
  $`\mathcal{O} K` is a principal ideal domain, by Mathlib's Minkowski criterion.
-/

public section

open Polynomial NumberField NumberField.InfinitePlace
open scoped NumberField

namespace TauCeti.NumberField.GaussianRationals

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- *The ring of integers of $`\mathbb{Q}(i)` is $`\mathbb{Z}[\theta]`*: the radicand $`-1` is not
$`1` modulo $`4`. -/
@[simp]
theorem adjoin_eq_top (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Algebra.adjoin ℤ {θ} = ⊤ :=
  adjoin_gen_eq_top_of_mod_four_ne_one (minpoly_eq_X_sq_sub_C hmin) hgen
    isUnit_one.neg.squarefree (by decide)

/-- The generator {lean}`θ` has index $`1` in the full ring of integers. -/
@[simp]
theorem index_eq_one (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    IntegralPrimitiveElement.index (⟨θ, hgen⟩ : IntegralPrimitiveElement K) = 1 := by
  have h : IntegralPrimitiveElement.adjoin (⟨θ, hgen⟩ : IntegralPrimitiveElement K) = ⊤ :=
    (IntegralPrimitiveElement.adjoin_def _).trans (adjoin_eq_top hmin hgen)
  exact (IntegralPrimitiveElement.index_eq_one_iff _).mpr h

/-- $`\mathbb{Q}(i)` is monogenic, generated integrally by {lean}`θ`. -/
theorem isMonogenic (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : IsMonogenic K :=
  isMonogenic_of_mod_four_ne_one (minpoly_eq_X_sq_sub_C hmin) hgen isUnit_one.neg.squarefree
    (by decide)

/-- *The discriminant of $`\mathbb{Q}(i)` is $`-4`.* -/
theorem discr_eq_neg_four (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : NumberField.discr K = -4 := by
  rw [discr_eq_four_mul_of_mod_four_ne_one (minpoly_eq_X_sq_sub_C hmin) hgen
    isUnit_one.neg.squarefree (by decide)]
  norm_num

/-- $`\mathbb{Q}(i)` has exactly one complex place: its discriminant $`-4` is negative. -/
theorem nrComplexPlaces_eq_one (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : nrComplexPlaces K = 1 :=
  InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero
    (by rw [discr_eq_neg_four hmin hgen]; decide) (by rw [finrank_eq_two hmin hgen]; decide)

omit [NumberField K] in
/-- A field containing a square root of $`-1` is totally complex. -/
theorem isTotallyComplex (hmin : minpoly ℤ θ = X ^ 2 + 1) : IsTotallyComplex K := by
  have hsq : (θ : K) ^ 2 = -1 := by exact_mod_cast sq_eq_neg_one hmin
  -- every place gives an embedding, so `K` has characteristic zero
  refine ⟨fun w ↦ ?_⟩
  have : CharZero K := RingHom.charZero w.embedding
  exact (isTotallyComplex_of_sq_ratCast_of_neg (x := (θ : K)) (r := (-1 : ℚ))
    (by rw [hsq, map_neg, map_one]) (by norm_num)).isComplex w

/-- A number field containing a square root of $`-1` has no real place. -/
theorem nrRealPlaces_eq_zero (hmin : minpoly ℤ θ = X ^ 2 + 1) : nrRealPlaces K = 0 :=
  nrRealPlaces_eq_zero_iff.mpr (isTotallyComplex hmin)

/-- The intrinsic label prefix of $`\mathbb{Q}(i)` is $`2.0.4`. -/
theorem hasLMFDBIntrinsicLabel (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : HasLMFDBIntrinsicLabel K 2 0 4 := by
  rw [hasLMFDBIntrinsicLabel_iff]
  refine ⟨finrank_eq_two hmin hgen, nrRealPlaces_eq_zero hmin, ?_⟩
  rw [discr_eq_neg_four hmin hgen]
  norm_num


/-- *$`\mathbb{Z}[i]` is a principal ideal domain*: the discriminant $`-4` is below the quadratic
Minkowski threshold $`9` of {name}`isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine`.
-/
theorem isPrincipalIdealRing (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : IsPrincipalIdealRing (𝓞 K) :=
  isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine (finrank_eq_two hmin hgen)
    (by rw [discr_eq_neg_four hmin hgen]; norm_num)

/-- The class number of $`\mathbb{Q}(i)` is $`1`. -/
theorem classNumber_eq_one (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : classNumber K = 1 :=
  classNumber_eq_one_iff.mpr (isPrincipalIdealRing hmin hgen)

end TauCeti.NumberField.GaussianRationals
