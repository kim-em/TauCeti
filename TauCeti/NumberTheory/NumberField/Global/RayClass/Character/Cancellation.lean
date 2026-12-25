/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Sum
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.DegreeOne
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.PartialSums
import scripts.DocRoles

set_option doc.verso true

/-!
# Cancellation for the ideal weight of a ray class character

The ideal partial sums of the unitary weight
{name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight)}`RayClassCharacter.toUnitaryIdealWeight`
of a ray class character $`\chi` of $`\mathfrak{m}` are the character sums
$`\operatorname{rayClassCharacterPartialSum}(\mathfrak{m}, \chi)`: the weight vanishes on the ideals
that are not prime to $`\mathfrak{m}` and is $`\chi` of the ray class on the others. For a
nontrivial character those sums are $`O(x^{1 - 1 / [K : \mathbb{Q}]})`, which is the cancellation
hypothesis {name}`TauCeti.HasCancellation` of the Arithmetic Dirichlet Series library. Through
{name}`TauCeti.differentiableOn_continuedLFunctionOfWeight` it continues the L-series of a
nontrivial ray class character holomorphically to $`\operatorname{Re} s > 1 - 1 / [K : \mathbb{Q}]`,
a half-plane containing the line $`\operatorname{Re} s = 1`.

Furthermore, {name}`TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight` of χ
is periodic of period the absolute norm ({name}`Ideal.absNorm`) of the finite part of
$`\mathfrak{m}` on the principal ideals $`(k : \mathcal{O} K)` for $`k \ge 1`
({name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_span_natCast_add_absNorm)}`RayClassCharacter.toMultiplicativeIdealWeight_span_natCast_add_absNorm`).
Combining
{forward (full := TauCeti.GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight)}`hasCancellation_toUnitaryIdealWeight`
with {name}`TauCeti.HasCancellation.normTwist_of_periodic_span_natCast` therefore gives cancellation
for every purely imaginary norm twist of a nontrivial ray class character in every degree
$`[K : \mathbb{Q}] \ge 1`, while the trivial character and its imaginary norm twists never cancel.

## Main results

* {forward}`TauCeti.GlobalNumberFields.RayClassCharacter.idealSummatory_toUnitaryIdealWeight`: the
  ideal partial sums of the weight are the character sums.
* {forward}`TauCeti.GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight_iff`
  and
  {forward}`TauCeti.GlobalNumberFields.RayClassCharacter.hasCancellation_normTwist_toUnitaryIdealWeight_iff`:
  the weight of $`\chi`, and any purely imaginary norm twist of it, has cancellation if and only if
  $`\chi \ne 1`.

## Implementation notes

The reindexing proof of
{forward (full := TauCeti.GlobalNumberFields.RayClassCharacter.idealSummatory_toUnitaryIdealWeight)}`idealSummatory_toUnitaryIdealWeight`
is adapted from the private lemma on the ideal partial sums of the restricted Galois character
unitary weight, formerly in
{module -checked}`TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Cancellation`, which
now derives its cancellation from
{forward (full := TauCeti.GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight)}`hasCancellation_toUnitaryIdealWeight`
instead.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §6 and §8.
-/

public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields.RayClassCharacter

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- *The ideal partial sums of a ray class weight are the character sums.* Summing the unitary
weight of {lean}`χ` over the nonzero ideals of norm at most {lean}`x` gives the sum of {lean}`χ`
over the integral ideals prime to {lean}`𝔪` of norm at most {lean}`x`, since the weight vanishes on
the other ideals. -/
theorem idealSummatory_toUnitaryIdealWeight (χ : RayClassCharacter 𝔪) (x : ℝ) :
    idealSummatory K χ.toUnitaryIdealWeight.toIdealArithmeticFunction x =
      rayClassCharacterPartialSum 𝔪 χ x := by
  classical
  have hmem (J : Ideal (𝓞 K)) : J ∈ integralIdealsPrimeTo 𝔪 ↔ J.IsPrimeTo 𝔪.support :=
    NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo
  let e : integralIdealsPrimeTo 𝔪 → (Ideal (𝓞 K))⁰ := fun I ↦
    ⟨I, mem_nonZeroDivisors_of_ne_zero ((hmem I).mp I.property).ne_bot⟩
  have hsum : rayClassCharacterPartialSum 𝔪 χ x =
      ∑ I ∈ normLE (fun I : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (I : Ideal (𝓞 K))) x,
        (χ.onIdeals I : ℂ) := by
    rw [rayClassCharacterPartialSum_def, ← finsum_mem_coe_finset, coe_normLE]
    exact finsum_set_coe_eq_finsum_mem (f := fun I ↦ (χ.onIdeals I : ℂ))
      {I : integralIdealsPrimeTo 𝔪 | Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x}
  -- The ideals prime to `𝔪` embed into the nonzero ideals; off the image the weight is `0`.
  rw [hsum, idealSummatory_apply]
  refine (Finset.sum_of_injOn e (fun I _ J _ h ↦ Subtype.ext (by simpa [e] using h))
    (fun I hI ↦ by simpa [e] using hI) (fun J hJ hJe ↦ ?_) (fun I _ ↦ ?_)).symm
  · have hJ𝔪 : ¬ (J : Ideal (𝓞 K)).IsPrimeTo 𝔪.support :=
      fun hJ𝔪 ↦ hJe ⟨⟨J, (hmem J).mpr hJ𝔪⟩, by simpa using hJ, rfl⟩
    simp [toMultiplicativeIdealWeight_apply_of_not_isPrimeTo χ hJ𝔪]
  · simp [e, toMultiplicativeIdealWeight_apply_of_isPrimeTo χ ((hmem I).mp I.property)]

/-- *Cancellation for a nontrivial ray class character.* The unitary weight of a nontrivial
ray class character has ideal partial sums $`O(x^{1 - 1 / [K : \mathbb{Q}]})`. -/
theorem hasCancellation_toUnitaryIdealWeight {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1) :
    HasCancellation χ.toUnitaryIdealWeight := by
  simpa [hasCancellation_iff_isBigO, idealSummatory_toUnitaryIdealWeight] using
    isBigO_rayClassCharacterPartialSum 𝔪 χ hχ

/-- *Imaginary norm twists of a nontrivial ray class character have cancellation* in every
number-field degree $`[K : \mathbb{Q}] \ge 1`. -/
theorem hasCancellation_normTwist_toUnitaryIdealWeight {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1)
    (z : ℂ) (hz : z.re = 0) :
    HasCancellation (UnitaryIdealWeight.normTwist z hz χ.toUnitaryIdealWeight) :=
  (hasCancellation_toUnitaryIdealWeight hχ).normTwist_of_periodic_span_natCast
    (Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finitePart_ne_bot)
    (fun _ hk ↦ by simpa using χ.toMultiplicativeIdealWeight_span_natCast_add_absNorm hk) z hz

/-- The unitary weight of the trivial ray class character never has cancellation. -/
theorem not_hasCancellation_toUnitaryIdealWeight_one :
    ¬ HasCancellation (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight :=
  not_hasCancellation_of_isTrivialOnGood (by
    rw [val_toUnitaryIdealWeight, toMultiplicativeIdealWeight_one]
    exact MultiplicativeIdealWeight.isTrivialOnGood_ofBadPrimes 𝔪.support.finite_toSet)

/-- No purely imaginary norm twist of the trivial ray class character has cancellation. -/
theorem not_hasCancellation_normTwist_toUnitaryIdealWeight_one (z : ℂ) (hz : z.re = 0) :
    ¬ HasCancellation
      (UnitaryIdealWeight.normTwist z hz (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight) := by
  set u : ℝ := -z.im
  have hz_eq : -((u : ℂ) * Complex.I) = z := by
    apply Complex.ext <;> simp [u, hz]
  have htwist : (UnitaryIdealWeight.normTwist z hz
      (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight).val.IsNormTwistOnGood u := by
    rw [UnitaryIdealWeight.val_normTwist, val_toUnitaryIdealWeight,
      toMultiplicativeIdealWeight_one, ← hz_eq]
    exact MultiplicativeIdealWeight.isNormTwistOnGood_normTwist_ofBadPrimes
      𝔪.support.finite_toSet u
  exact not_hasCancellation_of_isNormTwistOnGood htwist

/-- The unitary weight of {lean}`χ` has cancellation if and only if $`\chi \ne 1`. -/
@[simp]
theorem hasCancellation_toUnitaryIdealWeight_iff {χ : RayClassCharacter 𝔪} :
    HasCancellation χ.toUnitaryIdealWeight ↔ χ ≠ 1 :=
  ⟨fun h ↦ by rintro rfl; exact not_hasCancellation_toUnitaryIdealWeight_one h,
    hasCancellation_toUnitaryIdealWeight⟩

/-- Any purely imaginary norm twist of {lean}`χ.toUnitaryIdealWeight` has cancellation if and only
if $`\chi \ne 1`. -/
@[simp]
theorem hasCancellation_normTwist_toUnitaryIdealWeight_iff {χ : RayClassCharacter 𝔪} (z : ℂ)
    (hz : z.re = 0) :
    HasCancellation (UnitaryIdealWeight.normTwist z hz χ.toUnitaryIdealWeight) ↔ χ ≠ 1 :=
  ⟨fun h ↦ by rintro rfl; exact not_hasCancellation_normTwist_toUnitaryIdealWeight_one z hz h,
    fun hχ ↦ hasCancellation_normTwist_toUnitaryIdealWeight hχ z hz⟩

/-- A nontrivial ray class character's weight is never a pure imaginary norm twist on its good
ideals. -/
theorem not_isNormTwistOnGood_toUnitaryIdealWeight {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1)
    (u : ℝ) : ¬ χ.toUnitaryIdealWeight.val.IsNormTwistOnGood u :=
  fun hu ↦ not_hasCancellation_of_isNormTwistOnGood hu (hasCancellation_toUnitaryIdealWeight hχ)

/-- Twisting a nontrivial ray class character's weight by $`N(I)^{-z}` ($`\operatorname{Re} z = 0`)
translates its continued L-function by {lean}`z` across $`\operatorname{Re} s = 1`, in every degree
$`[K : \mathbb{Q}] \ge 1`. -/
theorem continuedLFunctionOfWeight_normTwist_toUnitaryIdealWeight {χ : RayClassCharacter 𝔪}
    (hχ : χ ≠ 1) {z : ℂ} (hz : z.re = 0) {s : ℂ}
    (hs : 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re) :
    continuedLFunctionOfWeight (UnitaryIdealWeight.normTwist z hz χ.toUnitaryIdealWeight) s =
      continuedLFunctionOfWeight χ.toUnitaryIdealWeight (s + z) :=
  continuedLFunctionOfWeight_normTwist hz (hasCancellation_toUnitaryIdealWeight hχ)
    (hasCancellation_normTwist_toUnitaryIdealWeight hχ z hz) hs

end TauCeti.GlobalNumberFields.RayClassCharacter
