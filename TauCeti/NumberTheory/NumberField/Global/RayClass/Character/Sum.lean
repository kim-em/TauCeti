/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Basic
public import TauCeti.Order.Northcott.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Character sums over the integral ideals of bounded norm

Let $`\mathfrak{m}` be a modulus of a number field $`K` and $`\chi` a ray class character of
$`\mathfrak{m}`. This file introduces
$`\operatorname{rayClassCharacterPartialSum}(\mathfrak{m}, \chi, x)`, the sum of $`\chi` over the
nonzero integral ideals prime to the finite part of $`\mathfrak{m}` whose norm is at most $`x`, and
identifies it with the $`\chi`-weighted combination of the ray class counting functions.

The sum ranges over ideals, not over chosen class representatives. Regrouping it by ray class is
exactly the partition {name}`TauCeti.GlobalNumberFields.idealClassSigmaEquiv`, and on each fibre
$`\chi` is constant, so each class contributes its counting function scaled by the single value
$`\chi` takes there.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.rayClassCharacterPartialSum`: the partial sum of a ray class
  character over the integral ideals of bounded norm.

## Main results

* {forward}`TauCeti.GlobalNumberFields.rayClassCharacterPartialSum_eq_sum`: the partial sum is
  $`\sum_c \chi(c) \cdot \operatorname{rayClassIdealCountingFunction}(\mathfrak{m}, c, x)`.
-/

public section

namespace TauCeti.GlobalNumberFields

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- *The partial sum of a ray class character.* The inclusive summatory function, in the sense of
{name}`TauCeti.summatory`, of {lean}`χ.onIdeals` over the nonzero integral ideals prime to the
finite part of {lean}`𝔪`, graded by the absolute norm. -/
noncomputable def rayClassCharacterPartialSum
    (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (x : ℝ) : ℂ :=
  summatory (fun I : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
    (fun I ↦ (χ.onIdeals I : ℂ)) x

open scoped Classical in
/-- *The partial sum as the {name}`finsum` defining it.* The rewrite rule turning
{name}`rayClassCharacterPartialSum` into the sum of {lean}`χ.onIdeals` over the integral ideals
prime to {lean}`𝔪` of norm at most {lean}`x`. -/
theorem rayClassCharacterPartialSum_def (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (x : ℝ) :
    rayClassCharacterPartialSum 𝔪 χ x =
      ∑ᶠ I : {I : integralIdealsPrimeTo 𝔪 // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x},
        (χ.onIdeals (I : integralIdealsPrimeTo 𝔪) : ℂ) := by
  rw [rayClassCharacterPartialSum, summatory_apply, ← finsum_mem_coe_finset, coe_normLE]
  exact (finsum_set_coe_eq_finsum_mem _).symm

/-- *A character partial sum is the weighted combination of the class counts.* The partial sum of
{lean}`χ` over the integral ideals prime to {lean}`𝔪` of norm at most {lean}`x` is the sum of the
ray class counting functions, each weighted by the value {lean}`χ` takes on its class. -/
theorem rayClassCharacterPartialSum_eq_sum (𝔪 : Modulus K) [Fintype (RayClassGroup 𝔪)]
    (χ : RayClassCharacter 𝔪) (x : ℝ) :
    rayClassCharacterPartialSum 𝔪 χ x =
      ∑ c : RayClassGroup 𝔪, (χ c : ℂ) * rayClassIdealCountingFunction 𝔪 c x := by
  have : Fintype {I : integralIdealsPrimeTo 𝔪 //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := Fintype.ofFinite _
  have (c : RayClassGroup 𝔪) : Fintype {I : integralIdealsPrimeTo 𝔪 //
      idealClass 𝔪 I = c ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := Fintype.ofFinite _
  -- regroup the ideals of norm at most `x` by ray class
  rw [rayClassCharacterPartialSum_def, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (idealClassSigmaEquiv 𝔪 x), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  -- on the fibre over `c` the character is constantly `χ c`, so the block is a multiple of it
  simp only [RayClassCharacter.onIdeals_apply, idealClassSigmaEquiv_apply_coe]
  rw [Finset.sum_eq_card_nsmul fun p _ ↦ by rw [p.property.1]]
  simp [rayClassIdealCountingFunction_def, mul_comm]

end TauCeti.GlobalNumberFields
