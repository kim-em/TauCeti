/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# The nine imaginary quadratic fields of class number one

The *Heegner numbers* are the positive squarefree integers $`d` for which the imaginary quadratic
field $`\mathbb{Q}(\sqrt{-d})` has class number one: $`1, 2, 3, 7, 11, 19, 43, 67, 163`. The
corresponding field discriminants are $`-4, -8, -3, -7, -11, -19, -43, -67, -163`: the discriminant
of $`\mathbb{Q}(\sqrt{-d})` is $`-d` when $`-d \equiv 1 (\operatorname{mod}(4))` and $`-4d`
otherwise.

This file certifies that each of these nine fields has class number one, the easy half of the class
number one theorem; the hard half is that no other imaginary quadratic field has class number one.
For each of the nine fundamental discriminants $`-n`, the class number of $`\mathbb{Q}(\sqrt{-n})`
is the number of primitive reduced binary quadratic forms of discriminant $`-n`
({name}`TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms`), and the kernel
checks that the principal form is the only one. Since $`\mathbb{Q}(\sqrt{-n})` is
$`\mathbb{Q}(\sqrt{-d})` for the Heegner numbers $`d \equiv 3 (\operatorname{mod}(4))`, this covers
seven of the nine radicands; for $`d = 1, 2` the model $`\mathbb{Q}(\sqrt{-d})` is handled by
Minkowski's bound ({name}`QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two`). Every quadratic
field of discriminant $`-n` has the same class number as $`\mathbb{Q}(\sqrt{-n})`
({name}`TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq`), so the
nine discriminants have class number one in any quadratic field.

## Main definitions and results

* {forward}`TauCeti.heegnerNumbers`: the nine Heegner numbers $`1, 2, 3, 7, 11, 19, 43, 67, 163`.
* {forward}`TauCeti.squarefree_of_mem_heegnerNumbers`: every Heegner number is squarefree, so $`-d`
  is the negative squarefree radicand of $`\mathbb{Q}(\sqrt{-d})`.
* {forward}`TauCeti.heegnerDiscriminants`: the absolute values $`3, 4, 7, 8, 11, 19, 43, 67, 163` of
  the nine field discriminants.
* {forward}`TauCeti.isFundamentalDiscr_neg_of_mem_heegnerDiscriminants`:
  $`-3, -4, -7, -8, -11, -19, -43, -67, -163` are fundamental discriminants.
* {forward}`TauCeti.card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants`: for these nine
  discriminants $`-n`, the principal form is the only primitive reduced form.
* {forward}`TauCeti.classNumber_neg_eq_one_of_mem_heegnerDiscriminants`: the fields
  $`\mathbb{Q}(\sqrt{-n})` of these nine discriminants $`-n` have class number one.
* {forward}`TauCeti.classNumber_eq_one_of_mem_heegnerNumbers`: for every Heegner number $`d`, the
  field $`\mathbb{Q}(\sqrt{-d})` has class number one.
* {forward}`TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants`: every quadratic
  field of discriminant $`-n`, for $`n` in
  {forward (full := TauCeti.heegnerDiscriminants)}`heegnerDiscriminants`, has class number one.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §2 (reduced forms and class numbers) and Theorem 7.30
  (the list of imaginary quadratic fields of class number one).
-/

public section

open Finset

namespace TauCeti

/-- The *Heegner numbers* $`1, 2, 3, 7, 11, 19, 43, 67, 163`: the positive squarefree integers
$`d` for which $`\mathbb{Q}(\sqrt{-d})` has class number one. That each of them has this property is
{forward}`TauCeti.classNumber_eq_one_of_mem_heegnerNumbers`. -/
def heegnerNumbers : Finset ℕ := {1, 2, 3, 7, 11, 19, 43, 67, 163}

/-- Membership in {name}`heegnerNumbers`, spelled out. -/
@[simp] theorem mem_heegnerNumbers {d : ℕ} :
    d ∈ heegnerNumbers ↔
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163 := by
  simp [heegnerNumbers]

/-- Every Heegner number is squarefree. -/
theorem squarefree_of_mem_heegnerNumbers {d : ℕ} (hd : d ∈ heegnerNumbers) : Squarefree d := by
  revert d
  decide +kernel

/-- The absolute values $`3, 4, 7, 8, 11, 19, 43, 67, 163` of the discriminants of the nine
imaginary quadratic fields of class number one: these fields have discriminant $`-n` for $`n` in
this set. That each $`\mathbb{Q}(\sqrt{-n})` has class number one is
{forward}`TauCeti.classNumber_neg_eq_one_of_mem_heegnerDiscriminants`. -/
def heegnerDiscriminants : Finset ℕ := {3, 4, 7, 8, 11, 19, 43, 67, 163}

/-- Membership in {name}`heegnerDiscriminants`, spelled out. -/
@[simp] theorem mem_heegnerDiscriminants {n : ℕ} :
    n ∈ heegnerDiscriminants ↔
      n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 8 ∨ n = 11 ∨ n = 19 ∨ n = 43 ∨ n = 67 ∨ n = 163 := by
  simp [heegnerDiscriminants]

/-- $`-3, -4, -7, -8, -11, -19, -43, -67, -163` are fundamental discriminants. -/
theorem isFundamentalDiscr_neg_of_mem_heegnerDiscriminants {n : ℕ}
    (hn : n ∈ heegnerDiscriminants) : Int.IsFundamentalDiscr (-n) := by
  revert n
  decide +kernel

/-- For $`-n` one of the discriminants $`-3, -4, -7, -8, -11, -19, -43, -67, -163`, the principal
form is the only primitive reduced form of discriminant $`-n`. -/
theorem card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants {n : ℕ}
    (hn : n ∈ heegnerDiscriminants) : #(primitiveReducedForms n) = 1 := by
  rw [mem_heegnerDiscriminants] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- *Class number one for the nine discriminants.* For $`-n` one of the fundamental discriminants
$`-3, -4, -7, -8, -11, -19, -43, -67, -163`, the imaginary quadratic field $`\mathbb{Q}(\sqrt{-n})`
has class number one. -/
theorem classNumber_neg_eq_one_of_mem_heegnerDiscriminants {n : ℕ} [NeZero n]
    (hn : n ∈ heegnerDiscriminants) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) = 1 := by
  rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms n
    (isFundamentalDiscr_neg_of_mem_heegnerDiscriminants hn),
    card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants hn]

/-- *Class number one for the Heegner numbers.* For each Heegner number
{lean}`d ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ)`, the imaginary quadratic field
$`\mathbb{Q}(\sqrt{-d})` has class number one. -/
theorem classNumber_eq_one_of_mem_heegnerNumbers {d : ℕ} [NeZero d] (hd : d ∈ heegnerNumbers) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 1 := by
  by_cases h : d = 1 ∨ d = 2
  · refine QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two ?_
    rcases h with rfl | rfl <;> decide
  · refine classNumber_neg_eq_one_of_mem_heegnerDiscriminants ?_
    simp only [mem_heegnerNumbers] at hd
    simp only [mem_heegnerDiscriminants]
    omega

/-- *The nine imaginary quadratic fields of class number one.* A quadratic field of discriminant
$`-n`, for {lean}`n` one of $`3, 4, 7, 8, 11, 19, 43, 67, 163`, has class number one: the principal
form is the only primitive reduced form of discriminant $`-n`. -/
theorem NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants {K : Type*} [Field K]
    [NumberField K] (hK : Module.finrank ℚ K = 2) {n : ℕ} (hn : NumberField.discr K = -n)
    (hmem : n ∈ heegnerDiscriminants) : NumberField.classNumber K = 1 := by
  rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hn,
    card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants hmem]

end TauCeti
