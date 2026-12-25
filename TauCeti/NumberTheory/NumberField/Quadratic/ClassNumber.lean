/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import Mathlib.NumberTheory.NumberField.ClassNumber

import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The class number of $`\mathbb{Q}(\sqrt{d})` from its integral model

For a squarefree nonsquare integer $`d`, the ring of integers of the model
{forward_lean}`QuadraticAlgebra ℚ d 0` of $`\mathbb{Q}(\sqrt{d})` is identified with an explicit
integral quadratic algebra: $`\mathbb{Z}[\sqrt{d}]` when $`d \not\equiv 1 (\operatorname{mod}(4))`
({name}`QuadraticAlgebra.ringOfIntegersEquiv`) and $`\mathbb{Z}[(1 + \sqrt{d})/2]` when
$`d \equiv 1 (\operatorname{mod}(4))` ({name}`QuadraticAlgebra.ringOfIntegersEquivHalf`). Along
these ring isomorphisms the class group of $`\mathbb{Q}(\sqrt{d})` is identified with the ideal
class group of the integral model by {name}`ClassGroup.mulEquiv`, so the class number of
$`\mathbb{Q}(\sqrt{d})` is the number of ideal classes of $`\mathbb{Z}[\sqrt{d}]`, respectively of
$`\mathbb{Z}[(1 + \sqrt{d})/2]`.

The integral models are domains because they are isomorphic to a ring of integers; this is the
{name}`IsDomain` instance used to form their class groups below. Combined with
{name}`RingEquiv.classNumber_eq` and
{name (scope := "TauCeti.NumberTheory.NumberField.Quadratic.Radicand")}`NumberField.nonempty_algEquiv_quadraticAlgebra`,
they identify the class number of any quadratic field presented by a squarefree radicand $`d` with
the number of ideal classes of the integral model of $`d`.

The same ring isomorphisms specialize the Dedekind equivalences *class number one ⇔ principal ideal
domain ⇔ unique factorization domain* to the integral models: $`\mathbb{Q}(\sqrt{d})` has class
number $`1` exactly when $`\mathbb{Z}[\sqrt{d}]`, respectively $`\mathbb{Z}[(1 + \sqrt{d})/2]`, is a
principal ideal domain, and exactly when it is a unique factorization domain. Minkowski's bound
certifies class number $`1` for the radicands with $`|\operatorname{discr}| \le 9`, namely
$`d = -1, \pm2` with $`d \not\equiv 1 (\operatorname{mod}(4))` and $`d = -3, 5, -7` with
$`d \equiv 1 (\operatorname{mod}(4))`.

## Main results

* {forward}`QuadraticAlgebra.natCard_classGroup_eq_classNumber_of_mod_four_ne_one`: for
  $`d \not\equiv 1 (\operatorname{mod}(4))`, $`\mathbb{Z}[\sqrt{d}]` has
  $`\operatorname{classNumber}(\mathbb{Q}(\sqrt{d}))` ideal classes.
* {forward}`QuadraticAlgebra.natCard_classGroup_eq_classNumber_of_mod_four_eq_one`: for
  $`d \equiv 1 (\operatorname{mod}(4))`, $`\mathbb{Z}[(1 + \sqrt{d})/2]` has
  $`\operatorname{classNumber}(\mathbb{Q}(\sqrt{d}))` ideal classes.
* {forward}`QuadraticAlgebra.classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_ne_one`,
  {forward}`QuadraticAlgebra.classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_ne_one`
  and their analogues
  {forward}`QuadraticAlgebra.classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_eq_one` and
  {forward}`QuadraticAlgebra.classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_eq_one`:
  class number one of $`\mathbb{Q}(\sqrt{d})` is principality, respectively unique factorization,
  of its integral model.
* {forward}`QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two`,
  {forward}`QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine`: the Minkowski
  certificates for the radicands of discriminant at most $`9` in absolute value.
-/

public section

open NumberField

namespace QuadraticAlgebra

variable {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d)

/-- *The class number of $`\mathbb{Q}(\sqrt{d})` for $`d \not\equiv 1 (\operatorname{mod}(4))`.* For
squarefree {lean}`d` with {lean}`d % 4 ≠ 1`, the ideal class group of $`\mathbb{Z}[\sqrt{d}]` (that
is, {lean}`QuadraticAlgebra ℤ d 0`) has $`\operatorname{classNumber}(\mathbb{Q}(\sqrt{d}))`
elements: it is identified with the class group of $`\mathbb{Q}(\sqrt{d})` by
{name}`ClassGroup.mulEquiv` of {name}`ringOfIntegersEquiv`. -/
theorem natCard_classGroup_eq_classNumber_of_mod_four_ne_one (hd4 : d % 4 ≠ 1) :
    haveI := (ringOfIntegersEquiv hsf hd4).symm.toMulEquiv.isDomain
    Nat.card (ClassGroup (QuadraticAlgebra ℤ d 0)) =
      classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  haveI := (ringOfIntegersEquiv hsf hd4).symm.toMulEquiv.isDomain
  (ringOfIntegersEquiv hsf hd4).symm.toRingEquiv.natCard_classGroup_eq_classNumber

/-- *The class number of $`\mathbb{Q}(\sqrt{d})` for $`d \equiv 1 (\operatorname{mod}(4))`.* For
squarefree {lean}`d` with {lean}`d % 4 = 1`, the ideal class group of
$`\mathbb{Z}[(1 + \sqrt{d})/2]` (that is, {lean}`QuadraticAlgebra ℤ ((d - 1) / 4) 1`) has
$`\operatorname{classNumber}(\mathbb{Q}(\sqrt{d}))` elements: it is identified with the class group
of $`\mathbb{Q}(\sqrt{d})` by {name}`ClassGroup.mulEquiv` of {name}`ringOfIntegersEquivHalf`. -/
theorem natCard_classGroup_eq_classNumber_of_mod_four_eq_one (hd4 : d % 4 = 1) :
    haveI := (ringOfIntegersEquivHalf hsf hd4).symm.toMulEquiv.isDomain
    Nat.card (ClassGroup (QuadraticAlgebra ℤ ((d - 1) / 4) 1)) =
      classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  haveI := (ringOfIntegersEquivHalf hsf hd4).symm.toMulEquiv.isDomain
  (ringOfIntegersEquivHalf hsf hd4).symm.toRingEquiv.natCard_classGroup_eq_classNumber

include hsf in
/-- *Class number one of $`\mathbb{Q}(\sqrt{d})` is principality of $`\mathbb{Z}[\sqrt{d}]`.* For
squarefree {lean}`d` with {lean}`d % 4 ≠ 1`, the class number of $`\mathbb{Q}(\sqrt{d})` is $`1`
exactly when $`\mathbb{Z}[\sqrt{d}]` is a principal ideal ring. -/
theorem classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_ne_one (hd4 : d % 4 ≠ 1) :
    classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 ↔
      IsPrincipalIdealRing (QuadraticAlgebra ℤ d 0) :=
  (ringOfIntegersEquiv hsf hd4).symm.toRingEquiv.classNumber_eq_one_iff_isPrincipalIdealRing

include hsf in
/-- *Class number one of $`\mathbb{Q}(\sqrt{d})` is unique factorization in
$`\mathbb{Z}[\sqrt{d}]`.* For squarefree {lean}`d` with {lean}`d % 4 ≠ 1`, the class number of
$`\mathbb{Q}(\sqrt{d})` is $`1` exactly when $`\mathbb{Z}[\sqrt{d}]` is a unique factorization
domain. -/
theorem classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_ne_one (hd4 : d % 4 ≠ 1) :
    classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 ↔
      UniqueFactorizationMonoid (QuadraticAlgebra ℤ d 0) :=
  (ringOfIntegersEquiv hsf hd4).symm.toRingEquiv.classNumber_eq_one_iff_uniqueFactorizationMonoid

include hsf in
/-- *Class number one of $`\mathbb{Q}(\sqrt{d})` is principality of
$`\mathbb{Z}[(1 + \sqrt{d})/2]`.* For squarefree {lean}`d` with {lean}`d % 4 = 1`, the class number
of $`\mathbb{Q}(\sqrt{d})` is $`1` exactly when $`\mathbb{Z}[(1 + \sqrt{d})/2]` is a principal ideal
ring. -/
theorem classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_eq_one (hd4 : d % 4 = 1) :
    classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 ↔
      IsPrincipalIdealRing (QuadraticAlgebra ℤ ((d - 1) / 4) 1) :=
  (ringOfIntegersEquivHalf hsf hd4).symm.toRingEquiv.classNumber_eq_one_iff_isPrincipalIdealRing

include hsf in
/-- *Class number one of $`\mathbb{Q}(\sqrt{d})` is unique factorization in
$`\mathbb{Z}[(1 + \sqrt{d})/2]`.* For squarefree {lean}`d` with {lean}`d % 4 = 1`, the class number
of $`\mathbb{Q}(\sqrt{d})` is $`1` exactly when $`\mathbb{Z}[(1 + \sqrt{d})/2]` is a unique
factorization domain. -/
theorem classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_eq_one (hd4 : d % 4 = 1) :
    classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 ↔
      UniqueFactorizationMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1) :=
  RingEquiv.classNumber_eq_one_iff_uniqueFactorizationMonoid
    (ringOfIntegersEquivHalf hsf hd4).symm.toRingEquiv

/-- *Minkowski certificate for $`d \not\equiv 1 (\operatorname{mod}(4))`.* For a nonsquare {lean}`d`
with $`|d| \le 2`, that is $`d = -1, 2, -2`, the field $`\mathbb{Q}(\sqrt{d})` of discriminant $`4d`
has class number $`1`: $`|4d| \le 9` lies below the quadratic Minkowski threshold. -/
theorem classNumber_eq_one_of_natAbs_le_two (hd : d.natAbs ≤ 2) :
    classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 := by
  have hns : ¬ IsSquare d := Fact.out
  have h0 : d ≠ 0 := fun h => hns ⟨0, by simp [h]⟩
  have h1 : d ≠ 1 := fun h => hns ⟨1, by simp [h]⟩
  have hsf : Squarefree d := by
    refine Int.squarefree_natAbs.mp ?_
    have : d.natAbs = 1 ∨ d.natAbs = 2 := by omega
    rcases this with h | h <;> rw [h]
    · exact squarefree_one
    · exact Nat.prime_two.squarefree
  have hd4 : d % 4 ≠ 1 := by omega
  exact classNumber_eq_one_iff.mpr <|
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine
      (QuadraticAlgebra.finrank_eq_two _ _)
      (by rw [discr_eq_four_mul_of_mod_four_ne_one hsf hd4]; omega)

/-- *Minkowski certificate for $`d \equiv 1 (\operatorname{mod}(4))`.* For a nonsquare {lean}`d`
with {lean}`d % 4 = 1` and $`|d| \le 9`, that is $`d = -3, 5, -7`, the field $`\mathbb{Q}(\sqrt{d})`
of discriminant {lean}`d` has class number $`1`: $`|d| \le 9` lies below the quadratic Minkowski
threshold. -/
theorem classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine (hd4 : d % 4 = 1)
    (hd : d.natAbs ≤ 9) : classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 := by
  have hns : ¬ IsSquare d := Fact.out
  have hsf : Squarefree d := by
    have : d = -7 ∨ d = -3 ∨ d = 1 ∨ d = 5 ∨ d = 9 := by omega
    rcases this with h | h | h | h | h
    · rw [h]
      exact Int.squarefree_natAbs.mp (show Squarefree 7 from (by decide : Nat.Prime 7).squarefree)
    · rw [h]; exact Int.squarefree_natAbs.mp Nat.prime_three.squarefree
    · exact absurd ⟨1, by simp [h]⟩ hns
    · rw [h]; exact Int.squarefree_natAbs.mp Nat.prime_five.squarefree
    · exact absurd ⟨3, by simp [h]⟩ hns
  exact classNumber_eq_one_iff.mpr <|
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine
      (QuadraticAlgebra.finrank_eq_two _ _) (by rwa [discr_eq_of_mod_four_eq_one hsf hd4])

end QuadraticAlgebra
