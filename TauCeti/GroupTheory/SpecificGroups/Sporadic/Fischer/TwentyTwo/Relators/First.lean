/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Images
import TauCeti.GroupTheory.Perm.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Relators $`0` to $`7` of the presentation of $`\mathrm{Fi}_{22}` at its images

The presentation of $`\mathrm{Fi}_{22}`
({name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyTwo")}`TauCeti.Sporadic.fi22Presentation`)
has thirteen relators. This file checks the relators of index $`0` to $`7` at the images
{name (full := TauCeti.Sporadic.Fi22.imageA)}`Fi22.imageA` and
{name (full := TauCeti.Sporadic.Fi22.imageB)}`Fi22.imageB` of the two standard generators, each as
an equation between permutations of the $`3510` points;
{module -checked}`TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Presentation`
assembles all thirteen. The relators are written as
{name (scope := "TauCeti.GroupTheory.Presentation.Relator")}`TauCeti.Relator.eval` produces them, so
a commutator $`[x, y]` of the source is Mathlib's
{lean}`open scoped commutatorElement in ∀ {G : Type} [Group G] (x y : G), ⁅x⁻¹, y⁻¹⁆ = x⁻¹ * y⁻¹ * x * y`.

Each relator is checked one row of $`270` points at a time through
{name}`Equiv.Perm.eq_one_of_rows`: the kernel evaluates the word at only $`270` points per decision,
so its cache of intermediate tables stays small. The relators are split over two files so that the
checks run in parallel.

## Main declarations

* {forward}`TauCeti.Sporadic.Fi22.relator_zero`: the relator $`a^2`.
* {forward}`TauCeti.Sporadic.Fi22.relator_one`: the relator $`b^{13}`.
* {forward}`TauCeti.Sporadic.Fi22.relator_two`: the relator $`(ab)^{11}`.
* {forward}`TauCeti.Sporadic.Fi22.relator_three`: the relator $`(ab^2)^{21}`.
* {forward}`TauCeti.Sporadic.Fi22.relator_four`: the relator $`[a,b]^3`.
* {forward}`TauCeti.Sporadic.Fi22.relator_five`: the relator $`[a,b^2]^3`.
* {forward}`TauCeti.Sporadic.Fi22.relator_six`: the relator $`[a,b^3]^3`.
* {forward}`TauCeti.Sporadic.Fi22.relator_seven`: the relator $`[a,b^4]^2`.
-/

public section

namespace TauCeti.Sporadic

namespace Fi22

open scoped commutatorElement

/-- The relator $`a^2` of the presentation of $`\mathrm{Fi}_{22}`, of index $`0`, holds at the
images. -/
theorem relator_zero : imageA ^ 2 = 1 :=
  -- `imageA` has the same map as its forward and inverse functions, so it is its own inverse
  -- by definition and no row needs checking
  (pow_two imageA).trans (inv_mul_cancel imageA)

/-- The relator $`b^{13}` of the presentation of $`\mathrm{Fi}_{22}`, of index $`1`, holds at the
images. -/
theorem relator_one : imageB ^ 13 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`(ab)^{11}` of the presentation of $`\mathrm{Fi}_{22}`, of index $`2`, holds at the
images. -/
theorem relator_two : (imageA * imageB) ^ 11 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`(ab^2)^{21}` of the presentation of $`\mathrm{Fi}_{22}`, of index $`3`, holds at
the images. -/
theorem relator_three : (imageA * imageB ^ 2) ^ 21 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,b]^3` of the presentation of $`\mathrm{Fi}_{22}`, of index $`4`, holds at the
images. -/
theorem relator_four : ⁅imageA⁻¹, imageB⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,b^2]^3` of the presentation of $`\mathrm{Fi}_{22}`, of index $`5`, holds at the
images. -/
theorem relator_five : ⁅imageA⁻¹, (imageB ^ 2)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,b^3]^3` of the presentation of $`\mathrm{Fi}_{22}`, of index $`6`, holds at the
images. -/
theorem relator_six : ⁅imageA⁻¹, (imageB ^ 3)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,b^4]^2` of the presentation of $`\mathrm{Fi}_{22}`, of index $`7`, holds at the
images. -/
theorem relator_seven : ⁅imageA⁻¹, (imageB ^ 4)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

end Fi22

end TauCeti.Sporadic
