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
# Relators $`8` to $`12` of the presentation of $`\mathrm{Fi}_{22}` at its images

The presentation of $`\mathrm{Fi}_{22}`
({name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyTwo")}`TauCeti.Sporadic.fi22Presentation`)
has thirteen relators. This file checks the relators of index $`8` to $`12` at the images
{name (full := TauCeti.Sporadic.Fi22.imageA)}`Fi22.imageA` and
{name (full := TauCeti.Sporadic.Fi22.imageB)}`Fi22.imageB` of the two standard generators, each as
an equation between permutations of the $`3510` points;
{module -checked}`TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Presentation`
assembles all thirteen. The relators are written as
{name (scope := "TauCeti.GroupTheory.Presentation.Relator")}`TauCeti.Relator.eval` produces them, so
a commutator $`[x, y]` of the source is Mathlib's $`[x^{-1}, y^{-1}] = x^{-1} y^{-1} x y`.

Each relator is checked one row of $`270` points at a time through
{name}`Equiv.Perm.eq_one_of_rows`: the kernel evaluates the word at only $`270` points per decision,
so its cache of intermediate tables stays small. The relators are split over two files so that the
checks run in parallel.

## Main declarations

* {forward}`TauCeti.Sporadic.Fi22.relator_eight`: the relator $`[a,b^5]^3`.
* {forward}`TauCeti.Sporadic.Fi22.relator_nine`: the relator $`[a,bab^2]^3`.
* {forward}`TauCeti.Sporadic.Fi22.relator_ten`: the relator $`[a,b^{-1}ab^{-2}]^2`.
* {forward}`TauCeti.Sporadic.Fi22.relator_eleven`: the relator $`[a,bab^5]^2`.
* {forward}`TauCeti.Sporadic.Fi22.relator_twelve`: the relator $`[a,b^2ab^5]^2`.
-/

public section

namespace TauCeti.Sporadic

namespace Fi22

open scoped commutatorElement

/-- The relator $`[a,b^5]^3` of the presentation of $`\mathrm{Fi}_{22}`, of index $`8`, holds at the
images. -/
theorem relator_eight : ⁅imageA⁻¹, (imageB ^ 5)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,bab^2]^3` of the presentation of $`\mathrm{Fi}_{22}`, of index $`9`, holds at
the images. -/
theorem relator_nine : ⁅imageA⁻¹, (imageB * imageA * imageB ^ 2)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,b^{-1}ab^{-2}]^2` of the presentation of $`\mathrm{Fi}_{22}`, of index $`10`,
holds at the images. -/
theorem relator_ten : ⁅imageA⁻¹, (imageB⁻¹ * imageA * imageB⁻¹ ^ 2)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,bab^5]^2` of the presentation of $`\mathrm{Fi}_{22}`, of index $`11`, holds at
the images. -/
theorem relator_eleven : ⁅imageA⁻¹, (imageB * imageA * imageB ^ 5)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator $`[a,b^2ab^5]^2` of the presentation of $`\mathrm{Fi}_{22}`, of index $`12`, holds
at the images. -/
theorem relator_twelve : ⁅imageA⁻¹, (imageB ^ 2 * imageA * imageB ^ 5)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

end Fi22

end TauCeti.Sporadic
