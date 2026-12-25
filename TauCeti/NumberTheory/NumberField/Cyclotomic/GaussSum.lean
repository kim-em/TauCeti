/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet Gauss sums inside a rational cyclotomic field

Let $`K` be the $`n`-th cyclotomic field over $`\mathbb{Q}` and let $`m \mid n`. Mathlib identifies
$`\operatorname{Gal}(K/\mathbb{Q})` with {forward_lean}`(ZMod n)ˣ` through
{name}`IsCyclotomicExtension.Rat.galEquivZMod`. The cyclotomic character
{name}`IsPrimitiveRoot.autToPow` of a primitive $`m`-th root of unity $`\zeta` in $`K` is the
reduction of {name (full := IsCyclotomicExtension.Rat.galEquivZMod)}`galEquivZMod` modulo $`m`
({name}`IsPrimitiveRoot.autToPow_eq_unitsMap_galEquivZMod`).

Consequently the Galois stabilizer of the Gauss sum of a primitive integer-valued Dirichlet
character $`\chi` of level $`m`, formed with $`\zeta`, is read off from the level-$`n` character
$`\operatorname{changeLevel}(\chi)` evaluated on
{name (full := IsCyclotomicExtension.Rat.galEquivZMod)}`galEquivZMod`. This is the form in which
Gauss sums of characters of several different levels can be compared inside one cyclotomic field,
and matched with Mathlib's character correspondence
{name}`IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar`.

## Main results

* {forward}`DirichletCharacter.mem_stabilizer_gaussSumOfPrimitiveRoot_iff_changeLevel`: an
  automorphism fixes the Gauss sum of a primitive level-$`m` character exactly when the character,
  lifted to level $`n`, is trivial on its image under
  {name (full := IsCyclotomicExtension.Rat.galEquivZMod)}`galEquivZMod`.
-/

public section

open IsCyclotomicExtension.Rat

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K]

namespace DirichletCharacter

/-- *The Galois stabilizer of a Dirichlet Gauss sum in a cyclotomic field.* Let {lean}`χ` be a
primitive integer-valued Dirichlet character of level $`m \mid n` and {lean}`ζ` a primitive
{lean}`m`-th root of unity in the {lean}`n`-th cyclotomic field. An automorphism fixes the Gauss sum
of {lean}`χ` formed with {lean}`ζ` exactly when {lean}`χ`, lifted to level {lean}`n`, takes the
value $`1` at its image under {name}`galEquivZMod`. -/
theorem mem_stabilizer_gaussSumOfPrimitiveRoot_iff_changeLevel {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℤ m) (hχ : IsPrimitive χ) (hmn : m ∣ n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (σ : Gal(K/ℚ)) :
    σ ∈ MulAction.stabilizer Gal(K/ℚ) (gaussSumOfPrimitiveRoot χ hζ) ↔
      changeLevel hmn χ (galEquivZMod n K σ) = 1 := by
  rw [stabilizer_gaussSumOfPrimitiveRoot χ hχ hζ, MonoidHom.mem_ker, MonoidHom.comp_apply,
    hζ.autToPow_eq_unitsMap_galEquivZMod hmn, ← MonoidHom.comp_apply, ← changeLevel_toUnitHom,
    Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]

end DirichletCharacter
