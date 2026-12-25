/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Cyclic
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Prod
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import scripts.DocRoles

set_option doc.verso true

/-!
# The square classes of the unit group of a number field

For a number field $`F`, Dirichlet's unit theorem decomposes the unit group of its ring of integers
as the product of its torsion subgroup (finite cyclic of even order, as it contains $`-1`) and a
free abelian group of rank {name}`NumberField.Units.rank` of $`F` — the structural equivalence
{name}`NumberField.unitsMulEquivTorsionProdMultiplicative` of
{module}`TauCeti.NumberTheory.NumberField.Units.Dirichlet`. Counting square classes in each factor
gives the exact number of unit square classes of genus theory:

$`|\mathcal{O}_F^{\times} / (\mathcal{O}_F^{\times})^2| = 2^{\operatorname{rank} F + 1}`,

equivalently the exact subgroup index
$`[\mathcal{O}_F^{\times} : (\mathcal{O}_F^{\times})^2] = 2^{\operatorname{rank} F + 1}`, which
sharpens the degree bound
{name (scope := "TauCeti.NumberTheory.EffectiveBounds.UnitSquares.Basic")}`NumberField.units_sq_index_le`
of {module -checked}`TauCeti.NumberTheory.EffectiveBounds.UnitSquares.Basic`. This is the
unit-square-class input to the ambiguous-class-number formula and the genus-field 2-rank
computation.

The counting combines the cyclic and free square-class computations of
{module}`TauCeti.Algebra.Group.ElementaryTwoQuotient.Cyclic` and
{module}`TauCeti.Algebra.Group.ElementaryTwoQuotient.FreeModule` through the product decomposition
of {module}`TauCeti.Algebra.Group.ElementaryTwoQuotient.Prod`.

## Main results

* {forward}`NumberField.card_elementaryTwoQuotient_units`:
  $`|\mathcal{O}_F^{\times} / (\mathcal{O}_F^{\times})^2| = 2^{\operatorname{rank} F + 1}`.
* {forward}`NumberField.twoRank_units`: the 2-rank of the unit group is
  $`\operatorname{rank} F + 1`.
* {forward}`NumberField.units_sq_index_eq`:
  $`[\mathcal{O}_F^{\times} : (\mathcal{O}_F^{\times})^2] = 2^{\operatorname{rank} F + 1}`.
-/

public section

open scoped NumberField

open Module NumberField NumberField.Units

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]

/-- Mathlib's {name}`NumberField.Units.torsionOrder` is by definition {lean}`Nat.card (torsion F)`,
so {name}`even_torsionOrder` supplies the parity of {lean}`Nat.card (torsion F)` that the cyclic
even-order count expects. -/
private theorem even_card_torsion : Even (Nat.card (torsion F)) :=
  even_torsionOrder F

/-- *The unit group of a number field has $`2^{\operatorname{rank} + 1}` square classes.* The
torsion subgroup is cyclic of even order (it contains $`-1`), contributing one factor of $`2`, and
the free part of Dirichlet rank contributes $`2^{\operatorname{rank}}`. -/
theorem card_elementaryTwoQuotient_units :
    Nat.card (TauCeti.ElementaryTwoQuotient (𝓞 F)ˣ) = 2 ^ (rank F + 1) := by
  rw [Nat.card_congr
      (TauCeti.elementaryTwoQuotientCongr (unitsMulEquivTorsionProdMultiplicative F)).toEquiv,
    TauCeti.card_elementaryTwoQuotient_prod,
    TauCeti.card_elementaryTwoQuotient_of_isCyclic_of_even _ (even_card_torsion F),
    TauCeti.card_elementaryTwoQuotient_multiplicative, finrank_pi, Fintype.card_fin]
  ring

/-- The elementary-2 quotient of the unit group of a number field is finite. -/
instance : Finite (TauCeti.ElementaryTwoQuotient (𝓞 F)ˣ) :=
  Nat.finite_of_card_ne_zero (by simp [card_elementaryTwoQuotient_units])

/-- The 2-rank of the unit group of a number field is {lean}`rank F + 1`. -/
theorem twoRank_units : TauCeti.twoRank (𝓞 F)ˣ = rank F + 1 :=
  TauCeti.twoRank_eq_of_card_elementaryTwoQuotient_eq_two_pow _
    (card_elementaryTwoQuotient_units F)

/-- *The exact unit-square index of genus theory.* For a number field {lean}`F`,
$`[\mathcal{O}_F^{\times} : (\mathcal{O}_F^{\times})^2] = 2^{\operatorname{rank} F + 1}`. This is
the subgroup-index reading of {name}`NumberField.card_elementaryTwoQuotient_units`; it sharpens the
degree bound
{name (scope := "TauCeti.NumberTheory.EffectiveBounds.UnitSquares.Basic")}`NumberField.units_sq_index_le`
to an equality. -/
theorem units_sq_index_eq : (Subgroup.square (𝓞 F)ˣ).index = 2 ^ (rank F + 1) := by
  rw [← TauCeti.card_elementaryTwoQuotient_eq_index_square, card_elementaryTwoQuotient_units]

end NumberField
