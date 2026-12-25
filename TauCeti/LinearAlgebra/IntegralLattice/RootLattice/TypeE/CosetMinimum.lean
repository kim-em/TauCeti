/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.CosetNorm
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimum norms of the discriminant classes of $`E_6`, $`E_7` and $`E_8`

The least norm of a dual vector in each discriminant class of the exceptional root lattices is

```
E₆ :  [0] ↦ 0,   [1] ↦ 4/3,   [2] ↦ 4/3,
E₇ :  [0] ↦ 0,   [1] ↦ 3/2,
E₈ :  [0] ↦ 0,
```

where the labels are those of the additive equivalence typeE₆DiscriminantGroupEquiv
$`: \operatorname{ZMod}(3) \simeq_{+} A_{E_6}` and the additive equivalence
typeE₇DiscriminantGroupEquiv $`: \operatorname{ZMod}(2) \simeq_{+} A_{E_7}`, so $`[1]` is the class
of the minuscule weight $`\varpi_1` (resp. $`\varpi_7`) and $`[2]` that of $`-\varpi_1`. These are
the shortest norms of the Conway--Sloane glue labels of an $`E_6` or $`E_7` component.

The minimum of each nonzero class is attained by $`\varpi_1`, $`-\varpi_1` or $`\varpi_7`. Since the
lattices are even, every norm in the class of $`\varpi` is $`\langle\varpi, \varpi\rangle + 2k` for
an integer $`k`, and since they are positive definite that norm is nonnegative; as
$`\langle\varpi_1, \varpi_1\rangle = 4/3` and $`\langle\varpi_7, \varpi_7\rangle = 3/2` are both
less than $`2`, this forces $`k \ge 0`. The argument is
{name}`TauCeti.IntegralLattice.IsPosSemidef.isLeast_form_self_of_form_self_lt_two`.

## Main declarations

* {forward}`TauCeti.IntegralLattice.isLeast_form_self_typeE₆MinusculeWeightClass`: the class of
  $`\varpi_1` has minimum norm $`4/3`, attained by $`\varpi_1`.
* {forward}`TauCeti.IntegralLattice.isLeast_form_self_typeE₆DiscriminantGroupEquiv`: the minimum
  norm of every labelled class of $`E_6`.
* {forward}`TauCeti.IntegralLattice.isLeast_form_self_typeE₇MinusculeWeightClass`: the class of
  $`\varpi_7` has minimum norm $`3/2`, attained by $`\varpi_7`.
* {forward}`TauCeti.IntegralLattice.isLeast_form_self_typeE₇DiscriminantGroupEquiv`: the minimum
  norm of every labelled class of $`E_7`.
* {forward}`TauCeti.IntegralLattice.isLeast_form_self_typeE₈RootLattice`: the unique class of the
  unimodular lattice $`E_8` has minimum norm $`0`.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 4, §8.2 and
  §8.3 (the dual lattices $`E_7^*` and $`E_6^*`), and Chapter 16, §1.
-/

public section

namespace TauCeti

namespace IntegralLattice

/-! ## Type $`E_6` -/

/-- *The minimum norm of the class of $`\varpi_1` in $`E_6` is $`4/3`*: it is attained by the
minuscule weight $`\varpi_1` and bounds the norm of every dual vector in its class. -/
theorem isLeast_form_self_typeE₆MinusculeWeightClass :
    IsLeast {q : ℚ | ∃ x : typeE₆RootLattice.dualCarrier,
      Submodule.Quotient.mk x = typeE₆MinusculeWeightClass ∧ typeE₆RootLattice.form x x = q}
      (4 / 3) := by
  have h := isPosDef_typeE₆RootLattice.isPosSemidef.isLeast_form_self_of_form_self_lt_two
    isEven_typeE₆RootLattice mk_typeE₆MinusculeWeightDual (by norm_num)
  rwa [coe_typeE₆MinusculeWeightDual, form_typeE₆MinusculeWeight_self] at h

/-- *The minimum norm of the class of $`-\varpi_1` in $`E_6` is $`4/3`*: it is attained by
$`-\varpi_1` and bounds the norm of every dual vector in its class. -/
theorem isLeast_form_self_neg_typeE₆MinusculeWeightClass :
    IsLeast {q : ℚ | ∃ x : typeE₆RootLattice.dualCarrier,
      Submodule.Quotient.mk x = -typeE₆MinusculeWeightClass ∧ typeE₆RootLattice.form x x = q}
      (4 / 3) := by
  have hform : typeE₆RootLattice.form ↑(-typeE₆MinusculeWeightDual)
      ↑(-typeE₆MinusculeWeightDual) = 4 / 3 := by
    simp
  have h := isPosDef_typeE₆RootLattice.isPosSemidef.isLeast_form_self_of_form_self_lt_two
    isEven_typeE₆RootLattice (x := -typeE₆MinusculeWeightDual)
    (by rw [Submodule.Quotient.mk_neg, mk_typeE₆MinusculeWeightDual]) (by rw [hform]; norm_num)
  rwa [hform] at h

/-- *The minimum norm of each discriminant class of $`E_6`.*  The class labelled {lean}`a : ZMod 3`
has minimum norm $`0` when $`a = 0` and $`4/3` otherwise. -/
theorem isLeast_form_self_typeE₆DiscriminantGroupEquiv (a : ZMod 3) :
    IsLeast {q : ℚ | ∃ x : typeE₆RootLattice.dualCarrier,
      Submodule.Quotient.mk x = typeE₆DiscriminantGroupEquiv a ∧ typeE₆RootLattice.form x x = q}
      (if a = 0 then 0 else 4 / 3) := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = -1 := by revert a; decide
  · rw [ite_eq_left rfl, map_zero]
    exact isPosDef_typeE₆RootLattice.isPosSemidef.isLeast_form_self_zero
  · rw [ite_eq_right one_ne_zero, typeE₆DiscriminantGroupEquiv_apply_one]
    exact isLeast_form_self_typeE₆MinusculeWeightClass
  · rw [ite_eq_right (by decide), map_neg, typeE₆DiscriminantGroupEquiv_apply_one]
    exact isLeast_form_self_neg_typeE₆MinusculeWeightClass

/-! ## Type $`E_7` -/

/-- *The minimum norm of the class of $`\varpi_7` in $`E_7` is $`3/2`*: it is attained by the
minuscule weight $`\varpi_7` and bounds the norm of every dual vector in its class. -/
theorem isLeast_form_self_typeE₇MinusculeWeightClass :
    IsLeast {q : ℚ | ∃ x : typeE₇RootLattice.dualCarrier,
      Submodule.Quotient.mk x = typeE₇MinusculeWeightClass ∧ typeE₇RootLattice.form x x = q}
      (3 / 2) := by
  have h := isPosDef_typeE₇RootLattice.isPosSemidef.isLeast_form_self_of_form_self_lt_two
    isEven_typeE₇RootLattice mk_typeE₇MinusculeWeightDual (by norm_num)
  rwa [coe_typeE₇MinusculeWeightDual, form_typeE₇MinusculeWeight_self] at h

/-- *The minimum norm of each discriminant class of $`E_7`.*  The class labelled {lean}`a : ZMod 2`
has minimum norm $`0` when $`a = 0` and $`3/2` otherwise. -/
theorem isLeast_form_self_typeE₇DiscriminantGroupEquiv (a : ZMod 2) :
    IsLeast {q : ℚ | ∃ x : typeE₇RootLattice.dualCarrier,
      Submodule.Quotient.mk x = typeE₇DiscriminantGroupEquiv a ∧ typeE₇RootLattice.form x x = q}
      (if a = 0 then 0 else 3 / 2) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  · rw [ite_eq_left rfl, map_zero]
    exact isPosDef_typeE₇RootLattice.isPosSemidef.isLeast_form_self_zero
  · rw [ite_eq_right one_ne_zero, typeE₇DiscriminantGroupEquiv_apply_one]
    exact isLeast_form_self_typeE₇MinusculeWeightClass

/-! ## Type $`E_8` -/

/-- *The discriminant class of $`E_8` has minimum norm $`0`.*  The lattice is unimodular, so every
class is the zero class, minimized by the zero vector. -/
theorem isLeast_form_self_typeE₈RootLattice (c : typeE₈RootLattice.DiscriminantGroup) :
    IsLeast {q : ℚ | ∃ x : typeE₈RootLattice.dualCarrier,
      Submodule.Quotient.mk x = c ∧ typeE₈RootLattice.form x x = q} 0 := by
  rw [Subsingleton.elim c 0]
  exact isPosDef_typeE₈RootLattice.isPosSemidef.isLeast_form_self_zero

end IntegralLattice

end TauCeti
