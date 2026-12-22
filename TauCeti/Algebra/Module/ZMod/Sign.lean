/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Signs act trivially on {lean}`ZMod 2`-modules

In a {lean}`ZMod 2`-module every element is its own negative ({name}`ZModModule.neg_eq_self`), so
every sign $`(-1)^r` acts as the identity. This is what makes the Koszul signs $`(-1)^p` in the
differential of a tensor product of complexes disappear with mod-two coefficients; the hom-groups of
$`\operatorname{ModuleCat}(\operatorname{ZMod}(2))` are {lean}`ZMod 2`-modules, so it applies to
morphisms there as well as to elements. For the same reason subtraction is addition, so an equation
$`x + y = z` is solved by moving $`y` across unchanged: $`x = z + y`.

## Main results

* {forward}`TauCeti.ZModModule.neg_one_pow_zsmul`: $`(-1)^r \cdot x = x` in a {lean}`ZMod 2`-module.
* {forward}`TauCeti.ZModModule.add_eq_iff_eq_add`: $`x + y = z \leftrightarrow x = z + y` in a
  {lean}`ZMod 2`-module.
-/

public section

namespace TauCeti.ZModModule

/-- In a {lean}`ZMod 2`-module, every sign $`(-1)^r` acts as the identity. -/
theorem neg_one_pow_zsmul {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) (r : ℕ) :
    ((-1 : ℤ) ^ r) • x = x := by
  simp [← Int.cast_smul_eq_zsmul (ZMod 2)]

/-- In a {lean}`ZMod 2`-module, a summand moves across an equation unchanged:
$`x + y = z \leftrightarrow x = z + y`. This is the module form of
{name}`CharTwo.add_eq_iff_eq_add`. -/
theorem add_eq_iff_eq_add {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {x y z : G} :
    x + y = z ↔ x = z + y := by
  rw [← ZModModule.sub_eq_add z y, eq_sub_iff_add_eq]

end TauCeti.ZModModule
