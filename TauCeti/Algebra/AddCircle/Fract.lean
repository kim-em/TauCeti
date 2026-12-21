/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Representatives in $`[0, 1)` on $`\operatorname{AddCircle}(1 : \Bbbk)` as fractional parts

On $`\operatorname{AddCircle}(1 : \Bbbk)` over a linearly ordered floor field, the representative in
$`[0, 1)` given by {name}`AddCircle.equivIco` applied to $`1` and $`0` is the fractional part of any
lift.

## Main declarations

* {forward}`AddCircle.coe_equivIco_one_apply_coe`: the representative in $`[0, 1)` of the class of
  $`a` is {name}`Int.fract` of $`a`.
* {forward}`AddCircle.fract_intCast_mul_equivIco`: the fractional part of $`c\langle x\rangle` is
  $`\langle c x\rangle`, where $`\langle y\rangle` is the representative of $`y`.
-/

public section

namespace AddCircle

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The representative in $`[0, 1)` of the class of {lean}`a` in {lean}`AddCircle (1 : 𝕜)` is
{lean}`Int.fract a`. -/
theorem coe_equivIco_one_apply_coe (a : 𝕜) :
    (equivIco 1 0 (a : AddCircle (1 : 𝕜)) : 𝕜) = Int.fract a := by
  rw [coe_equivIco_mk_apply, div_one, mul_one]

/-- The fractional part of {lean}`c` times the representative of {lean}`x` is the representative of
$`c \cdot x`. -/
theorem fract_intCast_mul_equivIco (c : ℤ) (x : AddCircle (1 : 𝕜)) :
    Int.fract (c * (equivIco 1 0 x : 𝕜)) = equivIco 1 0 (c • x) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← coe_zsmul, zsmul_eq_mul, coe_equivIco_one_apply_coe, coe_equivIco_one_apply_coe]
  have h : (c : 𝕜) * Int.fract a = c * a - ((c * ⌊a⌋ : ℤ) : 𝕜) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, Int.fract_sub_intCast]

end AddCircle
