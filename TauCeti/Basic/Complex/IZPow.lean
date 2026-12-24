/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.NormNum.Eq
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer powers of $`i` equal to $`\pm i`

Since $`i` has multiplicative order four, $`i^m` depends only on {forward_lean}`m % 4`
({name}`Complex.I_zpow_eq_zpow_mod`). This file records when an integer power of $`i` is $`i` or
$`-i`.

## Main results

* {forward}`TauCeti.Complex.I_zpow_eq_I_iff`: $`i^m = i` exactly when {forward_lean}`m % 4 = 1`.
* {forward}`TauCeti.Complex.I_zpow_eq_neg_I_iff`: $`i^m = -i` exactly when
  {forward_lean}`m % 4 = 3`.
-/

public section

namespace TauCeti.Complex

open _root_.Complex

/-- An integer power $`i^m` equals $`i` exactly when $`m \equiv 1 (\operatorname{mod}(4))`. -/
theorem I_zpow_eq_I_iff (m : ℤ) : I ^ m = I ↔ m % 4 = 1 := by
  rw [I_zpow_eq_zpow_mod]
  obtain h | h | h | h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  all_goals norm_num [h, Complex.ext_iff]

/-- An integer power $`i^m` equals $`-i` exactly when $`m \equiv 3 (\operatorname{mod}(4))`. -/
theorem I_zpow_eq_neg_I_iff (m : ℤ) : I ^ m = -I ↔ m % 4 = 3 := by
  rw [I_zpow_eq_zpow_mod]
  obtain h | h | h | h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  all_goals norm_num [h, Complex.ext_iff]

end TauCeti.Complex
