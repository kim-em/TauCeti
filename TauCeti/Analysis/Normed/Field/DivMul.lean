/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dividing and multiplying back by the same element in a normed division ring

In a division ring $`x / p \cdot p` is $`x` when $`p \ne 0` and $`0` when $`p = 0`, since
$`x / 0 = 0`. Hence neither multiplying back nor clearing $`x` with it enlarges the norm, whatever
$`p` is:

* {forward}`TauCeti.norm_div_mul_norm_le`: $`\|x / p\| \cdot \|p\| \le \|x\|`;
* {forward}`TauCeti.norm_sub_div_mul_self_le`: $`\|x - x / p \cdot p\| \le \|x\|`.
-/

public section

namespace TauCeti

variable {K : Type*} [NormedDivisionRing K]

/-- Multiplying a quotient back by its divisor does not enlarge the norm:
$`\|x / p\| \cdot \|p\| \le \|x\|`, with equality for $`p \ne 0` and left side $`0` for $`p = 0`. -/
theorem norm_div_mul_norm_le (x p : K) : ‖x / p‖ * ‖p‖ ≤ ‖x‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [← norm_mul, div_mul_cancel₀ _ hp]

/-- Clearing {lean}`x` with the quotient by any {lean}`p` does not enlarge it:
$`\|x - x / p \cdot p\| \le \|x\|`, the left side being $`0` for $`p \ne 0` and $`\|x\|` for
$`p = 0`. -/
theorem norm_sub_div_mul_self_le (x p : K) : ‖x - x / p * p‖ ≤ ‖x‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp [div_mul_cancel₀ _ hp]

end TauCeti
