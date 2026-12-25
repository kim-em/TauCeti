/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of $`1 + r \cdot B` to first order in $`r`

Mathlib's {name}`Matrix.det_one_add_smul` expands $`\det (1 + r \cdot B)` as
$`1 + \operatorname{trace}(B) \cdot r` plus a multiple of $`r^2`. This file regroups that expansion
as $`1 + r(\operatorname{trace}(B) + r(Q))`, and deduces that when $`\det (1 + r \cdot B) = 1` for a
non-zero-divisor $`r`, then $`r` divides the trace of $`B`. For instance, a matrix
$`1 + p^{k + 1} B` of determinant one over $`\mathbb{Z}_p` has $`p \mid \operatorname{trace}(B)`.

## Main results

* {forward}`Matrix.exists_det_one_add_smul_eq`:
  $`\det(1 + r \cdot B) = 1 + r(\operatorname{trace}(B) + r(Q))` for some $`Q`.
* {forward}`Matrix.dvd_trace_of_det_one_add_smul_eq_one`: if $`r` is a non-zero-divisor and
  $`\det (1 + r \cdot B) = 1`, then $`r \mid \operatorname{trace}(B)`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Expansion of the determinant to first order:
$`\det(1 + r \cdot B) = 1 + r(\operatorname{trace}(B) + r(Q))` for some $`Q`. -/
theorem exists_det_one_add_smul_eq (r : R) (B : Matrix n n R) :
    ∃ Q, (1 + r • B).det = 1 + r * (B.trace + r * Q) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, (1 + r • B).det = 1 + B.trace * r + Q * r ^ 2 := ⟨_, det_one_add_smul r B⟩
  exact ⟨Q, by rw [hQ]; ring⟩

/-- If {lean}`r` is a non-zero-divisor and $`1 + r \cdot B` has determinant one, then {lean}`r`
divides the trace of {lean}`B`. -/
theorem dvd_trace_of_det_one_add_smul_eq_one {r : R} (hr : r ∈ nonZeroDivisors R)
    {B : Matrix n n R} (h : (1 + r • B).det = 1) : r ∣ B.trace := by
  obtain ⟨Q, hQ⟩ := exists_det_one_add_smul_eq r B
  have h0 : r * (B.trace + r * Q) = 0 := by linear_combination h - hQ
  exact ⟨-Q, by linear_combination (mul_left_mem_nonZeroDivisors_eq_zero_iff hr).mp h0⟩

end Matrix
