/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Diagram
import scripts.DocRoles

set_option doc.verso true

/-!
# The shifted weights of the orthogonal groups

The Weyl dimension formulas for $`\operatorname{SO} (2n + 1)` (type $`B_n`) and
$`\operatorname{SO} (2n)` (type $`D_n`) both read a Young diagram $`\mu` through the integers
$`x_i = \mu_i + n - 1 - i`. For type $`D_n` the half-sum of the positive roots is
$`\rho = (n - 1, \ldots, 0)`, and the $`x_i` are the entries of $`\mu + \rho`; for type $`B_n` it is
$`\rho = (n - 1/2, \ldots, 1/2)`, and the $`x_i` are the entries of $`\mu + \rho` less $`1/2`. This
file records the sequence and the two properties of it that make the factors of both numerators
positive.

## Main definitions

* {forward}`TauCeti.orthogonalRhoShift`: the integers $`\mu_i + n - 1 - i`.
-/

public section

namespace TauCeti

variable (n : ℕ) (μ : YoungDiagram)

/-- The integers $`\mu_i + n - 1 - i`, shared by the orthogonal groups: the entries of $`\mu + \rho`
for the half-sum $`\rho = (n - 1, \ldots, 0)` of the positive roots of type $`D_n`
($`\operatorname{SO} (2n)`), and the entries $`\mu_i + n - i - 1/2` of $`\mu + \rho` less $`1/2` for
the half-sum $`\rho = (n - 1/2, \ldots, 1/2)` of the positive roots of type $`B_n`
($`\operatorname{SO} (2n + 1)`). Only the indices $`i < n` are used. -/
def orthogonalRhoShift (i : ℕ) : ℤ := μ.rowLen i + n - 1 - i

/-- The defining equation of {name}`TauCeti.orthogonalRhoShift`. -/
@[simp]
theorem orthogonalRhoShift_apply (i : ℕ) :
    orthogonalRhoShift n μ i = μ.rowLen i + n - 1 - i := (rfl)

variable {n μ} in
/-- The shifted entries are nonnegative below {lean}`n`. -/
theorem orthogonalRhoShift_nonneg {i : ℕ} (hi : i < n) : 0 ≤ orthogonalRhoShift n μ i := by
  rw [orthogonalRhoShift_apply]
  omega

/-- Adding the strictly decreasing $`\rho` to the weakly decreasing row lengths gives a strictly
decreasing sequence, which makes every factor of the orthogonal Weyl dimension numerators
positive. -/
theorem orthogonalRhoShift_strictAnti : StrictAnti (orthogonalRhoShift n μ) := by
  intro i j hij
  have := μ.rowLen_anti i j hij.le
  simp only [orthogonalRhoShift_apply]
  omega

end TauCeti
