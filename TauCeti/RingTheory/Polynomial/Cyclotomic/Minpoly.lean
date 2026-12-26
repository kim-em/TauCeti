/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic factors of a minimal polynomial over $`\mathbb{Q}`

$`\Phi_a` is irreducible over $`\mathbb{Q}`, so it divides the minimal polynomial of an element $`x`
of a $`\mathbb{Q}`-algebra as soon as the minimal polynomial divides $`\Phi_a q` for some $`q` that
does not annihilate $`x`.

## Main results

* {forward}`Polynomial.cyclotomic_dvd_minpoly`: if
  $`\operatorname{minpoly}(\mathbb{Q}, x) \mid \Phi_a(q)` and $`q` does not annihilate $`x`, then
  $`\Phi_a \mid \operatorname{minpoly}(\mathbb{Q}, x)`.
-/

public section

namespace Polynomial

/-- If the minimal polynomial of {lean}`x` divides $`\Phi_a q` and {lean}`q` does not annihilate
{lean}`x`, then $`\Phi_a` divides the minimal polynomial, since $`\Phi_a` is irreducible over
$`\mathbb{Q}`. -/
theorem cyclotomic_dvd_minpoly {A : Type*} [Ring A] [Algebra ℚ A] {x : A} {a : ℕ} (ha : 0 < a)
    {q : ℚ[X]} (hq : minpoly ℚ x ∣ cyclotomic a ℚ * q) (hn : aeval x q ≠ 0) :
    cyclotomic a ℚ ∣ minpoly ℚ x := by
  by_contra h
  have hcop := ((cyclotomic.irreducible_rat ha).coprime_iff_not_dvd.2 h).symm
  exact hn (minpoly.dvd_iff.1 (hcop.dvd_of_dvd_mul_left hq))

end Polynomial

end
