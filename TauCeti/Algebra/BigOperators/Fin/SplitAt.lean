/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a product over {forward_lean}`Fin k` at an index

For $`i \le k`, a product over {forward_lean}`Fin k` is the product over its first $`i` indices
times the product over its last $`k - i` indices ({forward}`Fin.prod_univ_eq_prod_mul_prod_of_le`).
Mathlib's {name}`Fin.prod_univ_add` states this for a product over {forward_lean}`Fin (a + b)`; the
version here keeps the index type {forward_lean}`Fin k` and indexes the two pieces by
$`\langle a, \_ \rangle` and $`\langle i + b, \_ \rangle`, the form in which the pieces arise when a
tuple on {forward_lean}`Fin k` is cut after its first $`i` entries.
-/

public section

namespace Fin

/-- *A product over {lean}`Fin k` splits at any $`i \le k`* into the product over the first
{lean}`i` indices and the product over the last $`k - i` indices. -/
@[to_additive /-- *A sum over {lean}`Fin k` splits at any $`i \le k`* into the sum over the first
{lean}`i` indices and the sum over the last $`k - i` indices. -/]
theorem prod_univ_eq_prod_mul_prod_of_le {M : Type*} [CommMonoid M] {k i : ℕ} (hi : i ≤ k)
    (f : Fin k → M) :
    ∏ j, f j = (∏ a : Fin i, f ⟨a, by omega⟩) * ∏ b : Fin (k - i), f ⟨i + b, by omega⟩ := by
  rw [← prod_congr' f (Nat.add_sub_cancel' hi), prod_univ_add]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => congrArg f (Fin.ext (by simp)))
    (Finset.prod_congr rfl fun b _ => congrArg f (Fin.ext (by simp)))

end Fin
