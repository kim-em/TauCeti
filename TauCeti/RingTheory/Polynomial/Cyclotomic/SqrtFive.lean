/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The fifth cyclotomic polynomial over a field containing $`\sqrt{5}`

Over any field $`E` of characteristic different from $`2` containing a square root $`s` of $`5`, the
fifth cyclotomic polynomial factors as

$`\Phi_5 = (X^2 - \alpha X + 1)(X^2 - \beta X + 1)`, with $`\alpha = (s - 1)/2` and
$`\beta = (-s - 1)/2`,

because $`\alpha + \beta = -1` and $`\alpha\beta = (1 - s^2)/4 = -1`. In particular $`\Phi_5` is not
irreducible over $`E`.

The hypothesis $`2 \ne 0` is genuinely needed: over {lean}`ZMod 2` one has $`1^2 = 5` while
$`\Phi_5` is irreducible, since $`2` has order $`4` modulo $`5`.

## Main results

* {forward}`Polynomial.cyclotomic_five_eq_mul_of_sq_eq_five`: the explicit factorisation.
* {forward}`Polynomial.not_irreducible_cyclotomic_five_of_sq_eq_five`: $`\Phi_5` is reducible over
  $`E`.

## References

Over $`K = \mathbb{Q}(\sqrt{5})` the fifth cyclotomic polynomial is reducible. This is why
irreducibility of $`\Phi_q` over a general base needs a hypothesis such as unramifiedness: $`5`
ramifies in $`\mathbb{Q}(\sqrt{5})`.

That $`\mathbb{Q}(\sqrt{5})` is the quadratic subfield of $`\mathbb{Q}(\zeta_5)` is Sharifi,
_Algebraic Number Theory_, Lemma 3.2.2.
-/

public section

namespace Polynomial

variable {E : Type*} [Field E] [NeZero (2 : E)]

/-- *$`\Phi_5` factors over a field containing $`\sqrt{5}`.* With $`s^2 = 5` the two factors are
$`X^2 - ((s - 1)/2) X + 1` and $`X^2 - ((-s - 1)/2) X + 1`.

Source: Sharifi, _Algebraic Number Theory_, Lemma 3.2.2
($`\mathbb{Q}(\sqrt{5}) \subseteq \mathbb{Q}(\mu_5)`), made explicit. -/
theorem cyclotomic_five_eq_mul_of_sq_eq_five {s : E} (hs : s ^ 2 = 5) :
    cyclotomic 5 E = (X ^ 2 - C ((s - 1) / 2) * X + 1) * (X ^ 2 - C ((-s - 1) / 2) * X + 1) := by
  have h2 : (2 : E) ≠ 0 := NeZero.ne 2
  have e1 : (s - 1) / 2 + (-s - 1) / 2 = -1 := by field_simp; ring
  have e2 : (s - 1) / 2 * ((-s - 1) / 2) = -1 := by field_simp; linear_combination (-1 : E) * hs
  have key : C ((s - 1) / 2) + C ((-s - 1) / 2) = (-1 : E[X]) := by rw [← C_add, e1, C_neg, C_1]
  have key2 : C ((s - 1) / 2) * C ((-s - 1) / 2) = (-1 : E[X]) := by rw [← C_mul, e2, C_neg, C_1]
  rw [cyclotomic_five]
  linear_combination (X ^ 3 + X) * key - X ^ 2 * key2

/-- *$`\Phi_5` is reducible over a field containing $`\sqrt{5}`.*

This bounds no degree by itself: {lean}`E` may already contain $`\zeta_5`, in which case $`\Phi_5`
splits into linear factors. What the statement gives is reducibility, and hence that $`\Phi_5` is
_not_ the minimal polynomial of a primitive fifth root of unity over {lean}`E`. -/
theorem not_irreducible_cyclotomic_five_of_sq_eq_five (h5 : ∃ x : E, x ^ 2 = 5) :
    ¬ Irreducible (cyclotomic 5 E) := by
  obtain ⟨s, hs⟩ := h5
  intro hirr
  have hdeg : ∀ a : E, (X ^ 2 - C a * X + 1 : E[X]).natDegree = 2 := fun a ↦ by
    simpa [sub_eq_add_neg] using
      natDegree_quadratic (a := (1 : E)) (b := -a) (c := 1) one_ne_zero
  rcases hirr.isUnit_or_isUnit (cyclotomic_five_eq_mul_of_sq_eq_five hs) with h | h <;>
    simpa [hdeg] using natDegree_eq_zero_of_isUnit h

end Polynomial
