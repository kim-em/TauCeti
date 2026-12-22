/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer models of polynomials

A polynomial $`p` in the variables $`\sigma` with coefficients in a commutative ring $`R` is the
image of an integer polynomial $`p_0` in the variables $`\sigma \oplus R` under the substitution
that sends {forward_lean}`Sum.inl i` to $`X(i)` and {forward_lean}`Sum.inr r` to the constant
$`C(r)`: the variable {forward_lean}`Sum.inr r` stands for the coefficient $`r`. The value of $`p`,
with its coefficients mapped along a ring homomorphism $`f` from $`R` to $`S`, at a point
$`y : \sigma \to S` is the value of $`p_0` at {forward_lean}`Sum.elim y f`.

Integer models make statements about polynomials with coefficients in a fixed ring accessible to
constructions that only handle integer polynomials, with the coefficients as extra variables.

## Main results

* {forward}`MvPolynomial.exists_aeval_X_C_eq`: every polynomial has an integer model.
* {forward}`MvPolynomial.eval_map_aeval_X_C`: evaluation of the polynomial with integer model
  $`p_0`.
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- A polynomial with coefficients in a commutative ring {lean}`R` is the image of an integer
polynomial in the variables $`\sigma \oplus R` under the substitution of $`X(i)` for
{forward_lean}`Sum.inl i` and of the constant $`C(r)` for {forward_lean}`Sum.inr r`: the variable
{forward_lean}`Sum.inr r` stands for the coefficient $`r`. -/
theorem exists_aeval_X_C_eq (p : MvPolynomial σ R) :
    ∃ p₀ : MvPolynomial (σ ⊕ R) ℤ, aeval (Sum.elim X C) p₀ = p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨X (Sum.inr r), by simp⟩
  | add p q hp hq =>
    obtain ⟨p₀, rfl⟩ := hp
    obtain ⟨q₀, rfl⟩ := hq
    exact ⟨p₀ + q₀, by simp⟩
  | mul_X p i hp =>
    obtain ⟨p₀, rfl⟩ := hp
    exact ⟨p₀ * X (Sum.inl i), by simp⟩

/-- The polynomial with integer model {lean}`p₀`, with coefficients mapped along a ring homomorphism
{lean}`f : R →+* S` and evaluated at $`y : \sigma \to S`, is {lean}`p₀` evaluated at
{lean}`Sum.elim y f`. For {lean}`f` the identity this is the evaluation of the polynomial itself at
a point of {lean}`R`. -/
theorem eval_map_aeval_X_C (f : R →+* S) (p₀ : MvPolynomial (σ ⊕ R) ℤ) (y : σ → S) :
    eval y ((aeval (Sum.elim X C) p₀).map f) = aeval (Sum.elim y f) p₀ := by
  induction p₀ using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rcases i with i | r <;> simp [hp]

end MvPolynomial
