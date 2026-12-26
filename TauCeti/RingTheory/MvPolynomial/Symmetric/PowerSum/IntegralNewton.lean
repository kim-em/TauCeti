/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral Newton polynomials in power sums

{forward}`TauCeti.integralNewtonPolynomial` $`j` $`m` is the integral recurrence $`P_{0,m} = 1`,
$`P_{j+1,m} = X_m P_{j,1} - j P_{j,m+1}`. At power sums, $`P_{j,1}` evaluates to $`j!` times the
elementary symmetric function. Unlike the division-based family expressing elementary symmetric
functions in power sums, this family uses no division and is meaningful over every commutative ring;
the extra index supports the geometric-power evaluations in
{module -checked}`TauCeti.RingTheory.TraceFunctional.Newton`. This family recovers factorially
scaled elementary symmetric functions from power sums, whereas the Newton polynomial family
expresses power sums in elementary symmetric functions.

## Main declarations

* {forward}`TauCeti.integralNewtonPolynomial`, {forward}`TauCeti.integralNewtonPolynomial_zero` and
  {forward}`TauCeti.integralNewtonPolynomial_succ` define and characterize the recurrence.
* {forward}`TauCeti.map_integralNewtonPolynomial` changes its coefficient ring.
* {forward}`Multiset.eval_integralNewtonPolynomial` evaluates it at power sums.

## Provenance

{forward}`TauCeti.integralNewtonPolynomial` and its multiset evaluation adapt the source's Newton
polynomial definition and the source's lemma evaluating it in
[src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean][Pseudorepresentations] in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). The commutative-ring generality is new here.

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed. (1995), Chapter I, §2.

[Pseudorepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MvPolynomial Finset

namespace TauCeti

variable {k : Type*} [CommRing k]

/-- The integral Newton recurrence $`P_{0,m} = 1`, $`P_{j+1,m} = X_m P_{j,1} - j P_{j,m+1}`.
Evaluating $`P_{j,1}` at power sums gives $`j!` times the $`j`-th elementary symmetric function. -/
noncomputable def integralNewtonPolynomial : ℕ → ℕ → MvPolynomial ℕ k :=
  Nat.rec 1 fun j b m ↦ X m * b 1 - j • b (m + 1)

/-- The initial Newton polynomial is one. -/
@[simp]
lemma integralNewtonPolynomial_zero (m : ℕ) :
    integralNewtonPolynomial 0 m = (1 : MvPolynomial ℕ k) :=
  (rfl)

/-- The recursion that defines {name}`integralNewtonPolynomial`. -/
lemma integralNewtonPolynomial_succ (j m : ℕ) :
    integralNewtonPolynomial (j + 1) m =
      (X m * integralNewtonPolynomial j 1 -
        j • integralNewtonPolynomial j (m + 1) : MvPolynomial ℕ k) :=
  (rfl)

/-- Changing coefficients preserves the integral Newton recurrence. -/
@[simp]
lemma map_integralNewtonPolynomial {S : Type*} [CommRing S] (j m : ℕ) (f : k →+* S) :
    MvPolynomial.map f (integralNewtonPolynomial j m) = integralNewtonPolynomial j m := by
  induction j generalizing m with
  | zero => simp
  | succ j ih => simp [integralNewtonPolynomial_succ, ih]

/-- Newton's identities without denominators: evaluating at the power sums of a multiset
returns the elementary symmetric function multiplied by the factorial of its degree. -/
lemma _root_.Multiset.eval_integralNewtonPolynomial (s : Multiset k) :
    ∀ j : ℕ, eval (fun m : ℕ ↦ (s.map fun a : k ↦ a ^ m).sum) (integralNewtonPolynomial j 1) =
      j.factorial * s.esymm j := by
  -- Adding a root `a` adds `a ^ m` to each power sum `p m`.
  have add_pow_eval (a : k) (p : ℕ → k) (j m : ℕ) :
      eval (fun m ↦ a ^ m + p m) (integralNewtonPolynomial (j + 1) m) =
        eval p (integralNewtonPolynomial (j + 1) m) +
          j * a * eval p (integralNewtonPolynomial j m) +
          a ^ m * eval p (integralNewtonPolynomial j 1) := by
    induction j generalizing m with
    | zero => simp [integralNewtonPolynomial_succ, integralNewtonPolynomial_zero, add_comm]
    | succ j ih =>
      -- unfold `integralNewtonPolynomial (j + 2) m` and apply `ih` at `1` and at `m + 1`
      simp only [integralNewtonPolynomial_succ (j + 1), map_sub, map_mul, map_nsmul, eval_X, ih]
      -- unfold `integralNewtonPolynomial (j + 1) m` from the right-hand side
      simp only [integralNewtonPolynomial_succ j, map_sub, map_mul, eval_X, nsmul_eq_mul,
        map_natCast]
      push_cast
      ring
  have const_coeff (j m : ℕ) : (integralNewtonPolynomial (j + 1) m).constantCoeff = (0 : k) := by
    induction j generalizing m <;> simp_all [integralNewtonPolynomial_succ]
  intro j
  induction s using Multiset.induction generalizing j with
  | empty =>
    -- all power sums are zero, so only the constant coefficient is left
    cases j with
    | zero => simp
    | succ j =>
      rw [Multiset.esymm_of_card_lt (by simp)]
      simp [const_coeff]
  | cons a s ih =>
    rcases j with _ | j
    · simp
    -- The power sums of `a ::ₘ s` are `a ^ m` plus those of `s`; `add_pow_eval` and `ih` expand
    -- the left side, and `esymm (j + 1)` of `a ::ₘ s` is `esymm (j + 1) + a * esymm j` of `s`.
    simp only [Multiset.map_cons, Multiset.sum_cons, add_pow_eval, ih]
    rw [Multiset.esymm_cons, Nat.factorial_succ]
    push_cast
    ring

end TauCeti
