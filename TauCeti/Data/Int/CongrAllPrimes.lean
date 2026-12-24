/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.Cofinite
public import TauCeti.Data.Int.Divisibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer vanishing and equality from divisibility

An integer divisible by every prime outside a finite set is zero by
{name}`Int.eq_zero_of_infinite_dvd`, and two integers congruent modulo every prime outside a finite
set are equal. "All but finitely many" is expressed as
{lean}`fun P : ℕ → Prop => ∀ᶠ ℓ in Filter.cofinite, P ℓ`.

The exceptions are what make these usable: an argument that produces congruences one prime at a time
is typically forced to omit a characteristic, and may omit it without weakening the conclusion;
{forward_lean}`Filter.eventually_cofinite_ne p` discharges a single omitted prime $`p`.
{name (scope := "TauCeti.LinearAlgebra.Matrix.QuadraticFormCongruence")}`TauCeti.Matrix.eq_quadratic_form_of_det_trace`
is such an argument.

## Main results

* {forward}`Int.eq_zero_of_eventually_prime_dvd`: an integer divisible by all but finitely many
  primes is zero.
* {forward}`Int.eq_of_eventually_prime_intCast_eq`: two integers agreeing in {forward_lean}`ZMod ℓ`
  for all but finitely many primes $`\mathcal{l}` are equal.

## Provenance

Ported from the AINTLIB HasseWeil project (Apache-2.0), revision 513e83879e2f, file
HasseWeil/WeilPairing/IntegerSeparation.lean, declarations the source's lemma that an integer
divisible by every prime other than p is zero and
[int_eq_of_congr_all_primes_ne][AINTLIB-53]. The source statements exclude a single prime $`p`;
here they are generalized to a cofinite set of primes, the names follow Mathlib's convention of
naming after the conclusion, and the proofs are shortened.

[AINTLIB-53]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/IntegerSeparation.lean#L53
-/

public section

namespace Int

/-- *An integer divisible by all but finitely many primes is zero.* -/
theorem eq_zero_of_eventually_prime_dvd {D : ℤ}
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → (ℓ : ℤ) ∣ D) : D = 0 := by
  refine eq_zero_of_infinite_dvd D
    (Nat.infinite_setOfPred_prime.sdiff (Filter.eventually_cofinite.mp h)) ?_
  exact fun ℓ hℓ ↦ not_not.mp hℓ.2 hℓ.1

/-- *Two integers agreeing modulo all but finitely many primes are equal.* -/
theorem eq_of_eventually_prime_intCast_eq {A B : ℤ}
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → (A : ZMod ℓ) = (B : ZMod ℓ)) : A = B :=
  (sub_eq_zero.mp <| eq_zero_of_eventually_prime_dvd <| h.mono fun ℓ hℓ hp ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub A B ℓ).mp (hℓ hp)).symm

end Int
