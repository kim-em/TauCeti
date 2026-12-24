/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Algebra.Group.Pow
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal polynomial degree of prime-power roots of unity over finite fields

Over a finite field $`k` of order $`q`, if $`r \mid q - 1` for every prime $`r \mid n` (and
$`4 \mid q - 1` when $`2 \mid n`), and $`\xi` is a primitive $`(q^n - 1)`-th root of unity in an
integral domain $`k`-algebra $`K`, then every prime power $`\xi^{l^a}` ($`l` prime) has minimal
polynomial of degree $`n` over $`k`. This combines
{name}`IsPrimitiveRoot.minimalPeriod_pow_prime_pow` from
{module}`TauCeti.RingTheory.RootsOfUnity.MinimalPeriod` with
{name}`TauCeti.FiniteField.pow_card_pow_eq_self_iff` and
{name}`TauCeti.FiniteField.pow_card_pow_natDegree_minpoly` from
{module}`TauCeti.FieldTheory.Finite.Minpoly.Orbit`.

## Main results

* {forward}`TauCeti.FiniteField.natDegree_minpoly_pow_prime_pow`:
  $`\deg(\operatorname{minpoly}_k(\xi^{l^a})) = n`.

## Attribution

Adapted from grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC),
[src/Lib/LocalGL/Green/LabelCharacters.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/LabelCharacters.lean)
(the source's lemma on injectivity of powers of a primitive root on an initial segment), generalized
to arbitrary $`n` whose prime factors $`r` divide $`q - 1` (with $`4 \mid q - 1` if $`2 \mid n`) and
connected to {name}`minpoly` via {module}`TauCeti.FieldTheory.Finite.Minpoly.Orbit`.
-/

public section

namespace TauCeti.FiniteField

/-- Over a finite field {lean}`k` of order $`q`, if $`r \mid q - 1` for every prime $`r \mid n`,
$`4 \mid q - 1` when $`2 \mid n`, {lean}`l` is prime, and {lean}`ξ` is a primitive $`(q^n - 1)`-th
root of unity in an integral domain {lean}`k`-algebra {lean}`K`, then the minimal polynomial of
$`\xi^{l^a}` over {lean}`k` has degree {lean}`n`. -/
theorem natDegree_minpoly_pow_prime_pow {k K : Type*} [Field k] [Fintype k] [CommRing K]
    [IsDomain K] [Algebra k K] {ξ : K} {n l : ℕ} (a : ℕ)
    (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ Fintype.card k - 1)
    (h4 : 2 ∣ n → 4 ∣ Fintype.card k - 1) (hl : l.Prime)
    (hξ : IsPrimitiveRoot ξ (Fintype.card k ^ n - 1)) :
    (minpoly k (ξ ^ l ^ a)).natDegree = n := by
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have hqn_pos : 0 < Fintype.card k ^ n - 1 :=
    Nat.pow_sub_one_pos_of_forall_prime_dvd hq hdvd
  have hpow : (ξ ^ l ^ a) ^ (Fintype.card k ^ n - 1) = 1 := by
    rw [pow_right_comm, hξ.pow_eq_one, one_pow]
  have hfix_n : (ξ ^ l ^ a) ^ Fintype.card k ^ n = ξ ^ l ^ a := by
    have h :=
      (((hξ.isUnit hqn_pos.ne').pow (l ^ a)).isPeriodicPt_pow_iff (zero_lt_one.trans hq) n).mpr hpow
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate] at h
  have hint : IsIntegral k (ξ ^ l ^ a) := .of_pow hqn_pos (hpow ▸ isIntegral_one)
  have hper : Function.IsPeriodicPt (· ^ Fintype.card k) (minpoly k (ξ ^ l ^ a)).natDegree
      (ξ ^ l ^ a) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
    exact pow_card_pow_natDegree_minpoly k hint
  have hmin := hξ.minimalPeriod_pow_prime_pow a hq hdvd h4 hl
  exact Nat.dvd_antisymm
    ((pow_card_pow_eq_self_iff (minpoly.irreducible hint) (minpoly.aeval k _)).mp hfix_n)
    (hmin ▸ hper.minimalPeriod_dvd)

end TauCeti.FiniteField
