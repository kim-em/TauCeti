/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.Localization.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Localizations at prime ideals

## The algebra structure between localizations at primes lying over each other

For a prime $`P` of an $`A`-algebra $`B` lying over a prime $`p` of $`A`, Mathlib's
{name}`Localization.AtPrime.algebraOfLiesOver` applied to $`p` and $`P` makes
{name}`Localization.AtPrime` at $`P` an algebra over {name}`Localization.AtPrime` at $`p`. It is not
an instance, so statements involving it may meet another algebra structure between the same
localizations.

## Main results

* {forward}`Localization.AtPrime.algebraOfLiesOver_eq`: every algebra structure on
  {name}`Localization.AtPrime` at $`P` over {name}`Localization.AtPrime` at $`p` compatible with
  that of $`A` is {name}`Localization.AtPrime.algebraOfLiesOver` applied to $`p` and $`P`.

## Powers of a principal prime

For a prime element $`\pi` of a commutative ring $`A` without zero divisors, the contraction to $`A`
of the $`n`-th power of the maximal ideal of the localization at $`(\pi)` is $`(\pi^n)`: the
symbolic powers of a principal prime are its ordinary powers.

* {forward}`Localization.AtPrime.under_maximalIdeal_pow_eq_span_pow`:
  $`(\mathfrak{m}^n) \cap A = (\pi^n)` for the localization at $`(\pi)`.
-/

public section

namespace Localization.AtPrime

/-- Every algebra structure on {lean}`Localization.AtPrime P` over {lean}`Localization.AtPrime p`
compatible with that of {lean}`A` is {lean}`Localization.AtPrime.algebraOfLiesOver p P`. -/
theorem algebraOfLiesOver_eq {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [alg : Algebra (Localization.AtPrime p) (Localization.AtPrime P)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P)] :
    algebraOfLiesOver p P = alg :=
  Algebra.algebra_ext _ _ <| RingHom.ext_iff.mp (algebraMap_eq p P).symm

/-- *Symbolic powers of a principal prime.* For a prime element {lean}`π` of a commutative ring
without zero divisors and $`\mathfrak{p} = (\pi)`, the contraction of the {lean}`n`-th power of the
maximal ideal of $`A_{\mathfrak{p}}` is $`(\pi^n)`. -/
theorem under_maximalIdeal_pow_eq_span_pow {A : Type*} [CommRing A] [IsCancelMulZero A]
    {𝔭 : Ideal A} [𝔭.IsPrime] {π : A} (hπ : Prime π) (h𝔭 : 𝔭 = Ideal.span {π}) (n : ℕ) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ n).under A = Ideal.span {π ^ n} := by
  subst h𝔭
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, ← map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Ideal.span {π}).primeCompl,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨fun ⟨s, hs, hsx⟩ ↦ hπ.pow_dvd_of_dvd_mul_left n ?_ (Ideal.mem_span_singleton.mp hsx),
    fun hx ↦ ⟨1, Submonoid.one_mem _, by rwa [one_mul, Ideal.mem_span_singleton]⟩⟩
  rwa [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton] at hs

end Localization.AtPrime
