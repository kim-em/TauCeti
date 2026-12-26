/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import TauCeti.RingTheory.Valuation.Pair
import Mathlib.Tactic.LinearCombination

set_option doc.verso true

/-!
# Valuation pairs in commutative star rings

Let $`A` be a commutative ring with an involution in which $`2` is a unit, and $`S` a valuation
pair in $`A` ({name}`Subring.IsValuationPair`). Then for every $`x \in A` there are $`a` and
$`b = 1 + x a` with the same norm,
$`\operatorname{conj}(a) \cdot a = \operatorname{conj}(b) \cdot b`. The valuation pair gives an
idempotent $`e` such that $`d = x (1 - x) - e (x (1 - x) - (1 + x))` divides both
$`x (1 - x)` and $`1 + x`; as $`(2 - x) (1 + x) - x (1 - x) = 2` is a unit, so is $`d`, and
$`a = d^{-1} (x (1 - e) - e^*)` works.

This is the norm step of Landherr's theorem, applied over the adeles of a CM field, where both the
infinite and the finite components have a valuation pair.

## Main results

* {forward}`Subring.IsValuationPair.exists_one_add_mul_eq_and_star_mul_self_eq`: over a valuation
  pair in a commutative star ring with $`2` a unit, every $`x` admits $`a` and $`b = 1 + x a` of
  equal norm.

## Provenance

Adapted from [New.Core.exists\_norm\_eq\_norm\_one\_add\_mul][Landherr-202] in [grh-lean’s Landherr
file at 72fead1](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[Landherr-202]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean#L202
-/

public section

namespace Subring.IsValuationPair

/-- In a commutative ring {lean}`A` with involution in which $`2` is a unit and which has a
valuation pair {lean}`S`, for every {lean}`x` there are $`a` and $`b = 1 + x a` with
$`\operatorname{conj}(a) \cdot a = \operatorname{conj}(b) \cdot b`. -/
theorem exists_one_add_mul_eq_and_star_mul_self_eq {A : Type*} [CommRing A] [StarRing A]
    {S : Subring A} (hS : S.IsValuationPair) (h2 : IsUnit (2 : A)) (x : A) :
    ∃ a b : A, 1 + x * a = b ∧ star a * a = star b * b := by
  -- An idempotent `e` with `d = x (1 - x) - e (x (1 - x) - (1 + x))` dividing both terms.
  obtain ⟨e, he, hle⟩ := Subring.isValuationPair_iff.1 hS (x * (1 - x)) (1 + x)
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1
    (le_sup_left.trans hle (Submodule.mem_span_singleton_self _))
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1
    (le_sup_right.trans hle (Submodule.mem_span_singleton_self _))
  rw [Subring.smul_def, smul_eq_mul] at hp hq
  have he' : (e : A) * e = e := congrArg Subtype.val he
  -- As `(2 - x) (1 + x) - x (1 - x) = 2` is a unit, so is `d`, with inverse `z`.
  obtain ⟨t, ht⟩ := h2.exists_left_inv
  set z : A := t * ((2 - x) * q - p)
  have hz : z * (x * (1 - x) - e * (x * (1 - x) - (1 + x))) = 1 := by
    linear_combination ht + t * (2 - x) * hq - t * hp
  refine ⟨z * (x * (1 - e) - star (e : A)), z * (x * (1 - star (e : A)) + e), ?_, ?_⟩
  · linear_combination (-1 : A) * hz
  · -- Both brackets have norm `x x* (1 - e) (1 - e*) + e e*`, as `e` and `e*` are idempotent.
    have he_star : star (e : A) * star (e : A) = star (e : A) := by rw [← star_mul, he']
    simp only [star_mul', star_sub, star_add, star_one, star_star]
    linear_combination star z * z * (x + star x) * (he_star + he')

end Subring.IsValuationPair
