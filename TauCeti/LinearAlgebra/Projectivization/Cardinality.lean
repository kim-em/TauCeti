/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of lines of $`k^{\iota}`

Over a finite division ring $`k` with $`q` elements, the projective space $`\mathbb{P}(k^n)` has
$`(q^n - 1)/(q - 1)` points ({name}`Projectivization.card''`), so
$`\#\mathbb{P}(k^n) \cdot (q - 1) \le q^n`. This file states that product bound with
{name}`Nat.card` for an arbitrary division ring $`k` and an arbitrary index type $`\iota`. It holds
trivially outside the finite case: when $`\iota` is infinite, $`\mathbb{P}(k^{\iota})` is infinite,
so its {name}`Nat.card` is $`0`; when $`k` is infinite, $`\#k - 1` is $`0` in $`\mathbb{N}` (and
$`-1` in an ordered ring). Only for finite $`k` does it read as the quotient bound
$`\#\mathbb{P}(k^{\iota}) \le q^{\#\iota}/(q - 1)`. This is the form in which the number of lines of
$`k^n` enters bounds by powers of $`q`, such as those for the step weights of Kneser's neighbour
method.

## Main results

* {forward}`Projectivization.card_pi_mul_le_pow`:
  $`\#\mathbb{P}(k^{\iota}) \cdot (\#k - 1) \le \#k^{\#\iota}` in $`\mathbb{N}`.
* {forward}`Projectivization.cast_card_pi_mul_le_pow`: the same bound read in an ordered ring, with
  the subtraction $`\#k - 1` taken there.
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-- *The number of lines of $`k^{\iota}`.* Over a division ring {lean}`k`,
$`\#\mathbb{P}(k^{\iota}) \cdot (\#k - 1) \le \#k^{\#\iota}`, all read with {name}`Nat.card` and
with truncated subtraction in $`\mathbb{N}`. For finite {lean}`k` this says that
$`\mathbb{P}(k^{\iota})` has at most $`\#k^{\#\iota}/(\#k - 1)` points; for infinite {lean}`k` both
$`\#k` and $`\#k - 1` are $`0`. -/
theorem card_pi_mul_le_pow (k ι : Type*) [DivisionRing k] :
    Nat.card (ℙ k (ι → k)) * (Nat.card k - 1) ≤ Nat.card k ^ Nat.card ι :=
  card k (ι → k) ▸ (Nat.sub_le _ _).trans TauCeti.natCard_fun_le

/-- *The number of lines of $`k^{\iota}`, read in an ordered ring.* Over a division ring {lean}`k`,
$`\#\mathbb{P}(k^{\iota}) \cdot (\#k - 1) \le \#k^{\#\iota}` in any ordered ring {lean}`R`, with the
subtraction taken in {lean}`R`: this is {name}`Projectivization.card_pi_mul_le_pow` when {lean}`k`
is finite, and for infinite {lean}`k` the left side is $`-\#\mathbb{P}(k^{\iota}) \le 0`. -/
theorem cast_card_pi_mul_le_pow (k ι : Type*) [DivisionRing k] {R : Type*} [Ring R]
    [PartialOrder R] [IsOrderedRing R] :
    (Nat.card (ℙ k (ι → k)) : R) * ((Nat.card k : R) - 1) ≤ (Nat.card k : R) ^ Nat.card ι := by
  rcases Nat.eq_zero_or_pos (Nat.card k) with h | h
  · rw [h, Nat.cast_zero, zero_sub, mul_neg_one]
    exact (neg_nonpos.2 (Nat.cast_nonneg _)).trans (pow_nonneg le_rfl _)
  · rw [← Nat.cast_one, ← Nat.cast_sub h, ← Nat.cast_mul, ← Nat.cast_pow]
    exact Nat.mono_cast (card_pi_mul_le_pow k ι)

end Projectivization
