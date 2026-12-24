/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.RingTheory.PowerSeries.Cartier
import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
import scripts.DocRoles

set_option doc.verso true

/-!
# Partition congruences from the Cartier operator

Over {forward_lean}`ZMod p` for a prime $`p`, write $`\Pi = \sum_n p(n) X^n` for the partition
series ({lean}`Nat.Partition.partCountGenFun 1`) and $`E` for the Euler product
$`\prod_{n \ge 1} (1 - X^n)`. Since $`\Pi E = 1`
({name}`Nat.Partition.partCountGenFun_one_mul_pentagonalSeries`), $`\Pi = \Pi^p E^{p-1}`, and
$`\Pi^p` is a series in $`X^p`, so the Cartier operator extracting the coefficients at $`p n + r`
sends $`\Pi` to $`\Pi` times the extraction from $`E^{p-1}`
({name}`PowerSeries.cartier_pow_card_mul`). Hence $`p` divides every $`p(p n + r)` as soon as the
coefficients of $`E^{p-1}` at $`p n + r` vanish modulo $`p`. Ramanujan's congruences modulo $`5` and
$`7` are instances.

## Main results

* {forward}`TauCeti.dvd_card_partition_mul_add_of_cartier_eq_zero`: the criterion above.
-/

public section

open PowerSeries

namespace TauCeti

/-- If the coefficients of $`E^{p-1}` at the exponents $`p n + r` vanish over {lean}`ZMod p`, where
$`E` is the Euler product, then {lean}`p` divides every $`p(p n + r)`. -/
theorem dvd_card_partition_mul_add_of_cartier_eq_zero {p r : ℕ} [Fact p.Prime] (hr : r < p)
    (hE : cartier (ZMod p) p r (pentagonalSeries (ZMod p) ^ (p - 1)) = 0) (n : ℕ) :
    p ∣ Fintype.card (p * n + r).Partition := by
  set P := Nat.Partition.partCountGenFun (1 : ZMod p)
  have hinv : P * pentagonalSeries (ZMod p) = 1 :=
    Nat.Partition.partCountGenFun_one_mul_pentagonalSeries (ZMod p)
  -- `Π = Π^{k+1} E^k` for every `k`, in particular for `k = p - 1`.
  have hP : P ^ (p - 1 + 1) * pentagonalSeries (ZMod p) ^ (p - 1) = P := by
    rw [pow_succ', mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at hP
  have hc := cartier_pow_card_mul (K := ZMod p) r (by rwa [ZMod.card]) P
    (pentagonalSeries (ZMod p) ^ (p - 1))
  rw [ZMod.card, hP, hE, mul_zero] at hc
  simpa [P, ZMod.natCast_eq_zero_iff] using congrArg (coeff n) hc

end TauCeti
