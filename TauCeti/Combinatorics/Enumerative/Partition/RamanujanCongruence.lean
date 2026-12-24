/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Congruence
public import TauCeti.RingTheory.QCalculus.Jacobi.Cube
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramanujan's partition congruences modulo $`5` and $`7`

For every $`n`, the number of partitions satisfies $`p(5n + 4) \equiv 0 (\operatorname{mod}(5))` and
$`p(7n + 5) \equiv 0 (\operatorname{mod}(7))`.

## Main results

* {forward}`TauCeti.five_dvd_card_partition_five_mul_add_four`: $`5 \mid p(5n + 4)`.
* {forward}`TauCeti.seven_dvd_card_partition_seven_mul_add_five`: $`7 \mid p(7n + 5)`.

## Proof

Ramanujan's argument, read in $`\mathbb{F}_{\ell}[[X]]`. Write $`\Pi` for the partition series
({lean}`Nat.Partition.partCountGenFun 1`) and $`E` for the Euler product, so $`\Pi E = 1`, and let
$`J = E^3` be Jacobi's series. Then $`\Pi = \Pi^{\mathcal{l}} E^{\mathcal{l}-1}`, and since
$`\Pi^{\mathcal{l}}` is a series in $`X^{\mathcal{l}}` over $`\mathbb{F}_{\mathcal{l}}`, the Cartier
operator extracting the coefficients at $`\mathcal{l} n + r` gives
$`C(\Pi) = \Pi \cdot C(E^{\mathcal{l}-1})` ({name}`PowerSeries.cartier_pow_card_mul`, packaged as
{name}`TauCeti.dvd_card_partition_mul_add_of_cartier_eq_zero`). It remains to see that
$`E^{\mathcal{l}-1}` has no coefficients in the residue class $`r`:

* For $`\mathcal{l} = 5`, $`E^4 = J E`. A product of terms $`X^{m(m+1)/2}` of $`J` and
  $`X^{k(3k-1)/2}` of $`E` lands at an exponent $`\equiv 4 (\operatorname{mod}(5))` only when
  $`3 (2m + 1)^2 + (6k - 1)^2 \equiv 0 \pmod{5}`, forcing $`5 \mid 2m + 1` since $`-3` is not a
  square mod $`5`, so the weight $`(-1)^m (2m + 1)` of that term of $`J` vanishes.
* For $`\mathcal{l} = 7`, $`E^6 = J^2`, and two triangular exponents sum to
  $`\equiv 5 (\operatorname{mod}(7))` only when $`(2a + 1)^2 + (2b + 1)^2 \equiv 0 \pmod{7}`,
  forcing $`7 \mid 2a + 1` since $`-1` is not a square mod $`7`.

The residue computations are finite checks in {lean}`ZMod 5` and {lean}`ZMod 7`.

## References

* S. Ramanujan, _Some properties of p(n), the number of partitions of n_, Proc. Cambridge Philos.
  Soc. 19 (1919), 207–210.
* G. H. Hardy and E. M. Wright, _An Introduction to the Theory of Numbers_, Chapter XIX.
-/

public section

open Finset PowerSeries

namespace TauCeti

/-- Reducing $`i + j = \mathcal{l} n + r` modulo {lean}`ℓ` gives $`i + j = r` in {lean}`ZMod ℓ`. -/
private theorem natCast_add_eq_of_add_eq_mul_add {ℓ i j n r : ℕ} (hn : i + j = ℓ * n + r) :
    (i + j : ZMod ℓ) = r := by
  have := congrArg (Nat.cast : ℕ → ZMod ℓ) hn
  push_cast at this
  rwa [ZMod.natCast_self, zero_mul, zero_add] at this

/-- Modulo $`5`, a triangular number $`m(m + 1) / 2` plus a pentagonal number is $`\equiv 4` only
when $`2 m + 1 \equiv 0`. -/
private theorem two_mul_add_one_eq_zero_five {m i j n : ℕ} {k : ℤ} (hi : m * (m + 1) / 2 = i)
    (hj : pentagonal k = j) (hn : i + j = 5 * n + 4) : (2 * m + 1 : ZMod 5) = 0 := by
  have h1 : (2 * i : ℤ) = m * (m + 1) := by
    exact_mod_cast hi ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  have h2 : (2 * j : ℤ) = k * (3 * k - 1) := hj ▸ two_mul_natCast_pentagonal k
  have key : ∀ a b c d : ZMod 5, 2 * c = a * (a + 1) → 2 * d = b * (3 * b - 1) → c + d = 4 →
      2 * a + 1 = 0 := by decide
  refine key m k i j (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h1)
    (by simpa using congrArg (Int.cast : ℤ → ZMod 5) h2) ?_
  simpa using natCast_add_eq_of_add_eq_mul_add hn

/-- Modulo $`7`, two triangular numbers $`a(a + 1) / 2` and $`b(b + 1) / 2` sum to $`\equiv 5` only
when $`2 a + 1 \equiv 0`. -/
private theorem two_mul_add_one_eq_zero_seven {a b i j n : ℕ} (hi : a * (a + 1) / 2 = i)
    (hj : b * (b + 1) / 2 = j) (hn : i + j = 7 * n + 5) : (2 * a + 1 : ZMod 7) = 0 := by
  have key : ∀ x y c d : ZMod 7, 2 * c = x * (x + 1) → 2 * d = y * (y + 1) → c + d = 5 →
      2 * x + 1 = 0 := by decide
  have h1 := hi ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
  have h2 := hj ▸ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self b)
  refine key a b i j (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h1)
    (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h2) ?_
  simpa using natCast_add_eq_of_add_eq_mul_add hn

/-- *Ramanujan's congruence modulo $`5`*: $`p(5n + 4) \equiv 0 (\operatorname{mod}(5))`. -/
theorem five_dvd_card_partition_five_mul_add_four (n : ℕ) :
    5 ∣ Fintype.card (5 * n + 4).Partition := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine dvd_card_partition_mul_add_of_cartier_eq_zero (by norm_num) ?_ n
  -- `E⁴ = J E`; every product of a term of `J` and a term of `E` at an exponent `5 n + 4` has
  -- coefficient zero in `ZMod 5`, because the weight `2 m + 1` of its `J`-term vanishes there.
  have hexp : 5 - 1 = 3 + 1 := by norm_num
  rw [hexp, pow_succ, pentagonalSeries_pow_three]
  refine cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_
  obtain ⟨m, hm, hm0⟩ := exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero hi
  obtain ⟨k, hk⟩ := not_not.1 <| (not_congr (coeff_pentagonalSeries_eq_zero_iff (ZMod 5))).1 hj
  exact hm0 (two_mul_add_one_eq_zero_five hm hk hij)

/-- *Ramanujan's congruence modulo $`7`*: $`p(7n + 5) \equiv 0 (\operatorname{mod}(7))`. -/
theorem seven_dvd_card_partition_seven_mul_add_five (n : ℕ) :
    7 ∣ Fintype.card (7 * n + 5).Partition := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  refine dvd_card_partition_mul_add_of_cartier_eq_zero (by norm_num) ?_ n
  -- `E⁶ = J²`; every product of two terms of `J` at an exponent `7 n + 5` has coefficient zero in
  -- `ZMod 7`, because the weight `2 a + 1` of its first factor vanishes there.
  have hexp : 7 - 1 = 3 + 3 := by norm_num
  rw [hexp, pow_add, pentagonalSeries_pow_three]
  refine cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_
  obtain ⟨a, ha, ha0⟩ := exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero hi
  obtain ⟨b, hb, -⟩ := exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero hj
  exact ha0 (two_mul_add_one_eq_zero_seven ha hb hij)

end TauCeti
