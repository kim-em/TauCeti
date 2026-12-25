/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramification of a rational quaternion algebra at a prime, from integer data

The quaternion algebra $`\mathbb{H}[\mathbb{Q},a,b]` is ramified at a prime $`p` when the Hilbert
symbol $`(a, b)` over $`\mathbb{Q}_p` is $`-1`
({name}`TauCeti.QuaternionAlgebra.IsRamifiedAtPrime`). Writing $`a = p^{\alpha} m` and
$`b = p^{\beta} n` with integers $`m` and $`n` prime to $`p`, Serre's closed formulas for the
Hilbert symbol over $`\mathbb{Q}_p` turn this into a finite computation with integers:

* for odd $`p`, $`\mathbb{H}[\mathbb{Q},a,b]` is ramified at $`p` exactly when
  $`(-1)^{\alpha \beta (p - 1)/2} \cdot (m / p)^{\beta} \cdot (n / p)^{\alpha} = -1`, in Legendre
  symbols;
* at $`p = 2`, it is ramified exactly when
  $`(m - 1)/2 \cdot (n - 1)/2 + \alpha (n^2 - 1)/8 + \beta (m^2 - 1)/8` is odd.

With the bound
{name (scope := "TauCeti.NumberTheory.Quaternion.Ramification.Discriminant")}`TauCeti.QuaternionAlgebra.discNat_eq_of_forall_dvd_ramificationBound`,
which only asks about the primes dividing
$`2 \cdot \operatorname{num}(a) \cdot \operatorname{den}(a) \cdot \operatorname{num}(b) \cdot \operatorname{den}(b)`,
this computes the discriminant $`D` of any explicit symbol algebra $`\mathbb{H}[\mathbb{Q},a,b]`
with integers $`a` and $`b`.

## Main results

* {forward}`TauCeti.QuaternionAlgebra.isRamifiedAtPrime_iff_of_ne_two`: ramification at an odd prime
  in Legendre symbols.
* {forward}`TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_iff`: ramification at $`2` by Serre's
  signs.

## References

* J.-P. Serre, _A Course in Arithmetic_, Chapter III, §1.2, Theorem 1.
-/

public section

namespace TauCeti.QuaternionAlgebra

variable {a b : ℚˣ}

/-- *Ramification at an odd prime.* For an odd prime {lean}`p`, if $`a = p^{\alpha} m` and
$`b = p^{\beta} n` with integers {lean}`m` and {lean}`n` prime to {lean}`p`, then
$`\mathbb{H}[\mathbb{Q},a,b]` is ramified at {lean}`p` exactly when
$`(-1)^{\alpha \beta (p - 1)/2} \cdot (m / p)^{\beta} \cdot (n / p)^{\alpha} = -1`. -/
theorem isRamifiedAtPrime_iff_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {α β : ℕ} {m n : ℤ}
    (hm : ¬(p : ℤ) ∣ m) (hn : ¬(p : ℤ) ∣ n) (ha : (a : ℚ) = p ^ α * m)
    (hb : (b : ℚ) = p ^ β * n) :
    IsRamifiedAtPrime a b p ↔
      (-1) ^ (α * β * ((p - 1) / 2)) * legendreSym p m ^ β * legendreSym p n ^ α = -1 := by
  rw [← Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast hp α β hm hn,
    isRamifiedAtPrime_def, Units.ext_iff, Units.val_neg, Units.val_one]
  congr! <;> ext <;> simp [ha, hb]

/-- *Ramification at $`2`.* If $`a = 2^{\alpha} m` and $`b = 2^{\beta} n` with odd integers
{lean}`m` and {lean}`n`, then $`\mathbb{H}[\mathbb{Q},a,b]` is ramified at $`2` exactly when
$`(m - 1)/2 \cdot (n - 1)/2 + \alpha (n^2 - 1)/8 + \beta (m^2 - 1)/8` is odd. -/
theorem isRamifiedAtPrime_two_iff {α β m n : ℤ} (hm : Odd m) (hn : Odd n)
    (ha : (a : ℚ) = 2 ^ α * m) (hb : (b : ℚ) = 2 ^ β * n) :
    IsRamifiedAtPrime a b 2 ↔
      Odd ((m - 1) / 2 * ((n - 1) / 2) + α * ((n ^ 2 - 1) / 8) + β * ((m ^ 2 - 1) / 8)) := by
  rw [isRamifiedAtPrime_def, hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (α := α) (β := β)
    hm hn (by simp [ha]) (by simp [hb]), ← ZMod.intCast_eq_one_iff_odd]
  generalize ((_ : ℤ) : ZMod 2) = x
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> simp

end TauCeti.QuaternionAlgebra
