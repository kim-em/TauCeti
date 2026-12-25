/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.FieldTheory.Finite.RegularFrobeniusOrbit

import Mathlib.FieldTheory.Finite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius orbits of finite-field multiplicative characters

Let $`k` be a finite field of cardinality {forward_lean}`q = Nat.card k` and $`L` a finite field
extension of $`k` of degree $`d = \operatorname{finrank}_k(L)`. Every multiplicative character
$`\chi` in {name}`MulChar` $`L` $`R` satisfies $`\chi^{q^d} = \chi`
({forward}`MulChar.pow_card_pow_finrank_eq_self`), so the $`d`-step Frobenius orbits
{name}`TauCeti.frobeniusOrbit` $`q` $`d` $`\chi` partition {name}`MulChar` $`L` $`R`
({forward}`MulChar.frobeniusOrbit_eq_of_mem`) and Frobenius regularity
({name}`TauCeti.IsFrobeniusRegular` $`k` $`L`) is invariant along orbits
({forward}`MulChar.isFrobeniusRegular_of_mem_frobeniusOrbit`).

## Main results

* {forward}`MulChar.pow_card_pow_finrank_eq_self`: $`\chi^{\operatorname{card}(k)^d} = \chi` on a
  degree-$`d` finite extension $`L / k`.
* {forward}`MulChar.frobeniusOrbit_eq_of_mem`: Frobenius orbits of length
  $`\operatorname{finrank}_k(L)` partition {name}`MulChar` $`L` $`R`.
* {forward}`MulChar.isFrobeniusRegular_of_mem_frobeniusOrbit`: Frobenius regularity is invariant
  along a Frobenius orbit in {name}`MulChar` $`L` $`R`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
-/

public section

namespace MulChar

variable (k : Type*) [Field k] [Finite k] {L R : Type*} [Field L] [Finite L] [Algebra k L]
  [CommMonoidWithZero R]

/-- On a finite field extension $`L / k` of degree $`d`, every multiplicative character satisfies
$`\chi^{\operatorname{card}(k)^d} = \chi`. -/
@[simp]
theorem pow_card_pow_finrank_eq_self (χ : MulChar L R) :
    χ ^ Nat.card k ^ Module.finrank k L = χ := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite L
  have hcard : Nat.card k ^ Module.finrank k L = Fintype.card L := by
    rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank]
  ext x
  rw [MulChar.pow_apply_coe, hcard, ← map_pow, FiniteField.pow_card]

/-- If {lean}`ψ` lies in the Frobenius orbit of {lean}`χ` over {lean}`k`, then {lean}`ψ` and
{lean}`χ` have the same Frobenius orbit. -/
theorem frobeniusOrbit_eq_of_mem {χ ψ : MulChar L R}
    (h : ψ ∈ TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ) :
    TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) ψ =
      TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ :=
  TauCeti.frobeniusOrbit_eq_of_mem Module.finrank_pos (pow_card_pow_finrank_eq_self k χ) h

/-- Every character in the Frobenius orbit of a Frobenius-regular character is Frobenius-regular. -/
theorem isFrobeniusRegular_of_mem_frobeniusOrbit {χ ψ : MulChar L R}
    (hreg : TauCeti.IsFrobeniusRegular k L χ)
    (hmem : ψ ∈ TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ) :
    TauCeti.IsFrobeniusRegular k L ψ :=
  hreg.of_mem_frobeniusOrbit k L (pow_card_pow_finrank_eq_self k χ) hmem

end MulChar
