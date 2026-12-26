/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A finite group of roots of unity

Let $`M` be a commutative monoid whose roots of unity form a finite group
$`\mu(M)`, the {name}`CommGroup.torsion` subgroup of $`M^\times`, of order $`w`. Then $`n \mid w`
whenever $`M` has a primitive $`n`-th root of unity with $`n \ne 0`. When $`M` is a domain,
$`\mu(M)` is the cyclic group $`\mu_w(M)`
({name}`Subgroup.eq_rootsOfUnity_natCard`), so $`M` has enough $`w`-th roots of unity.

If $`\zeta` generates the finite torsion subgroup of a commutative group $`G`, of order $`w`, then
for every $`n \mid w` the class of $`\zeta` modulo $`n`-th powers has order $`n`: if $`\zeta^k` is
an $`n`-th power in $`G`, then $`n \mid k`. For $`G = M^x` this applies to a generator of $`\mu(M)`.

Nonarchimedean local fields have finitely many roots of unity, and for them $`w` is the degree of
the full norm-residue symbol, which these facts make surjective.

## Main results

* {forward}`IsPrimitiveRoot.dvd_natCard_torsion_units`: if $`M` has a primitive $`n`-th root of
  unity with $`n \ne 0`, then $`n \mid \#\mu(M)`.
* {forward}`TauCeti.hasEnoughRootsOfUnity_natCard_torsion_units`: a domain with finitely many roots
  of unity has enough $`\#\mu(R)`-th roots of unity.
* {forward}`IsPrimitiveRoot.natCast_dvd_of_pow_eq_zpow`: if $`\zeta` generates the finite torsion
  subgroup of a commutative group, of order $`w`, $`n \mid w` and $`y^n = \zeta^k`, then
  $`n \mid k`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, proof of Theorem 6.2.4.
-/

public section

namespace IsPrimitiveRoot

/-- If {lean}`M` has a primitive {lean}`n`-th root of unity with $`n \ne 0`, then {lean}`n` divides
the number $`\#\mu(M)` of roots of unity of {lean}`M`. -/
theorem dvd_natCard_torsion_units {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) : n ∣ Nat.card (CommGroup.torsion Mˣ) := by
  have hu := hζ.isUnit_unit (NeZero.ne n)
  rw [hu.eq_orderOf]
  exact Subgroup.orderOf_dvd_natCard _ <|
    (CommGroup.mem_torsion _).2 (hu.isOfFinOrder (NeZero.ne n))

variable {G : Type*} [CommGroup G] [Finite (CommGroup.torsion G)]

/-- *A generator of the torsion is not a power.* If {lean}`ζ` generates the finite torsion subgroup
of a commutative group {lean}`G`, of order $`w`, and $`n \mid w`, then $`\zeta^k` is an {lean}`n`-th
power in {lean}`G` only if $`n \mid k`: the class of {lean}`ζ` modulo {lean}`n`-th powers has order
{lean}`n`. -/
theorem natCast_dvd_of_pow_eq_zpow {ζ : G}
    (hζ : IsPrimitiveRoot ζ (Nat.card (CommGroup.torsion G))) {n : ℕ}
    (hn : n ∣ Nat.card (CommGroup.torsion G)) {y : G} {k : ℤ} (h : y ^ n = ζ ^ k) :
    (n : ℤ) ∣ k := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.card_pos.ne' (zero_dvd_iff.1 hn)
  have hfin : IsOfFinOrder ζ := hζ.isOfFinOrder Nat.card_pos.ne'
  -- `ζ` generates the torsion subgroup, which contains `y` as `y ^ n = ζ ^ k` has finite order.
  have hzpowers : Subgroup.zpowers ζ = CommGroup.torsion G :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hfin)
      (by rw [Nat.card_zpowers, ← hζ.eq_orderOf])
  have hy : y ∈ Subgroup.zpowers ζ := by
    rw [hzpowers, CommGroup.mem_torsion]
    exact IsOfFinOrder.of_pow (h ▸ hfin.zpow) hn0
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  rw [← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq, ← hζ.eq_orderOf] at h
  simpa using dvd_add ((Int.natCast_dvd_natCast.2 hn).trans h.dvd) (dvd_mul_left (n : ℤ) j)

end IsPrimitiveRoot

namespace TauCeti

/-- A domain with finitely many roots of unity has enough $`w`-th roots of unity for their number
$`w = \#\mu(R)`: the finite group $`\mu(R)` of roots of unity is cyclic. -/
instance hasEnoughRootsOfUnity_natCard_torsion_units (R : Type*) [CommRing R] [IsDomain R]
    [Finite (CommGroup.torsion Rˣ)] : HasEnoughRootsOfUnity R (Nat.card (CommGroup.torsion Rˣ)) :=
  .of_card_le (by rw [← (CommGroup.torsion Rˣ).eq_rootsOfUnity_natCard])

end TauCeti
