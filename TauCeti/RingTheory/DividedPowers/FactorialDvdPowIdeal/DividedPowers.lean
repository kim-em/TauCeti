/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.RingTheory.DividedPowers.RegularFactorial
import scripts.DocRoles

set_option doc.verso true

/-!
# The largest divided power structure on rings with regular factorials

Let $`A` be a commutative semiring in which every factorial $`n!` is a regular element (for
instance, a ring in which a natural number $`p` is regular and every natural number coprime to $`p`
is a unit, via
{name (scope := "TauCeti.Algebra.Regular.NatCast")}`IsSMulRegular.natCast_of_coprime_isUnit`, or a
$`p`-torsion-free ring with $`p` in its Jacobson radical, via
{name}`IsSMulRegular.factorial_of_mem_factorialDvdPowIdeal` applied to
{name}`TauCeti.natCast_mem_factorialDvdPowIdeal`).
For every $`x \in \operatorname{factorialDvdPowIdeal}(A)` and $`n \ne 0`, the unique $`y : A` with
$`n! \cdot y = x^n` again lies in $`\operatorname{factorialDvdPowIdeal}(A)`
({name}`TauCeti.mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow`).

Hence $`\operatorname{factorialDvdPowIdeal}(A)` carries a unique divided power structure
{forward}`TauCeti.dividedPowersFactorialDvdPowIdeal`, which is maximal among all divided power
ideals of $`A` and terminal for divided power morphisms into $`A`.

## Main definitions

* {forward}`TauCeti.dividedPowersFactorialDvdPowIdeal`: the divided power structure on
  {name}`TauCeti.factorialDvdPowIdeal` of $`A` when every factorial $`n!` is regular in $`A`.

## Main results

* {forward}`TauCeti.dividedPowersFactorialDvdPowIdeal_dpow_eq_iff`: characterization
  $`\gamma_n(x) = y \leftrightarrow n! \cdot y = x^n`.
* {forward}`DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal`: every ring homomorphism
  into $`A` is a divided power morphism from any divided power ideal into $`\mathfrak{d}(A)`.

## References

* P. Berthelot and A. Ogus, _Notes on crystalline cohomology_, Princeton University Press, 1978,
  §3 (divided powers and uniqueness in the absence of torsion).
* Adapted from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), files [src/Lib/PadicComparison/Descent/TestCategory.lean][TestCategory]
  (the source's divided power ideal definition) and
  [src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean][DividedPowerEnvelope]
  (the source's unique-division predicate).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TestCategory]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Descent/TestCategory.lean
[DividedPowerEnvelope]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean
-/

public section

open scoped Nat

namespace TauCeti

section RegularFactorial

variable {A : Type*} [CommSemiring A]

/-- The canonical divided power structure on {lean}`TauCeti.factorialDvdPowIdeal A` when every
factorial {forward_lean}`n !` is a regular element of {lean}`A`, sending $`x \in \mathfrak{d}(A)` to
the unique $`y` with {forward_lean}`n ! * y = x ^ n`. -/
noncomputable def dividedPowersFactorialDvdPowIdeal (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) :
    DividedPowers (factorialDvdPowIdeal A) :=
  DividedPowers.ofIsSMulRegularFactorial h fun _ hx n hn ↦
    let ⟨y, hy⟩ := mem_factorialDvdPowIdeal.mp hx n
    ⟨y, mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow hx hn (h n) hy.symm, hy.symm⟩

/-- For $`x \in \mathfrak{d}(A)`, the divided power $`\gamma_n(x)` of
{lean}`dividedPowersFactorialDvdPowIdeal h` is characterized by {lean}`n ! * y = x ^ n`. -/
theorem dividedPowersFactorialDvdPowIdeal_dpow_eq_iff
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) {n : ℕ} {x y : A}
    (hx : x ∈ factorialDvdPowIdeal A) :
    (dividedPowersFactorialDvdPowIdeal h).dpow n x = y ↔ (n ! : A) * y = x ^ n :=
  DividedPowers.ofIsSMulRegularFactorial_dpow_eq_iff h _ hx

/-- Every ring homomorphism {lean}`f : R →+* A` into a commutative semiring with regular factorials
is a divided power morphism from any divided power ideal $`(I, \delta)` of {lean}`R` into
$`(\mathfrak{d}(A), \operatorname{dividedPowersFactorialDvdPowIdeal}(h))`. -/
theorem _root_.DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal
    {R : Type*} [CommSemiring R] {I : Ideal R} (δ : DividedPowers I)
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) (f : R →+* A) :
    DividedPowers.IsDPMorphism δ (dividedPowersFactorialDvdPowIdeal h) f :=
  DividedPowers.isDPMorphism_of_isSMulRegular_factorial δ (dividedPowersFactorialDvdPowIdeal h)
    (Ideal.map_le_iff_le_comap.mpr
      (δ.le_factorialDvdPowIdeal.trans (factorialDvdPowIdeal_le_comap f))) h

end RegularFactorial

end TauCeti
