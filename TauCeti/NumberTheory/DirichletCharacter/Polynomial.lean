/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TauCeti.GroupTheory.FiniteAbelian.EulerFactor
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of linear Euler factors over Dirichlet characters

Let $`n = p^k \cdot m` with $`p` prime and $`\neg p \mid m`, so $`m` is the prime-to-$`p` part of
$`n`. By {name}`DirichletCharacter.factorsThrough_iff_not_dvd_conductor`, a Dirichlet character
$`\chi` modulo $`n` factors through $`m` if and only if $`p` does not divide its conductor
$`\operatorname{conductor}(\chi)`. Consequently:

* When $`p` divides {name}`DirichletCharacter.conductor` of $`\chi`,
  $`\operatorname{primitiveCharacter}(\chi)(p) = 0` (see
  {name}`DirichletCharacter.primitiveCharacter`)
  ({name}`DirichletCharacter.primitiveCharacter_apply_prime_eq_zero`).
* When $`p` does not divide {name}`DirichletCharacter.conductor` of $`\chi`, $`\chi` is the lift
  from level $`m` of a unique character $`\psi` modulo $`m`, and
  $`\operatorname{primitiveCharacter}(\chi)(p) = \psi(p)`.

Together with {name}`CommGroup.prod_one_sub_C_monoidHom_mul_X` on the unit group
{forward_lean}`(ZMod m)ˣ`, this gives the polynomial Euler-factor identity

$`\prod_{\chi : \operatorname{DirichletCharacter}(R, n)} (1 - C(\operatorname{primitiveCharacter}(\chi)(p)) \cdot X) = (1 - X^{\operatorname{orderOf}((p : \operatorname{ZMod}(m)))})^{\operatorname{totient}(m) / \operatorname{orderOf}((p : \operatorname{ZMod}(m)))}`

over any integral domain $`R` with enough roots of unity for
{forward_lean}`Monoid.exponent (ZMod m)ˣ`, including at ramified primes $`p \mid n` where
$`k \ge 1`.

## Main results

* {forward}`DirichletCharacter.prod_primitiveCharacter_prime_eq`: if $`f(0) = 1`, the product of
  $`f(\operatorname{primitiveCharacter}(\chi)(p))` over $`\chi` modulo $`n = p^k \cdot m` equals the
  product of $`f(\psi(p))` over $`\psi` modulo $`m`.
* {forward}`DirichletCharacter.prod_one_sub_C_mul_X`,
  {forward}`DirichletCharacter.prod_one_sub_mul`: product of $`1 - C(\psi(a)) \cdot X` (and
  $`1 - \psi(a) \cdot z`) over $`\psi \in \operatorname{DirichletCharacter}(R, m)` at a unit
  $`a \in \operatorname{ZMod}(m)`.
* {forward}`DirichletCharacter.prod_one_sub_C_primitiveCharacter_prime_mul_X`,
  {forward}`DirichletCharacter.prod_one_sub_primitiveCharacter_prime_mul`: product of
  $`1 - C(\operatorname{primitiveCharacter}(\chi)(p)) \cdot X` (and
  $`1 - \operatorname{primitiveCharacter}(\chi)(p) \cdot z`) over all $`\chi` modulo
  $`n = p^k \cdot m`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, Theorem 4.3.
-/

public section

open Polynomial

namespace DirichletCharacter

variable {R : Type*} [CommRing R] [IsDomain R]

/-- *Reduction of a primitive-character product at {lean}`p` to the prime-to-{lean}`p` level.* If
$`n = p^k \cdot m` with {lean}`p` prime and $`\neg p \mid m`, and $`f : R \to M` sends $`0` to $`1`,
then the product of $`f(\operatorname{primitiveCharacter}(\chi)(p))` over all characters $`\chi`
modulo {lean}`n` equals the product of $`f(\psi(p))` over all characters $`\psi` modulo {lean}`m`:
characters whose conductor is divisible by {lean}`p` contribute {lean}`f 0 = 1`, while the remaining
characters biject with {lean}`DirichletCharacter R m` via {name}`factorsThroughEquiv`. -/
theorem prod_primitiveCharacter_prime_eq {M : Type*} [CommMonoid M] {n p k m : ℕ}
    (hp : p.Prime) (hn : n = p ^ k * m) (hm : ¬ p ∣ m) {f : R → M} (hf : f 0 = 1) :
    ∏ χ : DirichletCharacter R n, f (χ.primitiveCharacter p) =
      ∏ ψ : DirichletCharacter R m, f (ψ p) := by
  classical
  have := NeZero.of_not_dvd_right hm
  have : NeZero n := ⟨hn ▸ mul_ne_zero (pow_ne_zero k hp.ne_zero) (NeZero.ne m)⟩
  have hmn : m ∣ n := ⟨p ^ k, by rw [hn, mul_comm]⟩
  -- Split off the characters that do not factor through `m`; at those, `p ∣ χ.conductor`.
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun χ : DirichletCharacter R n ↦ χ.FactorsThrough m)]
  have hram : (∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter R n ↦ ¬ χ.FactorsThrough m),
      f (χ.primitiveCharacter p)) = 1 := by
    refine Finset.prod_eq_one fun χ hχ ↦ ?_
    have hpc : p ∣ χ.conductor :=
      by_contra fun hnpc ↦ (Finset.mem_filter.mp hχ).2
        ((factorsThrough_iff_not_dvd_conductor hp hn hm χ).mpr hnpc)
    rw [χ.primitiveCharacter_apply_prime_eq_zero hp hpc, hf]
  rw [hram, mul_one,
    Finset.prod_subtype (Finset.univ.filter _) (p := (·.FactorsThrough m)) (fun _ ↦ by simp),
    ← (factorsThroughEquiv hmn).symm.prod_comp]
  refine Finset.prod_congr rfl fun ψ _ ↦ congrArg f ?_
  have hcop : IsCoprime (p : ℤ) m := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hm)
  rw [coe_factorsThroughEquiv_symm_apply]
  simpa only [Int.cast_natCast] using
    (primitiveCharacter_changeLevel_apply hmn ψ p).trans
      (ψ.primitiveCharacter_apply_of_isCoprime hcop)

/-- *Product of linear Euler factors over {lean}`DirichletCharacter R m` at a unit.* For $`m \ne 0`
and a unit {lean}`a : ZMod m`, the product of $`1 - C(\psi(a)) \cdot X` over all characters $`\psi`
modulo {lean}`m` equals {lean}`((1 - X ^ orderOf a) ^ (m.totient / orderOf a) : R[X])` in $`R[X]`.
-/
theorem prod_one_sub_C_mul_X {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod m)ˣ)] {a : ZMod m} (ha : IsUnit a) :
    ∏ ψ : DirichletCharacter R m, (1 - C (ψ a) * X) =
      (1 - X ^ orderOf a) ^ (m.totient / orderOf a) := by
  have heval (ψ : DirichletCharacter R m) :
      ψ a = ((MulChar.equivToUnitHom ψ ha.unit : Rˣ) : R) :=
    (congrArg ψ ha.unit_spec.symm).trans (MulChar.coe_equivToUnitHom ψ ha.unit).symm
  simp_rw [heval]
  rw [MulChar.equivToUnitHom.prod_comp
    (fun φ : (ZMod m)ˣ →* Rˣ ↦ (1 : R[X]) - C ((φ ha.unit : Rˣ) : R) * X),
    CommGroup.prod_one_sub_C_monoidHom_mul_X ha.unit, ← orderOf_units, ha.unit_spec,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- *Evaluated product of $`1 - \psi(a) \cdot z` over {lean}`DirichletCharacter R m` at a unit.* -/
theorem prod_one_sub_mul {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod m)ˣ)] {a : ZMod m} (ha : IsUnit a) (z : R) :
    ∏ ψ : DirichletCharacter R m, (1 - ψ a * z) =
      (1 - z ^ orderOf a) ^ (m.totient / orderOf a) := by
  have h := congrArg (Polynomial.eval z) (prod_one_sub_C_mul_X (R := R) ha)
  simpa [eval_prod] using h

/-- *Polynomial Euler-factor product over primitive characters at a prime.* If $`n = p^k \cdot m`
with {lean}`p` prime and $`\neg p \mid m`, the product of
$`1 - C(\operatorname{primitiveCharacter}(\chi)(p)) \cdot X` over all characters $`\chi` in
{lean}`DirichletCharacter R n` equals
{lean}`((1 - X ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) : R[X])`. -/
theorem prod_one_sub_C_primitiveCharacter_prime_mul_X {n p k m : ℕ} (hp : p.Prime)
    (hn : n = p ^ k * m) (hm : ¬ p ∣ m)
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod m)ˣ)] :
    ∏ χ : DirichletCharacter R n, (1 - C (χ.primitiveCharacter p) * X) =
      (1 - X ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) := by
  have := NeZero.of_not_dvd_right hm
  rw [prod_primitiveCharacter_prime_eq hp hn hm (f := fun r : R ↦ (1 : R[X]) - C r * X) (by simp)]
  exact prod_one_sub_C_mul_X ((ZMod.isUnit_prime_iff_not_dvd hp).mpr hm)

/-- *Scalar Euler-factor product over primitive characters at a prime.* If $`n = p^k \cdot m` with
{lean}`p` prime and $`\neg p \mid m`, the product of
$`1 - \operatorname{primitiveCharacter}(\chi)(p) \cdot z` over all characters $`\chi` in
{lean}`DirichletCharacter R n` equals
{lean}`(1 - z ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m))`. -/
theorem prod_one_sub_primitiveCharacter_prime_mul {n p k m : ℕ} (hp : p.Prime)
    (hn : n = p ^ k * m) (hm : ¬ p ∣ m)
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod m)ˣ)] (z : R) :
    ∏ χ : DirichletCharacter R n, (1 - χ.primitiveCharacter p * z) =
      (1 - z ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) := by
  have h := congrArg (Polynomial.eval z)
    (prod_one_sub_C_primitiveCharacter_prime_mul_X (R := R) hp hn hm)
  simpa [eval_prod] using h

end DirichletCharacter
