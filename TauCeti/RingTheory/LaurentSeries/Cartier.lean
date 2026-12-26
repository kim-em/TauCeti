/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.PowerSeries.Cartier
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartier operators on Laurent series

For a positive modulus $`d` and a residue $`r < d`, the exponent-congruence component
{name}`LaurentSeries.contract` $`d`, $`f`, $`r` of a Laurent series $`f = \sum a_n X^n` is
$`\sum a_{d n + r} X^n`: this is the Cartier operator $`\Lambda_r` of modulus $`d` on Laurent
series. This file relates it to the Cartier operators {name}`PowerSeries.cartier` of power series,
and proves the Frobenius identities that make these operators useful over a finite field $`K` with
$`q` elements:

* $`\Lambda_r(g^q \cdot h) = g \cdot \Lambda_r(h)`, because $`g^q` is the expansion $`X \mapsto X^q`
  of $`g`;
* $`f = \sum_{r < q} X^r \cdot (\Lambda_r(f))^q`.

Through {forward}`LaurentSeries.contract_coe`, {name}`PowerSeries.exists_cartier_coe_polynomial_eq`
shows that these operators send a polynomial of degree at most $`N` to a polynomial of degree at
most $`N / d`. These are the operations used in Christol's theorem to pass from an algebraic power
series over $`K` to its Ore relation and to the finite set of series spanned by its Cartier
iterates.

## Main results

* {forward}`LaurentSeries.contract_coe`: on power series, {name}`LaurentSeries.contract` is
  {name}`PowerSeries.cartier`.
* {forward}`LaurentSeries.contract_pow_card_mul` and
  {forward}`LaurentSeries.sum_single_mul_contract_pow_card`: the two Frobenius identities above,
  deduced from {name}`LaurentSeries.contract_expand_mul` and
  {name}`FiniteField.LaurentSeries.expand_card`.
* {forward}`LaurentSeries.contract_pow_card`: $`\Lambda_r (g^q)` is $`g` at $`r = 0` and $`0`
  otherwise.

## References

* G. Christol, T. Kamae, M. Mendès France, G. Rauzy, *Suites algébriques, automates et
  substitutions*, Bull. Soc. Math. France 108 (1980), Sections 6 and 7.
* E. Rowland, M. Stipulanti, R. Yassawi, _An elementary proof of Bridy's theorem_, Section 3,
  Proposition 4.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- On power series, the exponent-congruence components of Laurent series are the Cartier
operators of power series. -/
@[simp]
theorem contract_coe (d : ℕ+) (F : R⟦X⟧) (r : Fin d) :
    contract d (F : R⸨X⸩) r = (PowerSeries.cartier R d r F : R⸨X⸩) := by
  ext k
  rw [coeff_contract, PowerSeries.coeff_coe, PowerSeries.coeff_coe, PowerSeries.coeff_cartier]
  by_cases hk : k < 0
  · have : (r : ℤ) < d := by exact_mod_cast r.isLt
    rw [ite_eq_left hk, ite_eq_left (by nlinarith)]
  · rw [ite_eq_right hk, ite_eq_right (by nlinarith)]
    lift k to ℕ using not_lt.mp hk
    norm_cast

end Semiring

section FiniteField

variable {K : Type*} [Field K] [Fintype K]

/-- Over a finite field with $`q` elements, multiplication by a $`q`-th power passes through the
Cartier operators of modulus $`q`. The modulus is given as a positive natural number {lean}`d` with
$`d = q`. -/
theorem contract_pow_card_mul (d : ℕ+) (hd : (d : ℕ) = Fintype.card K) (g h : K⸨X⸩) (r : Fin d) :
    contract d (g ^ Fintype.card K * h) r = g * contract d h r := by
  rw [← FiniteField.LaurentSeries.expand_card d hd, contract_expand_mul]

/-- Over a finite field with $`q` elements, the Cartier operators of modulus $`q` send a $`q`-th
power $`g^q` to {lean}`g` at residue zero and to $`0` at the other residues. The modulus is given as
a positive natural number {lean}`d` with $`d = q`. -/
theorem contract_pow_card (d : ℕ+) (hd : (d : ℕ) = Fintype.card K) (g : K⸨X⸩) (r : Fin d) :
    contract d (g ^ Fintype.card K) r = if r = 0 then g else 0 := by
  rw [← FiniteField.LaurentSeries.expand_card d hd, contract_expand]

/-- Over a finite field with $`q` elements, a Laurent series {lean}`f` is
$`\sum_{r < q} X^r \cdot (\Lambda_r(f))^q`, where $`\Lambda_r` is the Cartier operator of modulus
$`q`. The modulus is given as a positive natural number {lean}`d` with $`d = q`. -/
theorem sum_single_mul_contract_pow_card (d : ℕ+) (hd : (d : ℕ) = Fintype.card K) (f : K⸨X⸩) :
    ∑ r : Fin d, single (r : ℤ) 1 * contract d f r ^ Fintype.card K = f := by
  conv_rhs => rw [← sum_single_mul_expand_contract d f]
  simp only [FiniteField.LaurentSeries.expand_card d hd]

end FiniteField

/-! The examples check monomials with negative exponents, the residue restriction and the
Frobenius identity at a power. -/

example : contract 2 (single (-3) (1 : ℤ)) 1 = single (-2) 1 ∧
    contract 2 (single (-3) (1 : ℤ)) 0 = 0 := by
  norm_num

example (g : (ZMod 3)⸨X⸩) : contract 3 (g ^ 3) 0 = g := by
  have h := contract_pow_card 3 (ZMod.card 3).symm g 0
  rwa [ZMod.card, ite_eq_left rfl] at h

end LaurentSeries
