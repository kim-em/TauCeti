/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly

import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# The vertical blocks of an elementary Iwasawa module

Let $`O` be a discrete valuation ring with uniformiser $`\varpi`, complete for its maximal ideal,
with residue field $`k` of cardinality $`q`, and let $`\Lambda = O[[X]]`. The vertical factors of an
elementary $`\Lambda`-module
({name (scope := "TauCeti.RingTheory.Iwasawa.Elementary")}`TauCeti.Iwasawa.Elementary`) are the
blocks $`\Lambda / (\varpi^m)`. This file computes how a power series $`g` with nonzero reduction
modulo $`\varpi` acts on such a block, where $`d` is the degree of the distinguished factor of $`g`
in its Weierstrass factorization:

* $`g` acts injectively on $`\Lambda / (\varpi^m)`, since $`\varpi` is a prime of $`\Lambda` not
  dividing $`g`;
* the quotient $`\Lambda / (\varpi^m, g)` has $`q^{m d}` elements: it is the reduction modulo
  $`\varpi^m` of $`\Lambda / (g)`, which is free of rank $`d` over $`O`.

For $`\omega_n = (1 + X)^{p^n} - 1`, distinguished of degree $`p^n` when $`k` has characteristic
$`p`, this says that $`(\Lambda / (\varpi^m))[\omega_n] = 0` and
$`\#(\Lambda / (\varpi^m, \omega_n)) = q^{m p^n}`. So the vertical block has Euler quotient
$`\#(M / \omega_n M) / \#M[\omega_n] = q^{m p^n}`. This is the vertical contribution $`q^{\mu p^n}`
to the orders of the quotients $`M / \omega_n M` of a finitely generated torsion $`\Lambda`-module,
in the Euler quotient at finite level and in Iwasawa's growth formula, where $`\mu` is the sum of
the vertical exponents $`m`.

The torsion statements hold over any local domain and are in the power-series library:
{name}`PowerSeries.torsionBy_quotient_span_C_pow_eq_bot` and its case $`g = (1 + X)^N - 1`,
{name (scope := "TauCeti.RingTheory.PowerSeries.OneAddXPow")}`PowerSeries.torsionBy_quotient_span_C_pow_one_add_X_pow_sub_one_eq_bot`.

## Main results

* {forward}`TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow`: for a Weierstrass
  factorization $`g = f \cdot h`, the quotient $`\Lambda / (\varpi^m, g)` has $`q^{m \deg f}`
  elements.
* {forward}`TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one`: the case
  $`g = \omega_n`, with $`\#(\Lambda / (\varpi^m, \omega_n)) = q^{m p^n}`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, second edition,
  Grundlehren 323, (5.3.11)–(5.3.18).
* L. Washington, _Introduction to Cyclotomic Fields_, second edition, GTM 83, §13.3.
-/

public section

open IsLocalRing PowerSeries
open scoped PowerSeries

namespace TauCeti.Iwasawa

variable {O : Type*} [CommRing O]

/-- *The order of a vertical block modulo a Weierstrass series.* Let {lean}`O` be a discrete
valuation ring with uniformiser {lean}`ϖ`, complete for its maximal ideal, and $`g = f \cdot h` a
Weierstrass factorization in {lean}`O⟦X⟧`. Then $`O[[X]] / (\varpi^m, g)` has $`q^{m \deg f}`
elements, where $`q` is the cardinality of the residue field. -/
theorem natCard_quotSMulTop_quotient_span_C_pow [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ) {g h : O⟦X⟧}
    {f : Polynomial O} (H : g.IsWeierstrassFactorization f h) (m : ℕ) :
    Nat.card (QuotSMulTop g (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m)})) =
      Nat.card (ResidueField O) ^ (m * f.natDegree) := by
  rw [H.natCard_quotSMulTop_quotient_span_C, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, pow_mul]

/-- *The cyclotomic quotient of a vertical block.* Let {lean}`O` be a discrete valuation ring with
uniformiser {lean}`ϖ`, complete for its maximal ideal, whose residue field has characteristic
{lean}`p`, with cardinality $`q`. Then $`O[[X]] / (\varpi^m, \omega_n)` has $`q^{m p^n}` elements,
where $`\omega_n = (1 + X)^{p^n} - 1`. -/
theorem natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ)
    {p : ℕ} (hp : p.Prime) (hpO : (p : O) ∈ maximalIdeal O) (m n : ℕ) :
    Nat.card (QuotSMulTop ((1 + X) ^ p ^ n - 1 : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m)})) =
      Nat.card (ResidueField O) ^ (m * p ^ n) := by
  have H := (TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one hp hpO n
    ).isWeierstrassFactorizationAt
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X] at H
  rw [natCard_quotSMulTop_quotient_span_C_pow hϖ H,
    TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]

/-! ### Checks -/

-- Over `ℤ_p` with `ϖ = p`, the block `Λ ⧸ (p ^ m)` modulo `ω_n` has `p ^ (m p ^ n)` elements; for
-- `m = 1` this is `#𝔽_p[X] ⧸ (X ^ p ^ n) = p ^ p ^ n`, the vertical block with `μ = 1`.
example (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    Nat.card (QuotSMulTop ((1 + X) ^ p ^ n - 1 : ℤ_[p]⟦X⟧)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C ((p : ℤ_[p]) ^ m)})) = p ^ (m * p ^ n) := by
  rw [natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one PadicInt.irreducible_p
    Fact.out (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ Ideal.mem_span_singleton_self _),
    PadicInt.card_residueField]

-- The hypothesis on the reduction of `g` is needed: `p`, whose reduction is zero, kills the class
-- of `1` in `Λ ⧸ (p)`, so it has nonzero torsion there.
example (p : ℕ) [Fact p.Prime] :
    Submodule.torsionBy ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C ((p : ℤ_[p]) ^ 1)})
      (C (p : ℤ_[p])) ≠ ⊥ := by
  have : Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C ((p : ℤ_[p]) ^ 1)}) := by
    rw [Ideal.Quotient.nontrivial_iff, pow_one, ne_eq, Ideal.span_singleton_eq_top]
    exact (prime_C_iff.2 PadicInt.prime_p).not_isUnit
  refine (Submodule.ne_bot_iff _).2 ⟨1, ?_, one_ne_zero⟩
  rw [Submodule.mem_torsionBy_iff, ← map_one (Ideal.Quotient.mk _), ← Ideal.Quotient.mk_eq_mk,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, pow_one]
  exact Ideal.mem_span_singleton_self _

end TauCeti.Iwasawa
