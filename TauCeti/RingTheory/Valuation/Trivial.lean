/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trivial valuation attached to a prime ideal

The trivial valuation of a prime ideal $`\mathfrak{p}` of a commutative ring: it is $`0` on
$`\mathfrak{p}` and $`1` off it. It is the pullback of Mathlib's trivial valuation $`1` on the
quotient domain $`A / \mathfrak{p}` along the quotient map. This is the construction behind the
trivial-valuation section of the support map of the valuation spectrum.

## Main definitions

* {forward}`Ideal.trivialValuation` : The trivial valuation attached to a prime ideal
  $`\mathfrak{p}`, with values in any linearly ordered commutative monoid with zero $`\Gamma_0`
  (the valuation-spectrum section specializes it to {lean}`WithZero (Multiplicative ℤ)`).

## Main results

* {forward}`Ideal.trivialValuation_eq_zero_iff` : The trivial valuation vanishes exactly
  on $`\mathfrak{p}`.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Remark 4.6.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A] {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]

open scoped Classical in
/-- The trivial valuation attached to a prime ideal {lean}`𝔭` (Wedhorn, Remark 4.6): it is $`0` on
{lean}`𝔭` and $`1` off it, as the pullback of the trivial valuation on the quotient domain
$`A / \mathfrak{p}` along the quotient map. -/
noncomputable def trivialValuation (𝔭 : Ideal A) [𝔭.IsPrime] : Valuation A Γ₀ :=
  (1 : Valuation (A ⧸ 𝔭) Γ₀).comap (Ideal.Quotient.mk 𝔭)

/-- The value of the trivial valuation, as an {tactic}`if`. -/
lemma trivialValuation_apply {𝔭 : Ideal A} [𝔭.IsPrime] (a : A) [Decidable (a ∈ 𝔭)] :
    𝔭.trivialValuation (Γ₀ := Γ₀) a = if a ∈ 𝔭 then 0 else 1 := by
  simp only [trivialValuation, Valuation.comap_apply, Valuation.one_apply_def,
    Quotient.eq_zero_iff_mem]

/-- The trivial valuation vanishes exactly on the prime ideal. -/
@[simp]
lemma trivialValuation_eq_zero_iff [Nontrivial Γ₀] {𝔭 : Ideal A} [𝔭.IsPrime] {a : A} :
    𝔭.trivialValuation (Γ₀ := Γ₀) a = 0 ↔ a ∈ 𝔭 := by
  simp [trivialValuation, Quotient.eq_zero_iff_mem]

/-- The trivial valuation takes the value $`1` exactly off the prime ideal. -/
@[simp]
lemma trivialValuation_eq_one_iff [Nontrivial Γ₀] {𝔭 : Ideal A} [𝔭.IsPrime] {a : A} :
    𝔭.trivialValuation (Γ₀ := Γ₀) a = 1 ↔ a ∉ 𝔭 := by
  simp [trivialValuation, Quotient.eq_zero_iff_mem]

end Ideal
