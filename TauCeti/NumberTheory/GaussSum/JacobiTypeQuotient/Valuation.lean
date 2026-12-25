/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import TauCeti.NumberTheory.GaussSum.Valuation
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.Valuation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuations of Jacobi-type quotients away from the characteristic

Let $`F` be a finite field of characteristic $`p` and $`\psi` a primitive additive character of
$`F`, with values in a field $`K`. The Jacobi-type quotient $`J_c(\chi, \psi)` of
{module}`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic` is a unit at every place of $`K`
not above $`p`, and changing $`\chi` by a character of prime order $`\mathcal{l}` changes
$`J_c(\chi, \psi)` by a factor congruent to $`1` at every place above $`\mathcal{l}`. The valuation
of $`J_c(\chi, \psi)` above $`p` is in
{module -checked}`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger`.

## Main results

* {forward}`Valuation.map_jacobiTypeQuotient_eq_one`: over a finite field, for $`\psi` primitive,
  $`J_c(\chi, \psi)` is a unit at every place not above the characteristic, as Gauss sums are
  ({name}`Valuation.map_gaussSum_eq_one`).
* {forward}`Valuation.map_gaussSumPowDiv_mul_div_sub_one_lt_one`,
  {forward}`Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one`: over a finite field, for
  $`\psi` primitive, if $`\eta` is congruent to $`1` at a place on the units, then so are
  $`j_c(\chi \eta, \psi) / j_c(\chi, \psi)` and $`J_c(\chi \eta, \psi) / J_c(\chi, \psi)`.
* {forward}`Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one`: over a finite
  field, for $`\psi` primitive, if $`\eta^{\mathcal{l}} = 1` for a prime $`\mathcal{l}`, then
  $`J_c(\chi \eta, \psi) / J_c(\chi, \psi)` is congruent to $`1` at every place above
  $`\mathcal{l}`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., Chapter 15 (the Euler system of
  Gauss sums).
* K. Rubin, _The main conjecture_, appendix to S. Lang, _Cyclotomic Fields I and II_ (1990).
* These properties of $`J_c` correspond to part of the grh-lean lemma
  [New.OddPart.exists\_isJacobiFamily][Stickelberger-336] in
  [src/Lib/Cyclotomic/Stickelberger.lean][Stickelberger] of
  grh-lean (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC).

[Stickelberger]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean
[Stickelberger-336]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean#L336
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Valuation

open TauCeti

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {F : Type*} [Field F] [Fintype F]

/-- *$`J_c(\chi, \psi)` is a unit away from the characteristic.* For a primitive additive character
{lean}`ψ` of a finite field and a valuation {lean}`v` with $`v(p) = 1`, $`p` the characteristic, the
quotient $`J_c(\chi, \psi)` has valuation $`1`. -/
theorem map_jacobiTypeQuotient_eq_one (hv : v (ringChar F : K) = 1) (c : ℕ) (χ : MulChar F K)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) : v (jacobiTypeQuotient c χ ψ) = 1 := by
  simp only [jacobiTypeQuotient_def, gaussSumPowDiv_def, map_div₀, map_pow,
    v.map_gaussSum_eq_one hv _ hψ, one_pow, div_one]

/-- For a primitive additive character {lean}`ψ`, changing {lean}`χ` by a character {lean}`η` that
is congruent to $`1` at {lean}`v` on the units changes $`j_c(\chi, \psi)` by a factor congruent to
$`1` at {lean}`v`: the quotient is
$`(g(\chi \eta, \psi) / g(\chi, \psi))^c / (g(\chi^c \eta^c, \psi) / g(\chi^c, \psi))`. -/
theorem map_gaussSumPowDiv_mul_div_sub_one_lt_one (c : ℕ) (χ : MulChar F K) {η : MulChar F K}
    (hη : ∀ a : Fˣ, v (η a - 1) < 1) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (gaussSumPowDiv c (χ * η) ψ / gaussSumPowDiv c χ ψ - 1) < 1 := by
  have hηc : ∀ a : Fˣ, v ((η ^ c) a - 1) < 1 := fun a ↦ by
    rw [MulChar.pow_apply_coe]; exact v.map_pow_sub_one_lt_one (hη a) c
  rw [gaussSumPowDiv_def, gaussSumPowDiv_def, mul_pow, div_div_div_comm, ← div_pow]
  exact v.map_div_sub_one_lt_one
    (v.map_pow_sub_one_lt_one (v.map_gaussSum_mul_div_sub_one_lt_one χ hη hψ) c)
    (v.map_gaussSum_mul_div_sub_one_lt_one (χ ^ c) hηc hψ)

/-- For a primitive additive character {lean}`ψ`, changing {lean}`χ` by a character {lean}`η` that
is congruent to $`1` at {lean}`v` on the units changes $`J_c(\chi, \psi)` by a factor congruent to
$`1` at {lean}`v`: the quotient is
$`(j_c(\chi \eta, \psi) / j_c(\chi, \psi)) / (j_c(\chi^{-1} \eta^{-1}, \psi) / j_c(\chi^{-1}, \psi))`,
and $`\eta^{-1}` is again congruent to $`1`. -/
theorem map_jacobiTypeQuotient_mul_div_sub_one_lt_one (c : ℕ) (χ : MulChar F K)
    {η : MulChar F K} (hη : ∀ a : Fˣ, v (η a - 1) < 1) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (jacobiTypeQuotient c (χ * η) ψ / jacobiTypeQuotient c χ ψ - 1) < 1 := by
  have hηinv : ∀ a : Fˣ, v (η⁻¹ a - 1) < 1 := fun a ↦ by
    rw [MulChar.inv_apply_eq_inv']; exact v.map_inv_sub_one_lt_one (hη a)
  rw [jacobiTypeQuotient_def, jacobiTypeQuotient_def, mul_inv, div_div_div_comm]
  exact v.map_div_sub_one_lt_one (v.map_gaussSumPowDiv_mul_div_sub_one_lt_one c χ hη hψ)
    (v.map_gaussSumPowDiv_mul_div_sub_one_lt_one c χ⁻¹ hηinv hψ)

/-- *The congruence of $`J_c` at a prime {lean}`ℓ`.* If {lean}`ψ` is primitive,
$`\eta^{\mathcal{l}} = 1` for a prime {lean}`ℓ` and {lean}`v` is a valuation with {lean}`v ℓ < 1`,
then $`J_c(\chi \eta, \psi) / J_c(\chi, \psi)` is congruent to $`1` at {lean}`v`. -/
theorem map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hvℓ : v ℓ < 1) (c : ℕ) (χ : MulChar F K) {η : MulChar F K} (hη : η ^ ℓ = 1)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (jacobiTypeQuotient c (χ * η) ψ / jacobiTypeQuotient c χ ψ - 1) < 1 := by
  refine v.map_jacobiTypeQuotient_mul_div_sub_one_lt_one c χ (fun a ↦ ?_) hψ
  refine v.map_sub_one_lt_one_of_pow_eq_one hℓ hvℓ ?_
  rw [← MulChar.pow_apply_coe, hη, MulChar.one_apply_coe]

end Valuation
