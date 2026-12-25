/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi-type quotients of Gauss sums

Let $`\chi` be a multiplicative and $`\psi` an additive character of a finite commutative ring $`R`,
with values in a field $`K`, and let $`c` be a natural number. This file studies the quotients

  $`j_c(\chi, \psi) = g(\chi, \psi)^c / g(\chi^c, \psi)` and
  $`J_c(\chi, \psi) = j_c(\chi, \psi) / j_c(\chi^{-1}, \psi)`

of Gauss sums ({forward}`TauCeti.gaussSumPowDiv` and {forward}`TauCeti.jacobiTypeQuotient`). Over
the prime field $`\mathbb{F}_p`, the numbers $`J_c(\chi, \psi)` are the elements from which
Kolyvagin's Euler system of Gauss sums is built.

Over any finite commutative ring, $`j_c(\chi, \psi)` and $`J_c(\chi, \psi)` do not change when
$`\psi` is replaced by a shift $`x \mapsto \psi(b x)` by a unit $`b`. Every primitive additive
character is such a shift of any other, so they are the same for all primitive $`\psi`. A ring
endomorphism $`\sigma` of the values that sends $`\psi` to a power $`\psi^b` acts on
$`J_c(\chi, \psi)` through its action on the values of $`\chi`. For complex characters,
$`J_c(\chi, \psi)` has absolute value $`1` whenever $`J_c(\chi, \psi) \ne 0`.

Over a finite field $`F` of characteristic $`p`, with $`\psi` primitive, $`J_c(\chi, \psi)` is
nonzero, so it has absolute value $`1` when the values are complex numbers. Over a finite field, the
Galois action can also be read on the values of $`\chi` alone. The valuations of $`J_c(\chi, \psi)`
away from $`p` are in {module -checked}`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation`,
and its valuation above $`p`, from Stickelberger's theorem, is in
{module -checked}`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger`.

## Main results

* {forward}`TauCeti.jacobiTypeQuotient_mulShift`: $`J_c(\chi, \psi)` does not change when $`\psi` is
  replaced by a shift $`x \mapsto \psi(b x)`, $`b` a unit.
* {forward}`TauCeti.gaussSumPowDiv_eq_of_isPrimitive`,
  {forward}`TauCeti.jacobiTypeQuotient_eq_of_isPrimitive`: $`j_c(\chi, \psi)` and $`J_c(\chi, \psi)`
  are the same for any two primitive additive characters $`\psi`.
* {forward}`TauCeti.jacobiTypeQuotient_inv`: $`J_c(\chi^{-1}, \psi) = J_c(\chi, \psi)^{-1}`.
* {forward}`TauCeti.jacobiTypeQuotient_one`: over a finite field, $`J_c(1, \psi) = 1` for $`\psi`
  primitive.
* {forward}`TauCeti.map_jacobiTypeQuotient`,
  {forward}`TauCeti.map_jacobiTypeQuotient_of_compAddChar_eq_pow`: a ring homomorphism $`\sigma` of
  the values sends $`J_c(\chi, \psi)` to $`J_c(\sigma \circ \chi, \sigma \circ \psi)`; if an
  endomorphism $`\sigma` sends $`\chi` to $`\chi'` and $`\psi` to $`\psi^b`, then
  $`\sigma (J_c(\chi, \psi)) = J_c(\chi', \psi)`.
* {forward}`TauCeti.map_jacobiTypeQuotient_of_apply_eq_pow`: over a finite field, if $`\chi^m = 1`
  for some $`m \ne 0` and an endomorphism $`\sigma` of the values sends a primitive $`m`-th root of
  unity $`\mu` to $`\mu^t`, then $`\sigma (J_c(\chi, \psi)) = J_c(\chi^t, \psi)` for every additive
  character $`\psi`.
* {forward}`TauCeti.norm_jacobiTypeQuotient_of_ne_zero`, {forward}`TauCeti.norm_jacobiTypeQuotient`:
  $`\|J_c(\chi, \psi)\| = 1` for complex characters of a finite ring when $`J_c(\chi, \psi) \ne 0`,
  in particular for complex characters of a finite field with $`\psi` primitive.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., Chapter 15 (the Euler system of
  Gauss sums).
* K. Rubin, _The main conjecture_, appendix to S. Lang, _Cyclotomic Fields I and II_ (1990).
* The quotients $`J_c` and the properties proved here correspond to the source's predicate
  IsJacobiFamily and the source's existence lemma for that predicate in
  [src/Lib/Cyclotomic/Stickelberger.lean][Stickelberger] of grh-lean
  (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC); here the quotients are defined for arbitrary characters of a finite ring.

[Stickelberger]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open AddChar MulChar

namespace TauCeti

section Ring

variable {R K : Type*} [CommRing R] [Fintype R] [Field K]

/-- The quotient $`j_c(\chi, \psi) = g(\chi, \psi)^c / g(\chi^c, \psi)` of Gauss sums. -/
noncomputable def gaussSumPowDiv (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) : K :=
  gaussSum χ ψ ^ c / gaussSum (χ ^ c) ψ

theorem gaussSumPowDiv_def (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) :
    gaussSumPowDiv c χ ψ = gaussSum χ ψ ^ c / gaussSum (χ ^ c) ψ := by
  unfold gaussSumPowDiv; rfl

/-- The Jacobi-type quotient $`J_c(\chi, \psi) = j_c(\chi, \psi) / j_c(\chi^{-1}, \psi)`, where
$`j_c(\chi, \psi) = g(\chi, \psi)^c / g(\chi^c, \psi)`. -/
noncomputable def jacobiTypeQuotient (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) : K :=
  gaussSumPowDiv c χ ψ / gaussSumPowDiv c χ⁻¹ ψ

theorem jacobiTypeQuotient_def (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) :
    jacobiTypeQuotient c χ ψ = gaussSumPowDiv c χ ψ / gaussSumPowDiv c χ⁻¹ ψ := by
  unfold jacobiTypeQuotient; rfl

/-- $`j_c(\chi, \psi)` does not change when {lean}`ψ` is replaced by a shift $`x \mapsto \psi(b x)`,
{lean}`b` a unit: the numerator $`g(\chi, \psi)^c` and the denominator $`g(\chi^c, \psi)` both
acquire the factor {lean}`χ⁻¹ (b) ^ c`. -/
@[simp]
theorem gaussSumPowDiv_mulShift (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (b : Rˣ) :
    gaussSumPowDiv c χ (ψ.mulShift b) = gaussSumPowDiv c χ ψ := by
  have hb : χ⁻¹ b ≠ 0 := (b.isUnit.map χ⁻¹).ne_zero
  rw [gaussSumPowDiv_def, gaussSumPowDiv_def, gaussSum_mulShift_eq, gaussSum_mulShift_eq,
    ← inv_pow, MulChar.pow_apply_coe, mul_pow, mul_div_mul_left _ _ (pow_ne_zero c hb)]

/-- $`J_c(\chi, \psi)` does not change when {lean}`ψ` is replaced by a shift $`x \mapsto \psi(b x)`,
{lean}`b` a unit. Every primitive additive character is such a shift of any other, so
$`J_c(\chi, \psi)` is the same for all primitive {lean}`ψ`
({forward}`TauCeti.jacobiTypeQuotient_eq_of_isPrimitive`). -/
@[simp]
theorem jacobiTypeQuotient_mulShift (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (b : Rˣ) :
    jacobiTypeQuotient c χ (ψ.mulShift b) = jacobiTypeQuotient c χ ψ := by
  simp only [jacobiTypeQuotient_def, gaussSumPowDiv_mulShift]

/-- $`j_c(\chi, \psi)` is the same for all primitive additive characters {lean}`ψ`: any two are
shifts of each other by a unit ({name}`AddChar.IsPrimitive.existsUnique_units_mulShift_eq`). -/
theorem gaussSumPowDiv_eq_of_isPrimitive (c : ℕ) (χ : MulChar R K) {ψ φ : AddChar R K}
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) : gaussSumPowDiv c χ φ = gaussSumPowDiv c χ ψ := by
  obtain ⟨u, rfl, -⟩ := hψ.existsUnique_units_mulShift_eq hφ
  exact gaussSumPowDiv_mulShift c χ ψ u

/-- $`J_c(\chi, \psi)` is the same for all primitive additive characters {lean}`ψ`: any two are
shifts of each other by a unit ({name}`AddChar.IsPrimitive.existsUnique_units_mulShift_eq`). -/
theorem jacobiTypeQuotient_eq_of_isPrimitive (c : ℕ) (χ : MulChar R K) {ψ φ : AddChar R K}
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) :
    jacobiTypeQuotient c χ φ = jacobiTypeQuotient c χ ψ := by
  obtain ⟨u, rfl, -⟩ := hψ.existsUnique_units_mulShift_eq hφ
  exact jacobiTypeQuotient_mulShift c χ ψ u

/-- Inverting the character inverts $`J_c(\chi, \psi)`. -/
@[simp]
theorem jacobiTypeQuotient_inv (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) :
    jacobiTypeQuotient c χ⁻¹ ψ = (jacobiTypeQuotient c χ ψ)⁻¹ := by
  rw [jacobiTypeQuotient_def, jacobiTypeQuotient_def, inv_inv, inv_div]

variable {L : Type*} [Field L]

/-- A ring homomorphism {lean}`σ` of the values sends $`j_c(\chi, \psi)` to
$`j_c(\sigma \circ \chi, \sigma \circ \psi)`. -/
theorem map_gaussSumPowDiv (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (σ : K →+* L) :
    σ (gaussSumPowDiv c χ ψ) =
      gaussSumPowDiv c (χ.ringHomComp σ) (σ.toMonoidHom.compAddChar ψ) := by
  rw [gaussSumPowDiv_def, gaussSumPowDiv_def, map_div₀, map_pow, ← MulChar.gaussSum_ringHomComp,
    ← MulChar.gaussSum_ringHomComp, MulChar.ringHomComp_pow]

/-- A ring homomorphism {lean}`σ` of the values sends $`J_c(\chi, \psi)` to
$`J_c(\sigma \circ \chi, \sigma \circ \psi)`. -/
theorem map_jacobiTypeQuotient (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (σ : K →+* L) :
    σ (jacobiTypeQuotient c χ ψ) =
      jacobiTypeQuotient c (χ.ringHomComp σ) (σ.toMonoidHom.compAddChar ψ) := by
  rw [jacobiTypeQuotient_def, jacobiTypeQuotient_def, map_div₀, map_gaussSumPowDiv,
    map_gaussSumPowDiv, MulChar.ringHomComp_inv]

/-- *The Galois action on $`J_c(\chi, \psi)`.* If an endomorphism {lean}`σ` of the values sends
{lean}`χ` to {lean}`χ'` and {lean}`ψ` to $`\psi^b`, then
$`\sigma (J_c(\chi, \psi)) = J_c(\chi', \psi)`. As {lean}`σ` is injective,
$`\psi^b = \sigma \circ \psi` has the order of {lean}`ψ`, so {lean}`b` is prime to it; then
{lean}`ψ ^ b` equals {lean}`ψ.mulShift` applied to $`u` for a unit $`u` of {lean}`R`
({name}`AddChar.exists_units_mulShift_eq_pow`), and $`J_c` does not see this shift. -/
theorem map_jacobiTypeQuotient_of_compAddChar_eq_pow {σ : K →+* K} {χ χ' : MulChar R K}
    {ψ : AddChar R K} {b : ℕ} (hχ : χ.ringHomComp σ = χ')
    (hψ : σ.toMonoidHom.compAddChar ψ = ψ ^ b) (c : ℕ) :
    σ (jacobiTypeQuotient c χ ψ) = jacobiTypeQuotient c χ' ψ := by
  -- `ψ` has finite order, as `ψ ^ N = 1` for the characteristic `N` of `R`
  have hfin : IsOfFinOrder ψ := isOfFinOrder_iff_pow_eq_one.2
    ⟨ringChar R, Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite R _), ψ.pow_ringChar_eq_one⟩
  -- `σ ∘ ψ = ψ ^ b` has the order of `ψ`, so `b` is prime to it
  have hord := MonoidHom.orderOf_compAddChar (f := σ.toMonoidHom) σ.injective ψ
  rw [hψ, hfin.orderOf_pow, Nat.div_eq_self] at hord
  obtain ⟨u, hu⟩ := ψ.exists_units_mulShift_eq_pow
    (Nat.coprime_comm.1 (hord.resolve_left hfin.orderOf_pos.ne'))
  rw [map_jacobiTypeQuotient, hχ, hψ, ← hu, jacobiTypeQuotient_mulShift]

/-- *$`J_c(\chi, \psi)` has absolute value $`1` unless it vanishes.* For complex characters of a
finite ring, $`j_c(\chi, \psi)` and $`j_c(\chi^{-1}, \psi)` have the same absolute value, since
$`\|g(\chi^{-1}, \psi)\| = \|g(\chi, \psi)\|` for every {lean}`χ`. -/
theorem norm_jacobiTypeQuotient_of_ne_zero {c : ℕ} {χ : MulChar R ℂ} {ψ : AddChar R ℂ}
    (h : jacobiTypeQuotient c χ ψ ≠ 0) : ‖jacobiTypeQuotient c χ ψ‖ = 1 := by
  have hnorm : ‖gaussSumPowDiv c χ⁻¹ ψ‖ = ‖gaussSumPowDiv c χ ψ‖ := by
    rw [gaussSumPowDiv_def, gaussSumPowDiv_def, norm_div, norm_div, norm_pow, norm_pow, inv_pow,
      MulChar.norm_gaussSum_inv, MulChar.norm_gaussSum_inv]
  rw [jacobiTypeQuotient_def] at h ⊢
  rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (div_ne_zero_iff.1 h).1)]

end Ring

section Field

variable {F K : Type*} [Field F] [Fintype F] [Field K]

/-- $`j_c(\chi, \psi) \ne 0` when {lean}`ψ` is primitive. -/
theorem gaussSumPowDiv_ne_zero (c : ℕ) (χ : MulChar F K) {ψ : AddChar F K}
    (hψ : ψ.IsPrimitive) : gaussSumPowDiv c χ ψ ≠ 0 := by
  have h := natCast_card_ne_zero_of_ne_one hψ.ne_one
  rw [gaussSumPowDiv_def]
  exact div_ne_zero (pow_ne_zero c (gaussSum_ne_zero h χ hψ)) (gaussSum_ne_zero h _ hψ)

/-- $`J_c(\chi, \psi) \ne 0` when {lean}`ψ` is primitive. -/
theorem jacobiTypeQuotient_ne_zero (c : ℕ) (χ : MulChar F K) {ψ : AddChar F K}
    (hψ : ψ.IsPrimitive) : jacobiTypeQuotient c χ ψ ≠ 0 := by
  rw [jacobiTypeQuotient_def]
  exact div_ne_zero (gaussSumPowDiv_ne_zero c χ hψ) (gaussSumPowDiv_ne_zero c χ⁻¹ hψ)

/-- $`J_c(1, \psi) = 1` when {lean}`ψ` is primitive, as $`1^{-1} = 1` and $`j_c(1, \psi) \ne 0`. -/
@[simp]
theorem jacobiTypeQuotient_one (c : ℕ) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    jacobiTypeQuotient c 1 ψ = 1 := by
  rw [jacobiTypeQuotient_def, inv_one, div_self (gaussSumPowDiv_ne_zero c 1 hψ)]

/-- *The Galois action on $`J_c(\chi, \psi)`, read on the values of {lean}`χ`.* Let $`\chi^m = 1`
and let {lean}`μ` be a primitive {lean}`m`-th root of unity. If an endomorphism {lean}`σ` of the
values sends {lean}`μ` to $`\mu^t`, then $`\sigma (J_c(\chi, \psi)) = J_c(\chi^t, \psi)` for every
additive character {lean}`ψ`: the values of {lean}`ψ` are $`p`-th roots of unity, $`p` the
characteristic, on which {lean}`σ` acts by a power, and $`J_c` does not see such a change of
{lean}`ψ` ({name}`map_jacobiTypeQuotient_of_compAddChar_eq_pow`). -/
theorem map_jacobiTypeQuotient_of_apply_eq_pow {χ : MulChar F K} {m : ℕ} [NeZero m]
    (hχ : χ ^ m = 1) {μ : K} (hμ : IsPrimitiveRoot μ m) {σ : K →+* K} {t : ℕ}
    (hσμ : σ μ = μ ^ t) (c : ℕ) (ψ : AddChar F K) :
    σ (jacobiTypeQuotient c χ ψ) = jacobiTypeQuotient c (χ ^ t) ψ := by
  have hσχ := MulChar.ringHomComp_eq_pow hχ hμ hσμ
  rcases eq_or_ne ψ 1 with rfl | hψ
  · refine map_jacobiTypeQuotient_of_compAddChar_eq_pow hσχ ?_ (b := 1) c
    ext x
    simp
  -- `σ` sends a value `ζ ≠ 1` of `ψ`, a primitive `p`-th root of unity, to a power `ζ ^ b`.
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  set p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hζ : IsPrimitiveRoot (ψ x) p :=
    IsPrimitiveRoot.of_pow_eq_one_of_ne_one (ψ.pow_char_eq_one p x) hx
  obtain ⟨b, -, hσζ⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ (ψ x)) <| by
    rw [← map_pow, ψ.pow_char_eq_one p, map_one]
  exact map_jacobiTypeQuotient_of_compAddChar_eq_pow hσχ
    (MonoidHom.compAddChar_eq_pow ψ.pow_ringChar_eq_one hζ (σ := σ.toMonoidHom) hσζ.symm) c

/-- *$`J_c(\chi, \psi)` has absolute value $`1`.* For complex characters of a finite field with
{lean}`ψ` primitive, $`J_c(\chi, \psi) \ne 0`, so {name}`norm_jacobiTypeQuotient_of_ne_zero`
applies. -/
theorem norm_jacobiTypeQuotient (c : ℕ) (χ : MulChar F ℂ) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) : ‖jacobiTypeQuotient c χ ψ‖ = 1 :=
  norm_jacobiTypeQuotient_of_ne_zero (jacobiTypeQuotient_ne_zero c χ hψ)

end Field

end TauCeti
