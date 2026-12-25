/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.ComplexMultiplication.PartnerExponents
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
public import TauCeti.NumberTheory.NumberField.Quadratic.EmbeddingBound
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.LegendreSymbol.NegOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The numbers attached to a prime in $`\mathbb{Q}(\sqrt{-}d)`

Let $`d` be a prime, $`K = \mathbb{Q}(\sqrt{-}d) \subseteq \mathbb{C}` with
$`\sqrt{-}d = i \sqrt{d}`, and $`\chi_K = (\cdot / d)`, the Legendre symbol
$`\operatorname{legendreSym}(d)`. When $`d \equiv 3 (\operatorname{mod}(4))`, as for the primes
$`d \equiv 7 (\operatorname{mod}(8))` of the applications, quadratic reciprocity makes $`\chi_K` the
splitting character of $`K`: a prime $`p` splits in $`K` when $`(p / d) = 1`, is inert when
$`(p / d) = -1`, and ramifies when $`p = d`. The Taylor coefficients of the theta function of an
elliptic curve with complex multiplication by the integers of $`K`, and its formal group, are
studied at $`p` through the following numbers.

* $`\operatorname{piPrime}(d, p) = \pi_p`: $`\sqrt{-}d` if $`p = d` and $`p` otherwise, an element
  of the integers of $`K`.
* $`\operatorname{piPrimeValuation}(d, p) = v(\pi_p)`: the weight $`1 / 2` if $`p = d` and $`1`
  otherwise; for a prime $`p`, the valuation of $`\pi_p` normalised by $`v(p) = 1`.
* $`\operatorname{primeNorm}(d, p) = q_p`: $`p^2` if $`(p / d) = -1` and $`p` otherwise; for
  $`d \equiv 3 (\operatorname{mod}(4))` and a prime $`p`, the norm of a prime of $`K` above $`p`.
* $`\operatorname{rhoPrime}(d, p) = \rho_p = v(\pi_p) / (q_p - 1)`. For
  $`d \equiv 3 (\operatorname{mod}(4))` and a prime $`p`, where $`\pi_p` is a uniformiser of $`K` at
  $`p` and $`q_p` the residue cardinality, it is the valuation of the scale $`\varpi` used to
  rescale the Lubin–Tate parameter $`T` for $`\pi_p` to $`T(\varpi z)/\varpi`, where $`T` is the
  part of the formal parameter of the curve in degrees $`1 \bmod (q_p - 1)`.
* $`\operatorname{gammaPrime}(d, p) = \gamma_p = 1 / (p - 1) - \rho_p`, the leading per-derivative
  term in the valuation estimates at $`p` for the factorial-weighted Taylor coefficients of theta
  functions, subject to the deductions made there.
* $`\operatorname{partnerExponents}(d, p) = I_p^\circ`: all $`e \ge 0` if $`p = d`, the odd
  $`e \ge 0` if $`(p / d) = -1`, and no $`e` otherwise;
  $`\operatorname{positivePartnerExponents}(d, p) = I_p` is its subset of positive exponents.

The valuation $`v(\pi_p)` and the exponent sets, which the local prime sums of the Legendre symbol
also use, are defined in {module}`TauCeti.NumberTheory.ComplexMultiplication.PartnerExponents`.

This file computes $`\rho_p` and $`\gamma_p` in the three cases and bounds them
({forward (full := TauCeti.ComplexMultiplication.rhoPrime_of_ne_of_legendreSym_ne_neg_one)}`rhoPrime_of_ne_of_legendreSym_ne_neg_one`,
{forward (full := TauCeti.ComplexMultiplication.gammaPrime_of_legendreSym_eq_neg_one)}`gammaPrime_of_legendreSym_eq_neg_one`,
{forward (full := TauCeti.ComplexMultiplication.gammaPrime_self)}`gammaPrime_self`,
{forward (full := TauCeti.ComplexMultiplication.gammaPrime_le_one)}`gammaPrime_le_one`, …); it
expresses $`\gamma_p` as the series $`v(\pi_p) \cdot \sum_{e \in I_p} p^{-e}`
({forward (full := TauCeti.ComplexMultiplication.hasSum_gammaPrime)}`hasSum_gammaPrime`,
{forward (full := TauCeti.ComplexMultiplication.hasSum_div_pow_positivePartnerExponents)}`hasSum_div_pow_positivePartnerExponents`);
it shows that $`q_p` is a positive power of $`p`, and that for a prime $`p` it is greater than $`1`
and $`q_p - 1` is prime to $`p`
({forward (full := TauCeti.ComplexMultiplication.exists_primeNorm_eq_pow)}`exists_primeNorm_eq_pow`,
{forward (full := TauCeti.ComplexMultiplication.one_lt_primeNorm)}`one_lt_primeNorm`,
{forward (full := TauCeti.ComplexMultiplication.coprime_primeNorm_sub_one)}`coprime_primeNorm_sub_one`);
and it proves that $`\pi_p` lies in the order $`\operatorname{complexOrder}(-d)`, defined when
$`-d \equiv 0, 1 (\operatorname{mod}(4))` and equal to the integers of $`K` for
$`d \equiv 3 (\operatorname{mod}(4))`, that $`\pi_p` divides $`p` in this order, that
$`\pi_p \cdot \operatorname{conj}(\pi_p) = q_p` when $`(p / d) \ne 1` for a prime $`p`, and that
$`\pi_p` has absolute value $`p^{-v(\pi_p)} < 1` under every ring homomorphism from $`\mathbb{C}` to
a normed division ring over $`\mathbb{Q}_p`, such as $`\mathbb{C}_p`, so that a scale $`\varpi` with
$`\varpi^{q_p - 1} = \pi_p` has absolute value $`p^{-\rho_p}`
({forward (full := TauCeti.ComplexMultiplication.piPrime_mem_complexOrder)}`piPrime_mem_complexOrder`,
{forward (full := TauCeti.ComplexMultiplication.piPrime_dvd_natCast_in_complexOrder)}`piPrime_dvd_natCast_in_complexOrder`,
{forward (full := TauCeti.ComplexMultiplication.piPrime_mul_conj)}`piPrime_mul_conj`,
{forward (full := TauCeti.ComplexMultiplication.norm_map_piPrime)}`norm_map_piPrime`,
{forward (full := TauCeti.ComplexMultiplication.norm_map_piPrime_lt_one)}`norm_map_piPrime_lt_one`,
{forward (full := TauCeti.ComplexMultiplication.norm_map_piPrime_eq_rpow_neg_rhoPrime_pow)}`norm_map_piPrime_eq_rpow_neg_rhoPrime_pow`).

For $`d \equiv 3 (\operatorname{mod}(4))` and $`K` presented as a number field generated by a square
root of $`-d`, the quadratic character of $`K` is $`(\cdot / d)`
({name (full := TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_legendreSym)}`Multiquadratic.fundamentalDiscriminantChar_discr_eq_legendreSym`):
$`d` is the only ramified prime
({name (full := TauCeti.Multiquadratic.ramifiedPrimes_eq_singleton_of_sq_eq_neg)}`Multiquadratic.ramifiedPrimes_eq_singleton_of_sq_eq_neg`),
$`p` splits exactly when $`(p / d) = 1` and is inert exactly when $`(p / d) = -1`
({name (full := TauCeti.Multiquadratic.ncard_primesOver_eq_finrank_iff_legendreSym_eq_one)}`Multiquadratic.ncard_primesOver_eq_finrank_iff_legendreSym_eq_one`).
This file deduces that every prime of $`K` above $`p` has absolute norm $`q_p`
({forward (full := TauCeti.ComplexMultiplication.absNorm_eq_primeNorm)}`absNorm_eq_primeNorm`).

## Main definitions

* {forward}`TauCeti.ComplexMultiplication.piPrime`,
  {forward}`TauCeti.ComplexMultiplication.primeNorm`,
  {forward}`TauCeti.ComplexMultiplication.rhoPrime`,
  {forward}`TauCeti.ComplexMultiplication.gammaPrime`.

## References

* J. Lubin, J. Tate, _Formal complex multiplication in local fields_, Ann. of Math. 81 (1965).
* The definitions and results follow the formal proof in the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  [src/Lib/CM/FormalGroup/PrimeNotation.lean][PrimeNotation]: the definitions New.piPrime,
  New.varpiValuation and New.gammaPrime, and the results the source's sum formula for $`\gamma_p`,
  the source's sum formula over the positive partner exponents, the source's norm lemma for $`\pi_p`
  and the source's divisibility lemma for the integer $`\pi_p`, which this file adapts as
  {forward (full := TauCeti.ComplexMultiplication.hasSum_gammaPrime)}`hasSum_gammaPrime`,
  {forward (full := TauCeti.ComplexMultiplication.hasSum_div_pow_positivePartnerExponents)}`hasSum_div_pow_positivePartnerExponents`,
  {forward (full := TauCeti.ComplexMultiplication.norm_map_piPrime)}`norm_map_piPrime` and
  {forward (full := TauCeti.ComplexMultiplication.piPrime_dvd_natCast_in_complexOrder)}`piPrime_dvd_natCast_in_complexOrder`;
  $`q_p` is New.primeNorm of
  [src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean][ImaginaryQuadraticField].

[PrimeNotation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/PrimeNotation.lean
[ImaginaryQuadraticField]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean
-/

public section

open Complex
open scoped NumberField

namespace TauCeti.ComplexMultiplication

variable (d p : ℕ)

/-- $`\pi_p`: the square root $`\sqrt{-}d = \sqrt{d} \cdot i` of $`-d`,
{lean}`QuadraticAlgebra.sqrtRadicand (-d)`, if $`p = d`, and {lean}`p` otherwise. -/
noncomputable def piPrime : ℂ := if p = d then QuadraticAlgebra.sqrtRadicand (-(d : ℚ)) else p

section Basic

variable {d p}

theorem piPrime_def :
    piPrime d p = if p = d then QuadraticAlgebra.sqrtRadicand (-(d : ℚ)) else (p : ℂ) := by
  rw [piPrime]

/-- In the ramified case $`\pi_d = \sqrt{-}d`; {name}`QuadraticAlgebra.sqrtRadicand_of_nonpos` gives
the explicit formula $`\sqrt{d} \cdot i`. -/
theorem piPrime_self : piPrime d d = QuadraticAlgebra.sqrtRadicand (-(d : ℚ)) := by
  simp [piPrime]

theorem piPrime_of_ne (h : p ≠ d) : piPrime d p = p := by
  simp [piPrime, h]

/-- The square of $`\sqrt{-}d` is $`-d`. -/
@[simp] theorem piPrime_self_sq : piPrime d d ^ 2 = -d := by
  rw [piPrime_self, sq, QuadraticAlgebra.sqrtRadicand_mul_self, Rat.cast_neg, Rat.cast_natCast]

/-- $`\pi_p \ne 0` for $`p \ne 0`. -/
theorem piPrime_ne_zero (hp : p ≠ 0) : piPrime d p ≠ 0 := by
  by_cases h : p = d
  · subst h
    rw [piPrime_self, ne_eq, QuadraticAlgebra.sqrtRadicand_eq_zero_iff, neg_eq_zero]
    exact_mod_cast hp
  · rw [piPrime_of_ne h]
    exact_mod_cast hp

/-- $`\pi_p` lies in the order $`\mathbb{Z}[(-d + \sqrt{-}d) / 2] \subseteq \mathbb{C}`, which is
the ring of integers of $`\mathbb{Q}(\sqrt{-}d)` when {lean}`d` is a prime with
$`d \equiv 3 (\operatorname{mod}(4))`. -/
theorem piPrime_mem_complexOrder (hD : -(d : ℤ) % 4 = 0 ∨ -(d : ℤ) % 4 = 1) :
    piPrime d p ∈ QuadraticOrder.complexOrder (-d) (neg_nonpos.mpr (Int.natCast_nonneg d)) hD := by
  by_cases h : p = d
  · subst h
    rw [QuadraticOrder.mem_complexOrder_iff]
    refine ⟨p, 2, ?_⟩
    rw [piPrime_self, QuadraticAlgebra.sqrtRadicand_of_nonpos (by simp),
      QuadraticOrder.complexGenerator_def]
    push_cast
    rw [neg_neg]
    ring
  · rw [piPrime_of_ne h]
    exact Subalgebra.natCast_mem _ p

/-- $`\pi_p` divides {lean}`p` in the order $`\operatorname{complexOrder}(-d)`:
$`p = \pi_p \cdot (-\pi_p)` if $`p = d`, and $`\pi_p = p` otherwise. -/
theorem piPrime_dvd_natCast_in_complexOrder (hD : -(d : ℤ) % 4 = 0 ∨ -(d : ℤ) % 4 = 1) :
    (⟨piPrime d p, piPrime_mem_complexOrder hD⟩ :
        QuadraticOrder.complexOrder (-d) (neg_nonpos.mpr (Int.natCast_nonneg d)) hD) ∣
      (p : QuadraticOrder.complexOrder (-d) (neg_nonpos.mpr (Int.natCast_nonneg d)) hD) := by
  by_cases h : p = d
  · subst h
    refine ⟨-⟨piPrime p p, piPrime_mem_complexOrder hD⟩, Subtype.ext ?_⟩
    push_cast
    rw [mul_neg, ← sq, piPrime_self_sq, neg_neg]
  · refine ⟨1, Subtype.ext ?_⟩
    rw [SubringClass.coe_natCast, mul_one, Subtype.coe_mk, piPrime_of_ne h]

/-- Under every ring homomorphism from $`\mathbb{C}` to a normed division ring over $`\mathbb{Q}_p`,
such as $`\mathbb{C}_p`, $`\pi_p` has absolute value $`p^{-v(\pi_p)}`. -/
theorem norm_map_piPrime [Fact p.Prime] {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℚ_[p] K] (ι : ℂ →+* K) :
    ‖ι (piPrime d p)‖ = (p : ℝ) ^ (-piPrimeValuation d p) := by
  by_cases h : p = d
  · subst h
    have hsq : ‖ι (piPrime p p)‖ ^ 2 = (p : ℝ)⁻¹ := by
      rw [← norm_pow, ← map_pow, piPrime_self_sq, map_neg, map_natCast, norm_neg,
        norm_natCast_p]
    rw [piPrimeValuation_self, Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  · rw [piPrime_of_ne h, piPrimeValuation_of_ne h, map_natCast, norm_natCast_p, Real.rpow_neg_one]

/-- Under every ring homomorphism from $`\mathbb{C}` to a normed division ring over $`\mathbb{Q}_p`,
$`\pi_p` has absolute value less than $`1`. -/
theorem norm_map_piPrime_lt_one [Fact p.Prime] {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℚ_[p] K] (ι : ℂ →+* K) : ‖ι (piPrime d p)‖ < 1 := by
  rw [norm_map_piPrime]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    (neg_lt_zero.mpr piPrimeValuation_pos)

end Basic

variable [Fact d.Prime]

/-- $`q_p`: $`p^2` if $`(p / d) = -1` and {lean}`p` otherwise. For
$`d \equiv 3 (\operatorname{mod}(4))` and a prime {lean}`p`, it is the norm of a prime of
$`\mathbb{Q}(\sqrt{-}d)` above {lean}`p` ({forward}`absNorm_eq_primeNorm`). -/
def primeNorm : ℕ := if legendreSym d p = -1 then p ^ 2 else p

/-- $`\rho_p = v(\pi_p) / (q_p - 1)`. -/
noncomputable def rhoPrime : ℝ := piPrimeValuation d p / ((primeNorm d p : ℝ) - 1)

/-- $`\gamma_p = 1 / (p - 1) - \rho_p`. -/
noncomputable def gammaPrime : ℝ := 1 / ((p : ℝ) - 1) - rhoPrime d p

variable {d p}

theorem primeNorm_def : primeNorm d p = if legendreSym d p = -1 then p ^ 2 else p := by
  rw [primeNorm]

theorem rhoPrime_def : rhoPrime d p = piPrimeValuation d p / ((primeNorm d p : ℝ) - 1) := by
  rw [rhoPrime]

theorem gammaPrime_def : gammaPrime d p = 1 / ((p : ℝ) - 1) - rhoPrime d p := by
  rw [gammaPrime]

theorem primeNorm_of_legendreSym_eq_neg_one (h : legendreSym d p = -1) : primeNorm d p = p ^ 2 := by
  simp [primeNorm, h]

theorem primeNorm_of_legendreSym_ne_neg_one (h : legendreSym d p ≠ -1) : primeNorm d p = p := by
  simp [primeNorm, h]

@[simp] theorem primeNorm_self : primeNorm d d = d :=
  primeNorm_of_legendreSym_ne_neg_one fun h ↦ ne_of_legendreSym_eq_neg_one h rfl

/-- $`\rho_p = 1 / (p - 1)` when $`p \ne d` and $`(p / d) \ne -1`; for
$`d \equiv 3 (\operatorname{mod}(4))` and a prime {lean}`p`, this is the case of {lean}`p` split in
$`\mathbb{Q}(\sqrt{-}d)`. -/
theorem rhoPrime_of_ne_of_legendreSym_ne_neg_one (h₁ : p ≠ d) (h₂ : legendreSym d p ≠ -1) :
    rhoPrime d p = 1 / ((p : ℝ) - 1) := by
  rw [rhoPrime, piPrimeValuation_of_ne h₁, primeNorm_of_legendreSym_ne_neg_one h₂]

/-- $`\rho_p = 1 / (p^2 - 1)` when $`(p / d) = -1`; for $`d \equiv 3 (\operatorname{mod}(4))` and a
prime {lean}`p`, this is the case of {lean}`p` inert in $`\mathbb{Q}(\sqrt{-}d)`. -/
theorem rhoPrime_of_legendreSym_eq_neg_one (h : legendreSym d p = -1) :
    rhoPrime d p = 1 / ((p : ℝ) ^ 2 - 1) := by
  rw [rhoPrime, piPrimeValuation_of_ne (ne_of_legendreSym_eq_neg_one h),
    primeNorm_of_legendreSym_eq_neg_one h, Nat.cast_pow]

/-- $`\rho_d = 1 / (2d - 2)` in the ramified case $`p = d`. -/
@[simp] theorem rhoPrime_self : rhoPrime d d = 1 / (2 * (d : ℝ) - 2) := by
  rw [rhoPrime, piPrimeValuation_self, primeNorm_self, div_div, mul_sub, mul_one]

/-- $`\gamma_p = 0` when $`p \ne d` and $`(p / d) \ne -1`; for $`d \equiv 3 (\operatorname{mod}(4))`
and a prime {lean}`p`, this is the case of {lean}`p` split in $`\mathbb{Q}(\sqrt{-}d)`. -/
theorem gammaPrime_of_ne_of_legendreSym_ne_neg_one (h₁ : p ≠ d) (h₂ : legendreSym d p ≠ -1) :
    gammaPrime d p = 0 := by
  rw [gammaPrime, rhoPrime_of_ne_of_legendreSym_ne_neg_one h₁ h₂, sub_self]

/-- $`\gamma_p = p / (p^2 - 1)` when $`(p / d) = -1`; for $`d \equiv 3 (\operatorname{mod}(4))` and
a prime {lean}`p`, this is the case of {lean}`p` inert in $`\mathbb{Q}(\sqrt{-}d)`. -/
theorem gammaPrime_of_legendreSym_eq_neg_one (h : legendreSym d p = -1) :
    gammaPrime d p = p / ((p : ℝ) ^ 2 - 1) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast two_le_of_legendreSym_eq_neg_one h
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [gammaPrime, rhoPrime_of_legendreSym_eq_neg_one h]
  field_simp
  ring

/-- $`\gamma_d = 1 / (2d - 2)` in the ramified case $`p = d`. -/
@[simp] theorem gammaPrime_self : gammaPrime d d = 1 / (2 * (d : ℝ) - 2) := by
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (Fact.out : d.Prime).two_le
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [gammaPrime, rhoPrime_self]
  field_simp
  ring

/-- $`q_p` is a positive power of {lean}`p`. -/
theorem exists_primeNorm_eq_pow : ∃ k, 0 < k ∧ primeNorm d p = p ^ k := by
  by_cases h : legendreSym d p = -1
  · exact ⟨2, two_pos, primeNorm_of_legendreSym_eq_neg_one h⟩
  · exact ⟨1, one_pos, by rw [primeNorm_of_legendreSym_ne_neg_one h, pow_one]⟩

/-- $`0 \le \rho_p` for $`p \ne 0`. -/
theorem rhoPrime_nonneg (hp : p ≠ 0) : 0 ≤ rhoPrime d p := by
  obtain ⟨k, -, hq⟩ := exists_primeNorm_eq_pow (d := d) (p := p)
  have : 1 ≤ primeNorm d p := hq ▸ Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp)
  exact div_nonneg piPrimeValuation_pos.le (by rw [sub_nonneg]; exact_mod_cast this)

/-- $`\rho_p \le 1 / (p - 1)`, with equality when $`p \ne d` and $`(p / d) \ne -1`. -/
theorem rhoPrime_le_one_div : rhoPrime d p ≤ 1 / ((p : ℝ) - 1) := by
  by_cases h₁ : p = d
  · subst h₁
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    rw [rhoPrime_self]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  by_cases h₂ : legendreSym d p = -1
  · have hp : (2 : ℝ) ≤ p := by exact_mod_cast two_le_of_legendreSym_eq_neg_one h₂
    rw [rhoPrime_of_legendreSym_eq_neg_one h₂]
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  · rw [rhoPrime_of_ne_of_legendreSym_ne_neg_one h₁ h₂]

/-- $`0 \le \gamma_p`. -/
theorem gammaPrime_nonneg : 0 ≤ gammaPrime d p :=
  sub_nonneg.mpr rhoPrime_le_one_div

/-- $`\gamma_p \le 1 / (p - 1)` for $`p \ne 0`. -/
theorem gammaPrime_le_one_div (hp : p ≠ 0) : gammaPrime d p ≤ 1 / ((p : ℝ) - 1) :=
  sub_le_self _ (rhoPrime_nonneg hp)

/-- $`\gamma_p \le 1`. -/
theorem gammaPrime_le_one : gammaPrime d p ≤ 1 := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · -- `p = 0` or `p = 1`: then `p ≠ d` and `(p / d) ≠ -1`, so `γ_p = 0`
    have h₁ : p ≠ d := by have := (Fact.out : d.Prime).two_le; omega
    have h₂ : legendreSym d p ≠ -1 := fun h ↦
      (Nat.not_le_of_gt hp) (two_le_of_legendreSym_eq_neg_one h)
    rw [gammaPrime_of_ne_of_legendreSym_ne_neg_one h₁ h₂]
    exact zero_le_one
  · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    refine (gammaPrime_le_one_div (by omega)).trans ?_
    rw [div_le_one (by linarith)]
    linarith

/-- $`1 < q_p` for $`1 < p`. -/
theorem one_lt_primeNorm (hp : 1 < p) : 1 < primeNorm d p := by
  obtain ⟨k, hk, hq⟩ := exists_primeNorm_eq_pow (d := d) (p := p)
  rw [hq]
  exact Nat.one_lt_pow hk.ne' hp

/-- {lean}`p` is prime to $`q_p - 1` for $`p \ne 0`. -/
theorem coprime_primeNorm_sub_one (hp : p ≠ 0) : p.Coprime (primeNorm d p - 1) := by
  obtain ⟨k, hk, hq⟩ := exists_primeNorm_eq_pow (d := d) (p := p)
  simpa only [hq] using Nat.coprime_pow_sub_one hp hk.ne'

/-- $`v(\pi_p) = (q_p - 1) \cdot \rho_p` for $`1 < p`. -/
theorem piPrimeValuation_eq_mul_rhoPrime (hp : 1 < p) :
    piPrimeValuation d p = ((primeNorm d p : ℝ) - 1) * rhoPrime d p := by
  have : (1 : ℝ) < primeNorm d p := by exact_mod_cast one_lt_primeNorm hp
  rw [rhoPrime, mul_div_cancel₀ _ (by linarith)]

/-- Under every ring homomorphism from $`\mathbb{C}` to a normed division ring over $`\mathbb{Q}_p`,
such as $`\mathbb{C}_p`, $`\pi_p` has absolute value $`(p^{-\rho_p})^{q_p - 1}`. So a scale whose
$`(q_p - 1)`-th power is $`\pi_p` has absolute value $`p^{-\rho_p}`. -/
theorem norm_map_piPrime_eq_rpow_neg_rhoPrime_pow [Fact p.Prime] {K : Type*}
    [NormedDivisionRing K] [NormedAlgebra ℚ_[p] K] (ι : ℂ →+* K) :
    ‖ι (piPrime d p)‖ = ((p : ℝ) ^ (-rhoPrime d p)) ^ (primeNorm d p - 1) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [norm_map_piPrime, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
    Nat.cast_sub (one_lt_primeNorm hp).le, Nat.cast_one, neg_mul, mul_comm,
    ← piPrimeValuation_eq_mul_rhoPrime hp]

/-- If $`(p / d) \ne 1` for a prime {lean}`p`, then $`\pi_p \cdot \operatorname{conj}(\pi_p) = q_p`.
For $`d \equiv 3 (\operatorname{mod}(4))`, the condition $`(p / d) \ne 1` says that {lean}`p` does
not split in $`\mathbb{Q}(\sqrt{-}d)`
({name}`Multiquadratic.ncard_primesOver_eq_finrank_iff_legendreSym_eq_one`). -/
theorem piPrime_mul_conj (hp : p.Prime) (h : legendreSym d p ≠ 1) :
    piPrime d p * (starRingEnd ℂ) (piPrime d p) = primeNorm d p := by
  by_cases h₁ : p = d
  · subst h₁
    rw [primeNorm_self, piPrime_self, QuadraticAlgebra.conj_sqrtRadicand (by simp), mul_neg,
      QuadraticAlgebra.sqrtRadicand_mul_self]
    push_cast
    exact neg_neg _
  · -- `p ≠ d` is prime, so `(p / d) = ±1`, and it is not `1`
    have h₂ : legendreSym d p = -1 := legendreSym_eq_neg_one_of_ne_one hp h₁ h
    rw [piPrime_of_ne h₁, conj_natCast, primeNorm_of_legendreSym_eq_neg_one h₂]
    push_cast
    ring

/-- $`\sum_{e \in I_p} c \cdot p^{-e} = c \cdot \gamma_p / v(\pi_p)` for every real {lean}`c`. -/
theorem hasSum_div_pow_positivePartnerExponents (c : ℝ) :
    HasSum (fun e : positivePartnerExponents d p ↦ c / (p : ℝ) ^ (e : ℕ))
      (c * gammaPrime d p / piPrimeValuation d p) := by
  by_cases h₁ : p = d
  · -- `p = d`: `∑_{e ≥ 1} c p⁻ᵉ = c / (p - 1)`
    subst h₁
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    rw [positivePartnerExponents_self,
      (add_left_injective 1).hasSum_range_iff (f := fun e ↦ c / (p : ℝ) ^ e)]
    have hg := TauCeti.hasSum_mul_inv_pow_succ_of_one_lt_norm
      (d := (p : ℝ)) (by rw [Real.norm_natCast]; linarith) c
    convert hg using 1
    · ext k
      rw [Function.comp_apply, inv_pow, div_eq_mul_inv]
    · have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      rw [gammaPrime_self, piPrimeValuation_self]
      field_simp
  by_cases h₂ : legendreSym d p = -1
  · -- `p` inert: `∑_{e odd} c p⁻ᵉ = c p / (p² - 1)`
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast two_le_of_legendreSym_eq_neg_one h₂
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
      (add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)
    rw [positivePartnerExponents_of_legendreSym_eq_neg_one h₂,
      hinj.hasSum_range_iff (f := fun e ↦ c / (p : ℝ) ^ e)]
    have hg := TauCeti.hasSum_mul_inv_pow_succ_of_one_lt_norm
      (d := (p : ℝ) ^ 2) (by rw [norm_pow, Real.norm_natCast]; nlinarith) (c * p)
    convert hg using 1
    · ext k
      rw [Function.comp_apply, inv_pow, ← pow_mul]
      field_simp
      ring
    · have h2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [gammaPrime_of_legendreSym_eq_neg_one h₂, piPrimeValuation_of_ne h₁]
      field_simp
  · -- otherwise the sum is empty and `γ_p = 0`
    rw [gammaPrime_of_ne_of_legendreSym_ne_neg_one h₁ h₂, mul_zero, zero_div,
      positivePartnerExponents_of_ne_of_legendreSym_ne_neg_one h₁ h₂]
    exact hasSum_empty

/-- $`\gamma_p = v(\pi_p) \cdot \sum_{e \in I_p} p^{-e}`. -/
theorem hasSum_gammaPrime :
    HasSum (fun e : positivePartnerExponents d p ↦ piPrimeValuation d p / (p : ℝ) ^ (e : ℕ))
      (gammaPrime d p) := by
  convert hasSum_div_pow_positivePartnerExponents (d := d) (p := p) (piPrimeValuation d p) using 1
  rw [mul_div_cancel_left₀ _ piPrimeValuation_pos.ne']

/-! ### The decomposition of $`p` in $`\mathbb{Q}(\sqrt{-}d)` -/

section Splitting

variable {K : Type*} [Field K] [NumberField K] {x : K}

/-- For $`d \equiv 3 (\operatorname{mod}(4))` and $`K = \mathbb{Q}(\sqrt{-}d)`, generated by a
square root {lean}`x` of $`-d`, every prime of {lean}`K` above a prime {lean}`p` has absolute norm
$`q_p`. -/
theorem absNorm_eq_primeNorm (hd : d % 4 = 3) (hx : x ^ 2 = algebraMap ℤ K (-(d : ℤ)))
    (hgen : Algebra.adjoin ℚ {x} = ⊤) [Fact p.Prime] (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    [𝔭.LiesOver (Ideal.span {(p : ℤ)})] : Ideal.absNorm 𝔭 = primeNorm d p := by
  have hK := NumberField.finrank_rat_eq_two_of_sq_eq_neg_natCast hx
    (Fact.out : d.Prime).ne_zero hgen
  have hχ := Multiquadratic.fundamentalDiscriminantChar_discr_natCast_eq_legendreSym hd hx hgen p
  by_cases h : legendreSym d p = -1
  · rw [primeNorm_of_legendreSym_eq_neg_one h,
      Multiquadratic.absNorm_eq_sq_of_fundamentalDiscriminantChar_discr_eq_neg_one hK p 𝔭
        (hχ.trans h)]
  · rw [primeNorm_of_legendreSym_ne_neg_one h,
      Multiquadratic.absNorm_eq_of_fundamentalDiscriminantChar_discr_ne_neg_one hK p 𝔭
        (hχ ▸ h)]

end Splitting

end TauCeti.ComplexMultiplication
