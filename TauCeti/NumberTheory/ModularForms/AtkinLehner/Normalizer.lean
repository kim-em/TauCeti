/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atkin–Lehner normalizing constant

The raw weight-$`k` slash by an Atkin–Lehner matrix for a divisor $`Q` of the level is not an
involution: the matrix squares to $`Q` times an element of $`\Gamma_0(N)`, so the slash squares to
the scalar $`Q^{k - 2}`. The *arithmetic normalization* divides that away by multiplying the slash
by

{forward_lean (ns := TauCeti)}`atkinLehnerNormalizer Q k = (√Q) ^ (2 - k)`,

whose square is $`Q^{2 - k}` ({forward}`TauCeti.atkinLehnerNormalizer_sq`). The constant depends
only on the divisor and the weight, so it is isolated here, away from any modular form: the Fricke
operator — the member $`Q = N` of the Atkin–Lehner family — is normalized by it just as the general
$`\mathcal{W}_Q` is.

The square root is taken in $`\mathbb{R}` and cast to $`\mathbb{C}`, rather than as a complex power,
so that no branch of $`(\cdot)^{2 - k}` has to be chosen.

## Main definitions

* {forward}`TauCeti.atkinLehnerNormalizer`: the constant $`(\sqrt{Q})^{2 - k}`.

## Main results

* {forward}`TauCeti.natCast_eq_ofReal_sqrt_zpow_two`: $`Q` is the square of $`\sqrt{Q}` in
  $`\mathbb{C}`.
* {forward}`TauCeti.atkinLehnerNormalizer_sq`: it squares to $`Q^{2 - k}`.
* {forward}`TauCeti.atkinLehnerNormalizer_sq_mul`: consequently it cancels the scalar $`Q^{k - 2}`
  that the raw slash squares to.
* {forward}`TauCeti.atkinLehnerNormalizer_mul`: it is multiplicative in the divisor, which is what
  makes the normalized operators multiply the way the raw ones do.
* {forward}`TauCeti.atkinLehnerNormalizer_one`: at $`Q = 1` it is $`1`.
* {forward}`TauCeti.atkinLehnerNormalizer_weight_two`: in weight $`2` it is $`1`.
* {forward}`TauCeti.atkinLehnerNormalizer_two_mul`: in even weight $`2 m` it is $`Q^{1 - m}`.
* {forward}`TauCeti.atkinLehnerNormalizer_mul_zpow_sub_one`: in even weight $`k` it turns
  $`Q^{k - 1}` into $`Q^{k / 2}`.
* {forward}`TauCeti.conj_atkinLehnerNormalizer`: it is real, so complex conjugation fixes it; this
  is what lets the normalized operators be Petersson-unitary.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.
* A. O. L. Atkin and J. Lehner, _Hecke operators on $`\Gamma_0(m)`_, Math. Ann. 185 (1970), 134–160.
-/

public section

open scoped ComplexConjugate

namespace TauCeti

variable {Q : ℕ}

/-- The constant $`(\sqrt{Q})^{2 - k}` by which the raw Atkin–Lehner slash for the divisor {lean}`Q`
is multiplied, so that the normalized operator squares to $`1` rather than to $`Q^{k - 2}`. -/
noncomputable def atkinLehnerNormalizer (Q : ℕ) (k : ℤ) : ℂ :=
  ((Real.sqrt Q : ℝ) : ℂ) ^ (2 - k)

/-- Defining equation for {name}`atkinLehnerNormalizer`: it is $`(\sqrt{Q})^{2 - k}`. -/
theorem atkinLehnerNormalizer_def (Q : ℕ) (k : ℤ) :
    atkinLehnerNormalizer Q k = ((Real.sqrt Q : ℝ) : ℂ) ^ (2 - k) := (rfl)

/-- {lean}`atkinLehnerNormalizer Q k` is nonzero, which is what makes the normalized operator a
bijection and lets the normalization be undone. -/
theorem atkinLehnerNormalizer_ne_zero (hQ : Q ≠ 0) (k : ℤ) : atkinLehnerNormalizer Q k ≠ 0 :=
  zpow_ne_zero _ (by simpa using hQ)

/-- {lean}`Q` is the square of the real square root $`\sqrt{Q}`, cast to $`\mathbb{C}`. Rewriting
{lean}`Q` this way turns powers of {lean}`Q` into powers of $`\sqrt{Q}`, the base of
{name}`atkinLehnerNormalizer`. -/
theorem natCast_eq_ofReal_sqrt_zpow_two (Q : ℕ) :
    (Q : ℂ) = ((Real.sqrt Q : ℝ) : ℂ) ^ (2 : ℤ) := by
  norm_cast
  simp

/-- *The normalizer squares to $`Q^{2 - k}`.* -/
theorem atkinLehnerNormalizer_sq (Q : ℕ) (k : ℤ) :
    atkinLehnerNormalizer Q k ^ 2 = (Q : ℂ) ^ (2 - k) := by
  rw [atkinLehnerNormalizer_def, natCast_eq_ofReal_sqrt_zpow_two Q, ← zpow_mul', zpow_mul,
    zpow_ofNat]

/-- *The normalization cancels the scalar the raw slash squares to.* Multiplying
$`Q^{k - 2}` by the square of the normalizer leaves $`1`; this single identity is the whole
arithmetic content of the normalization. -/
theorem atkinLehnerNormalizer_sq_mul (hQ : Q ≠ 0) (k : ℤ) :
    atkinLehnerNormalizer Q k ^ 2 * (Q : ℂ) ^ (k - 2) = 1 := by
  rw [atkinLehnerNormalizer_sq, ← zpow_add₀ (Nat.cast_ne_zero.mpr hQ)]
  simp

/-- *The normalizer is multiplicative in the divisor*, because the square root is: $`\sqrt{Q R}` is
$`\sqrt{Q} \cdot \sqrt{R}`. This is what lets the composition law of the Atkin–Lehner operators be
read off from the composition law of the raw slashes. -/
@[simp]
theorem atkinLehnerNormalizer_mul (Q R : ℕ) (k : ℤ) :
    atkinLehnerNormalizer (Q * R) k = atkinLehnerNormalizer Q k * atkinLehnerNormalizer R k := by
  simp [atkinLehnerNormalizer_def, Real.sqrt_mul, mul_zpow]

/-- *At $`Q = 1` the normalizer is $`1`*, matching the raw slash by an element of $`\Gamma_0(N)`
being the identity. -/
@[simp]
theorem atkinLehnerNormalizer_one (k : ℤ) : atkinLehnerNormalizer 1 k = 1 := by
  simp [atkinLehnerNormalizer_def]

/-- *In weight $`2` the normalizer is $`1`*, matching the raw slash squaring to $`Q^{k - 2} = 1`
there: in weight $`2` the raw Atkin–Lehner operator is already an involution. -/
@[simp]
theorem atkinLehnerNormalizer_weight_two (Q : ℕ) : atkinLehnerNormalizer Q 2 = 1 := by
  simp [atkinLehnerNormalizer_def]

/-- *In even weight $`2 m` the normalizer is $`Q^{1 - m}`*: the square root disappears, since
$`(\sqrt{Q})^{2 - 2 m} = ((\sqrt{Q})^2)^{1 - m}`. -/
theorem atkinLehnerNormalizer_two_mul (Q : ℕ) (m : ℤ) :
    atkinLehnerNormalizer Q (2 * m) = (Q : ℂ) ^ (1 - m) := by
  rw [atkinLehnerNormalizer_def, natCast_eq_ofReal_sqrt_zpow_two Q, ← zpow_mul]
  congr 1
  ring

/-- *In even weight {lean}`k` the normalizer turns $`Q^{k - 1}` into $`Q^{k / 2}`*:
$`Q^{1 - k / 2} \cdot Q^{k - 1} = Q^{k / 2}`, as in {name}`atkinLehnerNormalizer_two_mul`. A raw
Fricke image carrying the factor $`Q^{k - 1}` thus carries $`Q^{k / 2}` once normalized. -/
theorem atkinLehnerNormalizer_mul_zpow_sub_one (hQ : Q ≠ 0) {k : ℤ} (hk : Even k) :
    atkinLehnerNormalizer Q k * (Q : ℂ) ^ (k - 1) = (Q : ℂ) ^ (k / 2) := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, atkinLehnerNormalizer_two_mul, ← zpow_add₀ (Nat.cast_ne_zero.mpr hQ)]
  congr 1
  omega

/-- *The normalizer is real*: it is a power of the real number $`\sqrt{Q}`, so complex conjugation
fixes it. The Petersson product is conjugate-linear in one argument, so this is what makes the
scalar a normalized operator contributes to $`\langle \mathcal{W} f, \mathcal{W} g \rangle` the
_square_ of the normalizer. -/
@[simp]
theorem conj_atkinLehnerNormalizer (Q : ℕ) (k : ℤ) :
    conj (atkinLehnerNormalizer Q k) = atkinLehnerNormalizer Q k := by
  rw [atkinLehnerNormalizer_def, map_zpow₀, Complex.conj_ofReal]

end TauCeti
