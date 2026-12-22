/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated Frobenius factorizations of $`x^n - 1`

Ring-level multiplicative telescoping for $`x^{p^a} - 1` and general-exponent factorizations of
$`x^n - 1` in a commutative ring $`R` equipped with a ring endomorphism $`\varphi \colon R \to R`
satisfying $`\varphi x = x^p`, $`\varphi \tau = x - 1`, and
{forward_lean}`Associated (x - 1) (τ * e)`.

In the Kisin-module period-matrix basis construction, this factorization relates cyclotomic periods
$`[\varepsilon]^n - 1` to Frobenius iterates of the chart Eisenstein element $`E`:

* {forward}`RingHom.associated_pow_pow_sub_one_mul_prod`: for $`\varphi x = x^p`,
  $`\varphi \tau = x - 1`, and {forward_lean}`Associated (x - 1) (τ * e)`, $`x^{p^a} - 1` is
  associated to $`\tau \cdot \prod_{b \in \operatorname{range}(a + 1)} \varphi^{[b]}(e)`.
* {forward}`RingHom.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum`: factoring out the geometric
  sum for {name}`Nat.divMaxPow` of $`n` and $`p` at $`x^{p^{\operatorname{padicValNat}(p, n)}}`
  extends the factorization to arbitrary $`n` whenever that geometric sum is a unit.

For the Jacobson-radical specialization replacing the geometric-sum unit hypothesis by
$`x^{p^{\operatorname{padicValNat}(p, n)}} - 1 \in \operatorname{jacobson}(R)` and the image of
$`\operatorname{divMaxPow}(n, p)` in $`R` being a unit ({name}`IsUnit`), see
{module -checked}`TauCeti.RingTheory.Jacobson.FrobeniusFactorization`.

## References

* Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean][PeriodMatrixBasis]
  (the source's lemma on associated Teichmüller $`p`-power-power differences,
  the source's lemma on associated Teichmüller power differences).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixBasis]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean
-/

public section

namespace RingHom

variable {R : Type*} [CommRing R]

/-- If {lean}`φ` is a ring endomorphism of a commutative ring {lean}`R` with {lean}`φ x = x ^ p`,
{lean}`φ τ = x - 1`, and {lean}`Associated (x - 1) (τ * e)`, then $`x^{p^a} - 1` is associated to
{lean}`τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e` for every $`a : \mathbb{N}`. -/
theorem associated_pow_pow_sub_one_mul_prod (φ : R →+* R) {p : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e)) (a : ℕ) :
    Associated (x ^ p ^ a - 1) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e) := by
  have hsc : Function.Semiconj (fun m : ℕ ↦ x ^ m - 1) (p * ·) φ := fun m ↦ by
    rw [map_sub, map_pow, map_one, hφx, ← pow_mul]
  have hiter : φ^[a] (x - 1) = x ^ p ^ a - 1 := by
    simpa [mul_left_iterate_apply_one] using (hsc.iterate_right a 1).symm
  rw [← hiter]
  exact φ.toMonoidHom.associated_iterate_mul_prod hφτ hassoc a

/-- General-exponent factorization: under {lean}`φ x = x ^ p`, {lean}`φ τ = x - 1`, and
{lean}`Associated (x - 1) (τ * e)`, if the geometric sum for {lean}`n.divMaxPow p` at
{lean}`x ^ p ^ padicValNat p n` is a unit, then $`x^n - 1` is associated to
{lean}`τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e`. -/
theorem associated_pow_sub_one_mul_prod_of_isUnit_geom_sum (φ : R →+* R) {p n : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hunit : IsUnit (∑ i ∈ Finset.range (n.divMaxPow p), (x ^ p ^ padicValNat p n) ^ i)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e) := by
  refine Associated.trans ?_
    (φ.associated_pow_pow_sub_one_mul_prod hφx hφτ hassoc (padicValNat p n))
  have hpow : x ^ n = (x ^ p ^ padicValNat p n) ^ n.divMaxPow p := by
    rw [← pow_mul, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  rw [hpow, ← mul_geom_sum]
  exact associated_mul_unit_left _ _ hunit

end RingHom
