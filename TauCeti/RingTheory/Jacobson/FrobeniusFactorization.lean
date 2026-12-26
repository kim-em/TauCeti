/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Algebra.Ring.Frobenius.Factorization
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.RingTheory.Jacobson.LiftingTheExponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobson-radical Frobenius factorizations of $`x^n - 1`

Jacobson-radical specializations of the iterated Frobenius factorizations in
{module}`TauCeti.Algebra.Ring.Frobenius.Factorization` and the congruence divisibility lemmas in
{module}`TauCeti.LinearAlgebra.SModEq.Basic`. In the Kisin-module period-matrix basis construction,
these results relate cyclotomic periods $`[\varepsilon]^n - 1` to Frobenius iterates of the chart
Eisenstein element $`E` and yield divisibility from congruences among those factors:

* {forward}`RingHom.associated_pow_sub_one_mul_prod_of_mem_jacobson`: specializes
  {name}`RingHom.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum` by deriving the geometric-sum
  unit hypothesis from
  $`x^{p^{\operatorname{padicValNat}(p, n)}} - 1 \in \operatorname{jacobson}(R)` and that
  $`\operatorname{divMaxPow}(n, p)` is a unit in $`R`.
* {forward}`RingHom.exists_mul_pow_add_mul_eq_mul_pow_sub_one`: combines
  {forward}`RingHom.associated_pow_sub_one_mul_prod_of_mem_jacobson` with
  {name}`TauCeti.exists_mul_pow_add_mul_eq_mul` to obtain
  {forward_lean}`τ * e * (c ^ padicValNat p n + β * z) = α * (x ^ n - 1)` from congruences
  $`z \mid \varphi^{b+1}(e) - c` for {forward_lean}`b < padicValNat p n`.

## References

* Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean][PeriodMatrixBasis]
  (the source's Teichmüller power associatedness lemma,
  the source's lemma factoring the Teichmüller power minus one through the tilted epsilon).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixBasis]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean
-/

public section

namespace RingHom

variable {R : Type*} [CommRing R]

/-- Jacobson-radical form of {name}`RingHom.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum`:
under the same endomorphism and initial association hypotheses ({lean}`φ x = x ^ p`,
{lean}`φ τ = x - 1`, {lean}`Associated (x - 1) (τ * e)`), the conditions
{lean}`x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R` and {lean}`IsUnit ((n.divMaxPow p : ℕ) : R)`
replace the geometric-sum unit hypothesis. -/
theorem associated_pow_sub_one_mul_prod_of_mem_jacobson (φ : R →+* R) {p n : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e) :=
  φ.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum hφx hφτ hassoc
    (TauCeti.isUnit_geom_sum_of_sub_one_mem_jacobson hx hm)

/-- Combined Jacobson factorization and principal-divisor congruence: under {lean}`φ x = x ^ p`,
{lean}`φ τ = x - 1`, {lean}`Associated (x - 1) (τ * e)`,
$`x^{p^v} - 1 \in \operatorname{jacobson}(R)`, {lean}`IsUnit (n.divMaxPow p : R)`, and
$`z \mid \varphi^{b+1}(e) - c` for $`b < v` ({forward_lean}`v = padicValNat p n`), there exist
$`\alpha \beta : R` with $`\tau \cdot e \cdot (c^v + \beta \cdot z) = \alpha \cdot (x^n - 1)`. -/
theorem exists_mul_pow_add_mul_eq_mul_pow_sub_one (φ : R →+* R) {p n : ℕ} {x τ e c z : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R) (hm : IsUnit ((n.divMaxPow p : ℕ) : R))
    (hcong : ∀ b < padicValNat p n, z ∣ φ^[b + 1] e - c) :
    ∃ α β : R, τ * e * (c ^ padicValNat p n + β * z) = α * (x ^ n - 1) :=
  TauCeti.exists_mul_pow_add_mul_eq_mul (f := fun b ↦ φ^[b] e)
    (φ.associated_pow_sub_one_mul_prod_of_mem_jacobson hφx hφτ hassoc hx hm).dvd hcong

end RingHom
