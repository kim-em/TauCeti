/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.Mirabolic
import scripts.DocRoles

set_option doc.verso true

/-!
# Translating measures on $`\mathbb{Z}_p`

Translation by $`b \in \mathbb{Z}_p` pushes a measure $`\mu` on $`\mathbb{Z}_p` forward along
$`x \mapsto x + b`. On Amice transforms it is multiplication by the binomial series $`(1 + T)^b`:
this is the coefficientwise form of $`(1 + T)^{x + b} = (1 + T)^b (1 + T)^x`, that is, of the
Chu–Vandermonde identity $`\binom{x + b}{n} = \sum_{i + j = n} \binom{b}{i} \binom{x}{j}` for the
Mahler basis.

The operator $`\psi` intertwines translation by $`p b` with translation by $`b` (the case $`a = 1`
of {name}`AbstractMeasure.psiMeasure_comp_affineRep`). On Amice transforms this is the semilinearity
of $`\psi` with respect to the binomial series:

$`\psi ((1 + T)^{p b} F) = (1 + T)^b \psi F`.

## Main results

* {forward}`AbstractMeasure.amiceTransform_map_addRight`: $`A_{\tau_b \mu} = (1 + T)^b A_{\mu}`.
* {forward}`TauCeti.psiSeries_binomialSeries_mul_mul`: $`\psi ((1 + T)^{p b} F) = (1 + T)^b \psi F`.
* {forward}`TauCeti.psiSeries_one_add_X_pow_mul_mul`: the same for natural exponents.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.2.
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3.5.
-/

public noncomputable section

open ContinuousMap PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

/-- *Translation on Amice transforms*: pushing a measure forward along $`x \mapsto x + b` multiplies
its Amice transform by the binomial series $`(1 + T)^b`. -/
theorem amiceTransform_map_addRight {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]
    (b : ℤ_[p]) (μ : D(ℤ_[p], R)) :
    (map (ContinuousMap.addRight b) μ).amiceTransform =
      binomialSeries R b * μ.amiceTransform := by
  ext n
  -- the Chu–Vandermonde identity for the Mahler basis, pushed into `R`
  have htest : ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))).comp
      (ContinuousMap.addRight b) = ∑ ij ∈ Finset.antidiagonal n,
        algebraMap ℤ_[p] R (Ring.choose b ij.1) • ((mahler ij.2 : C(ℤ_[p], ℤ_[p])) • 1) := by
    ext x
    simp only [comp_apply, coe_addRight, smul_apply', mahler_apply, FunLike.coe_sum,
      Finset.sum_apply]
    rw [add_comm, Ring.add_choose_eq n (Commute.all b x), Finset.sum_smul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [Algebra.smul_def, mahler_apply]
  rw [coeff_amiceTransform, map_apply, htest, map_sum, coeff_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [map_smul, coeff_amiceTransform, binomialSeries_coeff, smul_eq_mul,
    Algebra.smul_def (Ring.choose b ij.1) (1 : R), mul_one]

end AbstractMeasure

namespace TauCeti

open AbstractMeasure

/-- *Semilinearity of $`\psi`* on integral Amice transforms:
$`\psi ((1 + T)^{p b} F) = (1 + T)^b \psi F`. -/
theorem psiSeries_binomialSeries_mul_mul (b : ℤ_[p]) (F : ℤ_[p]⟦X⟧) :
    psiSeries p (binomialSeries ℤ_[p] ((p : ℤ_[p]) * b) * F) =
      binomialSeries ℤ_[p] b * psiSeries p F := by
  obtain ⟨μ, rfl⟩ := amiceTransformEquiv.surjective F
  -- translation by `c` is the action of `(c, 1) ∈ P(ℤ_p)`
  have htrans (c : ℤ_[p]) (ν : D(ℤ_[p], ℤ_[p])) :
      map (ContinuousMap.addRight c) ν = affineRep p ℤ_[p] ⟨.ofAdd c, 1⟩ ν := by
    rw [affineRep_apply]
    congr 2
    ext x
    simp [AffineGroup.smul_def, add_comm]
  -- `ψ ∘ (p b, 1) = (b, 1) ∘ ψ`
  have hψ := LinearMap.congr_fun (psiMeasure_comp_affineRep (R := ℤ_[p]) b 1) μ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← htrans, ← htrans] at hψ
  rw [amiceTransformEquiv_apply, ← amiceTransform_map_addRight, psiSeries_amiceTransform, hψ,
    amiceTransform_map_addRight, psiSeries_amiceTransform]

/-- *Semilinearity of $`\psi`* for natural exponents: $`\psi ((1 + T)^{p n} F) = (1 + T)^n \psi F`.
-/
theorem psiSeries_one_add_X_pow_mul_mul (n : ℕ) (F : ℤ_[p]⟦X⟧) :
    psiSeries p ((1 + X) ^ (p * n) * F) = (1 + X) ^ n * psiSeries p F := by
  simpa only [← Nat.cast_mul, binomialSeries_nat] using
    psiSeries_binomialSeries_mul_mul (p := p) (n : ℤ_[p]) F

-- At `p = 3`, `ψ ((1 + T) ^ 3 (1 + T)) = (1 + T) ψ (1 + T) = 0`: the factor `(1 + T) ^ 3` passes
-- through `ψ` as `1 + T`, while the remaining atom at the unit `1` is killed.
example : psiSeries 3 ((1 + X) ^ (3 * 1) * (1 + X)) = 0 := by
  rw [psiSeries_one_add_X_pow_mul_mul, psiSeries_one_add_X, mul_zero]

end TauCeti
