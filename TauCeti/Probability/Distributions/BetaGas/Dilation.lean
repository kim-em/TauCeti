/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Dilation of the beta gas

Dilating a configuration of $`n` particles by $`a` multiplies each of the $`n(n - 1) / 2` pairwise
interactions $`|x_i - x_j|^{\beta}` by $`|a|^{\beta}` and turns the potential $`V` into
$`s \mapsto V(a s)`. The change of variables $`x = a u`, with Jacobian $`|a|^n`, therefore relates
the gas with potential $`V` to the gas with the dilated potential: for $`a \ne 0` the partition
function of the dilated potential is $`(|a|^n |a|^{\beta n (n - 1) / 2})^{-1}` times that of $`V`,
and the image of the dilated gas under $`u \mapsto a u` is the gas with potential $`V`.

## Main results

* {forward (full := TauCeti.Probability.betaGasWeight_smul)}`betaGasWeight_smul`: the weight at a
  dilated configuration.
* {forward (full := TauCeti.Probability.betaGasPartitionFunction_comp_mul)}`betaGasPartitionFunction_comp_mul`:
  the partition function of the dilated potential.
* {forward (full := TauCeti.Probability.map_smul_betaGasMeasure_comp_mul)}`map_smul_betaGasMeasure_comp_mul`:
  dilating the gas with potential $`s \mapsto V(a s)` by $`a` gives the gas with potential $`V`.
* {forward (full := TauCeti.Probability.map_neg_betaGasMeasure)}`map_neg_betaGasMeasure`: for an
  even potential, the reflection $`x \mapsto -x` preserves the gas.
* {forward (full := TauCeti.Probability.betaGasMeasure_setOf_exists_lt_neg)}`betaGasMeasure_setOf_exists_lt_neg`:
  for an even potential, some particle lies below $`-M` exactly as likely as some particle lies
  above $`M`.
-/

public section
noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Probability

/-- *The beta-gas weight at a dilated configuration.* Dilating the particles by {lean}`a` multiplies
each of the $`n(n - 1) / 2` pairwise interactions by $`|a|^{\beta}` and turns the potential
{lean}`V` into $`s \mapsto V(a s)`. -/
theorem betaGasWeight_smul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (a : ℝ) (u : Fin n → ℝ) :
    betaGasWeight n β V (a • u) =
      |a| ^ (β * n.choose 2) * betaGasWeight n β (fun s ↦ V (a * s)) u := by
  have hpairs : ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
    simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ n - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]
  simp only [betaGasWeight_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, hpairs]
  rw [rpow_mul (abs_nonneg _), rpow_natCast]
  ring

/-- *The partition function of a dilated potential.* For $`a \ne 0`, the change of variables
$`x = a u` shows that the partition function of $`s \mapsto V(a s)` is that of {lean}`V` divided by
the Jacobian $`|a|^n` and by the factor $`|a|^{\beta n (n - 1) / 2}` of the pairwise interactions.
-/
theorem betaGasPartitionFunction_comp_mul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    betaGasPartitionFunction n β (fun s ↦ V (a * s)) =
      (|a| ^ n * |a| ^ (β * n.choose 2))⁻¹ * betaGasPartitionFunction n β V := by
  have h := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ)) (betaGasWeight n β V) a
  simp only [betaGasWeight_smul, integral_const_mul, Module.finrank_fin_fun, smul_eq_mul,
    abs_inv, abs_pow] at h
  have hβ : |a| ^ (β * n.choose 2) ≠ 0 := (rpow_pos_of_pos (abs_pos.2 ha) _).ne'
  rw [betaGasPartitionFunction_def, betaGasPartitionFunction_def, mul_inv, mul_comm (_ ^ n)⁻¹,
    mul_assoc, ← h, inv_mul_cancel_left₀ hβ]

/-- The beta-gas density of the dilated potential $`s \mapsto V(a s)` is the density of the gas with
potential {lean}`V`, evaluated at the dilated configuration, times the Jacobian $`|a|^n`. -/
private theorem betaGasPDFReal_comp_mul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0)
    (u : Fin n → ℝ) :
    betaGasPDFReal n β (fun s ↦ V (a * s)) u = |a| ^ n * betaGasPDFReal n β V (a • u) := by
  have hn : |a| ^ n ≠ 0 := pow_ne_zero n (abs_ne_zero.2 ha)
  have hβ : |a| ^ (β * n.choose 2) ≠ 0 := (rpow_pos_of_pos (abs_pos.2 ha) _).ne'
  rw [betaGasPDFReal_def, betaGasPDFReal_def, betaGasPartitionFunction_comp_mul n β V ha,
    betaGasWeight_smul]
  field_simp

/-- *Dilation of the beta gas.* If $`y` is distributed as the beta gas with potential
$`s \mapsto V(a s)` for $`a \ne 0`, then $`a y` is distributed as the beta gas with potential
{lean}`V`. For the quadratic potential this identifies gases whose confinement differs by a constant
factor. -/
theorem map_smul_betaGasMeasure_comp_mul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    (betaGasMeasure n β (fun s ↦ V (a * s))).map (a • ·) = betaGasMeasure n β V := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.smul₀ a ha
  have he : ⇑e = (a • ·) := MeasurableEquiv.coe_smul₀ ha
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (betaGasPDFReal n β V x)
  -- The density of the dilated gas is the Jacobian times the density of `V` along `e`.
  have hpdf : (fun u ↦ ENNReal.ofReal (betaGasPDFReal n β (fun s ↦ V (a * s)) u)) =
      ENNReal.ofReal (|a| ^ n) • f ∘ e := by
    funext u
    rw [betaGasPDFReal_comp_mul n β V ha, ENNReal.ofReal_mul (by positivity)]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, he, f]
  -- Pushing forward along `e` moves the density `f ∘ e` to `f` and dilates Lebesgue measure.
  have hmap : (volume.withDensity (f ∘ e)).map e = (volume.map e).withDensity f :=
    e.measurableEmbedding.map_withDensity_comp f
  have hvol : (volume : Measure (Fin n → ℝ)).map e = ENNReal.ofReal (|a| ^ n)⁻¹ • volume := by
    rw [he, Measure.map_addHaar_smul _ ha, Module.finrank_fin_fun, abs_inv, abs_pow]
  -- The Jacobian of the density cancels the dilation of Lebesgue measure.
  have hc : ENNReal.ofReal (|a| ^ n) * ENNReal.ofReal (|a| ^ n)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (pow_ne_zero n (abs_ne_zero.2 ha)), ENNReal.ofReal_one]
  rw [← he, betaGasMeasure_def, hpdf, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    Measure.map_smul _ e.measurable.aemeasurable, hmap, hvol, withDensity_smul_measure, smul_smul,
    hc, one_smul, betaGasMeasure_def]

/-- *Reflection of the beta gas.* For an even potential {lean}`V`, the reflection $`x \mapsto -x` of
all particles preserves the beta gas: this is the dilation by $`-1`. -/
@[simp]
theorem map_neg_betaGasMeasure (n : ℕ) (β : ℝ) {V : ℝ → ℝ} (hV : ∀ s, V (-s) = V s) :
    (betaGasMeasure n β V).map Neg.neg = betaGasMeasure n β V := by
  have h := map_smul_betaGasMeasure_comp_mul n β V (a := -1) (by norm_num)
  simp only [neg_one_mul, hV, neg_one_smul] at h
  exact h

/-- *Reflection of the extreme particles.* For an even potential {lean}`V`, some particle of the
beta gas lies below $`-M` exactly as likely as some particle lies above {lean}`M`. -/
theorem betaGasMeasure_setOf_exists_lt_neg (n : ℕ) (β : ℝ) {V : ℝ → ℝ} (hV : ∀ s, V (-s) = V s)
    (M : ℝ) :
    betaGasMeasure n β V {y | ∃ j, y j < -M} = betaGasMeasure n β V {y | ∃ j, M < y j} := by
  have hm : MeasurableSet {y : Fin n → ℝ | ∃ j, M < y j} := by measurability
  conv_rhs => rw [← map_neg_betaGasMeasure n β hV]
  rw [Measure.map_apply measurable_neg hm]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Pi.neg_apply, lt_neg]

end TauCeti.Probability
