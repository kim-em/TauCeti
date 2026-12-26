/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# The law of a sample mean under an exponential tilt

Let $`P` be a measure on $`\mathbb{R}` and $`s` a real number with $`\exp (s \cdot x)` integrable
for $`P`. The exponentially tilted measure {name}`MeasureTheory.Measure.tilted` of $`P` by
$`x \mapsto s \cdot x` has density $`\exp(s \cdot x - K(s))` with respect to $`P`, where
{forward_lean (ns := ProbabilityTheory)}`K = cgf id P` is the cumulant generating function. For a
sample $`x : \iota \to \mathbb{R}` indexed by a finite type $`\iota` with $`n` elements and with
mean {name}`TauCeti.finiteMean` over ℝ of $`x`, the product of these densities is
$`\exp(n \cdot (s \cdot m - K(s)))`, a function of the sample mean $`m` alone. So the law of the
sample mean under the product of $`n` copies of $`P` and its law under the product of $`n` copies of
the tilted measure differ by the factor $`\exp(n \cdot (K(s) - s \cdot y))`.

This identity is the first step of the saddlepoint approximation to the density of a sample
mean. In saddlepoint applications one chooses $`s` so that the tilted mean equals the point $`y`
of interest, typically by solving $`K'(s) = y`. Applying a local central limit theorem to the
tilted law requires additional hypotheses beyond the integrability assumed here.

## Main results

* {forward}`MeasureTheory.Measure.map_sampleMean_eq_tilted`: the tilting identity for the laws.
* {forward}`MeasureTheory.Measure.ae_eq_mul_of_map_sampleMean_eq_withDensity`: the tilting identity
  for densities of the two laws with respect to any reference measure, almost everywhere.

## References

* T. A. Severini, _Elements of Distribution Theory_, Cambridge University Press, 2005, proof of
  Theorem 14.4, p. 449 (for the density of the sum).
-/

public section

open ProbabilityTheory Real TauCeti

open scoped ENNReal

namespace MeasureTheory.Measure

/-- *The tilting identity for a sample mean.* Let $`\exp (s \cdot x)` be integrable for the measure
{lean}`P` on $`\mathbb{R}`, and let {lean}`ι` be a finite index type. The law of the mean of a
sample $`x : \iota \to \mathbb{R}` under the product of copies of {lean}`P` is the function
$`y \mapsto \exp(\operatorname{card}(\iota) \cdot (K(s) - s \cdot y))`,
{forward_lean}`K = cgf id P`, times its law under the product of copies of the tilted measure
{lean}`P.tilted (s * ·)`. -/
theorem map_sampleMean_eq_tilted (P : Measure ℝ) {s : ℝ}
    (hs : Integrable (fun x ↦ exp (s * x)) P) (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι ↦ P).map (finiteMean ℝ) =
      ((Measure.pi fun _ : ι ↦ P.tilted fun x ↦ s * x).map (finiteMean ℝ)).withDensity
        fun y ↦ ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y))) := by
  have hσ : SigmaFinite P := sigmaFinite_of_integrable_exp hs
  have hm : Measurable (finiteMean ℝ : (ι → ℝ) → ℝ) := continuous_finiteMean.measurable
  rcases eq_zero_or_neZero P with rfl | hP
  · -- For `P = 0` both products vanish, unless `ι` is empty, where the density is `1`.
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · have h0 : Measure.pi (fun _ : ι ↦ (0 : Measure ℝ)) = 0 :=
        measure_univ_eq_zero.1 (by simp [Measure.pi_univ])
      simp [h0]
  have hM : 0 < ∫ x, exp (s * x) ∂P := integral_exp_pos hs
  have hK : cgf id P s = log (∫ x, exp (s * x) ∂P) := by simp [cgf, mgf]
  -- The product of the densities of the tilted measure is a function `D` of the sample mean.
  let D : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (exp (Fintype.card ι * (s * y)) / (∫ x, exp (s * x) ∂P) ^ Fintype.card ι)
  have hD : Measurable D := by fun_prop
  have hprod (x : ι → ℝ) :
      ∏ i, exp (s * x i) = exp (Fintype.card ι * (s * finiteMean ℝ x)) := by
    rw [← exp_sum, ← Finset.mul_sum, sum_eq_card_smul_finiteMean (R := ℝ)]
    simp [mul_left_comm]
  have hpi : (Measure.pi fun _ : ι ↦ P.tilted fun x ↦ s * x) =
      (Measure.pi fun _ : ι ↦ P).withDensity (D ∘ finiteMean ℝ) := by
    rw [pi_tilted_eq_withDensity]
    congr 1
    funext x
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
    simp [D, Finset.prod_div_distrib, hprod]
  -- The tilting factor is the reciprocal of the product density.
  have hinv : (fun y ↦ ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y)))) =
      fun y ↦ (D y)⁻¹ := by
    funext y
    dsimp only [D]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), hK]
    simp [mul_sub, exp_sub, exp_natCast_mul, exp_log hM]
  rw [hpi, map_withDensity_comp hm.aemeasurable hD.aemeasurable, hinv,
    withDensity_inv_same hD (by filter_upwards with y using by dsimp [D]; positivity)
      (by filter_upwards with y using ENNReal.ofReal_ne_top)]

/-- *The tilting identity for the density of a sample mean.* Let $`\exp (s \cdot x)` be integrable
for the measure {lean}`P` on $`\mathbb{R}`. If the law of the sample mean under the product of
copies of {lean}`P` has density {lean}`f` with respect to a measure {lean}`ν`, and its law under the
product of copies of the tilted measure {lean}`P.tilted (s * ·)` has density {lean}`fs`, then
$`f(y) = \exp(\operatorname{card} \iota \cdot (K(s) - s \cdot y)) \cdot fs(y)` for {lean}`ν`-almost
every $`y`, with {forward_lean}`K = cgf id P`. The reference measure {lean}`ν` need not be σ-finite,
because the law under the tilted measure is finite. -/
theorem ae_eq_mul_of_map_sampleMean_eq_withDensity (P : Measure ℝ) {s : ℝ}
    (hs : Integrable (fun x ↦ exp (s * x)) P) (ι : Type*) [Fintype ι] {ν : Measure ℝ}
    {f fs : ℝ → ℝ≥0∞} (hf : AEMeasurable f ν) (hfs : AEMeasurable fs ν)
    (h : (Measure.pi fun _ : ι ↦ P).map (finiteMean ℝ) = ν.withDensity f)
    (h' : (Measure.pi fun _ : ι ↦ P.tilted fun x ↦ s * x).map (finiteMean ℝ) =
      ν.withDensity fs) :
    f =ᵐ[ν] fun y ↦ ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y))) * fs y := by
  let w : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (exp (Fintype.card ι * (cgf id P s - s * y)))
  have hw : Measurable w := by fun_prop
  have hw0 (y : ℝ) : w y ≠ 0 := by dsimp [w]; positivity
  have hwtop (y : ℝ) : w y ≠ ∞ := ENNReal.ofReal_ne_top
  have hfin : ∫⁻ y, fs y ∂ν ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h']
    exact measure_ne_top _ _
  -- Divide the identity of the laws by the tilting factor; the right side becomes `fs`.
  have key := congrArg (fun μ : Measure ℝ ↦ μ.withDensity fun y ↦ (w y)⁻¹)
    (map_sampleMean_eq_tilted P hs ι)
  simp only [h, h'] at key
  rw [withDensity_inv_same hw (Filter.Eventually.of_forall hw0)
    (Filter.Eventually.of_forall hwtop), ← withDensity_mul₀ hf hw.aemeasurable.fun_inv] at key
  filter_upwards [(withDensity_eq_iff hfs (hf.mul hw.aemeasurable.fun_inv) hfin).1 key.symm]
    with y hy
  simpa only [Pi.mul_apply, mul_comm (f y), ← mul_assoc,
    ENNReal.mul_inv_cancel (hw0 y) (hwtop y), one_mul] using congrArg (w y * ·) hy.symm

end MeasureTheory.Measure
