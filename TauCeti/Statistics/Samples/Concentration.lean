/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Statistics.Samples.EmpiricalMean
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Statistics.PACBayes.Hoeffding
import scripts.DocRoles

set_option doc.verso true

/-!
# Hoeffding's inequality for empirical means

For a function $`g : Z \to \mathbb{R}` with values in $`[0, 1]` and an i.i.d. sample of size $`n`
from a probability law $`P`, the empirical mean of $`g` deviates from its mean by at least
$`\varepsilon \ge 0` with probability at most $`2 \exp (-2 n \varepsilon^2)`. A union bound extends
this to finitely many such functions at once, with the bound multiplied by their number.

## Main results

* {forward}`TauCeti.hasSubgaussianMGF_empiricalMean_sub_integral`: the deviation of an empirical
  mean of a function with values in $`[0, 1]` is sub-Gaussian with variance proxy $`1 / (4n)`.
* {forward}`TauCeti.measureReal_abs_empiricalMean_sub_integral_ge_le`: Hoeffding's inequality for
  the empirical mean of a function with values in $`[0, 1]`.
* {forward}`TauCeti.measureReal_exists_abs_empiricalMean_sub_integral_ge_le`: its uniform version
  over a finite family of such functions.
* {forward}`TauCeti.measureReal_exists_sqrt_lt_abs_empiricalMean_sub_integral_le`: the uniform bound
  at confidence level $`\delta`.

## References

* W. Hoeffding, _Probability inequalities for sums of bounded random variables_, J. Amer.
  Statist. Assoc. 58 (1963).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

variable {Z ι : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {n : ℕ}

/-- *The empirical mean is sub-Gaussian.* For a function {lean}`g` with values in $`[0, 1]` and an
i.i.d. sample of size $`n \ne 0` from a probability law {lean}`P`, the deviation of the empirical
mean of {lean}`g` from its mean has a sub-Gaussian moment generating function with variance proxy
$`1 / (4n)`. -/
theorem hasSubgaussianMGF_empiricalMean_sub_integral (hn : n ≠ 0) {g : Z → ℝ}
    (hgm : AEMeasurable g P) (hg : ∀ᵐ w ∂P, g w ∈ Icc 0 1) :
    HasSubgaussianMGF (fun z ↦ empiricalMean g z - ∫ w, g w ∂P) (4 * n : ℝ≥0)⁻¹
      (Measure.pi fun _ : Fin n ↦ P) :=
  (PACBayes.hasSubgaussianMGF_empiricalRisk_sub_risk (ℓ := fun (_ : Unit) ↦ g) (θ := ()) hn hgm
    hg).congr (ae_of_all _ fun z ↦ by
      simp [PACBayes.empiricalRisk_def, PACBayes.risk_def, empiricalMean_def])

/-- *Hoeffding's inequality for an empirical mean.* For a function {lean}`g` with values in
$`[0, 1]` and an i.i.d. sample of size {lean}`n` from a probability law {lean}`P`, the empirical
mean of {lean}`g` deviates from its mean by at least $`\varepsilon \ge 0` with probability at most
$`2 \exp (-2 n \varepsilon^2)`. -/
theorem measureReal_abs_empiricalMean_sub_integral_ge_le {g : Z → ℝ} (hgm : AEMeasurable g P)
    (hg : ∀ᵐ w ∂P, g w ∈ Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ε ≤ |empiricalMean g z - ∫ w, g w ∂P|} ≤
      2 * Real.exp (-(2 * n * ε ^ 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using measureReal_le_one.trans one_le_two
  refine ((hasSubgaussianMGF_empiricalMean_sub_integral hn hgm hg).measureReal_abs_ge_le
    hε).trans_eq ?_
  congr 2
  push_cast
  field_simp
  ring

/-- *Hoeffding's inequality for a finite family.* For finitely many functions $`g_j` with values in
$`[0, 1]` and an i.i.d. sample of size {lean}`n` from a probability law {lean}`P`, the probability
that some empirical mean deviates from its mean by at least $`\varepsilon \ge 0` is at most
$`2 N \exp (-2 n \varepsilon^2)`, where $`N` is the number of functions. -/
theorem measureReal_exists_abs_empiricalMean_sub_integral_ge_le [Fintype ι] {g : ι → Z → ℝ}
    (hgm : ∀ j, AEMeasurable (g j) P) (hg : ∀ j, ∀ᵐ w ∂P, g j w ∈ Icc 0 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z | ∃ j, ε ≤ |empiricalMean (g j) z - ∫ w, g j w ∂P|} ≤
      2 * Fintype.card ι * Real.exp (-(2 * n * ε ^ 2)) := by
  rw [ofPred_exists]
  refine ((Measure.pi fun _ : Fin n ↦ P).measureReal_iUnion_fintype_le_card_mul fun j ↦
    measureReal_abs_empiricalMean_sub_integral_ge_le (hgm j) (hg j) hε).trans_eq ?_
  ring

/-- *Uniform deviation at confidence level {lean}`δ`.* For a finite family of $`[0, 1]`-valued
functions and a nonempty i.i.d. sample, all empirical means are within
$`\sqrt{\log(2 N / \delta) / (2 n)}` of their means outside an event of probability at most
{lean}`δ`. -/
theorem measureReal_exists_sqrt_lt_abs_empiricalMean_sub_integral_le [Fintype ι] (hn : 0 < n)
    {g : ι → Z → ℝ} (hgm : ∀ j, AEMeasurable (g j) P) (hg : ∀ j, ∀ᵐ w ∂P, g j w ∈ Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ∃ j,
      √(Real.log (2 * Fintype.card ι / δ) / (2 * n)) < |empiricalMean (g j) z - ∫ w, g j w ∂P|} ≤
        δ := by
  set b := Real.log (2 * Fintype.card ι / δ)
  -- the level is the square-root threshold of the sub-Gaussian tail with proxy `1 / (4n)`
  have hthr : √(b / (2 * n)) = √(2 * ((4 * n : ℝ≥0)⁻¹ : ℝ≥0) * b) := by
    congr 1
    push_cast
    field_simp
    ring
  rw [hthr, ofPred_exists]
  refine ((Measure.pi fun _ : Fin n ↦ P).measureReal_iUnion_fintype_le_card_mul fun j ↦
    (hasSubgaussianMGF_empiricalMean_sub_integral hn.ne' (hgm j) (hg j)).measureReal_abs_gt_sqrt_le
      b).trans ?_
  rcases (Fintype.card ι).eq_zero_or_pos with hι | hι
  · simpa [hι] using hδ.le
  refine le_of_eq ?_
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end TauCeti
