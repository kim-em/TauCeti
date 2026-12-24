/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import scripts.DocRoles

set_option doc.verso true

/-!
# Dyadic samples and $`L^q(dt / t)` norms on $`(0, 1]`

For a monotone $`\omega : \mathbb{R} \to \mathbb{R}\ge0\infty`, every $`s : \mathbb{R}` and every
exponent $`q`, the $`L^q(dt / t)` norm of $`t \mapsto t^{-s} \omega(t)` on $`(0, 1]` is comparable
with the $`\mathcal{l}^q` norm of the dyadic samples $`(2^{k s} \omega(2^{-k}))_k`, up to the
factors $`2^{|s|}` and $`(\log 2)^{1 / q}` and the sample at $`1`, which the integral does not see.
This identifies the dyadic and the continuous forms of Besov-type quasi-norms built from a monotone
modulus, in the whole range $`0 < q \le \infty`.

Up to the $`dt / t`-null point $`1`, the interval $`(0, 1]` is the disjoint union of the dyadic
intervals $`[2^{-(k + 1)}, 2^{-k})` ({name}`TauCeti.iUnion_Ico_pow_succ_pow`). On the $`k`-th of
them $`\omega` lies between its samples at the two ends, and the weight $`t^{-s}` is compared with
its values at the two ends up to the factor $`2^{|s|}`
({name}`TauCeti.rpow_neg_le_two_rpow_abs_mul_two_rpow_mul`,
{name}`TauCeti.two_rpow_add_one_mul_le_two_rpow_abs_mul_rpow_neg`). The two comparisons are then the
geometric-interval estimates
{name}`TauCeti.eLpNorm_multHaar_restrict_iUnion_le_ofReal_rpow_mul_eLpNorm_count` and
{name}`TauCeti.ofReal_rpow_mul_eLpNorm_count_le_eLpNorm_multHaar` for the intervals
$`[c b^{\mu j}, c b^{\mu j + |\mu|})` with $`b = 2`, $`c = 1 / 2` and $`\mu = -1`.

## Main declarations

* {forward}`Monotone.eLpNorm_rpow_neg_mul_multHaar_le`: the $`L^q(dt / t)` norm on $`(0, 1]` is
  bounded by the $`\mathcal{l}^q` norm of the dyadic samples.
* {forward}`Monotone.ofReal_rpow_mul_eLpNorm_count_succ_le_eLpNorm_rpow_neg_mul_multHaar`: the
  $`\mathcal{l}^q` norm of the dyadic samples at $`2^{-(k + 1)}`, $`k \ge 0`, is bounded by the
  $`L^q(dt / t)` norm on $`(0, 1]`.
-/

public section

open MeasureTheory TauCeti Measure
open scoped ENNReal

/-- The comparisons of the weight $`t^{-s}` on the dyadic interval $`[2^{-(k + 1)}, 2^{-k}]`
with its values at the two ends, in $`\mathbb{R}\ge0\infty`. -/
private theorem ofReal_rpow_neg_le_two_rpow_abs_mul_and_le {k : ℕ} {t : ℝ}
    (ht : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ t) (ht' : t ≤ ((2 : ℝ) ^ k)⁻¹) (s : ℝ) :
    ENNReal.ofReal (t ^ (-s)) ≤ 2 ^ |s| * 2 ^ ((k : ℝ) * s) ∧
      (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * s) ≤ 2 ^ |s| * ENNReal.ofReal (t ^ (-s)) := by
  have h₁ := ENNReal.ofReal_le_ofReal (rpow_neg_le_two_rpow_abs_mul_two_rpow_mul ht ht' s)
  have h₂ := ENNReal.ofReal_le_ofReal (two_rpow_add_one_mul_le_two_rpow_abs_mul_rpow_neg ht ht' s)
  rw [ENNReal.ofReal_mul (by positivity)] at h₁ h₂
  simp only [← ENNReal.ofReal_rpow_of_pos (two_pos : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The intervals $`[c b^{\mu j}, c b^{\mu j + |\mu|})` with $`b = 2`, $`c = 1 / 2` and $`\mu = -1`
are the dyadic intervals $`[2^{-(j + 1)}, 2^{-j})`. -/
private theorem Ico_inv_two_mul_two_rpow (j : ℕ) :
    Set.Ico ((2 : ℝ)⁻¹ * 2 ^ (-1 * (j : ℝ))) (2⁻¹ * 2 ^ (-1 * (j : ℝ) + |(-1 : ℝ)|)) =
      Set.Ico ((2 ^ (j + 1))⁻¹) ((2 ^ j)⁻¹) := by
  rw [abs_neg, abs_one, Real.rpow_add two_pos, neg_one_mul, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, Real.rpow_one, pow_succ, mul_inv]
  congr 1
  · ring
  · field_simp

/-- Up to the null point $`1`, the interval $`(0, 1]` is the union of the dyadic intervals, written
as the intervals $`[c b^{\mu j}, c b^{\mu j + |\mu|})` with $`b = 2`, $`c = 1 / 2` and $`\mu = -1`.
-/
private theorem multHaar_restrict_Ioc_zero_one_eq :
    multHaar.restrict (Set.Ioc (0 : ℝ) 1) = multHaar.restrict (⋃ j : ℕ,
      Set.Ico ((2 : ℝ)⁻¹ * 2 ^ (-1 * (j : ℝ))) (2⁻¹ * 2 ^ (-1 * (j : ℝ) + |(-1 : ℝ)|))) := by
  simp_rw [Ico_inv_two_mul_two_rpow, ← inv_pow,
    iUnion_Ico_pow_succ_pow (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

/-- *Dyadic samples bound $`L^q(dt / t)` norms*: for a monotone
$`\omega : \mathbb{R} \to \mathbb{R}\ge0\infty`, $`s : \mathbb{R}` and every exponent {lean}`q`, the
$`L^q(dt / t)` norm of $`t \mapsto t^{-s} \omega(t)` on $`(0, 1]` is at most
$`2^{|s|} (\log 2)^{1 / q}` times the $`\mathcal{l}^q` norm of the dyadic samples
$`(2^{k s} \omega(2^{-k}))_k`, written as an $`L^q` seminorm for the counting measure. -/
theorem Monotone.eLpNorm_rpow_neg_mul_multHaar_le {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (s : ℝ)
    (q : ℝ≥0∞) :
    eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t) q (multHaar.restrict (Set.Ioc 0 1)) ≤
      2 ^ |s| * ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ *
        eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * ω ((2 ^ k)⁻¹)) q count := by
  have hg : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-s)) * ω t :=
    (measurable_id.pow_const _).ennreal_ofReal.mul hω.measurable
  rw [multHaar_restrict_Ioc_zero_one_eq]
  calc _ ≤ ENNReal.ofReal (|(-1 : ℝ)| * Real.log 2) ^ q.toReal⁻¹ * eLpNorm (fun k : ℕ ↦
          2 ^ |s| * ((2 : ℝ≥0∞) ^ ((k : ℝ) * s) * ω ((2 ^ k)⁻¹))) q count := by
        refine eLpNorm_multHaar_restrict_iUnion_le_ofReal_rpow_mul_eLpNorm_count one_le_two
          (by norm_num) hg.aestronglyMeasurable fun j t ht ↦ ?_
        rw [Ico_inv_two_mul_two_rpow] at ht
        rw [eNorm_eq_self, ← mul_assoc]
        exact mul_le_mul' (ofReal_rpow_neg_le_two_rpow_abs_mul_and_le ht.1 ht.2.le s).1
          (hω ht.2.le)
    _ = _ := by
        rw [eLpNorm_const_mul_ennreal .of_discrete, abs_neg, abs_one, one_mul]
        ring

/-- *$`L^q(dt / t)` norms bound dyadic samples*: for a monotone
$`\omega : \mathbb{R} \to \mathbb{R}\ge0\infty`, $`s : \mathbb{R}` and every exponent {lean}`q`, the
$`\mathcal{l}^q` norm of the dyadic samples $`(2^{(k + 1) s} \omega(2^{-(k + 1)}))_k`, written as an
$`L^q` seminorm for the counting measure, is at most $`2^{|s|} (\log 2)^{-1 / q}` times the
$`L^q(dt / t)` norm of $`t \mapsto t^{-s} \omega(t)` on $`(0, 1]`. The sample at $`1` is not
controlled by the integral. -/
theorem Monotone.ofReal_rpow_mul_eLpNorm_count_succ_le_eLpNorm_rpow_neg_mul_multHaar
    {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (s : ℝ) (q : ℝ≥0∞) :
    ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ *
        eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * s) * ω ((2 ^ (k + 1))⁻¹)) q count ≤
      2 ^ |s| *
        eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t) q (multHaar.restrict (Set.Ioc 0 1)) := by
  set g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-s)) * ω t
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal.mul hω.measurable
  have hgI : Measurable ((Set.Ioc (0 : ℝ) 1).indicator g) := hg.indicator measurableSet_Ioc
  have h := ofReal_rpow_mul_eLpNorm_count_le_eLpNorm_multHaar (b := 2) (c := 2⁻¹) (μ := -1)
    (q := q) one_lt_two (by norm_num) (by norm_num)
    (hgI.const_mul (2 ^ |s|)).aestronglyMeasurable
    (g := fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * s) * ω ((2 ^ (k + 1))⁻¹)) fun j t ht ↦ by
      rw [Ico_inv_two_mul_two_rpow] at ht
      have htI : t ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2.le.trans (inv_le_one_of_one_le₀
          (one_le_pow₀ one_le_two))⟩
      rw [eNorm_eq_self, Set.indicator_of_mem htI, ← mul_assoc]
      exact mul_le_mul' (ofReal_rpow_neg_le_two_rpow_abs_mul_and_le ht.1 ht.2.le s).2 (hω ht.1)
  rwa [abs_neg, abs_one, one_mul, eLpNorm_const_mul_ennreal hgI.aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet] at h
