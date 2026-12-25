/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Minkowski's inequalities for finite families in mixed norms

For a finite family of functions $`f_i : \alpha \to \mathbb{R}\ge0\infty` and exponents $`t, p`,
compare the $`L^p` norm of the pointwise $`\mathcal{l}^t` norm $`\left(\sum_i f_i^t\right)^{1 / t}`
with the $`\mathcal{l}^t` norm of the $`L^p` norms $`\|f_i\|_p`. Minkowski's inequality gives one
comparison on each side of the diagonal $`t = p`:

* for $`t \le p`,
  $`\left\|\left(\sum_i f_i^t\right)^{1 / t}\right\|_p \le \left(\sum_i \|f_i\|_p^t\right)^{1 / t}`,
  by the triangle inequality in $`L^{p / t}` applied to the functions $`f_i^t`;
* for $`p \le t < \infty`,
  $`\left(\sum_i \|f_i\|_p^t\right)^{1 / t} \le \left\|\left(\sum_i f_i^t\right)^{1 / t}\right\|_p`,
  by Minkowski's integral inequality for finite sums in $`\mathcal{l}^{t / p}`, applied to the
  functions $`f_i^p`.

Minkowski's integral inequality for a finite family,
$`\left(\sum_i \left(\int^{-} f_i\right)^p\right)^{1 / p} \le \int^{-} \left(\sum_i f_i^p\right)^{1 / p}`
for $`1 \le p`, is the special case of {name}`TauCeti.lintegral_Lp_lintegral_le` in which one of the
two measures is the counting measure on a finite set, and is proved directly by Hölder's inequality,
which needs no σ-finiteness of the measure $`\mu` ({name}`TauCeti.sum_Lp_lintegral_le`).

These inequalities transfer bounds between a Banach space $`X` and the Bochner space $`L^p(X)` whose
norm is computed fibrewise, for instance for martingale type and cotype.

## Main results

* {forward}`TauCeti.eLpNorm_rpow_sum_rpow_le`:
  $`\left\|\left(\sum_i f_i^t\right)^{1 / t}\right\|_p \le \left(\sum_i \|f_i\|_p^t\right)^{1 / t}`
  for $`0 < t` and $`t \le p`.
* {forward}`TauCeti.rpow_sum_eLpNorm_rpow_le`:
  $`\left(\sum_i \|f_i\|_p^t\right)^{1 / t} \le \left\|\left(\sum_i f_i^t\right)^{1 / t}\right\|_p`
  for $`0 < t` and $`p \le t`.

## References

* G. B. Folland, _Real Analysis: Modern Techniques and Their Applications_, 2nd ed.,
  Theorem 6.19.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- *Minkowski's inequality in $`L^p(\mathcal{l}^t)` below the diagonal.* For $`0 < t` with
$`t \le p`, the $`L^p` norm of the pointwise $`\mathcal{l}^t` norm of finitely many functions is at
most the $`\mathcal{l}^t` norm of their $`L^p` norms:
$`\left\|\left(\sum_i f_i^t\right)^{1 / t}\right\|_p \le \left(\sum_i \|f_i\|_p^t\right)^{1 / t}`.
-/
theorem eLpNorm_rpow_sum_rpow_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (htp : ENNReal.ofReal t ≤ p) :
    eLpNorm (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) p μ ≤
      (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t) := by
  have ht0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have hp : p / ENNReal.ofReal t * ENNReal.ofReal t = p :=
    ENNReal.div_mul_cancel ht0 ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p / ENNReal.ofReal t := by
    rwa [ENNReal.le_div_iff_mul_le (.inl ht0) (.inl ENNReal.ofReal_ne_top), one_mul]
  set F := fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)
  have hF : AEStronglyMeasurable F μ :=
    ((Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).pow_const _)
      |>.aestronglyMeasurable
  -- The `t`-th power of the left side is the `L^{p / t}` norm of `∑ᵢ fᵢ ^ t`.
  have hpow (g : α → ℝ≥0∞) (hg : AEStronglyMeasurable g μ) :
      eLpNorm (fun x ↦ g x ^ t) (p / ENNReal.ofReal t) μ = eLpNorm g p μ ^ t := by
    simpa only [eNorm_eq_self, hp] using eLpNorm_eNorm_rpow g hg ht (p := p / ENNReal.ofReal t)
  have hsum : eLpNorm F p μ ^ t ≤ ∑ i ∈ s, eLpNorm (f i) p μ ^ t := by
    calc eLpNorm F p μ ^ t = eLpNorm (∑ i ∈ s, fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := by
          rw [← hpow F hF]
          congr 1
          ext x
          simp only [F, Finset.sum_apply, ← ENNReal.rpow_mul, one_div_mul_cancel ht.ne',
            ENNReal.rpow_one]
      _ ≤ ∑ i ∈ s, eLpNorm (fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := eLpNorm_sum_le hp1
      _ = ∑ i ∈ s, eLpNorm (f i) p μ ^ t :=
          sum_congr rfl fun i hi ↦ hpow _ (hf i hi).aestronglyMeasurable
  calc eLpNorm F p μ = (eLpNorm F p μ ^ t) ^ (1 / t) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one]
    _ ≤ _ := by gcongr

/-- *Minkowski's inequality in $`L^p(\mathcal{l}^t)` above the diagonal.* For $`p \le t < \infty`,
the $`\mathcal{l}^t` norm of the $`L^p` norms of finitely many functions is at most the $`L^p` norm
of their pointwise $`\mathcal{l}^t` norm:
$`\left(\sum_i \|f_i\|_p^t\right)^{1 / t} \le \left\|\left(\sum_i f_i^t\right)^{1 / t}\right\|_p`.
The measure need not be σ-finite. -/
theorem rpow_sum_eLpNorm_rpow_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (hpt : p ≤ ENNReal.ofReal t) :
    (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t) ≤
      eLpNorm (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [sum_congr rfl fun i hi ↦ by
      rw [eLpNorm_exponent_zero (hf i hi).aestronglyMeasurable, ENNReal.zero_rpow_of_pos ht],
      sum_const_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 ht)]
    exact zero_le
  have hp : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpt
  set R := p.toReal
  have hR : 0 < R := ENNReal.toReal_pos hp0 hp
  have hRt : R ≤ t := ENNReal.toReal_le_of_le_ofReal ht.le hpt
  have hP : 1 ≤ t / R := (one_le_div hR).2 hRt
  -- Write every `Lᵖ` norm as the `1 / R`-th power of the integral of the `R`-th power.
  have hnorm (g : α → ℝ≥0∞) (hg : AEMeasurable g μ) :
      eLpNorm g p μ = (∫⁻ x, g x ^ R ∂μ) ^ (1 / R) :=
    eLpNorm_eq_lintegral_rpow hp0 hp hg
  have hF : AEMeasurable (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) μ :=
    (Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).pow_const _
  have hmink := sum_Lp_lintegral_le s (f := fun i x ↦ f i x ^ R)
    (fun i hi ↦ (hf i hi).pow_const R) hP
  rw [hnorm _ hF]
  have hR0 := hR.ne'
  have ht0 := ht.ne'
  calc (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t)
      = ((∑ i ∈ s, (∫⁻ x, f i x ^ R ∂μ) ^ (t / R)) ^ (1 / (t / R))) ^ (1 / R) := by
        rw [← ENNReal.rpow_mul, sum_congr rfl fun i hi ↦ by
          rw [hnorm _ (hf i hi), ← ENNReal.rpow_mul, one_div_mul_eq_div]]
        congr 1
        field_simp
    _ ≤ (∫⁻ x, (∑ i ∈ s, (f i x ^ R) ^ (t / R)) ^ (1 / (t / R)) ∂μ) ^ (1 / R) :=
        ENNReal.rpow_le_rpow hmink (by positivity)
    _ = (∫⁻ x, ((∑ i ∈ s, f i x ^ t) ^ (1 / t)) ^ R ∂μ) ^ (1 / R) := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, sum_congr rfl fun i _ ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hR0]]
        congr 1
        field_simp

end TauCeti
