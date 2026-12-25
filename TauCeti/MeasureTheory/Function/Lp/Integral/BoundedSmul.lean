/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Data.ENNReal.Inv
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of $`L^p` functions against bounded multipliers on finite-measure sets

If $`h \in L^p`, $`1 \le p`, vanishes a.e. off a set $`W` of finite measure and $`k` is a scalar
multiplier a.e. bounded by $`B` on $`W`, then $`k \cdot h` is integrable and, by Hölder's
inequality on $`W`,

$`\left\|\int k \cdot h\right\| \le B \mu(W)^{1 - 1/p} \|h\|_p`

({forward}`TauCeti.integrable_smul_and_norm_integral_smul_le`). This is the estimate that makes
$`h \mapsto \int k \cdot h` continuous on $`L^p` functions supported in $`W`, used to pass to the
limit in kernel integrals $`\int K(x - y) h(y)\, dy` for $`x` away from the support of $`h`
({forward}`TauCeti.tendsto_integral_smul_of_tendsto_eLpNorm_sub`). The same Hölder bound holds for
an operator-valued kernel $`A` with $`\|A y\| \le M` on $`W`, in lower Lebesgue integral form:
$`\int^{-} \|A(y)(h(y))\| \le M \mu(W)^{1 - 1/p} \|h\|_p`
({forward}`TauCeti.lintegral_enorm_apply_le_mul_eLpNorm`).
-/

public section

namespace TauCeti

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- If {lean}`k` is a.e. bounded by {lean}`B` on a set {lean}`W` of finite measure, and
$`h \in L^p`, $`1 \le p`, vanishes a.e. off {lean}`W`, then $`k \cdot h` is integrable and, by
Hölder's inequality on {lean}`W`, $`\left\|\int k \cdot h\right\| \le B \mu(W)^{1 - 1/p} \|h\|_p`.
-/
theorem integrable_smul_and_norm_integral_smul_le {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] {k : α → 𝕜} {W : Set α} (hμW : μ W ≠ ∞)
    {B : ℝ} (hB : 0 ≤ B) (hk : AEStronglyMeasurable k (μ.restrict W))
    (hkB : ∀ᵐ y ∂μ.restrict W, ‖k y‖ ≤ B) {p : ℝ≥0∞} (hp : 1 ≤ p) {h : α → F}
    (hh : MemLp h p μ) (h0 : ∀ᵐ y ∂μ, y ∉ W → h y = 0) :
    Integrable (fun y => k y • h y) μ ∧
      ‖∫ y, k y • h y ∂μ‖ ≤ B * (μ W ^ (1 - 1 / p.toReal) * eLpNorm h p μ).toReal := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hμW
  have hexp := ENNReal.one_sub_one_div_toReal_nonneg hp
  have hhW : IntegrableOn h W μ := (hh.restrict W).integrable hp
  have hbound : ∀ᵐ y ∂μ.restrict W, ‖k y • h y‖ ≤ B * ‖h y‖ :=
    hkB.mono fun y hy => (norm_smul_le _ _).trans (by gcongr)
  have hint : IntegrableOn (fun y => k y • h y) W μ := hhW.bdd_smul B hk hkB
  have hkh0 : ∀ᵐ y ∂μ, y ∉ W → k y • h y = 0 := h0.mono fun y hy hyW => by simp [hy hyW]
  refine ⟨hint.integrable_of_ae_notMem_eq_zero hkh0, ?_⟩
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hkh0]
  refine (norm_integral_le_of_norm_le (hhW.norm.const_mul B) hbound).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [integral_norm_eq_lintegral_eNorm (hh.restrict W).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm (hh.restrict W).aestronglyMeasurable]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hμW)
    hh.eLpNorm_ne_top) ?_
  calc eLpNorm h 1 (μ.restrict W)
      ≤ eLpNorm h p (μ.restrict W) * μ.restrict W univ ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hh.restrict W).aestronglyMeasurable
    _ ≤ eLpNorm h p μ * μ W ^ (1 - 1 / p.toReal) := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one]
        gcongr
        exact Measure.restrict_le_self
    _ = _ := mul_comm _ _

/-- *Continuity of kernel integrals in $`L^p`.* Let {lean}`k` be a.e. bounded by {lean}`B` on a set
{lean}`W` of finite measure, and let $`\varphi i` and {lean}`f` be in $`L^p`, $`1 \le p`, and vanish
a.e. off {lean}`W` (for $`\varphi i`, membership in $`L^p` and vanishing hold eventually along
{lean}`l`). If $`\varphi i \to f` in $`L^p`, then $`\int k \cdot \varphi i \to \int k \cdot f`. -/
theorem tendsto_integral_smul_of_tendsto_eLpNorm_sub {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] {ι : Type*} {l : Filter ι} {k : α → 𝕜} {W : Set α} (hμW : μ W ≠ ∞)
    {B : ℝ} (hB : 0 ≤ B) (hk : AEStronglyMeasurable k (μ.restrict W))
    (hkB : ∀ᵐ y ∂μ.restrict W, ‖k y‖ ≤ B) {p : ℝ≥0∞} (hp : 1 ≤ p) {φ : ι → α → F} {f : α → F}
    (hφ : ∀ᶠ i in l, MemLp (φ i) p μ) (hf : MemLp f p μ)
    (hφ0 : ∀ᶠ i in l, ∀ᵐ y ∂μ, y ∉ W → φ i y = 0) (hf0 : ∀ᵐ y ∂μ, y ∉ W → f y = 0)
    (hlim : Tendsto (fun i => eLpNorm (φ i - f) p μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ y, k y • φ i y ∂μ) l (𝓝 (∫ y, k y • f y ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp := ENNReal.one_sub_one_div_toReal_nonneg hp
  have hlim' : Tendsto (fun i => B * (μ W ^ (1 - 1 / p.toReal) * eLpNorm (φ i - f) p μ).toReal) l
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.rpow_ne_top_of_nonneg hexp hμW))
    rw [mul_zero] at h
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul B
  refine squeeze_zero_norm' ?_ hlim'
  filter_upwards [hφ, hφ0] with i hiL hi
  obtain ⟨hint₁, -⟩ := integrable_smul_and_norm_integral_smul_le hμW hB hk hkB hp hiL hi
  obtain ⟨hint₂, -⟩ := integrable_smul_and_norm_integral_smul_le hμW hB hk hkB hp hf hf0
  obtain ⟨-, hle⟩ := integrable_smul_and_norm_integral_smul_le hμW hB hk hkB hp (hiL.sub hf)
    ((hi.and hf0).mono fun y hy hyW => by simp [hy.1 hyW, hy.2 hyW])
  rw [norm_norm, ← integral_sub hint₁ hint₂]
  simp_rw [← smul_sub]
  exact hle

/-- If the operators $`A y` satisfy $`\|A y\| \le M` for a.e. $`y \in W` and {lean}`h` vanishes a.e.
off {lean}`W`, then for $`1 \le p`, by Hölder's inequality on {lean}`W`,
$`\int^{-} \|A(y)(h(y))\| \le M \mu(W)^{1 - 1/p} \|h\|_p`. The bound is finite when {lean}`μ W` and
$`\|h\|_p` are. -/
theorem lintegral_enorm_apply_le_mul_eLpNorm {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {A : α → E →L[𝕜] G} {W : Set α} {M : ℝ} (hM : ∀ᵐ y ∂μ, y ∈ W → ‖A y‖ ≤ M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {h : α → E} (hh : AEStronglyMeasurable h μ)
    (h0 : ∀ᵐ y ∂μ, y ∉ W → h y = 0) :
    ∫⁻ y, ‖A y (h y)‖ₑ ∂μ ≤ ENNReal.ofReal M * μ W ^ (1 - 1 / p.toReal) * eLpNorm h p μ := by
  set W' := toMeasurable μ W
  calc (∫⁻ y, ‖A y (h y)‖ₑ ∂μ)
      ≤ ∫⁻ y, W'.indicator (fun y => ENNReal.ofReal M * ‖h y‖ₑ) y ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hM, h0] with y hyM hy
        by_cases hyW : y ∈ W
        · rw [indicator_of_mem (subset_toMeasurable μ W hyW)]
          refine ((A y).le_opENorm (h y)).trans ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hyM hyW)
        · rw [hy hyW, map_zero, eNorm_zero]
          exact zero_le
    _ = ENNReal.ofReal M * eLpNorm h 1 (μ.restrict W') := by
        rw [lintegral_indicator (measurableSet_toMeasurable μ W),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          eLpNorm_one_eq_lintegral_eNorm hh.restrict]
    _ ≤ ENNReal.ofReal M * (eLpNorm h p (μ.restrict W') *
          μ.restrict W' univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hh.restrict
    _ ≤ ENNReal.ofReal M * μ W ^ (1 - 1 / p.toReal) * eLpNorm h p μ := by
        rw [Measure.restrict_apply_univ, measure_toMeasurable, ENNReal.toReal_one, div_one,
          mul_comm (eLpNorm h p _), ← mul_assoc]
        gcongr
        exact Measure.restrict_le_self

end TauCeti
