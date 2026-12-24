/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.HolderSmoothing
import TauCeti.Analysis.PDE.HeatKernel.TraceExamples
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import scripts.DocRoles

set_option doc.verso true

/-!
# The heat flow of the Lipschitz datum $`\min \|x\| 1` at positive times

Let $`u(t, \cdot) = S(t) g` be the heat flow of the bounded, $`1`-Lipschitz, uniformly continuous
datum $`g(x) = \min \|x\| 1` on a finite-dimensional real inner product space $`E`, written as the
Cauchy heat potential {name}`TauCeti.heatCauchyPotential` of $`g`. The parabolic Schauder estimate
at positive times for bounded uniformly continuous data controls the norm of $`u` in
$`C_b^{2+\alpha,1+\alpha/2}` on the slab $`[\delta, T] \times E` after multiplication by the weight
$`\delta^{1 + \alpha/2}`. For this datum, this file bounds the second-order part of that norm,
checks that the weighted quantities are bounded, and shows that the orders of
$`\|D^2u(t, \cdot)\|_{\infty}` and of the Hölder seminorm of $`D^2u` are sharp.

* *The size of $`D^2u`.* $`\|D^2u(t, \cdot)\|_{\infty} \le C t^{-1/2}` for $`t > 0`
  ({forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_norm_iteratedFDeriv_two_heatCauchyPotential_le)}`exists_norm_iteratedFDeriv_two_heatCauchyPotential_le`).
* *The parabolic seminorm of $`D^2u`.* On $`t, s \ge \delta`,
  $`\|D^2u(t, x) - D^2u(s, y)\| \le C \delta^{-(1 + \alpha)/2} (\|x - y\| + \sqrt{|}t - s|)^{\alpha}`
  for $`0 \le \alpha \le 1`
  ({forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le)}`exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le`).
* *The weighted quantities are bounded.* For $`0 < \delta \le T`, multiplying both by
  $`\delta^{1 + \alpha/2}` gives quantities bounded independently of $`\delta`
  ({forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le)}`exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le`):
  the weight $`\delta^{1 + \alpha/2}` more than compensates the blow-up of $`D^2u` at the initial
  time.
* *The order $`t^{-1/2}` is attained.* In dimension at least one, for every small $`\delta` some
  time $`t \in [\delta, L \delta]` has $`\|D^2u(t, 0)\| \ge c \delta^{-1/2}`
  ({forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential)}`exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential`),
  so no bound $`\|D^2u(t, 0)\| \le C t^{-\gamma}` with $`\gamma < 1/2` holds for $`0 < t \le 1`
  ({forward (full := TauCeti.Examples.ParabolicLipschitzDatum.not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow)}`not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow`).
  Hence a weight is needed to bound $`D^2u` on $`[\delta, T] \times E` uniformly in $`\delta`.
* *The order $`t^{-(1 + \alpha)/2}` is attained.* The canonical lower bound is
  {name}`TauCeti.exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one`: in
  dimension at least one and for $`\alpha \ge 0`, every $`\alpha`-Hölder constant of
  $`D^2u(t, \cdot)` is at least $`c t^{-(1 + \alpha)/2}` for small $`t`. Restated as a power bound,
  in the form of the upper bound above: no bound
  $`\|D^2u(t, x) - D^2u(t, y)\| \le C t^{-\gamma} \|x - y\|^{\alpha}` with
  $`\gamma < (1 + \alpha)/2` holds for $`0 < t \le 1`
  ({forward (full := TauCeti.Examples.ParabolicLipschitzDatum.not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow)}`not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow`).
  Already the spatial seminorm at a single time has the order of the parabolic upper bound.

The upper bounds are the case $`m = 2`, $`\beta = 1` of the bounds on the heat flow of Hölder data,
{name}`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith` and
{name}`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_of_holderWith`. For
the lower bound, $`u(t, 0) = \int K_1(y) \min(\sqrt{t} \|y\|, 1) \, dy` lies between
$`\sqrt{t} \int K_1(y) \min(\|y\|, 1) \, dy` (for $`t \le 1`) and
$`\sqrt{t} \int \|y\| K_1(y) \, dy`, so it grows by a multiple of $`\sqrt{\delta}` between the times
$`\delta` and $`L \delta`. By the mean value theorem and the heat equation
$`\partial_t u = \Delta u`, the Laplacian of $`u(t, \cdot)` at $`0`, which is at most $`\dim E`
times $`\|D^2u(t, 0)\|`, is of order $`\delta^{-1/2}` at some time in between.

## Main declarations

All declarations are in the namespace TauCeti.Examples.ParabolicLipschitzDatum.

* {forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_norm_iteratedFDeriv_two_heatCauchyPotential_le)}`exists_norm_iteratedFDeriv_two_heatCauchyPotential_le`:
  the bound $`C t^{-1/2}` on $`D^2u`.
* {forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le)}`exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le`:
  the parabolic seminorm of $`D^2u` on $`t \ge \delta` is at most $`C \delta^{-(1 + \alpha)/2}`.
* {forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le)}`exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le`:
  the weighted bounds.
* {forward (full := TauCeti.Examples.ParabolicLipschitzDatum.exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential)}`exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential`:
  the lower bound $`c \delta^{-1/2}` in every window $`[\delta, L \delta]`.
* {forward (full := TauCeti.Examples.ParabolicLipschitzDatum.not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow)}`not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow`:
  the exponent $`-1/2` cannot be improved.
* {forward (full := TauCeti.Examples.ParabolicLipschitzDatum.not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow)}`not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow`:
  the exponent $`-(1 + \alpha)/2` of the Hölder seminorm of $`D^2u` cannot be improved.

## References

* A. Lunardi, _Analytic Semigroups and Optimal Regularity in Parabolic Problems_, Birkhäuser,
  1995, Chapter 3 (the heat semigroup on spaces of continuous functions, with the blow-up of its
  derivatives at $`t = 0`) and Chapter 5 (Hölder estimates with weights in time near $`t = 0`).
-/

public section

open MeasureTheory Filter Laplacian Module Real Set Topology
open scoped Convolution

namespace TauCeti.Examples.ParabolicLipschitzDatum

variable {E : Type*} [NormedAddCommGroup E]

private theorem lipschitzWith_min_norm_one : LipschitzWith 1 fun y : E ↦ min ‖y‖ 1 :=
  lipschitzWith_one_norm.min_const 1

private theorem norm_min_norm_one_le (y : E) : ‖min ‖y‖ 1‖ ≤ 1 := by
  rw [norm_of_nonneg (le_min (norm_nonneg y) zero_le_one)]
  exact min_le_right _ _

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- *The size of $`D^2u`.* The second derivative of the heat flow of $`\min \|x\| 1` satisfies
$`\|D^2u(t, x)\| \le C t^{-1/2}` for all $`t > 0` and $`x`. -/
theorem exists_norm_iteratedFDeriv_two_heatCauchyPotential_le :
    ∃ C ≥ 0, ∀ {t : ℝ}, 0 < t → ∀ x : E,
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith
    (E := E) (F := ℝ) two_ne_zero 1
  refine ⟨C, hC₀, fun ht x => ?_⟩
  rw [heatCauchyPotential_eq_convolution_fun _ ht]
  convert hC (ae_of_all _ norm_min_norm_one_le) lipschitzWith_min_norm_one.holderWith ht x
    using 2 <;> norm_num

/-- *The parabolic seminorm of $`D^2u`.* For $`0 \le \alpha \le 1`, the second derivative of the
heat flow of $`\min \|x\| 1` satisfies, for every $`\delta > 0`, all times $`t, s \ge \delta` and
all points $`x, y`,
$`\|D^2u(t, x) - D^2u(s, y)\| \le C \delta^{-(1 + \alpha)/2} (\|x - y\| + \sqrt{|}t - s|)^{\alpha}`.
-/
theorem exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C ≥ 0, ∀ {δ t s : ℝ}, 0 < δ → δ ≤ t → δ ≤ s → ∀ x y : E,
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x -
          iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) s) y‖ ≤
        C * δ ^ (-(1 + α) / 2) * (‖x - y‖ + √|t - s|) ^ α := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_of_holderWith (E := E)
      (F := ℝ) two_ne_zero (β := 1) (by norm_num) hα₀ hα₁
  refine ⟨C, hC₀, fun hδ ht hs x y => ?_⟩
  rw [heatCauchyPotential_eq_convolution_fun _ (hδ.trans_le ht),
    heatCauchyPotential_eq_convolution_fun _ (hδ.trans_le hs)]
  convert hC (ae_of_all _ norm_min_norm_one_le) lipschitzWith_min_norm_one.holderWith hδ ht hs x y
    using 3
  · simp
  · congr 1
    push_cast
    ring

/-- *The weighted quantities are bounded.* For $`0 \le \alpha \le 1` and every {lean}`T` there is
$`C` such that for every $`0 < \delta \le T`, all times $`t, s \ge \delta` and all points $`x, y`,
the second derivative of the heat flow of $`\min \|x\| 1` satisfies
$`\delta^{1 + \alpha/2} \|D^2u(t, x)\| \le C` and
$`\delta^{1 + \alpha/2} \|D^2u(t, x) - D^2u(s, y)\| \le C (\|x - y\| + \sqrt{|}t - s|)^{\alpha}`. -/
theorem exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {T : ℝ} :
    ∃ C, ∀ {δ t s : ℝ}, 0 < δ → δ ≤ T → δ ≤ t → δ ≤ s → ∀ x y : E,
      δ ^ (1 + α / 2) *
          ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x‖ ≤ C ∧
        δ ^ (1 + α / 2) *
            ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x -
              iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) s) y‖ ≤
          C * (‖x - y‖ + √|t - s|) ^ α := by
  obtain ⟨C₁, hC₁, hsup⟩ := exists_norm_iteratedFDeriv_two_heatCauchyPotential_le (E := E)
  obtain ⟨C₂, hC₂, hsem⟩ := exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le (E := E)
    hα₀ hα₁
  refine ⟨C₁ * T ^ ((1 + α) / 2) + C₂ * T ^ (1 / 2 : ℝ), fun {δ t s} hδ hδT ht hs x y => ?_⟩
  have hT : 0 < T := hδ.trans_le hδT
  refine ⟨?_, ?_⟩
  · have hδt : t ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos hδ ht (by norm_num)
    have hw : δ ^ (1 + α / 2) * δ ^ (-(1 / 2 : ℝ)) = δ ^ ((1 + α) / 2) := by
      rw [← rpow_add hδ]
      ring_nf
    calc δ ^ (1 + α / 2) * ‖iteratedFDeriv ℝ 2 _ x‖
        ≤ δ ^ (1 + α / 2) * (C₁ * δ ^ (-(1 / 2 : ℝ))) := by
          gcongr
          exact (hsup (hδ.trans_le ht) x).trans (by gcongr)
      _ = C₁ * δ ^ ((1 + α) / 2) := by rw [← hw]; ring
      _ ≤ C₁ * T ^ ((1 + α) / 2) := by gcongr
      _ ≤ C₁ * T ^ ((1 + α) / 2) + C₂ * T ^ (1 / 2 : ℝ) := by
          have : 0 ≤ C₂ * T ^ (1 / 2 : ℝ) := by positivity
          linarith
  · have hw : δ ^ (1 + α / 2) * δ ^ (-(1 + α) / 2) = δ ^ (1 / 2 : ℝ) := by
      rw [← rpow_add hδ]
      ring_nf
    calc δ ^ (1 + α / 2) * ‖iteratedFDeriv ℝ 2 _ x - iteratedFDeriv ℝ 2 _ y‖
        ≤ δ ^ (1 + α / 2) * (C₂ * δ ^ (-(1 + α) / 2) * (‖x - y‖ + √|t - s|) ^ α) := by
          gcongr
          exact hsem hδ ht hs x y
      _ = C₂ * δ ^ (1 / 2 : ℝ) * (‖x - y‖ + √|t - s|) ^ α := by rw [← hw]; ring
      _ ≤ C₂ * T ^ (1 / 2 : ℝ) * (‖x - y‖ + √|t - s|) ^ α := by gcongr
      _ ≤ (C₁ * T ^ ((1 + α) / 2) + C₂ * T ^ (1 / 2 : ℝ)) * (‖x - y‖ + √|t - s|) ^ α := by
          have : 0 ≤ C₁ * T ^ ((1 + α) / 2) := by positivity
          gcongr
          linarith

/-! ### The lower bound -/

private theorem integrable_heatKernel_one_mul_min_norm_one :
    Integrable fun y : E ↦ heatKernel 1 y * min ‖y‖ 1 :=
  (integrable_heatKernel one_pos).mul_bdd lipschitzWith_min_norm_one.continuous.aestronglyMeasurable
    (ae_of_all _ norm_min_norm_one_le)

/-- In dimension at least one, $`\int K_1(y) \min(\|y\|, 1) \, dy > 0`. -/
private theorem integral_heatKernel_one_mul_min_norm_one_pos [Nontrivial E] :
    0 < ∫ y : E, heatKernel 1 y * min ‖y‖ 1 := by
  refine (integral_pos_iff_support_of_nonneg (fun y => ?_)
    integrable_heatKernel_one_mul_min_norm_one).2 ?_
  · exact mul_nonneg (heatKernel_pos one_pos y).le (le_min (norm_nonneg _) zero_le_one)
  · have hsupp : ({0}ᶜ : Set E) ⊆ Function.support fun y : E ↦ heatKernel 1 y * min ‖y‖ 1 :=
      fun y hy => (mul_pos (heatKernel_pos one_pos y)
        (lt_min (norm_pos_iff.2 hy) one_pos)).ne'
    obtain ⟨y, hy⟩ := exists_ne (0 : E)
    exact (isOpen_compl_singleton.measure_pos volume ⟨y, hy⟩).trans_le (measure_mono hsupp)

/-- For $`\sqrt{t} \le 1`, $`u(t, 0) \ge \sqrt{t} \int K_1(y) \min(\|y\|, 1) \, dy`. -/
private theorem sqrt_mul_le_heatCauchyPotential_min_norm_one {t : ℝ} (ht : √t ≤ 1) :
    √t * ∫ y : E, heatKernel 1 y * min ‖y‖ 1 ≤
      heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t 0 := by
  rw [heatCauchyPotential_def, ← integral_const_mul]
  refine integral_mono (integrable_heatKernel_one_mul_min_norm_one.const_mul _)
    (integrable_heatKernel_one_smul_sub_smul_of_norm_le lipschitzWith_min_norm_one.continuous
      norm_min_norm_one_le 0 √t) fun y => ?_
  simp only [smul_eq_mul, zero_sub, norm_neg, norm_smul, norm_of_nonneg (sqrt_nonneg t)]
  have hK := (heatKernel_pos (E := E) one_pos y).le
  have h : √t * min ‖y‖ 1 ≤ min (√t * ‖y‖) 1 := by
    rw [mul_min_of_nonneg _ _ (sqrt_nonneg t), mul_one]
    exact min_le_min_left _ ht
  nlinarith

/-- For $`t \ge 0`, $`u(t, 0) \le \sqrt{t} \int \|y\| K_1(y) \, dy`. -/
private theorem heatCauchyPotential_min_norm_one_le {t : ℝ} (ht : 0 ≤ t) :
    heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t 0 ≤ heatKernelMoment E 1 * √t := by
  have h := abs_heatCauchyPotential_min_norm_one_sub_le (E := E) ht 0
  rw [norm_zero, min_eq_left zero_le_one, sub_zero] at h
  exact (le_abs_self _).trans h

/-- The mean value step: for $`\lambda > 1` with $`\lambda \sqrt{\delta} \le 1`, some time
$`s \in (\delta, \lambda^2 \delta)` has
$`\Delta u(s, 0) \ge (\lambda m_1 - M_1) \sqrt{\delta} / ((\lambda^2 - 1) \delta)`, where
$`m_1 = \int K_1(y) \min(\|y\|, 1) \, dy` and $`M_1 = \int \|y\| K_1(y) \, dy`. -/
private theorem exists_mem_Ioo_le_laplacian_heatKernel_convolution_min_norm_one {lam δ : ℝ}
    (hlam : 1 < lam) (hδ : 0 < δ) (hlamδ : lam * √δ ≤ 1) :
    ∃ s ∈ Ioo δ (lam ^ 2 * δ),
      (lam * (∫ y : E, heatKernel 1 y * min ‖y‖ 1) - heatKernelMoment E 1) * √δ /
          ((lam ^ 2 - 1) * δ) ≤ Δ (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0 := by
  set g : E → ℝ := fun y ↦ min ‖y‖ 1
  have hlam2 : 0 < lam ^ 2 - 1 := by nlinarith
  have hlt : δ < lam ^ 2 * δ := by nlinarith
  have hderiv : ∀ s ∈ Icc δ (lam ^ 2 * δ),
      HasDerivAt (fun s => (heatKernel s ⋆ g) 0) (Δ (heatKernel s ⋆ g) 0) s := fun s hs =>
    hasDerivAt_heatKernel_convolution (hδ.trans_le hs.1) (ae_of_all _ norm_min_norm_one_le) 0
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (heatKernel s ⋆ g) 0)
    (fun s => Δ (heatKernel s ⋆ g) 0) hlt
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hderiv s (Ioo_subset_Icc_self hs))
  refine ⟨s, hs, ?_⟩
  -- The values at the ends of the window.
  have hsqrt : √(lam ^ 2 * δ) = lam * √δ := by
    rw [sqrt_mul (sq_nonneg lam), sqrt_sq (by linarith)]
  have hup : (heatKernel δ ⋆ g) 0 ≤ heatKernelMoment E 1 * √δ := by
    rw [← heatCauchyPotential_eq_convolution _ hδ]
    exact heatCauchyPotential_min_norm_one_le hδ.le
  have hlow : lam * √δ * ∫ y : E, heatKernel 1 y * min ‖y‖ 1 ≤
      (heatKernel (lam ^ 2 * δ) ⋆ g) 0 := by
    rw [← heatCauchyPotential_eq_convolution _ (by positivity), ← hsqrt]
    exact sqrt_mul_le_heatCauchyPotential_min_norm_one (hsqrt ▸ hlamδ)
  rw [hslope, show lam ^ 2 * δ - δ = (lam ^ 2 - 1) * δ by ring]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- *The order $`t^{-1/2}` is attained.* In dimension at least one there are $`L \ge 1`, $`c > 0`
and $`\delta_0 > 0` such that for every $`0 < \delta \le \delta_0` some time
$`t \in [\delta, L \delta]` has $`c \delta^{-1/2} \le \|D^2u(t, 0)\|` for the heat flow $`u` of
$`\min \|x\| 1`. -/
theorem exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential [Nontrivial E] :
    ∃ L ≥ 1, ∃ c > 0, ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ t ∈ Icc δ (L * δ), c * δ ^ (-(1 / 2 : ℝ)) ≤
        ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) 0‖ := by
  set M₁ : ℝ := (heatKernelMoment E 1 : ℝ)
  set m₁ : ℝ := ∫ y : E, heatKernel 1 y * min ‖y‖ 1
  have hM₁ : 0 ≤ M₁ := (heatKernelMoment E 1).coe_nonneg
  have hm₁ : 0 < m₁ := integral_heatKernel_one_mul_min_norm_one_pos
  -- The window `[δ, λ² δ]`, with `λ m₁ - M₁ = 2 m₁`.
  set lam : ℝ := M₁ / m₁ + 2
  have hlam : 2 ≤ lam := le_add_of_nonneg_left (div_nonneg hM₁ hm₁.le)
  have hlam_m₁ : lam * m₁ - M₁ = 2 * m₁ := by
    simp only [lam]
    field_simp
    ring
  have hL : 0 < lam ^ 2 - 1 := by nlinarith
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  refine ⟨lam ^ 2, by nlinarith, 2 * m₁ / ((lam ^ 2 - 1) * n), by positivity, lam⁻¹ ^ 2,
    by positivity, fun {δ} hδ hδ₀ => ?_⟩
  have hlamδ : lam * √δ ≤ 1 := by
    have h₁ : √δ ≤ lam⁻¹ := by
      rw [← sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ lam))]
      exact sqrt_le_sqrt hδ₀
    calc lam * √δ ≤ lam * lam⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)
  obtain ⟨s, hs, hΔ⟩ :=
    exists_mem_Ioo_le_laplacian_heatKernel_convolution_min_norm_one (E := E) (by linarith) hδ
      hlamδ
  refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
  -- The slope is `2 m₁ / (λ² - 1) δ^(-1/2)`, and `|Δu(s, 0)| ≤ n ‖D²u(s, 0)‖`.
  have hslope : (lam * m₁ - M₁) * √δ / ((lam ^ 2 - 1) * δ) = 2 * m₁ / (lam ^ 2 - 1) * (√δ)⁻¹ := by
    rw [hlam_m₁, ← sqrt_div_self]
    field_simp
  have hnorm : |Δ (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0| ≤
      n * ‖iteratedFDeriv ℝ 2 (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0‖ := by
    simpa only [norm_eq_abs] using
      norm_laplacian_le_norm_iteratedFDeriv_two (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0
  have hrpow : δ ^ (-(1 / 2 : ℝ)) = (√δ)⁻¹ := by rw [rpow_neg hδ.le, sqrt_eq_rpow]
  rw [heatCauchyPotential_eq_convolution_fun _ (hδ.trans hs.1)]
  calc 2 * m₁ / ((lam ^ 2 - 1) * n) * δ ^ (-(1 / 2 : ℝ))
      = 2 * m₁ / (lam ^ 2 - 1) * (√δ)⁻¹ / n := by rw [hrpow]; field_simp
    _ ≤ ‖iteratedFDeriv ℝ 2 (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0‖ := by
        rw [div_le_iff₀' hn]
        exact (hslope ▸ hΔ).trans ((le_abs_self _).trans hnorm)

/-- *The exponent $`-1/2` cannot be improved.* In dimension at least one, for $`\gamma < 1/2` no
bound $`\|D^2u(t, 0)\| \le C t^{-\gamma}` holds for all $`0 < t \le 1`, where $`u` is the heat flow
of $`\min \|x\| 1`. -/
theorem not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow [Nontrivial E] {γ : ℝ}
    (hγ : γ < 1 / 2) :
    ¬∃ C, ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) 0‖ ≤ C * t ^ (-γ) := by
  rintro ⟨C, hC⟩
  obtain ⟨L, hL, c, hc, δ₀, hδ₀, hlow⟩ :=
    exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential (E := E)
  have hC₀ : 0 ≤ C := by
    simpa using (norm_nonneg (iteratedFDeriv ℝ 2
      (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) 1) 0)).trans (hC one_pos le_rfl)
  -- For small `δ`, `c δ^(-1/2) ≤ C max 1 (L^(-γ)) δ^(-γ)`, which forces `1/2 ≤ γ`.
  suffices ∀ δ ∈ Ioc 0 (min δ₀ L⁻¹), δ ^ (-(1 / 2 : ℝ)) ≤ C * max 1 (L ^ (-γ)) / c * δ ^ (-γ) by
    linarith [le_of_forall_mem_Ioc_rpow_le_mul_rpow
      (lt_min hδ₀ (inv_pos.2 (by linarith : (0 : ℝ) < L))) this]
  rintro δ ⟨hδ, hδ₁⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  obtain ⟨t, ht, hct⟩ := hlow hδ (hδ₁.trans (min_le_left _ _))
  have hδL : L * δ ≤ 1 := by
    have := hδ₁.trans (min_le_right _ _)
    calc L * δ ≤ L * L⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have ht₀ : 0 < t := hδ.trans_le ht.1
  -- `t^(-γ) ≤ max 1 (L^(-γ)) δ^(-γ)` on the window `[δ, L δ]`.
  have htγ : t ^ (-γ) ≤ max 1 (L ^ (-γ)) * δ ^ (-γ) := by
    simpa using rpow_le_max_mul_rpow one_pos hδ.le (by simpa using ht.1) ht.2 (-γ)
  calc c * δ ^ (-(1 / 2 : ℝ)) ≤ _ := hct
    _ ≤ C * t ^ (-γ) := hC ht₀ (ht.2.trans hδL)
    _ ≤ C * (max 1 (L ^ (-γ)) * δ ^ (-γ)) := by gcongr
    _ = C * max 1 (L ^ (-γ)) * δ ^ (-γ) := by ring

/-! ### The order of the Hölder seminorm of $`D^2u` -/

/-- *The exponent $`-(1 + \alpha)/2` cannot be improved.* In dimension at least one, for
$`\alpha \ge 0` and $`\gamma < (1 + \alpha)/2` no bound
$`\|D^2u(t, x) - D^2u(t, y)\| \le C t^{-\gamma} \|x - y\|^{\alpha}` holds for all $`0 < t \le 1` and
all points $`x, y`, where $`u` is the heat flow of $`\min \|x\| 1`. This restates the lower bound on
Hölder constants,
{name}`TauCeti.exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one`, as the
optimality of the exponent of the upper bound
{name}`exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le`. -/
theorem not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow [Nontrivial E]
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : γ < (1 + α) / 2) :
    ¬∃ C, ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x y : E,
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x -
          iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) y‖ ≤
        C * t ^ (-γ) * ‖x - y‖ ^ α := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc, t₀, ht₀, hlow⟩ :=
    exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one (E := E)
      α.toNNReal
  -- For `0 < t ≤ min t₀ 1`, `|C| t^(-γ)` is an `α`-Hölder constant of `D²u(t, ·)`.
  have key : ∀ t ∈ Ioc 0 (min t₀ 1), t ^ (-(1 + α) / 2) ≤ |C| / c * t ^ (-γ) := by
    rintro t ⟨ht, htm⟩
    have hH : HolderWith (|C| * t ^ (-γ)).toNNReal α.toNNReal
        (iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t)) := by
      refine holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ => ?_
      rw [coe_toNNReal _ (by positivity), coe_toNNReal _ hα, dist_eq_norm, dist_eq_norm]
      exact (hC ht (htm.trans (min_le_right _ _)) x y).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (by positivity)
    have h := hlow ht (htm.trans (min_le_left _ _)) hH
    rw [coe_toNNReal _ hα, coe_toNNReal _ (by positivity)] at h
    rwa [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  linarith [le_of_forall_mem_Ioc_rpow_le_mul_rpow (lt_min ht₀ one_pos) key]

end TauCeti.Examples.ParabolicLipschitzDatum
