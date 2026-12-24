/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Gaussian.EntireDensity
import TauCeti.Analysis.SpecialFunctions.Gaussian.HolomorphicReproducing
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import scripts.DocRoles

set_option doc.verso true

/-!
# Point evaluations in the Gaussian $`L^2` space of entire functions

Write $`N` = {name}`Fintype.card` $`\iota`, $`|w|^2 = \sum_i \|w(i)\|^2` and
$`\langle w, z\rangle = \sum_i \operatorname{conj}(w(i)) \cdot z(i)` on $`\iota \to \mathbb{C}`, and
let $`\mu = \pi^{-N} dw`. Let $`\mathcal{B}` be the space of entire functions $`F` on
$`\iota \to \mathbb{C}` with $`\|F\|^2_{\mathcal{B}} = \int |F(w)|^2 \exp(-|w|^2) \, d\mu < \infty`.
This file proves the pointwise bound

  $`|F(z)|^2 \exp(-|z|^2) \le \|F\|^2_{\mathcal{B}}`

for every $`F \in \mathcal{B}` and every $`z`, so that point evaluations are continuous on
$`\mathcal{B}`.

The Bargmann kernel $`w \mapsto \exp \langle w, z\rangle` has
$`\int |\exp \langle w, z\rangle|^2 \exp(-|w|^2) \, d\mu(w) = \exp |z|^2`
({name}`TauCeti.integral_cexp_reproducing` with $`b = \operatorname{conj}(z)`). For an entire $`F`
with $`\int |F(w)| \exp(-|w|^2/2) \, d\mu < \infty`, the reproducing formula
{name}`TauCeti.integral_mul_cexp_reproducing` and the Cauchy–Schwarz inequality
{name}`TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq` give
$`|F(z)|^2 \le \|F\|^2_{\mathcal{B}} \exp |z|^2`. A general $`F \in \mathcal{B}` is the limit of its
dilations $`F (r \cdot \cdot)`, $`r < 1`, which have this integrability
({name}`TauCeti.integrable_norm_comp_smul_mul_exp_neg_sum_norm_sq_div_two`) and whose norms converge
to $`\|F\|_{\mathcal{B}}` ({name}`TauCeti.tendsto_integral_norm_comp_smul_sq_mul_exp`).

The bound for the weighted $`L^1` norm, $`|F(z)| \exp(-|z|^2/2) \le \|F\|_1`, is
{name}`TauCeti.norm_mul_exp_neg_sum_norm_sq_le_integral`.

## Main results

* {forward}`TauCeti.integral_norm_cexp_sq_mul_exp_neg_sum_norm_sq`: the Gaussian $`L^2` norm of the
  Bargmann kernel, $`\int |\exp \langle w, z\rangle|^2 \exp(-|w|^2) \, d\mu(w) = \exp |z|^2`.
* {forward}`TauCeti.norm_sq_mul_exp_neg_sum_norm_sq_le_integral`: the pointwise bound
  $`|F(z)|^2 \exp(-|z|^2) \le \|F\|^2_{\mathcal{B}}` for an entire $`F` with $`|F|^2 \exp(-|w|^2)`
  integrable.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), the origin of these results. It is cited
  second-hand and was not consulted directly.
-/

public section

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- *The Gaussian $`L^2` norm of the Bargmann kernel*:
$`\int |\exp \langle w, z\rangle|^2 \exp(-|w|^2) \, d\mu(w) = \exp |z|^2` for the measure
$`\mu = \pi^{-N} dw`, where $`N` = {name}`Fintype.card` $`\iota`,
$`\langle w, z\rangle = \sum_i \operatorname{conj}(w(i)) \cdot z(i)` and
$`|w|^2 = \sum_i \|w(i)\|^2`. -/
theorem integral_norm_cexp_sq_mul_exp_neg_sum_norm_sq (z : ι → ℂ) :
    ∫ w : ι → ℂ, ‖cexp (∑ i, conj (w i) * z i)‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) = Real.exp (∑ i, ‖z i‖ ^ 2) := by
  have h := integral_cexp_reproducing (ι := ι) one_pos (fun _ ↦ false) (fun i ↦ conj (z i)) z
  simp only [Bool.false_eq_true, ite_false, ofReal_one, one_mul, neg_mul] at h
  -- The integrand is `conj (exp ⟨w, z⟩) exp ⟨w, z⟩ exp (-|w|²)`, a real function.
  have hpt (w : ι → ℂ) : cexp (∑ i, conj (z i) * w i) * cexp (∑ i, conj (w i) * z i) *
      cexp (-∑ i, (‖w i‖ : ℂ) ^ 2) =
      ((‖cexp (∑ i, conj (w i) * z i)‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2) : ℝ) : ℂ) := by
    have hc : cexp (∑ i, conj (z i) * w i) = conj (cexp (∑ i, conj (w i) * z i)) := by
      simp [← exp_conj, map_sum, mul_comm]
    rw [hc, conj_mul', ← ofReal_pow, ofReal_mul, ofReal_exp]
    push_cast
    ring
  have hz : ∑ i, conj (z i) * z i = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ conj_mul' (z i)
  simp only [hpt, integral_complex_ofReal, hz, ← ofReal_exp] at h
  exact_mod_cast h

/-- The pointwise bound $`|F(z)|^2 \exp(-|z|^2) \le \|F\|^2_{\mathcal{B}}` for an entire {lean}`F`
with $`\int |F(w)| \exp(-|w|^2/2) \, dw < \infty`, by the reproducing formula and Cauchy–Schwarz. -/
private theorem norm_sq_mul_exp_le_integral_of_integrable {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2))
    (z : ι → ℂ) :
    ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ≤ ∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) := by
  have hK := integral_norm_cexp_sq_mul_exp_neg_sum_norm_sq z
  set μ : Measure (ι → ℂ) := ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume
  have hc := hF.continuous
  set f : (ι → ℂ) → ℝ := fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
  set g : (ι → ℂ) → ℝ := fun w ↦
    ‖cexp (∑ i, conj (w i) * z i)‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
  have hsq (a : ℝ) (w : ι → ℂ) : (a * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) ^ 2 =
      a ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
    simpa only [f, hsq] using
      (integrable_norm_sq_mul_exp_neg_sum_norm_sq hF h1).smul_measure ENNReal.ofReal_ne_top
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
    simp only [g, hsq]
    exact Integrable.of_integral_ne_zero (hK ▸ (Real.exp_pos _).ne')
  -- `|F(z)| ≤ ∫ f g dμ` by the reproducing formula.
  have hle : ‖F z‖ ≤ ∫ w, f w * g w ∂μ := by
    nth_rewrite 1 [← integral_mul_cexp_reproducing hF h1 z]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun w ↦ ?_))
    simp only [f, g, norm_mul, ← ofReal_pow, ← ofReal_sum, ← ofReal_neg, norm_exp_ofReal]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  have hCS := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
    (sq_integral_mul_le_integral_sq_mul_integral_sq hf hg)
  simp only [f, g, hsq, hK] at hCS
  calc ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)
      ≤ (∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2) ∂μ) * Real.exp (∑ i, ‖z i‖ ^ 2) *
          Real.exp (-∑ i, ‖z i‖ ^ 2) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- *Point evaluations are bounded on the Gaussian $`L^2` space of entire functions.* Let {lean}`F`
be an entire function on $`\iota \to \mathbb{C}` with $`|F(w)|^2 \exp(-|w|^2)` integrable, where
$`|w|^2 = \sum_i \|w(i)\|^2`. Then for every {lean}`z`,
$`|F(z)|^2 \exp(-|z|^2) \le \int |F(w)|^2 \exp(-|w|^2) \, d\mu(w)` for the measure
$`\mu = \pi^{-N} dw`, $`N` = {name}`Fintype.card` $`\iota`. -/
theorem norm_sq_mul_exp_neg_sum_norm_sq_le_integral {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2))
    (z : ι → ℂ) :
    ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ≤ ∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) := by
  -- The bound holds for the dilations `F (r • ·)` with `0 < r < 1`; let `r → 1`.
  have hlim : Tendsto (fun r : ℝ ↦ ‖F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (𝓝[<] 1)
      (𝓝 (‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2))) := by
    have h : ContinuousAt (fun r : ℝ ↦ ‖F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) 1 := by
      have := hF.continuous
      fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_smul_measure]
  refine le_of_tendsto_of_tendsto hlim
    ((tendsto_integral_norm_comp_smul_sq_mul_exp h2).const_smul _)
    (eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun r hr ↦ ?_)
  have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
  simpa only [integral_smul_measure] using norm_sq_mul_exp_le_integral_of_integrable
    (F := fun w ↦ F (r • w)) (hF.comp (differentiable_id.const_smul r))
    (integrable_norm_comp_smul_mul_exp_neg_sum_norm_sq_div_two h2 hr1) z

end TauCeti
