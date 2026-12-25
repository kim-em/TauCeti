/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex exponentials of bounded integrands supported in a set of finite measure

Let $`g : X \to \mathbb{R}` be bounded by $`c` and vanish outside a set $`S` of finite measure. Then
$`\exp(z \int g \, d\mu)` is bounded in modulus by $`\exp (\|z\| c \mu(S))`, and the integrals
$`\int (\exp(z g) - 1) \, d\mu` depend continuously on $`g` under bounded almost-everywhere
convergence. These are the estimates behind the exponential formulas for integrals against Poisson
random measures.

## Main results

* {forward}`TauCeti.MeasureTheory.norm_cexp_mul_integral_le`:
  $`\|\exp(z \int g \, d\mu)\| \le \exp(\|z\| c \mu(S))`.
* {forward}`TauCeti.MeasureTheory.tendsto_integral_cexp_mul_sub_one`:
  $`\int (\exp(z g_k) - 1) \, d\mu \to \int (\exp(z g) - 1) \, d\mu` for such real $`g_k` converging
  almost everywhere to $`g`.
-/

public section

open MeasureTheory Filter Function Complex
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} {c : ℝ}

/-- The modulus of $`\exp(z \int g \, d\mu)` for {lean}`g` bounded by {lean}`c` and vanishing
outside a set {lean}`S` of finite measure is at most $`\exp (\|z\| c \mu(S))`. -/
theorem norm_cexp_mul_integral_le {g : X → ℝ} (hμS : μ S < ∞) (hg : ∀ x, |g x| ≤ c)
    (hgS : support g ⊆ S) (z : ℂ) :
    ‖cexp (z * ∫ x, g x ∂μ)‖ ≤ Real.exp (‖z‖ * c * μ.real S) := by
  rw [mul_assoc]
  refine norm_exp_mul_ofReal_le z ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    notMem_support.mp fun h ↦ hx (hgS h), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hμS fun x _ ↦ (Real.norm_eq_abs _).trans_le (hg x)

/-- If real functions $`s(i)`, uniformly bounded and vanishing outside a set {lean}`S` of finite
measure, converge almost everywhere to {lean}`f`, then $`\int (\exp(z \, s(i)) - 1) \, d\mu`
converges to $`\int (\exp(z f) - 1) \, d\mu`. -/
theorem tendsto_integral_cexp_mul_sub_one {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : X → ℝ} {s : ι → X → ℝ} (hs : ∀ i, AEStronglyMeasurable (s i) μ) (hμS : μ S < ∞)
    (hsc : ∀ i x, |s i x| ≤ c) (hsS : ∀ i, support (s i) ⊆ S)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ s i x) l (𝓝 (f x))) (z : ℂ) :
    Tendsto (fun i ↦ ∫ x, (cexp (z * s i x) - 1) ∂μ) l
      (𝓝 (∫ x, (cexp (z * f x) - 1) ∂μ)) := by
  refine tendsto_integral_of_norm_le_of_support_subset (c := Real.exp (‖z‖ * c) + 1)
    (fun i ↦ (by fun_prop : Continuous fun y : ℝ ↦ cexp (z * y) - 1).comp_aestronglyMeasurable
      (hs i)) hμS (fun i x ↦ ?_) (fun i x hx ↦ hsS i fun h ↦ hx (by simp [h])) ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    gcongr
    exact norm_exp_mul_ofReal_le z (hsc i x)
  · filter_upwards [hlim] with x hx
    exact ((((continuous_ofReal.tendsto _).const_mul z).cexp).sub_const 1).comp hx

end TauCeti.MeasureTheory
