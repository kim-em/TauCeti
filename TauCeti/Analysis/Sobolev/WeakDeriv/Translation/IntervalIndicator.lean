/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LpSeminorm.IntervalIndicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Difference quotients of the indicator of an interval

Let $`F` be a real normed space, $`c : F` and $`f = 𝟙_{(a, b)} c` the function equal to $`c` on the
open interval $`(a, b)` and to $`0` elsewhere. This file shows that, for $`a < b` and $`c \ne 0`,
$`f` has bounded $`L^1` difference quotients but no weak derivative, so that the difference-quotient
characterisation of Sobolev functions fails at the exponent $`p = 1`, whatever the fibre $`F \ne 0`.

* For $`a \le b`, the intervals $`(a, b)` and $`(a - t, b - t)` have symmetric difference of length
  $`2 \min(|t|, b - a)`
  ({name (scope := "TauCeti.MeasureTheory.Measure.Lebesgue.Basic")}`TauCeti.volume_Ioo_sub_sub_symmDiff_Ioo`);
  for $`c \ne 0` this is the set where the translate $`f (\cdot + t)` differs from $`f`. Hence
  $`\|f (\cdot + t) - f\|_{L^1} = 2 \min |t| (b - a) \|c\|`
  ({name}`TauCeti.eLpNorm_indicator_Ioo_comp_add_sub`), where both sides are $`0` if $`b \le a`.
  Every difference quotient is bounded by $`\|t^{-1} \cdot (f (\cdot + t) - f)\|_{L^1} \le 2 \|c\|`
  ({name}`TauCeti.eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_le`), with equality for
  $`0 < |t| \le b - a`. For a real indicator the upper bound is also the general translation
  estimate for functions of bounded variation
  ({name (scope := "TauCeti.Analysis.BoundedVariation.Translation")}`TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn`),
  since the variation measure of $`𝟙_{(a, b)}` has a unit atom at each endpoint
  ({name (scope := "TauCeti.Analysis.BoundedVariation.OneDimensional.Interval")}`TauCeti.Real.variationMeasure_indicator_Ioo`);
  the computation gives the exact value, for every fibre $`F`.
* For $`a \le b` and complete $`F`, the distributional derivative of $`f` is the atomic measure
  $`(\delta_a - \delta_b) c`: for every test function $`\varphi`,
  $`\int \varphi' f = (\varphi(b) - \varphi(a)) \cdot c`
  ({forward}`TauCeti.integral_lineDeriv_smul_indicator_Ioo`). If $`b < a`, $`f` and its
  distributional derivative vanish.
* If $`a < b` and $`c \ne 0`, $`f` has no weak derivative on any open set containing $`a` or $`b`
  ({forward}`TauCeti.not_hasWeakLineDerivOn_indicator_Ioo`), since a weakly differentiable function
  has no jump ({name}`TauCeti.HasWeakLineDerivOn.eq_of_ae_eq_const_of_mem`).

Together, for every nonzero real normed space $`F` there is $`f \in L^1(\mathbb{R}; F)` whose
difference quotients all have $`L^1` norm at most $`2`, but which has no weak derivative on
$`\mathbb{R}`
({forward}`TauCeti.exists_memLp_one_eLpNorm_inv_smul_comp_add_sub_le_not_hasWeakLineDerivOn`). For
$`1 < p \le \infty` and a fibre with the Radon–Nikodým property, bounded $`L^p` difference quotients
do give a weak derivative; the indicator shows that the restriction $`1 < p` is needed.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.3 and the remarks following it (the difference-quotient characterisation for
  $`1 < p \le \infty` and its failure at $`p = 1`).
* W. Arendt and M. Kreuter, _Mapping theorems for Sobolev spaces of vector-valued functions_,
  Studia Math. 240 (2018), Theorem 2.2.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Distributions

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

/-- *The distributional derivative of an interval indicator is atomic.* For $`a \le b` and every
test function {lean}`φ`, $`\int \varphi' (𝟙_{(a, b)} c) = (\varphi(b) - \varphi(a)) \cdot c`: the
distributional derivative of the function equal to {lean}`c` on $`(a, b)` and to $`0` elsewhere is
$`(\delta_a - \delta_b) c`. -/
theorem integral_lineDeriv_smul_indicator_Ioo [CompleteSpace F] {Ω : Opens ℝ} (hab : a ≤ b) (c : F)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (Ioo a b).indicator (fun _ => c) x = (φ b - φ a) • c := by
  have hφ : Differentiable ℝ (φ : ℝ → ℝ) := φ.contDiff.differentiable (by simp)
  have hφ' : Continuous (deriv (φ : ℝ → ℝ)) := φ.contDiff.continuous_deriv (by simp)
  have hind : (fun x => lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (Ioo a b).indicator (fun _ => c) x) =
      (Ioo a b).indicator fun x => deriv (φ : ℝ → ℝ) x • c := by
    ext x
    simp only [lineDeriv_one, indicator_apply]
    split_ifs <;> simp
  rw [hind, integral_indicator measurableSet_Ioo, integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ x) (hφ'.intervalIntegrable a b)]

/-- *An interval indicator has no weak derivative.* If $`a < b` and $`c \ne 0`, the function equal
to {lean}`c` on $`(a, b)` and to $`0` elsewhere has no weak derivative on any open set containing
{lean}`a` or {lean}`b`. -/
theorem not_hasWeakLineDerivOn_indicator_Ioo {Ω : Opens ℝ} (hab : a < b) {c : F} (hc : c ≠ 0)
    (hΩ : a ∈ Ω ∨ b ∈ Ω) (g : ℝ → F) :
    ¬HasWeakLineDerivOn volume Ω ((Ioo a b).indicator fun _ => c) g 1 := by
  intro h
  refine hΩ.elim
    (fun he => hc.symm (h.eq_of_ae_eq_const_of_mem he (sub_pos.2 hab) (y₀ := 0) (y₁ := c) ?_ ?_))
    (fun he => hc (h.eq_of_ae_eq_const_of_mem he (sub_pos.2 hab) (y₀ := c) (y₁ := 0) ?_ ?_))
  -- The indicator is constant on each side of the endpoint, with value `0` outside `(a, b)`.
  all_goals
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
    grind [indicator_apply]

/-- *Bounded difference quotients do not give a weak derivative in $`L^1`.* For every nonzero real
normed space {lean}`F` there is $`f \in L^1(\mathbb{R}; F)` with
$`\|t^{-1} \cdot (f (\cdot + t) - f)\|_{L^1} \le 2` for every real $`t` which has no weak derivative
on $`\mathbb{R}`: the indicator of $`(0, 1)` times a unit vector. For $`1 < p \le \infty` and a
fibre with the Radon–Nikodým property, bounded $`L^p` difference quotients do give a weak
derivative. -/
theorem exists_memLp_one_eLpNorm_inv_smul_comp_add_sub_le_not_hasWeakLineDerivOn [Nontrivial F] :
    ∃ f : ℝ → F, MemLp f 1 volume ∧
      (∀ t : ℝ, eLpNorm (fun x => t⁻¹ • (f (x + t) - f x)) 1 volume ≤ 2) ∧
      ∀ g : ℝ → F, ¬HasWeakLineDerivOn volume ⊤ f g 1 := by
  obtain ⟨c, hc⟩ := exists_norm_eq F zero_le_one
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hmem : MemLp ((Ioo (0 : ℝ) 1).indicator fun _ => c) 1 volume :=
    memLp_indicator_const 1 nullMeasurableSet_Ioo c (Or.inr (by simp))
  refine ⟨(Ioo (0 : ℝ) 1).indicator fun _ => c, hmem, fun t => ?_,
    fun g => not_hasWeakLineDerivOn_indicator_Ioo zero_lt_one hc0 (Or.inl (Opens.mem_top _)) g⟩
  have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  simpa [hc'] using eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_le (a := 0) (b := 1) c t

end TauCeti
