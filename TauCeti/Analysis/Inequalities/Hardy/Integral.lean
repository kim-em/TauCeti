/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import scripts.DocRoles

set_option doc.verso true

/-!
# Hardy's integral inequalities for derivatives

Hardy's inequalities with power weights ({name}`TauCeti.hardy_rpow_weight_le` and
{name}`TauCeti.hardy_tail_rpow_weight_le`, for $`p \ge 1` and a real $`\varepsilon`)

* $`\int_0^\infty \left(\int_0^x f\right)^p x^{p(\varepsilon - 1)}\,dx \le (1 - 1/p - \varepsilon)^{-p} \int_0^\infty f^p x^{\varepsilon p}\,dx`
  if $`\varepsilon < 1 - 1/p`,
* $`\int_0^\infty \left(\int_x^\infty f\right)^p x^{p(\varepsilon - 1)}\,dx \le (\varepsilon - 1 + 1/p)^{-p} \int_0^\infty f^p x^{\varepsilon p}\,dx`
  if $`\varepsilon > 1 - 1/p`,

give, at $`\varepsilon = 0` and $`\varepsilon = 1` and applied to the derivative of a function, the
inequalities

* $`\int_0^\infty (\|F(x)\|/x)^p\,dx \le (p/(p - 1))^p \int_0^\infty \|F'\|^p` for $`p > 1` and $`F`
  absolutely continuous on every compact subinterval of $`(0, \infty)` with $`F(x) \to 0` as
  $`x \to 0^+`;
* $`\int_0^\infty \|G\|^p \le p^p \int_0^\infty \|x G'\|^p` for $`p \ge 1` and $`G` absolutely
  continuous on every compact subinterval of $`(0, \infty)` with $`G(x) \to 0` as $`x \to \infty`,

for functions valued in a finite-dimensional real normed space.

## Main results

* {forward}`TauCeti.hardy_deriv_le`: Hardy's inequality for a function vanishing at $`0^+` and its
  derivative.
* {forward}`TauCeti.hardy_deriv_tail_le`: the companion inequality for a function vanishing at
  $`\infty`.

## Method

The fundamental theorem of calculus for absolutely continuous functions gives
$`\|F(x)\| \le \int_0^x \|F'\|` and $`\|G(x)\| \le \int_x^\infty \|G'\|` in the limit
({name}`TauCeti.eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT` and
{name}`TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop`), and the weighted inequalities with
$`\varepsilon = 0` and $`\varepsilon = 1` conclude.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, _Inequalities_, Cambridge University Press, 1934,
  Theorems 327, 328 and 330, pp. 240–246.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, _The Analysis and Geometry of Hardy's Inequality_,
  Universitext, Springer, 2015, Theorem 1.2.1, p. 3, and Corollary 1.2.2, p. 5.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- *Hardy's inequality for a function vanishing at $`0^+`* (Balinsky–Evans–Lewis, Corollary 1.2.2,
(1.2.4); Hardy–Littlewood–Pólya, Theorem 327): for $`p > 1` and {lean}`F` absolutely continuous on
every compact subinterval of $`(0, \infty)` with $`F(x) \to 0` as $`x \to 0^+`,
$`\int_0^\infty (\|F(x)\| / x)^p\,dx \le (p / (p - 1))^p \int_0^\infty \|F'(x)\|^p\,dx`. -/
theorem hardy_deriv_le {p : ℝ} (hp : 1 < p) {F : ℝ → E}
    (hF : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hF0 : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    ∫⁻ x in Ioi 0, (‖F x‖ₑ / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, ‖deriv F x‖ₑ ^ p := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
    (hardy_le hp (f := fun t ↦ ‖deriv F t‖ₑ) (aestronglyMeasurable_deriv F _).eNorm)
  gcongr
  exact eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT hx (fun a ha ↦ hF a x ha.1 ha.2.le) hF0

/-- *Hardy's inequality for a function vanishing at $`\infty`* (Balinsky–Evans–Lewis, Corollary
1.2.2, (1.2.5); Hardy–Littlewood–Pólya, Theorem 328): for $`p \ge 1` and {lean}`G` absolutely
continuous on every compact subinterval of $`(0, \infty)` with $`G(x) \to 0` as $`x \to \infty`,
$`\int_0^\infty \|G(x)\|^p\,dx \le p^p \int_0^\infty \|x G'(x)\|^p\,dx`. -/
theorem hardy_deriv_tail_le {p : ℝ} (hp : 1 ≤ p) {G : ℝ → E}
    (hG : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval G a b)
    (hG0 : Tendsto G atTop (𝓝 0)) :
    ∫⁻ x in Ioi 0, ‖G x‖ₑ ^ p ≤ ENNReal.ofReal (p ^ p) * ∫⁻ x in Ioi 0, ‖x • deriv G x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := hardy_tail_rpow_weight_le hp (ε := 1) (by linarith [inv_pos.2 hp0])
    (f := fun t ↦ ‖deriv G t‖ₑ) (aestronglyMeasurable_deriv G _).eNorm
  simp only [sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul,
    zero_add, Real.rpow_neg_eq_inv_rpow, inv_inv] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) (h.trans_eq ?_)
  · gcongr
    exact eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop (fun b hb ↦ hG x b hx hb) hG0
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg hx.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hx.le hp0.le, mul_comm]

end Deriv

end TauCeti
