/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for integral curves of log-Lipschitz fields

These computations fix the conventions of {module}`TauCeti.Analysis.ODE.Gronwall.LogLipschitz`,
where the modulus is $`\mathcal{l}(r) = r(1 - \log r)` on $`[0, 1]`.

* *Osgood's condition.* $`\int_0^1 dr / \ell(r) = \infty`: the function
  $`r \mapsto (r (1 - \log r))^{-1}` is not integrable on $`[0, 1]`
  ({name (scope := "TauCeti.Analysis.SpecialFunctions.Integrability.Log")}`TauCeti.not_intervalIntegrable_mul_one_sub_log_inv`,
  in {module -checked}`TauCeti.Analysis.SpecialFunctions.Integrability.Log`). This is what makes
  integral curves unique ({name}`IsIntegralCurveOn.eqOn_Icc_of_logLipschitz`).
* *Non-uniqueness without it.* The field $`x \mapsto \sqrt{|}x|` on $`\mathbb{R}` has, for
  $`t \ge 0`, the two integral curves $`0` and $`t \mapsto t^2 / 4` from $`0`
  ({forward}`TauCeti.Examples.LogLipschitz.isIntegralCurveOn_sq_div_four`), so it is not
  log-Lipschitz at small scales for any constant
  ({forward}`TauCeti.Examples.LogLipschitz.not_forall_dist_sqrt_abs_le`).
* *The Hölder exponent.* For $`r_0 > 0`, $`r(t) = r_0 ^ {\exp(-C t)}` solves $`r' = -C r \log r`
  with $`r(0) = r_0` ({forward}`TauCeti.Examples.LogLipschitz.hasDerivAt_rpow_exp_neg_mul`). For
  $`\rho = B / e`, the comparison equation $`B' = C B (1 - \log B)` behind
  {name}`IsIntegralCurveOn.dist_le_exp_mul_dist_rpow` is $`\rho' = -C \rho \log \rho`, so the
  exponent $`\exp(-C(t))` of the Hölder estimate is this one.
-/

public section

open Set Real
open scoped NNReal

namespace TauCeti.Examples.LogLipschitz

/-- $`t \mapsto t^2 / 4` is an integral curve of $`x \mapsto \sqrt{|}x|` for $`t \ge 0`, starting at
$`0`. -/
theorem isIntegralCurveOn_sq_div_four :
    IsIntegralCurveOn (fun t : ℝ ↦ t ^ 2 / 4) (fun _ x ↦ √|x|) (Ici 0) := by
  unfold IsIntegralCurveOn
  intro t ht
  have hsq : t ^ 2 / 4 = (t / 2) ^ 2 := by ring
  have h : √|t ^ 2 / 4| = t / 2 := by
    rw [hsq, abs_of_nonneg (by positivity), sqrt_sq (by linarith [mem_Ici.1 ht])]
  beta_reduce
  rw [h]
  convert ((hasDerivAt_pow 2 t).div_const 4).hasDerivWithinAt using 1
  ring

/-- *Non-uniqueness for a non-Osgood field.* The field $`x \mapsto \sqrt{|}x|` has, on $`[0, 1]`,
the two distinct integral curves $`0` and $`t \mapsto t^2 / 4` from $`0`, so by
{name}`IsIntegralCurveOn.eqOn_Icc_of_logLipschitz` it is not log-Lipschitz at small scales for any
constant {lean}`C`. -/
theorem not_forall_dist_sqrt_abs_le (C : ℝ≥0) :
    ¬∀ p q : ℝ, dist p q ≤ 1 → dist √|p| √|q| ≤ C * (dist p q * (1 - log (dist p q))) := by
  intro hv
  have hzero : IsIntegralCurveOn (fun _ ↦ (0 : ℝ)) (fun _ x ↦ √|x|) (Icc 0 1) :=
    (isIntegralCurve_const fun _ ↦ by simp).isIntegralCurveOn _
  have h := (isIntegralCurveOn_sq_div_four.mono Icc_subset_Ici_self).eqOn_Icc_of_logLipschitz
    hzero (fun _ _ ↦ hv _ _) (left_mem_Icc.2 zero_le_one) (by simp) (right_mem_Icc.2 zero_le_one)
  norm_num at h

/-- *The Hölder exponent.* For $`r_0 > 0`, $`r(t) = r_0 ^ {\exp(-C t)}` solves $`r' = -C r \log r`,
with $`r(0) = r_0`. -/
theorem hasDerivAt_rpow_exp_neg_mul {r₀ : ℝ} (hr₀ : 0 < r₀) (C t : ℝ) :
    HasDerivAt (fun t ↦ r₀ ^ exp (-(C * t)))
      (-C * r₀ ^ exp (-(C * t)) * log (r₀ ^ exp (-(C * t)))) t := by
  have h0 : HasDerivAt (fun t ↦ -(C * t)) (-C) t := by
    simpa only [neg_mul] using hasDerivAt_const_mul (x := t) (-C)
  convert h0.exp.const_rpow hr₀ using 1
  rw [log_rpow hr₀]
  ring

end TauCeti.Examples.LogLipschitz
