/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Basic
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Subinterval.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirac Plancherel identity of a subinterval

Write $`a_{s\to t}` for the transmission coefficient of the translated potential $`q(s + \cdot)` at
time $`t - s`. The finite-time Plancherel identity on the subinterval reads
$`\int \log |a_{s\to t}(x)| \, dx = \frac{\pi}{2} \int_s^t |q|^2`
({forward}`TauCeti.integral_log_norm_diracScatteringA_comp_add`); its cut-off form for the potential
$`q 1_{(s, t)}` is {forward}`TauCeti.integral_log_norm_diracScatteringA_indicator_Ioo`.

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §9.
-/

public section

open Complex MeasureTheory Set
open scoped Interval ENNReal

namespace TauCeti

variable {q : ℝ → ℂ} {s t : ℝ}

/-- *The Plancherel identity of a subinterval.* For {lean}`q` square integrable on $`[s, t]`, the
transmission coefficient $`a_{s\to t}` of the translated potential satisfies
$`\int \log |a_{s\to t}(x)| \, dx = \frac{\pi}{2} \int_s^t |q|^2`. -/
theorem integral_log_norm_diracScatteringA_comp_add
    (hq : MemLp q 2 (volume.restrict (Icc s t))) (hst : s ≤ t) :
    ∫ x : ℝ, Real.log ‖diracScatteringA (fun u ↦ q (s + u)) (t - s) x‖ =
      Real.pi / 2 * ∫ r in s..t, ‖q r‖ ^ 2 := by
  have hq' := hq.comp_add_left_restrict_Icc s
  rw [sub_self] at hq'
  rw [integral_log_norm_diracScatteringA hq' (sub_nonneg.mpr hst),
    intervalIntegral.integral_comp_add_left (fun r ↦ ‖q r‖ ^ 2) s]
  simp

/-- *The Plancherel identity of a subinterval, cut-off form.* For $`0 \le s \le t` and {lean}`q`
square integrable on $`[s, t]`, the potential $`q 1_{(s, t)}` satisfies
$`\int \log |a(t, x)| \, dx = \frac{\pi}{2} \int_s^t |q|^2`. -/
theorem integral_log_norm_diracScatteringA_indicator_Ioo
    (hq : MemLp q 2 (volume.restrict (Icc s t))) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x : ℝ, Real.log ‖diracScatteringA ((Ioo s t).indicator q) t x‖ =
      Real.pi / 2 * ∫ r in s..t, ‖q r‖ ^ 2 := by
  have hqI : IntegrableOn q (Icc s t) := hq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp_rw [fun x : ℝ ↦ (diracScatteringA_and_B_indicator_Ioo hqI hs hst (x : ℂ)).1]
  exact integral_log_norm_diracScatteringA_comp_add hq hst

end TauCeti
