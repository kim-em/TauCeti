/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Scale invariance of Leray's lower bound on the blow-up rate

If $`u` solves the Navier–Stokes equations, so does
$`u_\lambda(t, x) = \lambda u(\lambda^2 t, \lambda x)` for every $`\lambda > 0`, and if $`u` blows
up at $`T^*`, then $`u_\lambda` blows up at $`T^* / \lambda^2`. In dimension three
$`\|\nabla u_\lambda(t)\|_2 = \lambda^{1/2} \|\nabla u(\lambda^2 t)\|_2`
({name (scope := "TauCeti.Examples.Analysis.PDE.Incompressible.FujitaKato")}`TauCeti.eHomogeneousSobolevNorm_one_rpow_smul_dilateLp`,
in {module -checked}`TauCeti.Examples.Analysis.PDE.Incompressible.FujitaKato`). So Leray's lower
bound $`\|\nabla u(t)\|_2 \ge c \nu^{3/4} (T^* - t)^{-1/4}`
({name (scope := "TauCeti.Analysis.PDE.Incompressible.BlowUpRate")}`TauCeti.exists_mul_rpow_le_sqrt_gradientForm`)
is invariant under the scaling exactly when
$`(T^* / \lambda^2 - t)^{-1/4} = \lambda^{1/2} (T^* - \lambda^2 t)^{-1/4}`, which is checked here
({forward}`TauCeti.div_sq_sub_rpow_neg_quarter`).
-/

public section

namespace TauCeti

/-- *The time factor of Leray's bound under parabolic scaling.* For $`\lambda > 0` and
$`\lambda^2 t < T`, $`(T / \lambda^2 - t)^{-1/4} = \lambda^{1/2} (T - \lambda^2 t)^{-1/4}`. -/
theorem div_sq_sub_rpow_neg_quarter {l T t : ℝ} (hl : 0 < l) (h : l ^ 2 * t < T) :
    (T / l ^ 2 - t) ^ (-(1 / 4) : ℝ) = l ^ (1 / 2 : ℝ) * (T - l ^ 2 * t) ^ (-(1 / 4) : ℝ) := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hl4 : (l ^ 2) ^ (-(1 / 4) : ℝ) = (l ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_neg hl.le]
    norm_num
  rw [show T / l ^ 2 - t = (T - l ^ 2 * t) / l ^ 2 by
      rw [sub_div, mul_div_cancel_left₀ t hl2.ne'],
    Real.div_rpow (sub_nonneg.2 h.le) hl2.le, hl4, div_inv_eq_mul, mul_comm]

end TauCeti
