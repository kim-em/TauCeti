/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Schwarz lemma at the cusp

A periodic holomorphic function $`f : \mathbb{H} \to \mathbb{C}` of period $`h > 0` that converges
to a cusp value $`c` at $`i\infty` and satisfies a global bound $`\|f z - c\| \le M` obeys the
quantitative exponential decay bound
$`\|f(\tau) - c\| \le M \exp\left(-\frac{2 \pi \operatorname{Im}(\tau)}{h}\right)`
({forward}`TauCeti.UpperHalfPlane.norm_sub_le_mul_exp_of_periodic`).

This upgrades qualitative decay at a cusp into an explicit rate in $`\operatorname{Im}(\tau)`, and
is used to bound values and locate peaks of automorphic functions away from cusps.

## Main results

* {forward}`TauCeti.UpperHalfPlane.norm_sub_le_mul_exp_of_periodic`: Schwarz lemma at the cusp for
  any period $`h > 0`, arbitrary cusp limit $`c : \mathbb{C}`, and any $`\tau : \mathbb{H}`.

## Attribution

Adapted from the source's lemma New.Rows.norm\_I\_le\_of\_periodic in
the source file src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
arbitrary period $`h > 0`, arbitrary cusp limit $`c : \mathbb{C}`, and arbitrary point
$`\tau : \mathbb{H}`.
-/

public section

open _root_.UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- *Schwarz lemma at the cusp.* A holomorphic function $`f : \mathbb{H} \to \mathbb{C}` of period
$`h > 0` tending to $`c : \mathbb{C}` along {name}`atImInfty` and satisfying $`\|f z - c\| \le M`
for all $`z : \mathbb{H}` obeys {lean}`‖f τ - c‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h))` for
every $`\tau : \mathbb{H}`. -/
theorem norm_sub_le_mul_exp_of_periodic {f : ℍ → ℂ} {h M : ℝ} {c : ℂ} (hh : 0 < h)
    (hf_per : Function.Periodic (f ∘ ofComplex) h)
    (hf_hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f)
    (hf_lim : Filter.Tendsto f atImInfty (nhds c)) (hf_bdd : ∀ z : ℍ, ‖f z - c‖ ≤ M) (τ : ℍ) :
    ‖f τ - c‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h)) := by
  have hf_bdd_im : IsBoundedAtImInfty f := by
    simpa only [IsBoundedAtImInfty, Filter.BoundedAtFilter, Pi.one_def] using hf_lim.isBigO_one ℝ
  have hdiff : DifferentiableOn ℂ (cuspFunction h f) (Metric.ball 0 1) :=
    differentiableOn_cuspFunction_ball hh hf_per hf_hol hf_bdd_im
  have hzero : cuspFunction h f 0 = c := by
    rw [cuspFunction_apply_zero hh (hdiff.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hf_per,
      valueAtInfty, hf_lim.limUnder_eq]
  have hmaps : Set.MapsTo (cuspFunction h f) (Metric.ball 0 1)
      (Metric.closedBall (cuspFunction h f 0) M) := fun q _ ↦ by
    rcases ne_or_eq q 0 with hq | rfl
    · rw [hzero, Metric.mem_closedBall, dist_eq_norm, cuspFunction_of_ne_zero hq f]
      exact hf_bdd (ofComplex (Function.Periodic.invQParam h q))
    · exact Metric.mem_closedBall_self ((norm_nonneg _).trans (hf_bdd τ))
  have hdist : dist (cuspFunction h f (Function.Periodic.qParam h τ))
        (cuspFunction h f 0) ≤ M / 1 * dist (Function.Periodic.qParam h τ) 0 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps
      (by simpa [Metric.mem_ball, dist_zero_right] using
        Function.Periodic.norm_qParam_lt_one hh τ.coe_im_pos)
  rw [eq_cuspFunction _ hh.ne' hf_per, hzero, dist_eq_norm] at hdist
  simpa [Function.Periodic.norm_qParam, neg_div] using hdist

end TauCeti.UpperHalfPlane
