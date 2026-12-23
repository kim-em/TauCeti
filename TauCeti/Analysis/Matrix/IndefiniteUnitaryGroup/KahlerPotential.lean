/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.NegLogOneSubNormSq
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kähler metric of the ball is invariant under $`U(1, n)`

The invariant Kähler form of complex hyperbolic space on the open unit ball $`B` of $`\mathbb{C}^n`
is $`\omega = -i \partial\bar\partial \log(1 - \|w\|^2)`: its Hermitian metric is the Levi form of
the potential $`-\log(1 - \|w\|^2)`, computed in closed form in
{name}`TauCeti.leviForm_neg_log_one_sub_norm_sq_apply`.

An element $`g = [[a, b^T], [c, D]]` of $`U(1, n)` acts on $`B` by the fractional linear map
$`\operatorname{ballMap}(g, w) = (c + D(w)) / (a + b^T(w))`, and the transformation rule
$`1 - \|g \cdot w\|^2 = (1 - \|w\|^2) / \|a + b^T w\|^2` shows that the pullback of the potential
differs from the potential by $`\log \|a + b^T w\|^2`, which is pluriharmonic because $`a + b^T w`
is holomorphic and does not vanish on $`B`. Since the Levi form transforms as a Hermitian form under
holomorphic maps, the metric is invariant: $`\omega` is $`U(1, n)`-invariant.

## Main results

* {forward}`Matrix.GeneralLinearGroup.log_one_sub_norm_ballMap_sq`: the transformation rule
  $`\log(1 - \|g \cdot w\|^2) = \log(1 - \|w\|^2) - \log \|a + b^T w\|^2` on the open ball.
* {forward}`Matrix.GeneralLinearGroup.leviForm_neg_log_one_sub_norm_sq_ballMap`: the Levi form of
  $`-\log(1 - \|w\|^2)` is invariant under the maps of $`U(1, n)`.

## References

* W. M. Goldman, _Complex Hyperbolic Geometry_, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Metric Filter Topology TauCeti TauCeti.Matrix

namespace Matrix.GeneralLinearGroup

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- *The transformation rule of the Kähler potential*: for $`g \in U(1, q)` and {lean}`w` in the
open unit ball, $`\log(1 - \|g \cdot w\|^2) = \log(1 - \|w\|^2) - \log \|a + b^T w\|^2`. -/
theorem log_one_sub_norm_ballMap_sq {𝕜 : Type*} [RCLike 𝕜] {g : GL (Fin 1 ⊕ q) 𝕜}
    {w : EuclideanSpace 𝕜 q} (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hw : ‖w‖ < 1) :
    Real.log (1 - ‖ballMap g w‖ ^ 2) =
      Real.log (1 - ‖w‖ ^ 2) - Real.log (‖ballMapDenom g w‖ ^ 2) := by
  have hd := ballMapDenom_ne_zero hg hw.le
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [one_sub_norm_ballMap_sq hg hd, Real.log_div hpos.ne' (by positivity)]

variable {g : GL (Fin 1 ⊕ q) ℂ} {w : EuclideanSpace ℂ q}

/-- *The Kähler metric of the ball is $`U(1, q)`-invariant.* For $`g \in U(1, q)` and {lean}`w` in
the open unit ball, the Levi form of the potential $`-\log(1 - \|z\|^2)` at $`g \cdot w`, evaluated
on the images of {lean}`v` and {lean}`v'` under the derivative of {lean}`g` at {lean}`w`, is its
Levi form at {lean}`w` evaluated on {lean}`v` and {lean}`v'`. -/
theorem leviForm_neg_log_one_sub_norm_sq_ballMap (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q ℂ)
    (hw : ‖w‖ < 1) (v v' : EuclideanSpace ℂ q) :
    leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) (ballMap g w) (fderiv ℂ (ballMap g) w v)
        (fderiv ℂ (ballMap g) w v') =
      leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) w v v' := by
  have hd := ballMapDenom_ne_zero hg hw.le
  have hpot {z : EuclideanSpace ℂ q} (hz : ‖z‖ < 1) :
      ContDiffAt ℝ 2 (fun z : EuclideanSpace ℂ q ↦ -Real.log (1 - ‖z‖ ^ 2)) z :=
    contDiffAt_neg_log_one_sub_norm_sq ℂ contDiffAt_id hz
  -- On the ball, the pulled-back potential is the potential plus `log ‖a + bᵀ z‖²`.
  have heq : (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) ∘ ballMap g =ᶠ[𝓝 w]
      (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) + fun z ↦ Real.log (‖ballMapDenom g z‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with z hz
    simp only [Function.comp_apply, Pi.add_apply,
      log_one_sub_norm_ballMap_sq hg (mem_ball_zero_iff.1 hz)]
    ring
  exact leviForm_comp_apply_of_eventuallyEq_add_log_norm_sq
    (hpot ((norm_ballMap_lt_one_iff hg hd).2 hw)) (contDiffAt_ballMap hd) (hpot hw)
    (contDiff_ballMapDenom g).contDiffAt hd heq v v'

end Matrix.GeneralLinearGroup
