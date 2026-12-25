/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Basic
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp

import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Contour.Argument.Principle

set_option doc.verso true

/-!
# The ceiling of the boundary contour maps to a $`q`-circle

Under the level-one $`q`-parameter $`q_1(z) = \exp(2\pi i z)` ({name}`Function.Periodic.qParam`
with period $`1`), the truncation ceiling of the fundamental-domain boundary — the horizontal
from $`-1/2 + Hi` to $`1/2 + Hi` — traces the circle of radius $`e^{-2\pi H}` about the
origin, traversed once counterclockwise. This is the change of variables that turns the ceiling
contour integral of the logarithmic derivative of a level-one form into a $`q`-circle integral
of its cusp function, whose value is $`2\pi i` times the order at the cusp.

## Main declarations

* {forward}`TauCeti.ModularForm.fdBoundaryQRadius`: the radius $`e^{-2\pi H}` of the ceiling's
  $`q`-circle, with {forward}`TauCeti.ModularForm.fdBoundaryQRadius_def`,
  {forward}`TauCeti.ModularForm.fdBoundaryQRadius_pos`, and
  {forward}`TauCeti.ModularForm.fdBoundaryQRadius_lt_one`.
* {forward}`TauCeti.ModularForm.qParam_fdBoundarySegment5`: the ceiling parametrizes the
  $`q`-circle.
* {forward}`TauCeti.ModularForm.circleIntegral_logDeriv_cuspFunction`: the $`q`-circle integral
  of the cusp function's logarithmic derivative is $`2\pi i` times the cusp order.

## References

* [AINTLIB (LeanModularForms)](https://github.com/CBirkbeck/AINTLIB) — the valence-formula
  development ([ForMathlib/ValenceFormula/PVChain/Seg5CuspIntegral.lean][Seg5CuspIntegral])
  this file ports onto the current Mathlib pin.

[Seg5CuspIntegral]: https://github.com/CBirkbeck/AINTLIB/blob/c3bc9bfafaf32cf281da174a7ec287c1e56acc99/projects/LeanModularForms/LeanModularForms/ForMathlib/ValenceFormula/PVChain/Seg5CuspIntegral.lean
-/

public section

open Complex Filter Function MeasureTheory Set Topology UpperHalfPlane

open scoped ModularForm MatrixGroups Modular Real UpperHalfPlane

namespace TauCeti

namespace ModularForm

/-- The radius of the $`q`-image of the truncation ceiling of the boundary contour at
height {lean}`H`. Sealed as a definition so the ceiling bridge, the cusp-function circle
integral, and the radius bounds all speak about one constant. -/
noncomputable def fdBoundaryQRadius (H : ℝ) : ℝ := Real.exp (-2 * Real.pi * H)

/-- The defining equation of the $`q`-circle radius, in the normal form of
{name}`Function.Periodic.norm_qParam`. -/
lemma fdBoundaryQRadius_def (H : ℝ) :
    fdBoundaryQRadius H = Real.exp (-2 * Real.pi * H) := by
  unfold fdBoundaryQRadius
  rfl

/-- The $`q`-circle radius is positive. -/
lemma fdBoundaryQRadius_pos (H : ℝ) : 0 < fdBoundaryQRadius H := by
  simpa only [fdBoundaryQRadius_def] using Real.exp_pos (-2 * Real.pi * H)

/-- The $`q`-circle radius is less than one for a positive truncation height. -/
lemma fdBoundaryQRadius_lt_one {H : ℝ} (hH : 0 < H) : fdBoundaryQRadius H < 1 := by
  rw [fdBoundaryQRadius_def, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

/-- Under the level-one $`q`-parameter, the ceiling of the boundary contour traces the
$`q`-circle of radius $`e^{-2\pi H}`: the segment parameter $`t \in [4, 5]` becomes the angle
$`2\pi(t - 9/2)`, sweeping $`[-\pi, \pi]` once counterclockwise. -/
theorem qParam_fdBoundarySegment5 (H t : ℝ) :
    Periodic.qParam (1 : ℝ) (fdBoundarySegment5 H t) =
      circleMap 0 (fdBoundaryQRadius H) (2 * Real.pi * (t - 9 / 2)) := by
  have hz : fdBoundarySegment5 H t = ((t - 9 / 2 : ℝ) : ℂ) + H * Complex.I := by
    rw [fdBoundarySegment5_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      Complex.real_smul]
    push_cast
    ring
  have hexp : 2 * ↑Real.pi * Complex.I * (((t - 9 / 2 : ℝ) : ℂ) + ↑H * Complex.I) /
      ((1 : ℝ) : ℂ) = ↑(-2 * Real.pi * H) + ↑(2 * Real.pi * (t - 9 / 2)) * Complex.I := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * H) * Complex.I_sq
  rw [hz, Periodic.qParam, fdBoundaryQRadius_def, circleMap_zero, hexp, Complex.exp_add,
    Complex.ofReal_exp]


/-- The $`q`-circle integral of the logarithmic derivative of the cusp function is $`2\pi i`
times the $`q`-expansion order at the cusp: the cusp function is analytic on the closed
$`q`-disc and vanishes there at most at the origin, so the argument principle localizes
the order contribution to the origin — the cusp order, which is $`0` when the cusp
function does not vanish there. The order is finite because a cusp function vanishing
identically near $`0` would also vanish somewhere on the punctured disc. -/
theorem circleIntegral_logDeriv_cuspFunction {g : UpperHalfPlane → ℂ} {H : ℝ}
    (hga : ∀ q ∈ Metric.closedBall (0 : ℂ) (fdBoundaryQRadius H),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 g) q)
    (hgz : ∀ q ∈ Metric.closedBall (0 : ℂ) (fdBoundaryQRadius H), q ≠ 0 →
      UpperHalfPlane.cuspFunction 1 g q ≠ 0) :
    circleIntegral (logDeriv (UpperHalfPlane.cuspFunction 1 g)) 0 (fdBoundaryQRadius H) =
      2 * Real.pi * Complex.I * qExpansionOrderAtCusp 1 g := by
  have hR := fdBoundaryQRadius_pos H
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (fdBoundaryQRadius H) :=
    Metric.mem_closedBall_self hR.le
  have hfin : analyticOrderAt (UpperHalfPlane.cuspFunction 1 g) 0 ≠ ⊤ :=
    TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero hR
      (fun z hz hz0 => hgz z (Metric.ball_subset_closedBall hz) hz0)
  have hmer : MeromorphicOn (UpperHalfPlane.cuspFunction 1 g)
      (Metric.closedBall 0 (fdBoundaryQRadius H)) := fun q hq => (hga q hq).meromorphicAt
  have honly : ∀ z ∈ Metric.closedBall (0 : ℂ) (fdBoundaryQRadius H),
      meromorphicOrderAt (UpperHalfPlane.cuspFunction 1 g) z ≠ 0 → z = 0 := by
    intro z hz hord
    by_contra hz0
    refine hord ?_
    rw [(hga z hz).meromorphicOrderAt_eq,
      (hga z hz).analyticOrderAt_eq_zero.mpr (hgz z hz hz0)]
    rfl
  have hn : meromorphicOrderAt (UpperHalfPlane.cuspFunction 1 g) 0 =
      ((qExpansionOrderAtCusp 1 g : ℤ) : WithTop ℤ) := by
    rw [(hga 0 h0).meromorphicOrderAt_eq,
      qExpansionOrderAtCusp_eq_analyticOrderAt (hga 0 h0)]
    lift analyticOrderAt (UpperHalfPlane.cuspFunction 1 g) 0 to ℕ using hfin with n hnn
    simp
  have key := Contour.argumentPrinciple_local hR hmer honly hn
  rw [key]

/-- Above a threshold height, the cusp function is nonvanishing on the punctured contour $`q`-disk:
{name}`cuspFunction_eventually_ne_zero` gives non-vanishing on _some_ punctured neighbourhood of
$`0`, while the contour needs it on the disc of radius
$`\operatorname{fdBoundaryQRadius}(H) = \exp(-2\pi H)` — that radius shrinks as $`H` grows, so the
disc sits inside the neighbourhood exactly above a threshold. The threshold device follows the
source's general valence-formula lemma for $`S` in the file ForMathlib/ValenceFormula.lean of
AINTLIB. -/
theorem exists_threshold_cuspFunction_ne_zero {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    [ModularFormClass F 𝒮ℒ k] {f : F}
    (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ q ∈ Metric.closedBall (0 : ℂ) (fdBoundaryQRadius H), q ≠ 0 →
        cuspFunction 1 ⇑f q ≠ 0 := by
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      (cuspFunction_eventually_ne_zero (f := f) one_pos one_mem_strictPeriods_SL hf))
  refine ⟨(Real.log ε⁻¹ + 1) / (2 * Real.pi), fun H hH q hq hq0 ↦ hne ?_ hq0⟩
  have hlog : 1 - Real.log ε ≤ 2 * Real.pi * H := by
    linarith [Real.log_inv ε, (div_le_iff₀ (by positivity)).mp hH]
  have hlt : fdBoundaryQRadius H < ε := by
    rw [fdBoundaryQRadius_def, ← Real.exp_log hε, Real.exp_lt_exp]
    linarith
  simpa using (mem_closedBall_zero_iff.mp hq).trans_lt hlt

/-- The cusp function of a level-one modular form is analytic on the closed {lean}`q`-disk of the
contour: it is differentiable on the unit ball, and the disk's radius $`\exp(-2\pi H)` stays
below $`1`. -/
theorem analyticAt_cuspFunction_of_mem_closedBall {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    [ModularFormClass F 𝒮ℒ k] (f : F)
    {H : ℝ} (hH : 0 < H) :
    ∀ q ∈ Metric.closedBall (0 : ℂ) (fdBoundaryQRadius H),
      AnalyticAt ℂ (cuspFunction 1 ⇑f) q := by
  have hper : Periodic (⇑f ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  exact fun q hq => (differentiableOn_cuspFunction_ball one_pos hper (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f)).analyticAt <|
      Metric.isOpen_ball.mem_nhds <| mem_ball_zero_iff.mpr <|
        (mem_closedBall_zero_iff.mp hq).trans_lt (fdBoundaryQRadius_lt_one hH)

end ModularForm

end TauCeti

end
