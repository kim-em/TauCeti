/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.FlowExistence
public import TauCeti.Analysis.Sobolev.GraphStep.ZeroAtInfty
import TauCeti.Analysis.Calculus.Morse.Energy
import TauCeti.Analysis.Calculus.Morse.Orbit.SquareIntegrable
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev moduli of connecting trajectories and the stable–unstable intersection

Let $`f` be a function on a real Hilbert space $`E` and $`\gamma` a negative gradient trajectory,
$`\gamma' = -\nabla f(\gamma)`, from a nondegenerate critical point $`p` at $`-\infty` to a
nondegenerate critical point $`q` at $`+\infty`. Morse homology describes the trajectories from $`p`
to $`q` in two ways.

* In the finite-dimensional flow model they are the points of $`W^u(p) \cap W^s(q)`, the points
  whose orbit under the negative gradient flow tends to $`p` in backward and to $`q` in forward
  time.
* In Schwarz's functional-analytic model they are the paths $`\xi \in W^{1,2}(\mathbb{R}, E)` for
  which $`\gamma + \xi` is again a negative gradient trajectory. Here $`\xi` is read through its
  continuous representative {name}`TauCeti.WeakDerivStep.toZeroAtInfty`. When $`E` is proper and
  $`\nabla f` is locally Lipschitz, this set is the zero set of the trajectory section
  {name (scope := "TauCeti.Analysis.ODE.TrajectoryOperator.Section")}`TauCeti.WeakDerivStep.boundedTrajectorySection`
  of $`-\nabla f` around $`\gamma`
  ({name (scope := "TauCeti.Analysis.ODE.TrajectoryOperator.Section")}`TauCeti.WeakDerivStep.boundedTrajectorySection_eq_zero_iff`).
  For $`C^2` functions $`f` the linearization of this section at $`\xi = 0` is the operator
  $`\xi \mapsto \xi' + \operatorname{Hess} f(\gamma) \xi`, which Schwarz shows is Fredholm when $`E`
  is finite-dimensional. This file uses none of these hypotheses.

This file identifies the two sets, through the evaluation $`\xi \mapsto \gamma 0 + \xi 0` of the
trajectory $`\gamma + \xi` at time $`0`.

*Connecting trajectories differ by a $`W^{1,2}` path.* If $`\delta` is another negative gradient
trajectory from $`p` to $`q`, then $`\delta - \gamma` is the continuous representative of a unique
element of $`W^{1,2}(\mathbb{R}, E)` ({forward}`IsIntegralCurve.existsUnique_toZeroAtInfty_eq_sub`).
Since the energy $`f(p) - f(q)` of a trajectory is finite, $`\delta - \gamma` lies in $`L^2`
({name}`IsIntegralCurve.memLp_two_sub`) and so does its derivative
$`\nabla f(\gamma) - \nabla f(\delta)` ({name}`IsIntegralCurve.memLp_two_gradient_of_tendsto`); both
estimates are in {module}`TauCeti.Analysis.Calculus.Morse.Energy`. No Lipschitz bound on the
gradient is used.

*Evaluation is a bijection.* When the gradient is globally Lipschitz, so that the negative gradient
flow $`\varphi` exists, the evaluation at time $`0` maps the set of
$`\xi \in W^{1,2}(\mathbb{R}, E)` for which $`\gamma + \xi` is a negative gradient trajectory
bijectively onto $`W^u(p) \cap W^s(q)` ({forward}`IsIntegralCurve.bijOn_add_toZeroAtInfty_zero`). It
lands there because $`\xi` vanishes at $`\pm\infty`, and it is injective because a trajectory is the
orbit of its value at time $`0`
({forward}`IsIntegralCurve.toZeroAtInfty_eq_negativeGradientFlow_sub`, which also describes the
inverse); the orbit of a point of $`W^u(p) \cap W^s(q)` is a trajectory from $`p` to $`q`, so by the
first part it is $`\gamma + \xi` for some $`\xi \in W^{1,2}(\mathbb{R}, E)`. The evaluation is the
restriction of a continuous map on $`W^{1,2}(\mathbb{R}, E)`, since the continuous representative is
bounded by the Sobolev norm.

*Evaluation is a homeomorphism.* Its inverse is continuous as well, so the two descriptions of the
trajectories agree as topological spaces ({forward}`IsIntegralCurve.sobolevModuliHomeomorph`). On
the moduli the $`W^{1,2}` distance is controlled by the $`L^2` distance, because the derivative of
$`\xi_1 - \xi_2` is the difference of the negative gradients along the trajectories
$`\gamma + \xi_1` and $`\gamma + \xi_2` ({forward}`IsIntegralCurve.norm_sub_sq_le_mul_integral`).
The $`L^2` distance of the orbits of two points of $`W^u(p) \cap W^s(q)` tends to $`0` as the points
approach each other, by the energy estimates for the tails of trajectories near nondegenerate
critical points in {module}`TauCeti.Analysis.Calculus.Morse.Orbit.SquareIntegrable`
({name}`Flow.IsNegativeGradient.tendsto_integral_norm_sub_sq`).

## Main results

* {forward}`IsIntegralCurve.existsUnique_toZeroAtInfty_eq_sub`: two negative gradient trajectories
  from $`p` to $`q` differ by a unique element of $`W^{1,2}(\mathbb{R}, E)`.
* {forward}`IsIntegralCurve.toZeroAtInfty_eq_negativeGradientFlow_sub`: if $`\gamma + \xi` is a
  negative gradient trajectory, then $`\xi` is the orbit of $`\gamma 0 + \xi 0` minus $`\gamma`.
* {forward}`IsIntegralCurve.bijOn_add_toZeroAtInfty_zero`: the evaluation at time $`0` is a
  bijection from the Sobolev moduli onto $`W^u(p) \cap W^s(q)`.
* {forward}`IsIntegralCurve.norm_sub_sq_le_mul_integral`: if $`\gamma + \xi_1` and $`\gamma + \xi_2`
  are integral curves of a $`K`-Lipschitz vector field, then
  $`\|\xi_1 - \xi_2\|^2 \le (1 + K^2) \int \|\xi_1(t) - \xi_2(t)\|^2`.
* {forward}`IsIntegralCurve.sobolevModuliHomeomorph`: the evaluation at time $`0` is a homeomorphism
  from the Sobolev moduli onto $`W^u(p) \cap W^s(q)`.

## References

* M. Schwarz, _Morse Homology_, Progress in Mathematics *111*, Birkhäuser, 1993, Chapter 2
  (the trajectories between two critical points as the zero set of a section over a Sobolev
  space of paths).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 10 (the space of paths $`\gamma + W^{1,2}(\mathbb{R}, E)` and its trajectories).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ δ : ℝ → E} {p q : E}

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

/-- *Two trajectories between nondegenerate critical points differ by a $`W^{1,2}` path.* Let
{lean}`δ` and {lean}`γ` be negative gradient trajectories of a function differentiable along both,
from a nondegenerate critical point {lean}`p` at $`-\infty` to a nondegenerate critical point
{lean}`q` at $`+\infty`. Then $`\delta - \gamma` is the continuous representative of a unique
element of $`W^{1,2}(\mathbb{R}, E)`: both the difference and its derivative
$`\nabla f(\gamma) - \nabla f(\delta)` are square integrable. The gradient need not be Lipschitz. -/
theorem existsUnique_toZeroAtInfty_eq_sub (hδ : IsIntegralCurve δ fun _ x ↦ -∇ f x)
    (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hδf : ∀ t, DifferentiableAt ℝ f (δ t))
    (hγf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hδp : Tendsto δ atBot (𝓝 p)) (hδq : Tendsto δ atTop (𝓝 q))
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    ∃! ξ : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) = δ - γ := by
  -- `δ - γ` solves `v' = g` with `g = -∇f(δ) + ∇f(γ)`, which is the trajectory equation for
  -- the zero coefficient.
  obtain ⟨ξ, -, hξ⟩ := exists_trajectoryOperator_ae_eq_of_hasDerivAt (p := 2)
    (A := fun _ ↦ 0) (AL := 0) (Lp.coeFn_zero _ _ _)
    (g := fun t ↦ -∇ f (δ t) - -∇ f (γ t)) (fun s ↦ by simpa using (hδ s).sub (hγ s))
    (hδ.memLp_two_sub hγ hδf hγf hp hq hδp hδq hγp hγq)
    ((hδ.memLp_two_gradient_of_tendsto hδf hp.contDiffAt.continuousAt hq.contDiffAt.continuousAt
      hδp hδq).neg.sub
      (hγ.memLp_two_gradient_of_tendsto hγf hp.contDiffAt.continuousAt hq.contDiffAt.continuousAt
        hγp hγq).neg)
  have hξv : ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) = δ - γ :=
    coe_toZeroAtInfty_eq_of_ae_eq _ (hδ.continuous.sub hγ.continuous) (by simpa using hξ)
  exact ⟨ξ, hξv, fun η hη ↦ toZeroAtInfty_injective ENNReal.ofNat_ne_top
    (DFunLike.coe_injective (hη.trans hξv.symm))⟩

/-- Adding a $`W^{1,2}` path to a path tending to {lean}`r` along a filter {lean}`l` at infinity
gives a path tending to {lean}`r` along {lean}`l`. -/
private theorem tendsto_add_toZeroAtInfty {l : Filter ℝ} {r : E} (hl : l ≤ cocompact ℝ)
    (hγr : Tendsto γ l (𝓝 r))
    (ξ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Tendsto (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)) l (𝓝 r) := by
  have h := hγr.add ((zero_at_infty (toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)).mono_left hl)
  rwa [add_zero] at h

variable {K : ℝ≥0}

/-- *A point of the Sobolev moduli is an orbit minus the reference path.* For a function with
globally Lipschitz gradient, if $`\gamma + \xi` is a negative gradient trajectory, then
$`\xi = \varphi(\cdot, \gamma 0 + \xi 0) - \gamma`, where $`\varphi` is the negative gradient flow:
the path {lean}`ξ` is determined by the value of $`\gamma + \xi` at time $`0`. -/
theorem toZeroAtInfty_eq_negativeGradientFlow_sub (hL : LipschitzWith K (∇ f))
    {ξ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (hξ : IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
      fun _ x ↦ -∇ f x) :
    ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) =
      (fun t ↦ negativeGradientFlow f hL t
        (γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)) -
        γ := by
  ext t
  have h := eq_negativeGradientFlow f hL hξ t
  simp only [Pi.add_apply] at h
  simp only [Pi.sub_apply, ← h, add_sub_cancel_left]

/-- *The Sobolev moduli of trajectories is the stable–unstable intersection.* Let {lean}`f` be a
differentiable function with globally Lipschitz gradient, with negative gradient flow $`\varphi`,
and let {lean}`γ` be a negative gradient trajectory from a nondegenerate critical point {lean}`p` at
$`-\infty` to a nondegenerate critical point {lean}`q` at $`+\infty`. Then evaluation at time $`0`,
$`\xi \mapsto \gamma 0 + \xi 0`, maps the set of $`\xi \in W^{1,2}(\mathbb{R}, E)` for which
$`\gamma + \xi` is again a negative gradient trajectory bijectively onto $`W^u(p) \cap W^s(q)`. -/
theorem bijOn_add_toZeroAtInfty_zero (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x)
    (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x}
      (_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
        _root_.Flow.stableSet (negativeGradientFlow f hL) q) := by
  refine ⟨fun ξ hξ ↦ ?_, fun ξ₁ hξ₁ ξ₂ hξ₂ h ↦ ?_, fun x hx ↦ ?_⟩
  · -- The orbit of the value at time `0` is the trajectory `γ + ξ`, which keeps the limits.
    have horbit : (fun t ↦ negativeGradientFlow f hL t
        (γ 0 + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ 0)) =
        γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) :=
      funext fun t ↦ (eq_negativeGradientFlow f hL hξ t).symm
    exact ⟨by simpa only [_root_.Flow.mem_unstableSet, horbit] using
        tendsto_add_toZeroAtInfty atBot_le_cocompact hγp ξ,
      by simpa only [_root_.Flow.mem_stableSet, horbit] using
        tendsto_add_toZeroAtInfty atTop_le_cocompact hγq ξ⟩
  · -- Paths with the same value at time `0` are the same orbit minus `γ`.
    refine toZeroAtInfty_injective ENNReal.ofNat_ne_top (DFunLike.coe_injective ?_)
    rw [toZeroAtInfty_eq_negativeGradientFlow_sub hL hξ₁,
      toZeroAtInfty_eq_negativeGradientFlow_sub hL hξ₂]
    exact congrArg (fun x ↦ (fun t ↦ negativeGradientFlow f hL t x) - γ) h
  · -- The orbit of `x` is a trajectory from `p` to `q`, hence `γ` plus a `W^{1,2}` path.
    have hδ : IsIntegralCurve (fun t ↦ negativeGradientFlow f hL t x) fun _ y ↦ -∇ f y :=
      (isNegativeGradient_negativeGradientFlow f hL).isIntegralCurve x
    obtain ⟨ξ, hξ, -⟩ := hδ.existsUnique_toZeroAtInfty_eq_sub hγ (fun _ ↦ hf _) (fun _ ↦ hf _) hp hq
      (_root_.Flow.mem_unstableSet.1 hx.1) (_root_.Flow.mem_stableSet.1 hx.2) hγp hγq
    have hξ' : γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) =
        fun t ↦ negativeGradientFlow f hL t x := by
      rw [hξ, add_sub_cancel]
    refine ⟨ξ, ?_, ?_⟩
    · rw [mem_ofPred_eq, hξ']
      exact hδ
    · have h0 := congrFun hξ' 0
      rw [Pi.add_apply, _root_.Flow.map_zero_apply] at h0
      exact h0

/-- *On the Sobolev moduli the $`W^{1,2}` distance is controlled by the $`L^2` distance.* For a
{lean}`K`-Lipschitz vector field {lean}`X`, if $`\gamma + \xi_1` and $`\gamma + \xi_2` are integral
curves of {lean}`X`, then $`\|\xi_1 - \xi_2\|^2 \le (1 + K^2) \int \|\xi_1(t) - \xi_2(t)\|^2`, where
$`\xi_i t` are the values of the continuous representatives. The derivative of $`\xi_1 - \xi_2` is
$`X(\gamma + \xi_1) - X(\gamma + \xi_2)`, whose norm is at most $`K \|\xi_1 - \xi_2\|`. For
$`X = -\nabla f` this applies to negative gradient trajectories. -/
theorem norm_sub_sq_le_mul_integral {X : E → E} (hX : LipschitzWith K X)
    {ξ₁ ξ₂ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (h₁ : IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₁))
      fun _ x ↦ X x)
    (h₂ : IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₂))
      fun _ x ↦ X x) :
    ‖ξ₁ - ξ₂‖ ^ 2 ≤ (1 + (K : ℝ) ^ 2) *
      ∫ t, ‖toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₁ t -
        toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₂ t‖ ^ 2 := by
  set w : ℝ → E := fun t ↦ toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₁ t -
    toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₂ t with hw
  -- `w` is the difference of the two trajectories, a `C¹` representative of `ξ₁ - ξ₂`.
  have hwγ : w = (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₁)) -
      (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₂)) := by
    ext t
    simp [hw]
  have hprev : ⇑(prev _ (ξ₁ - ξ₂)) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w := by
    have h := prev_ae_eq_toZeroAtInfty (F := E) ENNReal.ofNat_ne_top (ξ₁ - ξ₂)
    rw [map_sub, FunLike.coe_sub] at h
    exact h.filter_mono ae_restrict_le
  have hXc : Continuous (Function.uncurry fun (_ : ℝ) (y : E) ↦ X y) :=
    hX.continuous.comp continuous_snd
  have hcd : ContDiff ℝ 1 w := hwγ ▸
    (contDiff_one_of_hasDerivAt hXc h₁).sub (contDiff_one_of_hasDerivAt hXc h₂)
  have hint : Integrable fun t ↦ ‖w t‖ ^ 2 := by
    have h := (Lp.memLp (prev _ (ξ₁ - ξ₂))).ae_eq hprev
    rw [Opens.coe_top, Measure.restrict_univ] at h
    exact h.integrable_norm_pow two_ne_zero
  rw [norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq, norm_prev_sq_eq_integral hprev,
    norm_weakFDeriv_sq_eq_integral hcd hprev, add_mul, one_mul, ← integral_const_mul]
  refine add_le_add le_rfl (integral_mono_of_nonneg (ae_of_all _ fun t ↦ by positivity)
    (hint.const_mul _) (ae_of_all _ fun t ↦ ?_))
  -- The derivative of `w` is the difference of the values of `X` along the integral curves.
  have hderiv : deriv w t = X ((γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₁)) t) -
      X ((γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₂)) t) := by
    rw [hwγ]
    exact ((h₁ t).sub (h₂ t)).deriv
  beta_reduce
  rw [hderiv, ← mul_pow, ← dist_eq_norm]
  gcongr
  refine (hX.dist_le_mul _ _).trans_eq ?_
  rw [dist_eq_norm, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]

/-- Evaluation at time $`0` maps the Sobolev moduli to $`W^u(p) \cap W^s(q)` continuously. -/
private theorem continuous_bijOn_add_toZeroAtInfty_zero_equiv {S : Set E}
    (h : BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x} S) :
    Continuous (h.equiv _) :=
  Continuous.restrict h.mapsTo <| continuous_const.add <|
    ((continuous_eval_const 0).comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp
      (toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top).continuous
/-- The inverse of evaluation at time $`0` sends a point {lean}`x` of $`W^u(p) \cap W^s(q)` to the
orbit of {lean}`x` minus {lean}`γ`. -/
private theorem toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm
    (hL : LipschitzWith K (∇ f)) {S : Set E}
    (h : BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x} S) (x : S) :
    ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ((h.equiv _).symm x : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))) =
      (fun t ↦ negativeGradientFlow f hL t x) - γ := by
  have hx : γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top
      ((h.equiv _).symm x : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) 0 = x :=
    congrArg Subtype.val ((h.equiv _).apply_symm_apply x)
  rw [toZeroAtInfty_eq_negativeGradientFlow_sub hL ((h.equiv _).symm x).property, hx]

/-- The inverse of evaluation at time $`0` is continuous from $`W^u(p) \cap W^s(q)` to the Sobolev
moduli: by {name}`IsIntegralCurve.norm_sub_sq_le_mul_integral` the $`W^{1,2}` distance of two points
of the moduli is controlled by the $`L^2` distance of the orbits, which tends to $`0` by
{name}`Flow.IsNegativeGradient.tendsto_integral_norm_sub_sq`. -/
private theorem continuous_bijOn_add_toZeroAtInfty_zero_equiv_symm (hf : Differentiable ℝ f)
    (hL : LipschitzWith K (∇ f)) (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q)
    (h : BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x}
      (_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
        _root_.Flow.stableSet (negativeGradientFlow f hL) q)) :
    Continuous (h.equiv _).symm := by
  refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun x ↦ ?_)
  rw [ContinuousAt, Function.comp_apply, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun y : ↥(_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
      _root_.Flow.stableSet (negativeGradientFlow f hL) q) ↦
        ∫ t, ‖negativeGradientFlow f hL t y - negativeGradientFlow f hL t x‖ ^ 2) (𝓝 x) (𝓝 0) :=
    (tendsto_nhdsWithin_iff_subtype x.property _ _).1
    ((isNegativeGradient_negativeGradientFlow f hL).tendsto_integral_norm_sub_sq hf hp hq
      x.property)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    (((hlim.const_mul (1 + (K : ℝ) ^ 2)).sqrt).trans_eq (by simp))
  have hb := norm_sub_sq_le_mul_integral hL.neg ((h.equiv _).symm y).property
    ((h.equiv _).symm x).property
  rw [toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm hL h y,
    toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm hL h x] at hb
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at hb
  simpa only [Function.comp_apply, abs_norm] using Real.abs_le_sqrt hb

/-- *The Sobolev moduli of trajectories is homeomorphic to the stable–unstable intersection.* Let
{lean}`f` be a differentiable function with globally Lipschitz gradient, with negative gradient flow
$`\varphi`, and let {lean}`γ` be a negative gradient trajectory from a nondegenerate critical point
{lean}`p` at $`-\infty` to a nondegenerate critical point {lean}`q` at $`+\infty`. Evaluation at
time $`0`, $`\xi \mapsto \gamma 0 + \xi 0`, is a homeomorphism from the set of
$`\xi \in W^{1,2}(\mathbb{R}, E)` for which $`\gamma + \xi` is a negative gradient trajectory, with
the topology of $`W^{1,2}(\mathbb{R}, E)`, onto $`W^u(p) \cap W^s(q)`, with the topology of
{lean}`E`. Its inverse sends $`x` to the orbit of $`x` minus {lean}`γ`
({forward}`IsIntegralCurve.toZeroAtInfty_sobolevModuliHomeomorph_symm_apply`). -/
noncomputable def sobolevModuliHomeomorph (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x)
    (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    {ξ : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
        fun _ x ↦ -∇ f x} ≃ₜ
      ↥(_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
        _root_.Flow.stableSet (negativeGradientFlow f hL) q) where
  toEquiv := (bijOn_add_toZeroAtInfty_zero hγ hf hL hp hq hγp hγq).equiv _
  continuous_toFun := continuous_bijOn_add_toZeroAtInfty_zero_equiv _
  continuous_invFun := continuous_bijOn_add_toZeroAtInfty_zero_equiv_symm hf hL hp hq
    (bijOn_add_toZeroAtInfty_zero hγ hf hL hp hq hγp hγq)

variable (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hf : Differentiable ℝ f)
  (hL : LipschitzWith K (∇ f)) (hp : IsNondegenerateCriticalPoint f p)
  (hq : IsNondegenerateCriticalPoint f q) (hγp : Tendsto γ atBot (𝓝 p))
  (hγq : Tendsto γ atTop (𝓝 q))

/-- The homeomorphism {name}`IsIntegralCurve.sobolevModuliHomeomorph` is evaluation at time $`0`. -/
theorem coe_sobolevModuliHomeomorph_apply
    (ξ : {ξ : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
        fun _ x ↦ -∇ f x}) :
    (sobolevModuliHomeomorph hγ hf hL hp hq hγp hγq ξ : E) =
      γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0 :=
  (rfl)

/-- The inverse of {name}`IsIntegralCurve.sobolevModuliHomeomorph` sends a point {lean}`x` of
$`W^u(p) \cap W^s(q)` to the path whose continuous representative is the orbit of {lean}`x` minus
{lean}`γ`. -/
theorem toZeroAtInfty_sobolevModuliHomeomorph_symm_apply
    (x : ↥(_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
      _root_.Flow.stableSet (negativeGradientFlow f hL) q)) :
    ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top
        ((sobolevModuliHomeomorph hγ hf hL hp hq hγp hγq).symm x : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))) =
      (fun t ↦ negativeGradientFlow f hL t x) - γ :=
  toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm hL
    (bijOn_add_toZeroAtInfty_zero hγ hf hL hp hq hγp hγq) x
end IsIntegralCurve
