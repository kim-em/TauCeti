/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Operator.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting a map out of $`L^p` through an injection, from its values on simple functions

Let $`\Phi : L^p(\mu; E) \to V` be a continuous linear map into a Hausdorff topological vector
space, and let $`\iota : W \to V` be a continuous linear injection from a Banach space $`W`. Suppose
that for every simple function $`g` some $`w \in W` of norm at most $`\|g\|_p` has image
$`\iota w = \Phi g`. For $`p < \infty` the simple functions are dense in $`L^p`, so $`\Phi` factors
as $`\iota \circ \Psi` for a continuous linear map $`\Psi : L^p(\mu; E) \to W` of norm at most one.

This is how inclusions of $`L^p` spaces into interpolation spaces are proved: $`W` is an
interpolation space of a couple, $`\iota` its inclusion into the ambient space of the couple, and
the required elements $`w` are obtained by interpolating simple functions explicitly.

## Main declarations

* {forward}`ContinuousLinearMap.liftOfSimpleFunc`: the factorisation $`\Psi : L^p(\mu; E) \to W`. It
  lifts $`\Phi` ({forward}`ContinuousLinearMap.apply_liftOfSimpleFunc`), has norm at most one
  ({forward}`ContinuousLinearMap.norm_liftOfSimpleFunc_le`), preserves norms when the chosen
  elements do ({forward}`ContinuousLinearMap.norm_liftOfSimpleFunc`), and is injective when $`\Phi`
  is ({forward}`ContinuousLinearMap.liftOfSimpleFunc_injective`).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 E W V α : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (Φ : Lp E p μ →L[𝕜] V) (ι : W →L[𝕜] V) (hι : Function.Injective ι)

attribute [local instance] Lp.simpleFunc.module

/-- The linear map on simple functions chosen by the hypothesis of {forward}`liftOfSimpleFunc`. -/
private def simpleFuncLift
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖) :
    Lp.simpleFunc E p μ →ₗ[𝕜] W :=
  (Φ.toLinearMap.comp (Lp.simpleFunc.coeToLp α E 𝕜).toLinearMap).codLift ι.toLinearMap hι
    fun g ↦ ⟨(h g).choose, (h g).choose_spec.1⟩

private theorem ι_simpleFuncLift
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖)
    (g : Lp.simpleFunc E p μ) : ι (simpleFuncLift Φ ι hι h g) = Φ g := by
  rw [simpleFuncLift]
  exact LinearMap.congr_fun (LinearMap.comp_codLift _ _ hι _) g

private theorem norm_simpleFuncLift_le
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖)
    (g : Lp.simpleFunc E p μ) :
    ‖simpleFuncLift Φ ι hι h g‖ ≤ 1 * ‖Lp.simpleFunc.coeToLp α E 𝕜 g‖ := by
  rw [one_mul, hι ((ι_simpleFuncLift Φ ι hι h g).trans (h g).choose_spec.1.symm)]
  exact (h g).choose_spec.2

variable [CompleteSpace W]

/-- *Lifting from simple functions.* Let $`\Phi : L^p(\mu; E) \to V` be continuous linear and
$`\iota : W \to V` a continuous linear injection from a Banach space, such that $`\Phi g = \iota w`
for every simple function $`g` and some $`w \in W` with $`\|w\| \le \|g\|_p`. For $`p < \infty` this
continuous linear map $`L^p(\mu; E) \to W` lifts {lean}`Φ` through {lean}`ι`
({forward}`apply_liftOfSimpleFunc`) and has norm at most one ({forward}`norm_liftOfSimpleFunc_le`).
-/
def liftOfSimpleFunc
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖) :
    Lp E p μ →L[𝕜] W :=
  (simpleFuncLift Φ ι hι h).extendOfNorm
    (Lp.simpleFunc.coeToLp α E 𝕜 : Lp.simpleFunc E p μ →L[𝕜] Lp E p μ).toLinearMap

variable {Φ ι hι} (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖)
  (hp : p ≠ ∞)
include hp

/-- {name}`liftOfSimpleFunc` lifts {lean}`Φ` through {lean}`ι`. -/
@[simp]
theorem apply_liftOfSimpleFunc [T2Space V] (f : Lp E p μ) :
    ι (Φ.liftOfSimpleFunc ι hι h f) = Φ f := by
  refine congrFun ((Lp.simpleFunc.denseRange hp).equalizer
    (ι.comp (Φ.liftOfSimpleFunc ι hι h)).continuous Φ.continuous (funext fun g => ?_)) f
  simp only [Function.comp_apply, coe_comp]
  rw [liftOfSimpleFunc]
  exact (congrArg ι (LinearMap.extendOfNorm_eq (Lp.simpleFunc.denseRange hp)
    ⟨1, norm_simpleFuncLift_le Φ ι hι h⟩ g)).trans (ι_simpleFuncLift Φ ι hι h g)

/-- {name}`liftOfSimpleFunc` does not increase norms. -/
theorem norm_liftOfSimpleFunc_le (f : Lp E p μ) : ‖Φ.liftOfSimpleFunc ι hι h f‖ ≤ ‖f‖ := by
  rw [liftOfSimpleFunc]
  simpa using LinearMap.norm_extendOfNorm_apply_le (Lp.simpleFunc.denseRange hp) 1
    (norm_simpleFuncLift_le Φ ι hι h) f

/-- {name}`liftOfSimpleFunc` preserves norms when, for every simple function $`g`, some $`w \in W`
with $`\iota w = \Phi g` has norm at least $`\|g\|_p`. -/
theorem norm_liftOfSimpleFunc
    (h' : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖(g : Lp E p μ)‖ ≤ ‖w‖)
    (f : Lp E p μ) : ‖Φ.liftOfSimpleFunc ι hι h f‖ = ‖f‖ := by
  have hnorm (g : Lp.simpleFunc E p μ) :
      ‖simpleFuncLift Φ ι hι h g‖ = ‖Lp.simpleFunc.coeToLp α E 𝕜 g‖ := by
    refine le_antisymm (by simpa using norm_simpleFuncLift_le Φ ι hι h g) ?_
    obtain ⟨w, hw, hgw⟩ := h' g
    rw [hι ((ι_simpleFuncLift Φ ι hι h g).trans hw.symm)]
    exact hgw
  rw [liftOfSimpleFunc, ← LinearMap.extendOfIsometry_apply _ (Lp.simpleFunc.denseRange hp) hnorm]
  exact LinearIsometry.norm_map _ f

/-- {name}`liftOfSimpleFunc` has operator norm at most one. -/
theorem opNorm_liftOfSimpleFunc_le : ‖Φ.liftOfSimpleFunc ι hι h‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (Lp.simpleFunc.denseRange hp) zero_le_one
    (norm_simpleFuncLift_le Φ ι hι h)

/-- {name}`liftOfSimpleFunc` is injective when {lean}`Φ` is. -/
theorem liftOfSimpleFunc_injective [T2Space V] (hΦ : Function.Injective Φ) :
    Function.Injective (Φ.liftOfSimpleFunc ι hι h) := fun f g hfg => hΦ <| by
  rw [← apply_liftOfSimpleFunc (hι := hι) h hp, hfg, apply_liftOfSimpleFunc (hι := hι) h hp]

end ContinuousLinearMap
