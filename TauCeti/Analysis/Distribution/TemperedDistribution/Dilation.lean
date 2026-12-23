/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import scripts.DocRoles

set_option doc.verso true

/-!
# The dilation action on tempered distributions

Let $`G` be a commutative group acting continuously and $`\mathbb{R}`-linearly on a real normed
space $`E`, for instance the units of $`\mathbb{R}` or $`\mathbb{C}` acting on a normed space over
it. Then $`G` acts on Schwartz functions by $`r(a) f (x) = f (a \cdot x)`
({name}`SchwartzMap.compSMulCLM`). The *contragredient action* on tempered distributions is the
transpose of $`r(a^{-1})`,

$`\langle r'(a) T, f\rangle = \langle T, r(a^{-1}) f\rangle`,

a homomorphism from $`G` to the monoid of continuous linear endomorphisms of $`\mathcal{S}'(E, F)`
({forward}`TemperedDistribution.contragredientSMul`). The inverse makes $`r'` a homomorphism rather
than an antihomomorphism, and is the normalization under which, for a quasi-character $`\omega` of
$`F^x`, the distribution $`f \mapsto \int f(x) \omega(x) \, d^\times x` satisfies
$`r'(a) T = \omega(a) T`: these eigendistributions are the subject of Tate's local theory.

The action fixes the Dirac distribution at the origin, and moves the Dirac distribution at $`x` to
the one at $`a^{-1} \cdot x` ({forward}`TemperedDistribution.contragredientSMul_delta`). On the
distribution defined by a Schwartz function $`g` and an additive Haar measure it is the dilation
$`r(a) g`, multiplied by the factor $`\operatorname{distribHaarChar}(E, a)` by which $`a` scales
Haar measure ({forward}`TemperedDistribution.contragredientSMul_toTemperedDistributionCLM`). Unlike
the pullback
{name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables")}`TemperedDistribution.compCLM`,
which extends composition of functions with a change of variables and therefore carries the
Jacobian, $`r'` is the plain transpose.

## Main definitions

* {forward}`TemperedDistribution.contragredientSMul`: the action
  $`\langle r'(a) T, f\rangle = \langle T, r(a^{-1}) f\rangle`.

## Main results

* {forward}`TemperedDistribution.contragredientSMul_delta`:
  $`r'(a) \delta_x = \delta_{a^{-1} \cdot x}`, so $`r'(a) \delta_0 = \delta_0`.
* {forward}`TemperedDistribution.contragredientSMul_toTemperedDistributionCLM`: on the distribution
  of a Schwartz function $`g`, $`r'(a) g = |a| \cdot r(a) g` with
  $`|a| = \operatorname{distribHaarChar}(E, a)`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, §2.2.
* S. S. Kudla, _Tate's thesis_, in _An introduction to the Langlands program_, §3.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace TemperedDistribution

variable {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [ContinuousConstSMul G E] [SMulCommClass G ℝ E]

section TVS

variable (F : Type*) [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- The *contragredient dilation action* of {lean}`G` on tempered distributions,
$`\langle r'(a) T, f\rangle = \langle T, r(a^{-1}) f\rangle`, where $`r(a) f = f (a \cdot \cdot)` is
{name}`SchwartzMap.compSMulCLM`. -/
def contragredientSMul : G →* (𝓢'(E, F) →L[ℂ] 𝓢'(E, F)) where
  toFun a := PointwiseConvergenceCLM.precomp F (SchwartzMap.compSMulCLM ℂ a⁻¹)
  -- Evaluating a precomposition on the type synonym `→Lₚₜ` is definitional; the
  -- `ContinuousLinearMap` evaluation lemmas do not fire through the synonym.
  map_one' := by
    ext T f
    simp only [inv_one, map_one]
    rfl
  map_mul' a b := by
    ext T f
    simp only [mul_inv_rev, map_mul]
    rfl

variable {F}

/-- The contragredient action evaluates as
$`\langle r'(a) T, f\rangle = \langle T, r(a^{-1}) f\rangle`. -/
@[simp]
theorem contragredientSMul_apply_apply (a : G) (T : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    contragredientSMul F a T f = T (SchwartzMap.compSMulCLM ℂ a⁻¹ f) :=
  (rfl)

end TVS

/-- The contragredient action moves the Dirac distribution at {lean}`x` to the one at
$`a^{-1} \cdot x`. In particular it fixes the Dirac distribution at the origin. -/
@[simp]
theorem contragredientSMul_delta (a : G) (x : E) :
    contragredientSMul ℂ a (delta x) = delta (a⁻¹ • x) := by
  ext f
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On the tempered distribution $`f \mapsto \int f \cdot g \, d\mu` of a Schwartz function
{lean}`g` and an additive Haar measure {lean}`μ`, the contragredient action is dilation of {lean}`g`
times the module of {lean}`a`: $`r'(a) g = \operatorname{distribHaarChar}(E, a) \cdot r(a) g`. -/
theorem contragredientSMul_toTemperedDistributionCLM (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : G) (g : 𝓢(E, F)) :
    contragredientSMul F a (SchwartzMap.toTemperedDistributionCLM E F μ g) =
      ((distribHaarChar E a : ℝ) : ℂ) •
        SchwartzMap.toTemperedDistributionCLM E F μ (SchwartzMap.compSMulCLM ℂ a g) := by
  ext f
  have h := integral_comp_smul_eq_inv_distribHaarChar_smul μ
    (fun x ↦ f (a⁻¹ • x) • g x) a
  simp only [inv_smul_smul] at h
  rw [smul_apply]
  simp only [contragredientSMul_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply,
    SchwartzMap.compSMulCLM_apply, h, Complex.coe_smul]
  rw [smul_inv_smul₀ (NNReal.coe_ne_zero.2 distribHaarChar_pos.ne')]

end TemperedDistribution
