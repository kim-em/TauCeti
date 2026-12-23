/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Codifferential
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The codifferential of test forms

On an open set $`\Omega` of an oriented finite-dimensional real inner product space $`V` of
dimension $`n`, the codifferential $`\delta = (-1)^{n(k + 2) + 1} \star d \star` of
$`(k + 1)`-forms, {name}`Orientation.codifferential`, sends test forms to test forms: the Hodge star
acts pointwise by a linear isomorphism of the fibres, and the exterior derivative of test forms is
{name}`TestFunction.extDerivCLM`. This file packages it as a continuous linear map
{forward}`Orientation.testCodifferentialCLM` between test forms, alongside
{name}`TestFunction.extDerivCLM`.

On test forms $`\delta` is the formal adjoint of $`d` for the Gram inner product of forms integrated
against the volume measure,
$`\int \langle d\varphi, \psi \rangle = \int \langle \varphi, \delta\psi \rangle`
({forward}`Orientation.integral_alternatingFormInner_extDerivCLM_eq_testCodifferentialCLM`). This is
the identity through which weak exterior derivatives and the adjoints of $`d` on spaces of
square-integrable forms are tested.

## Main declarations

* {forward}`Orientation.testCodifferentialCLM`: the codifferential a continuous $`\mathbb{R}`-linear
  map from $`\mathcal{D}(\Omega, \Lambda^{k+1})` to $`\mathcal{D}(\Omega, \Lambda^{k})`.
* {forward}`Orientation.testCodifferentialCLM_apply`: pointwise it is
  {name}`Orientation.codifferential`.
* {forward}`Orientation.testCodifferentialCLM_postcompCLM_toSpanSingleton_ιMulti`: on a scalar test
  times a simple covector, the codifferential is a signed sum of directional derivatives.
* {forward}`Orientation.testCodifferentialCLM_neg_orientation`: $`\delta` does not depend on the
  orientation.
* {forward}`Orientation.testCodifferentialCLM_testCodifferentialCLM`: $`\delta(\delta(\psi)) = 0`.
* {forward}`Orientation.integral_alternatingFormInner_extDerivCLM_eq_testCodifferentialCLM`:
  $`\int \langle d\varphi, \psi \rangle = \int \langle \varphi, \delta\psi \rangle`.

## References

* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2, (2.7) and (2.8).
-/

public section

noncomputable section

open Module MeasureTheory TopologicalSpace TestFunction TauCeti
open scoped Distributions

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {Ω : Opens V} {k l : ℕ}

/-- The *codifferential of test forms* $`\delta = (-1)^{n(k + 2) + 1} \star d \star`, from test
$`(k + 1)`-forms to test {lean}`k`-forms on {lean}`Ω`, for {lean}`k + 1 + l = finrank ℝ V`. The
Hodge stars act pointwise and the exterior derivative is {name}`TestFunction.extDerivCLM`, so
pointwise it is {name}`Orientation.codifferential`
({forward}`Orientation.testCodifferentialCLM_apply`). -/
def testCodifferentialCLM (hkl : k + 1 + l = finrank ℝ V) :
    𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) :=
  (-1 : ℝ) ^ (n * (k + 2) + 1) •
    (postcompCLM (LinearMap.toContinuousLinearMap
        (o.formHodgeStar (show l + 1 + k = finrank ℝ V by omega)).toLinearMap) ∘L
      extDerivCLM ∘L
        postcompCLM (LinearMap.toContinuousLinearMap (o.formHodgeStar hkl).toLinearMap))

/-- The codifferential of a test form is pointwise its codifferential as a differential form. -/
@[simp]
theorem testCodifferentialCLM_apply (hkl : k + 1 + l = finrank ℝ V)
    (ψ : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) (x : V) :
    o.testCodifferentialCLM hkl ψ x = o.codifferential hkl ψ x := by
  rw [codifferential_apply _ hkl (by omega)]
  simp [testCodifferentialCLM, postcompCLM_apply, Function.comp_def]

/-- The codifferential of a test form, as a function, is its codifferential as a differential
form. -/
theorem coe_testCodifferentialCLM (hkl : k + 1 + l = finrank ℝ V)
    (ψ : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    (o.testCodifferentialCLM hkl ψ : V → V [⋀^Fin k]→L[ℝ] ℝ) = o.codifferential hkl ψ :=
  funext (o.testCodifferentialCLM_apply hkl ψ)

/-- Reversing the orientation does not change the codifferential of test forms. -/
@[simp]
theorem testCodifferentialCLM_neg_orientation (hkl : k + 1 + l = finrank ℝ V) :
    ((-o).testCodifferentialCLM hkl : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) =
      o.testCodifferentialCLM hkl := by
  ext ψ x : 2
  simp

/-- *$`\delta \circ \delta = 0`* on test forms. -/
@[simp]
theorem testCodifferentialCLM_testCodifferentialCLM {l' : ℕ} (hkl : k + 1 + l = finrank ℝ V)
    (hkl' : k + 1 + 1 + l' = finrank ℝ V) (ψ : 𝓓(Ω, V [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ)) :
    o.testCodifferentialCLM hkl (o.testCodifferentialCLM hkl' ψ) = 0 := by
  ext x : 1
  rw [testCodifferentialCLM_apply, coe_testCodifferentialCLM,
    o.codifferential_codifferential hkl hkl' ψ.contDiff (by simp)]
  simp

/-- *$`\delta \circ \delta = 0`* on test forms, as an identity of continuous linear maps. -/
@[simp]
theorem testCodifferentialCLM_comp_testCodifferentialCLM {l' : ℕ}
    (hkl : k + 1 + l = finrank ℝ V) (hkl' : k + 1 + 1 + l' = finrank ℝ V) :
    (o.testCodifferentialCLM hkl ∘L o.testCodifferentialCLM hkl' :
      𝓓(Ω, V [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) →L[ℝ] 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) = 0 := by
  ext ψ : 1
  exact o.testCodifferentialCLM_testCodifferentialCLM hkl hkl' ψ

open exteriorPower LineDeriv

/-- On a scalar test function times the form dual to $`v_0 \land \cdots \land v_k`, the
codifferential differentiates the scalar in each direction $`v_i` and deletes that vector, with sign
$`(-1)^{i + 1}`. This relates testing against the codifferential to testing coefficients against
directional derivatives. -/
theorem testCodifferentialCLM_postcompCLM_toSpanSingleton_ιMulti
    (hkl : k + 1 + l = finrank ℝ V) (φ : 𝓓(Ω, ℝ)) (v : Fin (k + 1) → V) :
    o.testCodifferentialCLM hkl (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ
      (alternatingFormEquiv V (k + 1) (ιMulti ℝ (k + 1) v))) φ) =
      -∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
        postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ
          (alternatingFormEquiv V k (ιMulti ℝ k (i.removeNth v)))) (∂_{v i} φ) := by
  let α := alternatingFormEquiv V (k + 1) (ιMulti ℝ (k + 1) v)
  have hα : o.codifferential hkl (fun _ ↦ α) = 0 := by
    simpa using o.codifferential_const_add hkl α 0
  ext x : 1
  have hd := o.codifferential_function_smul hkl (φ.contDiff.differentiable (by simp) x)
    (differentiableAt_const α)
  rw [hα, Pi.zero_apply, smul_zero, zero_sub] at hd
  simp only [testCodifferentialCLM_apply, postcompCLM_apply, Function.comp_def,
    ContinuousLinearMap.toSpanSingleton_apply, hd, α, ← alternatingFormEquiv_koszulDifferential,
    koszulDifferential_ιMulti, map_sum, map_smul, innerₗ_apply_apply, inner_gradient_left,
    mul_smul, neg_apply, sum_apply, smul_apply, lineDerivOp_apply_eq_fderiv]

variable [MeasurableSpace V] [BorelSpace V]

/-- *The codifferential of test forms is the formal adjoint of their exterior derivative*:
$`\int \langle d\varphi, \psi \rangle = \int \langle \varphi, \delta\psi \rangle` for test forms
{lean}`φ` of degree {lean}`k` and {lean}`ψ` of degree $`k + 1`, with the Gram inner product of forms
integrated against the volume measure. -/
theorem integral_alternatingFormInner_extDerivCLM_eq_testCodifferentialCLM
    (hkl : k + 1 + l = finrank ℝ V)
    (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) (ψ : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    ∫ x, alternatingFormInner V (k + 1) (extDerivCLM φ x) (ψ x) =
      ∫ x, alternatingFormInner V k (φ x) (o.testCodifferentialCLM hkl ψ x) := by
  simpa only [extDerivCLM_apply, testCodifferentialCLM_apply] using
    o.integral_alternatingFormInner_extDeriv_eq_codifferential hkl (φ.contDiff.of_le (by simp))
      (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport

end Orientation
