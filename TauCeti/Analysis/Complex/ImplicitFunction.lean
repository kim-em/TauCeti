/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.JointImplicitFunction
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import scripts.DocRoles

set_option doc.verso true

/-!
# The holomorphic implicit function theorem

Let $`G(z, v)` be holomorphic near $`(z_0, v_0)` on a product of finite-dimensional complex normed
spaces, with invertible partial derivative in $`v` at $`(z_0, v_0)`. Then there is a holomorphic map
$`\psi (z, w)`, defined near $`(z_0, G (z_0, v_0))`, with $`\psi (z_0, G (z_0, v_0)) = v_0` and
$`G (z, \psi (z, w)) = w`, and near $`((z_0, v_0), G (z_0, v_0))` the equation $`G(z, v) = w` holds
exactly when $`v = \psi (z, w)`. For each $`z`, $`w \mapsto \psi (z, w)` is the local inverse of
$`v \mapsto G (z, v)`, and it depends holomorphically on the parameter $`z` and the value $`w`
jointly.

Holomorphy here is complex differentiability on a neighbourhood, with no smoothness assumption. In
finite dimensions it already gives analyticity
({name}`DifferentiableOn.analyticAt_of_finiteDimensional`, a consequence of the polydisc Cauchy
formula), and the map $`\psi` is then the joint implicit function
{name}`HasStrictFDerivAt.jointImplicitFunctionOfProdDomain` of the analytic equation, which is
analytic.

## Main results

* {forward}`TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt`: the *joint
  holomorphic implicit function theorem*.

## References

* R. C. Gunning, H. Rossi, _Analytic Functions of Several Complex Variables_, Prentice-Hall
  (1965), Chapter I (the holomorphic inverse and implicit function theorems).
-/

public section

open Filter
open scoped Topology

namespace TauCeti

section Joint

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The joint holomorphic implicit function theorem.* Let $`G : E_1 \times E_2 \to F` be complex
differentiable near {lean}`u`, with invertible partial derivative $`\partial_2 G(u)`, a continuous
$`\mathbb{C}`-linear map from $`E_2` to $`F`. Then there is a map $`\psi : E_1 \times F \to E_2`,
holomorphic (indeed analytic) near {lean}`(u.1, G u)`, with $`\psi` sending {lean}`(u.1, G u)` to
{lean}`u.2` and $`G (z, \psi (z, w)) = w` near {lean}`(u.1, G u)`; moreover, for $`(z, v)` near
{lean}`u` and $`w` near {lean}`G u`, $`G(z, v) = w` holds exactly when $`\psi (z, w) = v`. One
choice of $`\psi` is {name}`HasStrictFDerivAt.jointImplicitFunctionOfProdDomain`, and any two maps
with these properties agree near {lean}`(u.1, G u)`
({name}`HasStrictFDerivAt.eventuallyEq_jointImplicitFunctionOfProdDomain_of_continuousAt`). -/
theorem exists_jointImplicitFunction_of_eventually_differentiableAt {G : E₁ × E₂ → F}
    {u : E₁ × E₂} (hG : ∀ᶠ x in 𝓝 u, DifferentiableAt ℂ G x)
    (hinv : (fderiv ℂ G u ∘L .inr ℂ E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ × F → E₂, (∀ᶠ p in 𝓝 (u.1, G u), AnalyticAt ℂ ψ p) ∧ ψ (u.1, G u) = u.2 ∧
      (∀ᶠ p in 𝓝 (u.1, G u), G (p.1, ψ p) = p.2) ∧
      ∀ᶠ q in 𝓝 (u, G u), G q.1 = q.2 ↔ ψ (q.1.1, q.2) = q.1.2 := by
  have := FiniteDimensional.completeSpace ℂ E₁
  have := FiniteDimensional.completeSpace ℂ E₂
  -- `F` is isomorphic to `E₂` through the partial derivative, hence complete
  have : FiniteDimensional ℂ F :=
    let ⟨e, _⟩ := hinv
    LinearEquiv.finiteDimensional e.toLinearEquiv
  have := FiniteDimensional.completeSpace ℂ F
  have hGa : AnalyticAt ℂ G u :=
    analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2 hG
  have dfu := hGa.hasStrictFDerivAt
  exact ⟨dfu.jointImplicitFunctionOfProdDomain hinv,
    (dfu.analyticAt_jointImplicitFunctionOfProdDomain hinv hGa).eventually_analyticAt,
    dfu.jointImplicitFunctionOfProdDomain_apply_self hinv,
    dfu.eventually_apply_jointImplicitFunctionOfProdDomain hinv,
    dfu.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain hinv⟩

end Joint

end TauCeti
