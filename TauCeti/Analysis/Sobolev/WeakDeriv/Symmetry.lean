/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak derivatives commute

Let $`u` have weak derivatives $`u_1` in the direction $`v` and $`u_2` in the direction $`w` on an
open set $`\Omega`. If $`u_1` has a weak derivative $`u_{12}` in the direction $`w`, then $`u_2` has
the same weak derivative $`u_{12}` in the direction $`v`: the mixed weak derivatives
$`\partial_w \partial_v u` and $`\partial_v \partial_w u` agree as soon as one of them exists. No
regularity beyond the existence of the three weak derivatives is assumed.

The proof moves both derivatives onto the test function and uses that directional derivatives of
test functions commute ({name}`TestFunction.lineDerivOp_comm`).

For vector-valued test functions paired through an inner product, the same computation shows that
the first weak derivatives of a single function already satisfy the symmetry of mixed partials in
the sense of distributions:
$`\int \langle \partial_w \varphi, \partial_v u \rangle = \int \langle \partial_v \varphi, \partial_w u \rangle`,
with no second weak derivative assumed.

## Main declarations

* {forward}`TauCeti.HasWeakLineDerivOn.comm`: weak derivatives in two directions commute.
* {forward}`TauCeti.HasWeakFDerivOn.ae_flip_eq`: a second weak Fréchet derivative is almost
  everywhere a symmetric bilinear map.
* {forward}`TauCeti.HasWeakLineDerivOn.integral_inner_lineDeriv_comm`: the distributional symmetry
  of mixed partials, tested against vector-valued test functions.
-/

public section

namespace TauCeti

open LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}
  {u u₁ u₂ u₁₂ : E → F} {v w : E}

/-- *Weak derivatives commute.* If {lean}`u` has weak derivatives $`u_1 = \partial_v u` and
$`u_2 = \partial_w u` on {lean}`Ω`, and {lean}`u₁` has a weak derivative
$`u_{12} = \partial_w \partial_v u`, then {lean}`u₁₂` is also a weak derivative of {lean}`u₂` in the
direction {lean}`v`, that is, $`\partial_v \partial_w u = \partial_w \partial_v u`. -/
theorem HasWeakLineDerivOn.comm (h₁ : HasWeakLineDerivOn μ Ω u u₁ v)
    (h₁₂ : HasWeakLineDerivOn μ Ω u₁ u₁₂ w) (h₂ : HasWeakLineDerivOn μ Ω u u₂ w) :
    HasWeakLineDerivOn μ Ω u₂ u₁₂ v := by
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨h₁.completeSpace, h₂.locallyIntegrableOn_deriv, h₁₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  calc ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u₂ x ∂μ
      = ∫ x, (∂_{v} φ : 𝓓(Ω, ℝ)) x • u₂ x ∂μ := by simp only [TestFunction.lineDerivOp_apply]
    _ = -∫ x, lineDeriv ℝ (∂_{v} φ : 𝓓(Ω, ℝ)) x w • u x ∂μ := by
        rw [h₂.integral_lineDeriv_smul_eq_neg_integral_smul, neg_neg]
    _ = -∫ x, lineDeriv ℝ (∂_{w} φ : 𝓓(Ω, ℝ)) x v • u x ∂μ := by
        simp only [TestFunction.lineDeriv_lineDerivOp_comm φ v w]
    _ = ∫ x, (∂_{w} φ : 𝓓(Ω, ℝ)) x • u₁ x ∂μ := by
        rw [h₁.integral_lineDeriv_smul_eq_neg_integral_smul, neg_neg]
    _ = ∫ x, lineDeriv ℝ (φ : E → ℝ) x w • u₁ x ∂μ := by
        simp only [TestFunction.lineDerivOp_apply]
    _ = -∫ x, (φ : E → ℝ) x • u₁₂ x ∂μ := h₁₂.integral_lineDeriv_smul_eq_neg_integral_smul φ

/-- *Second weak derivatives are symmetric.* If {lean}`u` has a weak derivative {lean}`U` on
{lean}`Ω` and {lean}`U` has a weak derivative {lean}`V`, then for almost every $`x \in \Omega` the
bilinear map $`V(x)` is symmetric: $`V(x)(v)(w) = V(x)(w)(v)` for all $`v` and $`w`. -/
theorem HasWeakFDerivOn.ae_flip_eq [FiniteDimensional ℝ E] [BorelSpace E] {U : E → E →L[ℝ] F}
    {V : E → E →L[ℝ] E →L[ℝ] F} (hu : HasWeakFDerivOn μ Ω u U) (hU : HasWeakFDerivOn μ Ω U V) :
    ∀ᵐ x ∂μ.restrict Ω, (V x).flip = V x := by
  have := hu.completeSpace
  have hcomm (v w : E) : (fun x ↦ V x w v) =ᵐ[μ.restrict Ω] fun x ↦ V x v w :=
    ((hu.hasWeakLineDerivOn v).comm
      ((hU.clm_comp (ContinuousLinearMap.apply ℝ F v)).hasWeakLineDerivOn w)
      (hu.hasWeakLineDerivOn w)).ae_eq
      ((hU.clm_comp (ContinuousLinearMap.apply ℝ F w)).hasWeakLineDerivOn v)
  let b := Module.finBasis ℝ E
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hcomm (b i) (b j)] with x hx
  refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
  refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
  simpa using (hx j i).symm

section Inner

open scoped InnerProductSpace

variable [OpensMeasurableSpace E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {f f₁ f₂ : E → V}

/-- *Mixed partials of a weakly differentiable function are symmetric as distributions.* If
{lean}`f` has weak derivatives $`f_1 = \partial_v f` and $`f_2 = \partial_w f` on {lean}`Ω`, then
$`\int \langle \partial_w \varphi, f_1 \rangle = \int \langle \partial_v \varphi, f_2 \rangle` for
every $`\varphi \in \mathcal{D}(\Omega, V)`: both sides are
$`-\int \langle \partial_v \partial_w \varphi, f \rangle`. No second weak derivative of {lean}`f` is
assumed. -/
theorem HasWeakLineDerivOn.integral_inner_lineDeriv_comm (h₁ : HasWeakLineDerivOn μ Ω f f₁ v)
    (h₂ : HasWeakLineDerivOn μ Ω f f₂ w) (φ : 𝓓(Ω, V)) :
    ∫ x, ⟪lineDeriv ℝ (φ : E → V) x w, f₁ x⟫_ℝ ∂μ =
      ∫ x, ⟪lineDeriv ℝ (φ : E → V) x v, f₂ x⟫_ℝ ∂μ := by
  have e₁ := h₁.integral_inner_lineDeriv_eq_neg (∂_{w} φ)
  have e₂ := h₂.integral_inner_lineDeriv_eq_neg (∂_{v} φ)
  simp only [TestFunction.lineDeriv_lineDerivOp_comm φ w v] at e₁
  simpa only [TestFunction.lineDerivOp_apply, neg_inj] using e₁.symm.trans e₂

end Inner

end TauCeti
