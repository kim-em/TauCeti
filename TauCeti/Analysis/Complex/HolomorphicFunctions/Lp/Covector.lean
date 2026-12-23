/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Removable
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import scripts.DocRoles

set_option doc.verso true

/-!
# Liouville's theorem for covector fields solving a twisted Cauchy–Riemann equation

Let $`F` be a complex normed space, $`g : \mathbb{C} \to \mathbb{R}` a differentiable function with
derivative $`g'`, and $`\eta` a real-differentiable field of real covectors on $`F` solving

$`\partial_x \eta + (\partial_y \eta) \circ i + (\partial_x g) \eta + (\partial_y g) \eta \circ i = 0`.

Then the weighted field $`\theta = e^g \eta` solves the Cauchy–Riemann equation
$`\partial_x \theta + (\partial_y \theta) \circ i = 0`, so for every vector $`v` the value
$`\theta(w) v - i \theta(w) (i v)` of its complex-linear extension is holomorphic in $`w`
({name}`TauCeti.differentiableAt_extendRCLike_apply`). Formal adjoints of linearized Floer operators
of quadratic Hamiltonians $`(c / 2) \|y\|^2` with the complex structure $`i` take this form along
the constant map $`0`: their zeroth-order coefficient is multiplication by the complex scalar
$`-(\partial_x g + i \partial_y g)` for an exponent $`g` built from the slopes $`c` and the
longitudinal coordinates of the ends, and their cokernel elements are such covector fields.

Combined with Liouville's theorem in weighted $`L^2` off a finite set
({name}`TauCeti.HolomorphicFunctions.eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq`), this
gives a vanishing theorem: if $`\eta` solves the equation off a finite set $`S`, is square
integrable there, and $`g \le \log (1 + |w|)` off $`S`, then $`\eta` vanishes off $`S`
({forward}`TauCeti.HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_sq_norm_of_le_log`). It
is stated in the real coordinates $`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, in which
cokernel elements of Floer operators are given.

## References

* I. N. Vekua, _Generalized Analytic Functions_, Chapter I, on the similarity principle.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, where
  the linearized operators of quadratic Hamiltonians serve as models for the index.
-/

public section

open Complex Set MeasureTheory ContinuousLinearMap

namespace TauCeti.HolomorphicFunctions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If $`g \le \log (1 + |w|)`, the complex-linear extension of the covector $`e^g \eta`, evaluated
at {lean}`v`, satisfies $`\|\cdot\|^2 / (1 + |w|)^2 \le \|v\|^2 \|\eta\|^2`. -/
private theorem norm_sq_extendRCLike_exp_smul_div_le {w : ℂ} {g : ℝ}
    (hw : g ≤ Real.log (1 + ‖w‖)) (η : F →L[ℝ] ℝ) (v : F) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ) (Real.exp g • η) v‖ ^ 2 / (1 + ‖w‖) ^ 2 ≤
      ‖v‖ ^ 2 * ‖η‖ ^ 2 := by
  have hn : ‖StrongDual.extendRCLike (𝕜 := ℂ) (Real.exp g • η) v‖ ≤
      Real.exp g * ‖η‖ * ‖v‖ := by
    refine (StrongDual.norm_extendRCLike_bound (𝕜 := ℂ) _ v).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp g ≤ 1 + ‖w‖ :=
    (Real.exp_le_exp.2 hw).trans_eq (Real.exp_log (by positivity))
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (Real.exp g * ‖η‖ * ‖v‖) ^ 2 := by gcongr
    _ = ‖v‖ ^ 2 * ‖η‖ ^ 2 * Real.exp g ^ 2 := by ring
    _ ≤ ‖v‖ ^ 2 * ‖η‖ ^ 2 * (1 + ‖w‖) ^ 2 := by gcongr

/-- *Vanishing of square-integrable solutions, in real coordinates.* Let $`S \subseteq \mathbb{C}`
be finite, let $`g : \mathbb{C} \to \mathbb{R}` have derivative $`g'(w)` at every $`w \notin S` with
$`g(w) \le \log (1 + |w|)` there, and let the covector field {lean}`η : ℝ × ℝ → F →L[ℝ] ℝ`, read in
the real coordinates $`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`
({name}`Complex.equivRealProdCLM`), be real-differentiable off {lean}`S` with
$`\partial_x \eta + (\partial_y \eta) \circ i + g'(1) \eta + g'(i) \eta \circ i = 0` there. If
$`\|\eta\|^2` is integrable off {lean}`S`, then {lean}`η` vanishes off {lean}`S`: Liouville's
theorem in weighted $`L^2` applies to the holomorphic functions $`e^g (\eta(v) - i \eta(i v))`. -/
theorem eqOn_zero_preimage_of_integrableOn_sq_norm_of_le_log {S : Set ℂ} (hS : S.Finite)
    {g : ℂ → ℝ} {g' : ℂ → ℂ →L[ℝ] ℝ} (hg : ∀ w ∉ S, HasFDerivAt g (g' w) w)
    {η : ℝ × ℝ → F →L[ℝ] ℝ} (hη : ∀ z, equivRealProdCLM.symm z ∉ S → DifferentiableAt ℝ η z)
    (hD : ∀ z, equivRealProdCLM.symm z ∉ S → ∀ u : F, fderiv ℝ η z (1, 0) u +
      g' (equivRealProdCLM.symm z) 1 * η z u + (fderiv ℝ η z (0, 1) (I • u) +
        g' (equivRealProdCLM.symm z) I * η z (I • u)) = 0)
    (hle : ∀ w ∉ S, g w ≤ Real.log (1 + ‖w‖))
    (hi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) (equivRealProdCLM.symm ⁻¹' Sᶜ)) :
    EqOn η 0 (equivRealProdCLM.symm ⁻¹' Sᶜ) := by
  have hm : MeasurableSet Sᶜ := hS.isClosed.isOpen_compl.measurableSet
  -- The weighted field `θ = e^g η`, read in the complex coordinate.
  set θ : ℂ → F →L[ℝ] ℝ := fun w ↦ Real.exp (g w) • η (equivRealProdCLM w)
  have hθ (w : ℂ) (hw : w ∉ S) : HasFDerivAt θ (Real.exp (g w) •
      (fderiv ℝ η (equivRealProdCLM w) ∘L (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) +
        (Real.exp (g w) • g' w).smulRight (η (equivRealProdCLM w))) w :=
    (hg w hw).exp.smul ((hη _ (by rwa [ContinuousLinearEquiv.symm_apply_apply])).hasFDerivAt.comp
      w equivRealProdCLM.hasFDerivAt)
  -- It satisfies the Cauchy–Riemann equation off `S`.
  have hcr (w : ℂ) (hw : w ∉ S) (u : F) : fderiv ℝ θ w 1 u + fderiv ℝ θ w I (I • u) = 0 := by
    have h := hD (equivRealProdCLM w) (by rwa [ContinuousLinearEquiv.symm_apply_apply]) u
    have he1 : (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) 1 = (1, 0) := by simp [equivRealProdCLM_apply]
    have heI : (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) I = (0, 1) := by simp [equivRealProdCLM_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    rw [(hθ w hw).fderiv]
    simp only [add_apply, smul_apply, coe_comp, Function.comp_apply, he1, heI, smulRight_apply,
      smul_eq_mul]
    linear_combination Real.exp (g w) * h
  -- The integrability hypothesis, transported along `ℝ × ℝ ≃ ℂ`.
  have hiℂ : IntegrableOn (fun w : ℂ ↦ ‖η (equivRealProdCLM w)‖ ^ 2) Sᶜ := by
    have h := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      equivRealProdCLM.toHomeomorph.measurableEmbedding).2 hi
    have he : ⇑Complex.measurableEquivRealProd = ⇑equivRealProdCLM := by
      funext w
      simp [Complex.measurableEquivRealProd_apply, equivRealProdCLM_apply]
    have hpre : equivRealProdCLM ⁻¹' (equivRealProdCLM.symm ⁻¹' Sᶜ) = Sᶜ := by
      ext w
      simp
    rwa [he, hpre] at h
  intro z hz
  refine ContinuousLinearMap.ext fun v ↦ ?_
  set f := fun w ↦ StrongDual.extendRCLike (𝕜 := ℂ) (θ w) v
  have hf : DifferentiableOn ℂ f Sᶜ := fun w hw ↦
    (differentiableAt_extendRCLike_apply (hθ w hw).differentiableAt (hcr w hw)
      v).differentiableWithinAt
  -- `f` is square integrable for the weight `(1 + |w|)⁻²`.
  have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 / (1 + ‖w‖) ^ 2) Sᶜ := by
    refine (hiℂ.const_mul (‖v‖ ^ 2)).mono'
      (((hf.continuousOn.norm.pow 2).div
        (by fun_prop : Continuous fun w : ℂ ↦ (1 + ‖w‖) ^ 2).continuousOn
        fun w _ ↦ by positivity).aestronglyMeasurable hm) ?_
    refine (ae_restrict_iff' hm).2 (Filter.Eventually.of_forall fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_sq_extendRCLike_exp_smul_div_le (hle w hw) (η (equivRealProdCLM w)) v
  have h0 := congrArg Complex.re
    (eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq hS hf hint
      (x := equivRealProdCLM.symm z) hz)
  simpa [f, θ, StrongDual.extendRCLike_apply, Complex.exp_ofReal_re, Real.exp_ne_zero] using h0

end TauCeti.HolomorphicFunctions
