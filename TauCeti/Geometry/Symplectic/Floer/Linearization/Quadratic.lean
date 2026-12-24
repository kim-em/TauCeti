/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Adjoint
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator of quadratic Hamiltonians along the origin

Let $`F` be a finite-dimensional complex inner product space, with the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle` ({name}`TauCeti.imInnerSymplecticForm`)
and the complex structure $`i`. The quadratic model operators of the pair of pants and of the
spheres with moving input ends linearize the Floer equation along the constant map $`0`, for
Hamiltonian perturbations whose two components at each point are multiples $`p \|y\|^2` and
$`q \|y\|^2` of the squared norm.

* *The coefficient.* For the complex structure $`i`, the Hamiltonian vector fields $`-2 p i y` and
  $`-2 q i y` are complex linear, so the zeroth-order part of the linearized operator at such a
  point is $`v \mapsto -(2 q v - 2 p i v)`, along every map
  ({forward}`TauCeti.SymplecticForm.floerLinearizationCoeff_mul_norm_sq`). The quadratic model
  operators on the plane, on the pair of pants and on spheres with moving input ends are computed
  from it.
* *The conjugated cokernel equation.* If the zeroth-order part is $`-(\sigma(1) v + \sigma(i) i v)`
  for a real covector $`\sigma` of $`\mathbb{C}`, the derivative of an exponent $`g`, then a
  covector field annihilated by the formal adjoint satisfies
  $`\partial s \eta + (\partial t \eta) \circ i + \sigma(1) \eta + \sigma(i) \eta \circ i = 0`: the
  weighted field $`e^g \eta` satisfies the Cauchy–Riemann equation
  ({forward}`TauCeti.SymplecticForm.cauchyRiemann_of_floerLinearizationAdjoint_eq_zero`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, where
  the linearized operators of quadratic Hamiltonians serve as models for the index.
-/

public section

noncomputable section

open Complex ContinuousLinearMap

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The zeroth-order coefficient for quadratic Hamiltonians.* Along any map {lean}`u`, for the
complex structure $`i` and Hamiltonians whose components at {lean}`z` are $`p \|y\|^2` and
$`q \|y\|^2`, the zeroth-order part of the linearized operator at {lean}`z` is
$`v \mapsto -(2 q v - 2 p i v)`. -/
theorem floerLinearizationCoeff_mul_norm_sq {Ks Kt : ℝ × ℝ → F → ℝ} {u : ℝ × ℝ → F}
    {z : ℝ × ℝ} {p q : ℝ}
    (hKs : Ks z = fun y ↦ p * ‖y‖ ^ 2) (hKt : Kt z = fun y ↦ q * ‖y‖ ^ 2) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt u z v =
      -((2 * q) • v - (2 * p) • (I • v)) := by
  rw [floerLinearizationCoeff_apply, hKs, hKt,
    hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq,
    hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  simp only [fderiv_fun_const, zero_apply, zero_sub,
    fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id, smul_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, smul_smul, ← Complex.coe_smul]
  rw [← neg_smul, ← sub_smul, ← sub_smul, ← neg_smul]
  congr 1
  push_cast
  linear_combination (2 * q : ℂ) * I_sq

/-- *The conjugated cokernel equation.* Let the zeroth-order part of the linearized operator along
$`0` at {lean}`z`, for the complex structure $`i`, be $`v \mapsto -(\sigma(1) v + \sigma(i) i v)`
for a real covector {lean}`σ` of $`\mathbb{C}`. If the formal adjoint annihilates a covector field
{lean}`η` differentiable at {lean}`z`, then
$`\partial s \eta + \sigma(1) \eta + ((\partial t \eta) \circ i + \sigma(i) \eta \circ i) = 0` at
{lean}`z`: when {lean}`σ` is the derivative of an exponent $`g`, the weighted field $`e^g \eta`
satisfies the Cauchy–Riemann equation there. -/
theorem cauchyRiemann_of_floerLinearizationAdjoint_eq_zero (ω : SymplecticForm F)
    {Ks Kt : ℝ × ℝ → F → ℝ} {σ : ℂ →L[ℝ] ℝ} {η : ℝ × ℝ → F →L[ℝ] ℝ} {z : ℝ × ℝ}
    (hη : DifferentiableAt ℝ η z)
    (hC : ∀ v, ω.floerLinearizationCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt (fun _ ↦ 0) z v = -(σ 1 • v + σ I • (I • v)))
    (hD : ω.floerLinearizationAdjoint
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt (fun _ ↦ 0) η z = 0) (u : F) :
    fderiv ℝ η z (1, 0) u + σ 1 * η z u + (fderiv ℝ η z (0, 1) (I • u) + σ I * η z (I • u)) =
      0 := by
  rw [floerLinearizationAdjoint_eq_neg hη (differentiableAt_const _), fderiv_fun_const,
    neg_eq_zero] at hD
  have h := congrArg (fun T : F →L[ℝ] ℝ ↦ T u) hD
  simp only [zero_apply, zero_sub,
    add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    neg_apply, hC, map_neg, neg_neg,
    map_add, map_smul, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, ContinuousLinearMap.comp_neg] at h
  rw [stdComplexLineReal_eq, stdComplexLineImag_eq, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

end TauCeti.SymplecticForm
