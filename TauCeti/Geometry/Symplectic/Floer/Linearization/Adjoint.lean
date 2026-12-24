/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.Constructions.SumProd
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal adjoint of the linearized Floer operator

Let $`u : \mathbb{R} \times \mathbb{R} \to V` be a map into a finite-dimensional symplectic vector
space, and let $`D \xi = \partial s \xi + J(z, u z) \partial t \xi + C(z) \xi` be the linearized
Floer operator along $`u` ({name}`TauCeti.SymplecticForm.floerLinearization`), written with its
zeroth-order part $`C` = {name}`TauCeti.SymplecticForm.floerLinearizationCoeff`
({name (full := TauCeti.SymplecticForm.floerLinearization_eq_add)}`floerLinearization_eq_add`). The
coefficients $`J(z, u z)` and $`C(z)` depend on the domain point, through $`z` and through $`u`.

Cokernel elements of $`D` are fields $`\eta`, defined on $`\mathbb{R} \times \mathbb{R}` with values
the continuous $`\mathbb{R}`-linear maps from $`V` to $`\mathbb{R}`, of covectors annihilating its
range for the duality pairing $`\int \eta(D \xi) \, ds \, dt`. This is the form in which the
transversality arguments of {module -checked}`TauCeti.Geometry.Symplectic.Floer.Perturbation.Basic`
and {module -checked}`TauCeti.Geometry.Symplectic.Floer.Transversality.AlmostComplexVariation` take
them: Hamiltonian variations of the perturbation, and variations of the almost complex structure at
injective points, force such an $`\eta` to vanish on an open set. The pairing uses no metric on
$`V`, so no compatibility of $`J` with $`\omega` is needed in this file (the $`\omega`-form below
only asks that $`J` preserve $`\omega`), and $`J` need not square to $`-1`.

Integrating by parts against this pairing gives the *formal adjoint*

$`D^* \eta = -\partial s \eta - \partial t (\eta \circ J(z, u z)) + \eta \circ C(z)`

({forward}`TauCeti.SymplecticForm.floerLinearizationAdjoint`), again a field of covectors.

* *Cauchy–Riemann form.* Expanding $`\partial t (\eta \circ J)`, the adjoint is
  $`D^* \eta = -(\partial s \eta + (\partial t \eta) \circ J + \eta \circ (\partial t J - C))`
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_eq_neg)}`floerLinearizationAdjoint_eq_neg`),
  where $`\partial t J` is the $`t`-derivative of $`z \mapsto J(z, u z)`. So $`D^* \eta = 0` is a
  first-order real Cauchy–Riemann equation for $`\eta` with leading coefficient
  $`\theta \mapsto \theta \circ J`, which is again a complex structure, on the dual space, when $`J`
  is one: this is the equation on which unique continuation for cokernel elements acts. Written
  through $`\omega` as the vector field $`\zeta = (\omega^\flat)^{-1} \circ \eta`
  ({name (full := TauCeti.SymplecticForm.fderiv_flatEquiv_symm_apply)}`fderiv_flatEquiv_symm_apply`),
  at a point where $`J` preserves $`\omega` the adjoint is $`-\omega^\flat` of
  $`\partial s \zeta - J \partial t \zeta + A^T \zeta`, a Cauchy–Riemann operator for $`-J`, with
  $`A = \partial t J - C` and $`{}^T` the $`\omega`-transpose
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_eq_neg_flatEquiv)}`floerLinearizationAdjoint_eq_neg_flatEquiv`);
  for a constant structure $`J_0` and the zero perturbation, $`A = 0`
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_const_eq_neg_flatEquiv)}`floerLinearizationAdjoint_const_eq_neg_flatEquiv`),
  and $`D^* \eta = 0` reads $`\partial s \eta = -(\partial t \eta) \circ J_0`
  ({forward (full := TauCeti.SymplecticForm.fderiv_apply_eq_neg_fderiv_apply_apply_of_floerLinearizationAdjoint_eq_zero)}`fderiv_apply_eq_neg_fderiv_apply_apply_of_floerLinearizationAdjoint_eq_zero`).
  From the first form, two adjoints differ on $`\eta` by at most
  $`\|J - J_1\| \|\partial t \eta\| + \|A - A_1\| \|\eta\|`
  ({forward (full := TauCeti.SymplecticForm.norm_floerLinearizationAdjoint_sub_floerLinearizationAdjoint_le)}`norm_floerLinearizationAdjoint_sub_floerLinearizationAdjoint_le`),
  and translating the data, the map and $`\eta` translates the adjoint
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_comp_add_right)}`floerLinearizationAdjoint_comp_add_right`).
  The adjoint on $`\eta` only sees the data over the support of $`\eta`: the structures near it and
  the perturbation on it
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_congr_data_of_tsupport)}`floerLinearizationAdjoint_congr_data_of_tsupport`),
  and the map near it
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_congr_map_of_tsupport)}`floerLinearizationAdjoint_congr_map_of_tsupport`).
* *Weights.* Multiplying $`\eta` by a function $`\beta(s)` gives $`\beta D^* \eta - \beta' \eta`
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_smul_fst)}`floerLinearizationAdjoint_smul_fst`);
  for a function $`f` of both variables the derivative of $`f` in $`t` also enters, through
  $`\eta \circ J`
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_fun_smul)}`floerLinearizationAdjoint_fun_smul`),
  so $`\|D^* (f \eta)\| \le |f| \|D^* \eta\| + \|df\| (1 + \|J\|) \|\eta\|`
  ({forward (full := TauCeti.SymplecticForm.norm_floerLinearizationAdjoint_fun_smul_le)}`norm_floerLinearizationAdjoint_fun_smul_le`),
  which is $`\|df\| (1 + \|J\|) \|\eta\|` when $`D^* \eta = 0`
  ({forward (full := TauCeti.SymplecticForm.norm_floerLinearizationAdjoint_fun_smul_le_of_eq_zero)}`norm_floerLinearizationAdjoint_fun_smul_le_of_eq_zero`),
  and for $`|f| \le 1`, $`\|df\| \le M` and $`\|J\| \le B`,
  $`\|D^* (f \eta)\|^2 \le 2 \|D^* \eta\|^2 + 2 (M (1 + B))^2 \|\eta\|^2`
  ({forward (full := TauCeti.SymplecticForm.norm_floerLinearizationAdjoint_fun_smul_sq_le)}`norm_floerLinearizationAdjoint_fun_smul_sq_le`).
  In particular the weight $`e^{\delta s}` shifts the adjoint by $`-\delta`
  ({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_exp_smul)}`floerLinearizationAdjoint_exp_smul`).
  Since $`D (e^{-\delta s} \xi) = e^{-\delta s} (D - \delta) \xi`
  ({name}`TauCeti.SymplecticForm.floerLinearization_exp_smul`), this is the weight dual to
  $`e^{-\delta s}`: both conjugated operators are $`D - \delta` and its adjoint $`D^* - \delta`.
  Integrated against a continuous weight $`w \ge 0`, a cutoff $`\beta` with values in $`[0, 1]`
  costs $`\int w \|D^* (\beta \eta)\|^2 \le 2 \int w \|D^* \eta\|^2 + C \int_K \|\eta\|^2`, with
  $`K` a compact set off which $`d\beta` vanishes
  ({forward (full := TauCeti.SymplecticForm.exists_integral_mul_norm_floerLinearizationAdjoint_smul_sq_le)}`exists_integral_mul_norm_floerLinearizationAdjoint_smul_sq_le`,
  the weighted adjoint counterpart of
  {name (full := TauCeti.SymplecticForm.exists_integral_norm_floerLinearization_smul_sq_le)}`exists_integral_norm_floerLinearization_smul_sq_le`);
  the weighted square norm of $`D^* \eta` is integrable for $`\eta` of compact support in an open
  set on which the data and the weight are regular
  ({forward (full := TauCeti.SymplecticForm.integrable_mul_norm_floerLinearizationAdjoint_sq)}`integrable_mul_norm_floerLinearizationAdjoint_sq`).
* *Green's formula.* Pointwise,
  $`\eta(D \xi) = (D^* \eta)(\xi) + \partial s (\eta(\xi)) + \partial t ((\eta \circ J)(\xi))`
  ({forward (full := TauCeti.SymplecticForm.apply_floerLinearization_eq_floerLinearizationAdjoint_apply_add)}`apply_floerLinearization_eq_floerLinearizationAdjoint_apply_add`).
  Integrated, when the common support of $`\eta` and $`\xi` is compact and $`\eta`, $`\xi` and the
  data are $`C^1` (Hamiltonians $`C^2`) on it, $`\int \eta(D \xi) = \int (D^* \eta)(\xi)` over the
  plane
  ({forward (full := TauCeti.SymplecticForm.integral_apply_floerLinearization_eq_integral_floerLinearizationAdjoint_apply)}`integral_apply_floerLinearization_eq_integral_floerLinearizationAdjoint_apply`).
  Over a closed rectangle, with regularity only on the rectangle, the same identity holds when
  $`\eta(\xi)` takes equal values on the two vertical sides and $`(\eta \circ J)(\xi)` on the two
  horizontal sides
  ({forward (full := TauCeti.SymplecticForm.setIntegral_apply_floerLinearization_eq_setIntegral_floerLinearizationAdjoint_apply)}`setIntegral_apply_floerLinearization_eq_setIntegral_floerLinearizationAdjoint_apply`,
  by the divergence theorem); on $`[a, b] \times [0, 1]` this covers $`\xi` vanishing at $`s = a, b`
  with $`\eta`, $`\xi` and $`J(\cdot, u \cdot)` of period one in $`t`.
* *Classical cokernel elements.* If $`\eta` is $`C^1` on an open set $`U`, then it annihilates
  $`D \xi` for every smooth $`\xi` compactly supported in $`U` exactly when $`D^* \eta = 0` on $`U`
  ({forward (full := TauCeti.SymplecticForm.forall_integral_apply_floerLinearization_eq_zero_iff)}`forall_integral_apply_floerLinearization_eq_zero_iff`).
  This is the fundamental lemma of the calculus of variations
  ({name}`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), applied to Green's formula with
  test maps $`\varphi v`.

For the cylindrical datum $`(J_t, 0, H_t)`, the zeroth-order coefficient $`\partial t J - C` at $`z`
is a continuous function {forward}`TauCeti.SymplecticForm.cylindricalAdjointCoeff` evaluated at
$`(t, w z, \partial t w z)` of the time, the value and the slice velocity of the map
({forward (full := TauCeti.SymplecticForm.fderiv_sub_floerLinearizationCoeff_eq_cylindricalAdjointCoeff)}`fderiv_sub_floerLinearizationCoeff_eq_cylindricalAdjointCoeff`,
{forward (full := TauCeti.SymplecticForm.continuous_cylindricalAdjointCoeff)}`continuous_cylindricalAdjointCoeff`),
uniformly continuous near the curve of a stationary cylinder
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_norm_cylindricalAdjointCoeff_sub_le)}`exists_pos_forall_norm_cylindricalAdjointCoeff_sub_le`).
This is how the coefficients of the adjoint along maps close to an orbit in $`C^1` are compared with
those at the orbit.

For $`t`-dependent data along a stationary map, the metric version of this adjoint, for the pairing
$`\int \omega(\cdot, J_t \cdot)`, is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Adjoint")}`TauCeti.Floer.stationaryCylinderAdjoint`.
The regularity of weak ($`L^2`) cokernel elements, which makes them $`C^1`, is not treated here.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix C.1, on the formal adjoint of a real
  Cauchy–Riemann operator and the cokernel in transversality arguments.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open Set Filter MeasureTheory Topology ContinuousLinearMap

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {u ξ : ℝ × ℝ → V} {η η₁ η₂ : ℝ × ℝ → V →L[ℝ] ℝ} {z : ℝ × ℝ}

/-- The *formal adjoint* of the linearized Floer operator along {lean}`u`, for the duality pairing
$`\int \eta(\xi) \, ds \, dt` between covector fields {lean}`η` and maps $`\xi`:

$`D^* \eta = -\partial s \eta - \partial t (\eta \circ J(z, u z)) + \eta \circ C(z)`,

with $`C` = {name}`floerLinearizationCoeff` the zeroth-order part of {name}`floerLinearization`. -/
noncomputable def floerLinearizationAdjoint (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) (z : ℝ × ℝ) : V →L[ℝ] ℝ :=
  -fderiv ℝ η z stdComplexLineReal -
      fderiv ℝ (fun w ↦ (η w).comp (J w (u w))) z stdComplexLineImag +
    (η z).comp (ω.floerLinearizationCoeff J Ks Kt u z)

/-- The coordinate expression of the formal adjoint. -/
theorem floerLinearizationAdjoint_def (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) (z : ℝ × ℝ) :
    ω.floerLinearizationAdjoint J Ks Kt u η z =
      -fderiv ℝ η z stdComplexLineReal -
          fderiv ℝ (fun w ↦ (η w).comp (J w (u w))) z stdComplexLineImag +
        (η z).comp (ω.floerLinearizationCoeff J Ks Kt u z) :=
  (rfl)

/-! ### Linearity and locality -/

/-- The formal adjoint sends the zero covector field to zero. -/
@[simp]
theorem floerLinearizationAdjoint_zero (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerLinearizationAdjoint J Ks Kt u 0 z = 0 := by
  simp [floerLinearizationAdjoint_def]

/-- The formal adjoint respects real scaling. -/
@[simp]
theorem floerLinearizationAdjoint_smul (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) (z : ℝ × ℝ) (c : ℝ) :
    ω.floerLinearizationAdjoint J Ks Kt u (c • η) z =
      c • ω.floerLinearizationAdjoint J Ks Kt u η z := by
  have h : (fun w ↦ ((c • η) w).comp (J w (u w))) = c • fun w ↦ (η w).comp (J w (u w)) := by
    ext w
    simp
  rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, h,
    fderiv_const_smul_field (𝕜 := ℝ) (f := η) c,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fun w ↦ (η w).comp (J w (u w))) c]
  simp only [Pi.smul_apply, smul_apply, smul_comp, smul_add, smul_sub, smul_neg]

/-- The formal adjoint is additive on covector fields differentiable at the domain point, when
$`w \mapsto J(w, u w)` is differentiable there. -/
@[simp]
theorem floerLinearizationAdjoint_add (hη₁ : DifferentiableAt ℝ η₁ z)
    (hη₂ : DifferentiableAt ℝ η₂ z) (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    ω.floerLinearizationAdjoint J Ks Kt u (η₁ + η₂) z =
      ω.floerLinearizationAdjoint J Ks Kt u η₁ z + ω.floerLinearizationAdjoint J Ks Kt u η₂ z := by
  have h : (fun w ↦ ((η₁ + η₂) w).comp (J w (u w))) =
      (fun w ↦ (η₁ w).comp (J w (u w))) + fun w ↦ (η₂ w).comp (J w (u w)) := by
    ext w
    simp
  rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, floerLinearizationAdjoint_def,
    h, fderiv_add hη₁ hη₂, fderiv_add (hη₁.clm_comp hJu) (hη₂.clm_comp hJu)]
  simp only [add_apply, Pi.add_apply, add_comp]
  abel

/-- The formal adjoint is subtractive on covector fields differentiable at the domain point, when
$`w \mapsto J(w, u w)` is differentiable there. -/
@[simp]
theorem floerLinearizationAdjoint_sub (hη₁ : DifferentiableAt ℝ η₁ z)
    (hη₂ : DifferentiableAt ℝ η₂ z) (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    ω.floerLinearizationAdjoint J Ks Kt u (η₁ - η₂) z =
      ω.floerLinearizationAdjoint J Ks Kt u η₁ z - ω.floerLinearizationAdjoint J Ks Kt u η₂ z := by
  have h : (fun w ↦ ((η₁ - η₂) w).comp (J w (u w))) =
      (fun w ↦ (η₁ w).comp (J w (u w))) - fun w ↦ (η₂ w).comp (J w (u w)) := by
    ext w
    simp
  rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, floerLinearizationAdjoint_def,
    h, fderiv_sub hη₁ hη₂, fderiv_sub (hη₁.clm_comp hJu) (hη₂.clm_comp hJu)]
  simp only [sub_apply, Pi.sub_apply, sub_comp]
  abel

/-- The formal adjoint at {lean}`z` depends only on the germ of the covector field at {lean}`z`. -/
theorem floerLinearizationAdjoint_congr_of_eventuallyEq (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {z : ℝ × ℝ}
    (h : η₁ =ᶠ[𝓝 z] η₂) :
    ω.floerLinearizationAdjoint J Ks Kt u η₁ z = ω.floerLinearizationAdjoint J Ks Kt u η₂ z := by
  have hc : (fun w ↦ (η₁ w).comp (J w (u w))) =ᶠ[𝓝 z] fun w ↦ (η₂ w).comp (J w (u w)) :=
    h.mono fun w hw ↦ by simp only [hw]
  rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, h.fderiv_eq, hc.fderiv_eq,
    h.eq_of_nhds]

/-- The formal adjoint at {lean}`z` depends on the structures {lean}`J` only near {lean}`z`, through
the $`t`-derivative of $`w \mapsto \eta w \circ J(w, u w)`, and on the perturbation {lean}`Ks`,
{lean}`Kt` only at {lean}`z`, through the zeroth-order coefficient. -/
theorem floerLinearizationAdjoint_congr_data (ω : SymplecticForm V)
    {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) {z : ℝ × ℝ} (hJ : J =ᶠ[𝓝 z] J') (hKs : Ks z = Ks' z)
    (hKt : Kt z = Kt' z) :
    ω.floerLinearizationAdjoint J Ks Kt u η z = ω.floerLinearizationAdjoint J' Ks' Kt' u η z := by
  have hc : (fun w ↦ (η w).comp (J w (u w))) =ᶠ[𝓝 z] fun w ↦ (η w).comp (J' w (u w)) :=
    hJ.mono fun w hw ↦ by simp only [hw]
  rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, hc.fderiv_eq,
    ω.floerLinearizationCoeff_congr_data u hJ.eq_of_nhds hKs hKt]

/-- *Translation invariance of the formal adjoint.* Translating the data, the map and the covector
field by {lean}`v` translates the formal adjoint by {lean}`v`, as for the linearized operator
({name}`floerLinearization_comp_add_right`). -/
theorem floerLinearizationAdjoint_comp_add_right (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) (v z : ℝ × ℝ) :
    ω.floerLinearizationAdjoint (fun w ↦ J (w + v)) (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v))
        (fun w ↦ u (w + v)) (fun w ↦ η (w + v)) z =
      ω.floerLinearizationAdjoint J Ks Kt u η (z + v) := by
  simp only [floerLinearizationAdjoint_def, fderiv_comp_add_right,
    fderiv_comp_add_right (f := fun w ↦ (η w).comp (J w (u w)))]
  congr 2
  ext y
  simp only [floerLinearizationCoeff_apply, fderiv_comp_add_right]

/-- The formal adjoint vanishes off the topological support of the covector field. -/
theorem floerLinearizationAdjoint_of_notMem_tsupport (hz : z ∉ tsupport η) :
    ω.floerLinearizationAdjoint J Ks Kt u η z = 0 := by
  rw [floerLinearizationAdjoint_congr_of_eventuallyEq ω J Ks Kt u
    (notMem_tsupport_iff_eventuallyEq.1 hz), floerLinearizationAdjoint_zero]

/-- The formal adjoint on a covector field {lean}`η` depends on the data only over the topological
support of {lean}`η`: near each of its points for the structures {lean}`J`, and at the point for the
perturbation {lean}`Ks`, {lean}`Kt`. This is the counterpart of
{name}`floerLinearization_congr_data_of_tsupport`. -/
theorem floerLinearizationAdjoint_congr_data_of_tsupport (ω : SymplecticForm V)
    {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ)
    (h : ∀ z ∈ tsupport η, J =ᶠ[𝓝 z] J' ∧ Ks z = Ks' z ∧ Kt z = Kt' z) :
    ω.floerLinearizationAdjoint J Ks Kt u η = ω.floerLinearizationAdjoint J' Ks' Kt' u η := by
  funext z
  by_cases hz : z ∈ tsupport η
  · obtain ⟨hJ, hKs, hKt⟩ := h z hz
    exact ω.floerLinearizationAdjoint_congr_data u η hJ hKs hKt
  · rw [floerLinearizationAdjoint_of_notMem_tsupport hz,
      floerLinearizationAdjoint_of_notMem_tsupport hz]

/-- The formal adjoint at {lean}`z` depends only on the germ of the map at {lean}`z`. -/
theorem floerLinearizationAdjoint_congr_map_of_eventuallyEq (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u u' : ℝ × ℝ → V}
    (η : ℝ × ℝ → V →L[ℝ] ℝ) {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] u') :
    ω.floerLinearizationAdjoint J Ks Kt u η z = ω.floerLinearizationAdjoint J Ks Kt u' η z := by
  have hc : (fun w ↦ (η w).comp (J w (u w))) =ᶠ[𝓝 z] fun w ↦ (η w).comp (J w (u' w)) :=
    h.mono fun w hw ↦ by simp only [hw]
  rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, hc.fderiv_eq,
    ω.floerLinearizationCoeff_congr_of_eventuallyEq J Ks Kt h]

/-- The formal adjoint on a covector field {lean}`η` depends on the map only near the topological
support of {lean}`η`. This is the counterpart for the map of
{name}`floerLinearizationAdjoint_congr_data_of_tsupport`. -/
theorem floerLinearizationAdjoint_congr_map_of_tsupport (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u u' : ℝ × ℝ → V}
    (η : ℝ × ℝ → V →L[ℝ] ℝ) (h : ∀ z ∈ tsupport η, u =ᶠ[𝓝 z] u') :
    ω.floerLinearizationAdjoint J Ks Kt u η = ω.floerLinearizationAdjoint J Ks Kt u' η := by
  funext z
  by_cases hz : z ∈ tsupport η
  · exact ω.floerLinearizationAdjoint_congr_map_of_eventuallyEq J Ks Kt η (h z hz)
  · rw [floerLinearizationAdjoint_of_notMem_tsupport hz,
      floerLinearizationAdjoint_of_notMem_tsupport hz]

/-! ### The Cauchy–Riemann form and weights -/

/-- *The formal adjoint as a Cauchy–Riemann operator.* For a covector field {lean}`η` and
$`w \mapsto J(w, u w)` differentiable at {lean}`z`,
$`D^* \eta = -(\partial s \eta + (\partial t \eta) \circ J + \eta \circ (\partial t J - C))`, where
$`\partial t J` is the $`t`-derivative of $`w \mapsto J(w, u w)` and $`C` =
{name}`floerLinearizationCoeff`. -/
theorem floerLinearizationAdjoint_eq_neg (hη : DifferentiableAt ℝ η z)
    (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    ω.floerLinearizationAdjoint J Ks Kt u η z =
      -(fderiv ℝ η z stdComplexLineReal + (fderiv ℝ η z stdComplexLineImag).comp (J z (u z)) +
        (η z).comp (fderiv ℝ (fun w ↦ J w (u w)) z stdComplexLineImag -
          ω.floerLinearizationCoeff J Ks Kt u z)) := by
  rw [floerLinearizationAdjoint_def, fderiv_clm_comp hη hJu]
  simp only [add_apply, comp_apply, compL_apply, flip_apply, comp_sub]
  abel

/-- *The formal adjoint through {lean}`ω`.* Write a covector field as
$`\eta = \omega^\flat \circ \zeta`, where $`\omega^\flat v = \omega(v, \cdot)`. At a point where
$`J(z, u z)` preserves {lean}`ω`, the formal adjoint is $`-\omega^\flat` of

$`\partial s \zeta - J(z, u z) \partial t \zeta + A^T \zeta`,

where $`A = \partial t J - C` is the zeroth-order coefficient of
{name}`floerLinearizationAdjoint_eq_neg` and $`{}^T` is the {lean}`ω`-transpose. This is a
Cauchy–Riemann operator for $`-J`, which is compatible with $`-\omega` when {lean}`J` is compatible
with {lean}`ω`. -/
theorem floerLinearizationAdjoint_eq_neg_flatEquiv (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {z : ℝ × ℝ} (hη : DifferentiableAt ℝ η z)
    (hJu : DifferentiableAt ℝ (fun w ↦ (J w (u w)).toLinearMap.toContinuousLinearMap) z)
    (hc : ω.Invariant (J z (u z))) :
    ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η
        z =
      -ω.flatEquiv (fderiv ℝ (fun w ↦ ω.flatEquiv.symm (η w)) z stdComplexLineReal +
        (-J z (u z)) (fderiv ℝ (fun w ↦ ω.flatEquiv.symm (η w)) z stdComplexLineImag) +
        ω.leftAdjointL (fderiv ℝ (fun w ↦ (J w (u w)).toLinearMap.toContinuousLinearMap) z
            stdComplexLineImag -
          ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
            u z) (ω.flatEquiv.symm (η z))) := by
  rw [floerLinearizationAdjoint_eq_neg hη hJu, fderiv_flatEquiv_symm_apply,
    fderiv_flatEquiv_symm_apply]
  ext w
  simp only [ContinuousLinearMap.comp_apply, map_neg,
    flatEquiv_apply, map_add, apply_leftAdjointL_apply, apply_flatEquiv_symm_apply, neg_apply,
    add_apply, AlmostComplexStructure.neg_apply, hc.apply_apply_eq_neg,
    LinearMap.coe_toContinuousLinearMap']
  ring

/-- *The formal adjoint of constant data.* For a constant {lean}`ω`-invariant structure {lean}`J₀`
and the zero perturbation, the formal adjoint along any map is
$`-\omega^\flat (\partial s \zeta - J_0 \partial t \zeta)` for
$`\zeta = (\omega^\flat)^{-1} \circ \eta`: a Cauchy–Riemann operator for $`-J_0`. -/
theorem floerLinearizationAdjoint_const_eq_neg_flatEquiv (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (u : ℝ × ℝ → V) {η : ℝ × ℝ → V →L[ℝ] ℝ} {z : ℝ × ℝ}
    (hη : DifferentiableAt ℝ η z) (h : ω.Invariant J₀) :
    ω.floerLinearizationAdjoint (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) u η z =
      -ω.flatEquiv (fderiv ℝ (fun w ↦ ω.flatEquiv.symm (η w)) z stdComplexLineReal +
        (-J₀) (fderiv ℝ (fun w ↦ ω.flatEquiv.symm (η w)) z stdComplexLineImag)) := by
  rw [ω.floerLinearizationAdjoint_eq_neg_flatEquiv (J := fun _ _ ↦ J₀) hη
    (differentiableAt_const _) h,
    ω.floerLinearizationCoeff_eq_zero_of_eq_base u (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  simp

/-- *The formal adjoint of constant data as a Cauchy–Riemann equation.* For a constant
{lean}`ω`-invariant structure {lean}`J₀` and the zero perturbation, a covector field annihilated by
the formal adjoint at {lean}`z` satisfies $`\partial s \eta = -(\partial t \eta) \circ J_0` there.
-/
theorem fderiv_apply_eq_neg_fderiv_apply_apply_of_floerLinearizationAdjoint_eq_zero
    {J₀ : AlmostComplexStructure V} (hJ₀ : ω.Invariant J₀) (u : ℝ × ℝ → V)
    (hD : ω.floerLinearizationAdjoint (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) u η z = 0) (y : V) :
    fderiv ℝ η z (1, 0) y = -fderiv ℝ η z (0, 1) (J₀ y) := by
  by_cases hη : DifferentiableAt ℝ η z
  swap
  · simp [fderiv_zero_of_not_differentiableAt hη]
  rw [floerLinearizationAdjoint_const_eq_neg_flatEquiv ω u hη hJ₀, neg_eq_zero,
    ω.flatEquiv.map_eq_zero_iff] at hD
  simp only [fderiv_flatEquiv_symm_apply, stdComplexLineReal_eq, stdComplexLineImag_eq,
    AlmostComplexStructure.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at hD
  -- `hD` says `ω♭⁻¹ (∂s η) = J₀ (ω♭⁻¹ (∂t η))`; pair both sides with `y` through `ω`.
  simpa [hJ₀.apply_apply_eq_neg] using congr(ω $hD y)

/-- *Comparing two formal adjoints.* At a point where $`w \mapsto J(w, u w)` and
$`w \mapsto J_1(w, u_1 w)` are differentiable, the formal adjoints along two data sets differ on
{lean}`η` by at most
$`\|J(z, u z) - J_1(z, u_1 z)\| \|\partial t \eta\| + \|A(z) - A_1(z)\| \|\eta\|`, where
$`A = \partial t J - C` is the zeroth-order coefficient of the Cauchy–Riemann form
{name}`floerLinearizationAdjoint_eq_neg`. This is the adjoint counterpart of
{name}`norm_floerLinearization_sub_floerLinearization_le`. -/
theorem norm_floerLinearizationAdjoint_sub_floerLinearizationAdjoint_le
    {J₁ : ℝ × ℝ → V → V →L[ℝ] V} {Ks₁ Kt₁ : ℝ × ℝ → V → ℝ} {u₁ : ℝ × ℝ → V}
    (hη : DifferentiableAt ℝ η z) (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z)
    (hJu₁ : DifferentiableAt ℝ (fun w ↦ J₁ w (u₁ w)) z) :
    ‖ω.floerLinearizationAdjoint J Ks Kt u η z - ω.floerLinearizationAdjoint J₁ Ks₁ Kt₁ u₁ η z‖ ≤
      ‖J z (u z) - J₁ z (u₁ z)‖ * ‖fderiv ℝ η z stdComplexLineImag‖ +
        ‖(fderiv ℝ (fun w ↦ J w (u w)) z stdComplexLineImag -
              ω.floerLinearizationCoeff J Ks Kt u z) -
            (fderiv ℝ (fun w ↦ J₁ w (u₁ w)) z stdComplexLineImag -
              ω.floerLinearizationCoeff J₁ Ks₁ Kt₁ u₁ z)‖ * ‖η z‖ := by
  rw [floerLinearizationAdjoint_eq_neg hη hJu, floerLinearizationAdjoint_eq_neg hη hJu₁,
    show ∀ a b c b' c' : V →L[ℝ] ℝ, -(a + b + c) - -(a + b' + c') = -((b - b') + (c - c')) by
      intro a b c b' c'; abel, norm_neg, ← comp_sub, ← comp_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    exact (opNorm_comp_le _ _).trans_eq (mul_comm _ _)

/-- *Multiplying by a function.* If {lean}`f` and {lean}`η` are differentiable at {lean}`z`, the
formal adjoint sends $`f \eta` to
$`f D^* \eta - (\partial s f) \eta - (\partial t f) (\eta \circ J(z, u z))`: the leading terms
$`-\partial s \eta` and $`-\partial t (\eta \circ J)` differentiate the factor. This is the adjoint
counterpart of {name}`floerLinearization_fun_smul`. -/
theorem floerLinearizationAdjoint_fun_smul {f : ℝ × ℝ → ℝ} (hf : DifferentiableAt ℝ f z)
    (hη : DifferentiableAt ℝ η z) (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z =
      f z • ω.floerLinearizationAdjoint J Ks Kt u η z - fderiv ℝ f z stdComplexLineReal • η z -
        fderiv ℝ f z stdComplexLineImag • (η z).comp (J z (u z)) := by
  have hd : HasFDerivAt (fun w ↦ f w • η w) _ z := hf.hasFDerivAt.smul hη.hasFDerivAt
  have hc : (fun w ↦ (f w • η w).comp (J w (u w))) = fun w ↦ f w • (η w).comp (J w (u w)) := by
    ext w
    simp
  have hdc : HasFDerivAt (fun w ↦ f w • (η w).comp (J w (u w))) _ z :=
    hf.hasFDerivAt.smul (hη.clm_comp hJu).hasFDerivAt
  rw [floerLinearizationAdjoint_def, hd.fderiv, hc, hdc.fderiv, floerLinearizationAdjoint_def]
  simp only [add_apply, smul_apply, smulRight_apply, smul_comp]
  module

/-- *Multiplying by a function of $`s`.* If {lean}`β` has derivative {lean}`β'` at $`s`, the formal
adjoint at $`z = (s, t)` sends $`\beta(s) \eta` to $`\beta(s) D^* \eta - \beta' \eta`: the factor
only differentiates in the $`s` direction, where the adjoint has the leading term $`-\partial s`.
This is the case $`f(s, t) = \beta(s)` of {name}`floerLinearizationAdjoint_fun_smul`. -/
theorem floerLinearizationAdjoint_smul_fst {β : ℝ → ℝ} {β' : ℝ} (hβ : HasDerivAt β β' z.1)
    (hη : DifferentiableAt ℝ η z) (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ β w.1 • η w) z =
      β z.1 • ω.floerLinearizationAdjoint J Ks Kt u η z - β' • η z := by
  have hb : HasFDerivAt (fun w : ℝ × ℝ ↦ β w.1) _ z := hβ.hasFDerivAt.comp z hasFDerivAt_fst
  rw [floerLinearizationAdjoint_fun_smul hb.differentiableAt hη hJu, hb.fderiv]
  simp [stdComplexLineReal_fst, stdComplexLineImag_fst]

/-- *The adjoint on a cut-off covector field, pointwise.* At a point where {lean}`f`, {lean}`η` and
$`w \mapsto J(w, u w)` are differentiable,
$`\|D^* (f \eta)\| \le |f| \|D^* \eta\| + \|df\| (1 + \|J\|) \|\eta\|`. -/
theorem norm_floerLinearizationAdjoint_fun_smul_le {f : ℝ × ℝ → ℝ} (hf : DifferentiableAt ℝ f z)
    (hη : DifferentiableAt ℝ η z) (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    ‖ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z‖ ≤
      |f z| * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ +
        ‖fderiv ℝ f z‖ * (1 + ‖J z (u z)‖) * ‖η z‖ := by
  have hre : ‖fderiv ℝ f z stdComplexLineReal‖ ≤ ‖fderiv ℝ f z‖ :=
    (le_opNorm _ _).trans (by simp [stdComplexLineReal])
  have him : ‖fderiv ℝ f z stdComplexLineImag‖ ≤ ‖fderiv ℝ f z‖ :=
    (le_opNorm _ _).trans (by simp [stdComplexLineImag])
  have hJ : ‖(η z).comp (J z (u z))‖ ≤ ‖J z (u z)‖ * ‖η z‖ :=
    (opNorm_comp_le _ _).trans_eq (mul_comm _ _)
  rw [floerLinearizationAdjoint_fun_smul hf hη hJu, sub_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h := norm_add_le (fderiv ℝ f z stdComplexLineReal • η z)
    (fderiv ℝ f z stdComplexLineImag • (η z).comp (J z (u z)))
  rw [norm_smul, norm_smul] at h
  have h₁ := mul_le_mul_of_nonneg_right hre (norm_nonneg (η z))
  have h₂ := mul_le_mul hJ him (norm_nonneg _) (by positivity)
  nlinarith [norm_nonneg (fderiv ℝ f z), norm_nonneg (η z), norm_nonneg (J z (u z))]

/-- *The adjoint on a cut-off solution, pointwise.* If $`D^* \eta = 0` at {lean}`z`, where
{lean}`f`, {lean}`η` and $`w \mapsto J(w, u w)` are differentiable, then
$`\|D^* (f \eta)\| \le \|df\| (1 + \|J\|) \|\eta\|`: the adjoint of $`f \eta` only involves the
derivative of {lean}`f`. -/
theorem norm_floerLinearizationAdjoint_fun_smul_le_of_eq_zero {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f z) (hη : DifferentiableAt ℝ η z)
    (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z)
    (hD : ω.floerLinearizationAdjoint J Ks Kt u η z = 0) :
    ‖ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z‖ ≤
      ‖fderiv ℝ f z‖ * (1 + ‖J z (u z)‖) * ‖η z‖ :=
  (ω.norm_floerLinearizationAdjoint_fun_smul_le hf hη hJu).trans_eq
    (by rw [hD, norm_zero, mul_zero, zero_add])

/-- *The formal adjoint on a cut-off covector field, pointwise.* If $`|f| \le 1`, $`\|df\| \le M`
and $`\|J\| \le B` at {lean}`z`, then
$`\|D^* (f \eta)\|^2 \le 2 \|D^* \eta\|^2 + 2 (M (1 + B))^2 \|\eta\|^2` at {lean}`z`. This is the
adjoint counterpart of {name}`norm_floerLinearization_fun_smul_sq_le`. -/
theorem norm_floerLinearizationAdjoint_fun_smul_sq_le {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f z) (hη : DifferentiableAt ℝ η z)
    (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) (hf₁ : |f z| ≤ 1) {M B : ℝ}
    (hM : ‖fderiv ℝ f z‖ ≤ M) (hB : ‖J z (u z)‖ ≤ B) :
    ‖ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z‖ ^ 2 ≤
      2 * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 + 2 * (M * (1 + B)) ^ 2 * ‖η z‖ ^ 2 := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have h₁ : ‖fderiv ℝ f z stdComplexLineReal • η z‖ ≤ M * ‖η z‖ := by
    rw [norm_smul]
    gcongr
    exact (le_opNorm _ _).trans (by simp [stdComplexLineReal, hM])
  have h₂ : ‖fderiv ℝ f z stdComplexLineImag • (η z).comp (J z (u z))‖ ≤ M * (B * ‖η z‖) := by
    rw [norm_smul]
    gcongr
    · exact (le_opNorm _ _).trans (by simp [stdComplexLineImag, hM])
    · exact (opNorm_comp_le _ _).trans (by rw [mul_comm]; gcongr)
  rw [floerLinearizationAdjoint_fun_smul hf hη hJu, sub_eq_add_neg, sub_eq_add_neg]
  exact norm_smul_add_add_sq_le hf₁ ((norm_neg _).trans_le h₁) ((norm_neg _).trans_le h₂)

/-- *Conjugating the formal adjoint by an exponential weight.* On covector fields of the form
$`e^{\delta s} \eta`, the formal adjoint acts as $`e^{\delta s} (D^* - \delta) \eta`. This is the
dual of {name}`floerLinearization_exp_smul`, where the weight $`e^{-\delta s}` turns $`D` into
$`D - \delta`. -/
theorem floerLinearizationAdjoint_exp_smul (δ : ℝ) (hη : DifferentiableAt ℝ η z)
    (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ Real.exp (δ * w.1) • η w) z =
      Real.exp (δ * z.1) • (ω.floerLinearizationAdjoint J Ks Kt u η z - δ • η z) := by
  have hβ : HasDerivAt (fun s ↦ Real.exp (δ * s)) (Real.exp (δ * z.1) * δ) z.1 := by
    simpa using ((hasDerivAt_id z.1).const_mul δ).exp
  rw [floerLinearizationAdjoint_smul_fst hβ hη hJu, smul_sub, smul_smul]

/-! ### Green's formula -/

/-- *The pointwise Green identity.* For a map {lean}`ξ`, a covector field {lean}`η` and
$`w \mapsto J(w, u w)` differentiable at {lean}`z`,
$`\eta(D \xi) = (D^* \eta)(\xi) + \partial s (\eta(\xi)) + \partial t ((\eta \circ J)(\xi))`. -/
theorem apply_floerLinearization_eq_floerLinearizationAdjoint_apply_add
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z)
    (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) :
    η z (ω.floerLinearization J Ks Kt u ξ z) =
      ω.floerLinearizationAdjoint J Ks Kt u η z (ξ z) +
        fderiv ℝ (fun w ↦ η w (ξ w)) z stdComplexLineReal +
        fderiv ℝ (fun w ↦ (η w).comp (J w (u w)) (ξ w)) z stdComplexLineImag := by
  rw [fderiv_clm_apply hη hξ, fderiv_clm_apply (hη.clm_comp hJu) hξ,
    floerLinearization_eq_add, floerLinearizationAdjoint_def]
  simp only [map_add, add_apply, sub_apply, neg_apply, comp_apply, flip_apply]
  abel

/-- *Continuity of the formal adjoint.* Let {lean}`u` and the covector field {lean}`η` be $`C^1` at
{lean}`z`, and let the coefficients {lean}`J` be $`C^1` and the Hamiltonians $`K_s`, $`K_t` be
$`C^2` at {lean}`(z, u z)`. Then the formal adjoint $`D^* \eta` is continuous at {lean}`z`. -/
theorem continuousAt_floerLinearizationAdjoint
    (hJ : ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z)) (hu : ContDiffAt ℝ 1 u z)
    (hη : ContDiffAt ℝ 1 η z) :
    ContinuousAt (ω.floerLinearizationAdjoint J Ks Kt u η) z := by
  have hA : ContDiffAt ℝ 1 (fun w ↦ (η w).comp (J w (u w))) z :=
    hη.clm_comp (hJ.comp₂ contDiffAt_id hu)
  rw [show ω.floerLinearizationAdjoint J Ks Kt u η = _ from
    funext (ω.floerLinearizationAdjoint_def J Ks Kt u η)]
  exact (((hη.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).neg.sub
    ((hA.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)).add
    (hη.continuousAt.clm_comp (ω.continuousAt_floerLinearizationCoeff hJ hKs hKt hu))

/-- *Global continuity of the formal adjoint.* Let {lean}`u` be $`C^1` and the covector field
{lean}`η` be $`C^1`, and let the coefficients {lean}`J` be $`C^1` and the Hamiltonians $`K_s`,
$`K_t` be $`C^2` at every point $`(z, u(z))`. Then the formal adjoint $`D^* \eta` is continuous.
This is the adjoint counterpart of {name}`continuous_floerLinearization`. -/
theorem continuous_floerLinearizationAdjoint
    (hJ : ∀ z, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u)
    (hη : ContDiff ℝ 1 η) : Continuous (ω.floerLinearizationAdjoint J Ks Kt u η) :=
  continuous_iff_continuousAt.2 fun z ↦
    continuousAt_floerLinearizationAdjoint (hJ z) (hKs z) (hKt z) hu.contDiffAt hη.contDiffAt

/-- The formal adjoint on a covector field {lean}`η` supported in a set {lean}`U` is continuous when
{lean}`η` is $`C^1` and the data are regular along {lean}`u` on {lean}`U`. This is the adjoint
counterpart of {name}`continuous_floerLinearization_of_tsupport_subset`. -/
theorem continuous_floerLinearizationAdjoint_of_tsupport_subset {U : Set (ℝ × ℝ)}
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) (hη : ContDiff ℝ 1 η) (hηU : tsupport η ⊆ U) :
    Continuous (ω.floerLinearizationAdjoint J Ks Kt u η) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : z ∈ U
  · exact continuousAt_floerLinearizationAdjoint (hJ z hz) (hKs z hz) (hKt z hz) (hu z hz)
      hη.contDiffAt
  · have h : ω.floerLinearizationAdjoint J Ks Kt u η =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.mem_of_superset ((isClosed_tsupport η).isOpen_compl.mem_nhds fun h ↦ hz (hηU h))
        fun w hw ↦ floerLinearizationAdjoint_of_notMem_tsupport hw
    exact continuousAt_const.congr h.symm

/-- For a $`C^1` covector field {lean}`θ` supported in the support of a covector field {lean}`η`
with compact support in an open set {lean}`S`, on which the data are regular along {lean}`u`, and a
weight {lean}`w` continuous on {lean}`S`, the {lean}`w`-weighted square norm of $`D^* \theta` is
integrable. For $`\theta = \eta` the right side $`\int w \|D^* \eta\|^2` of a weighted semi-Fredholm
estimate of the formal adjoint is finite. -/
theorem integrable_mul_norm_floerLinearizationAdjoint_sq (ω : SymplecticForm V)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ 1 u z) {w : ℝ × ℝ → ℝ} (hwc : ContinuousOn w S)
    {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ) (hθη : tsupport θ ⊆ tsupport η)
    (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ S) :
    Integrable fun z ↦ w z * ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2 := by
  have hg : Continuous fun z ↦ ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2 :=
    (continuous_floerLinearizationAdjoint_of_tsupport_subset hJ hKs hKt hu hθ
      (hθη.trans hηS)).norm.pow 2
  -- The integrand vanishes off the compact set `tsupport η ⊆ S`.
  have hzero (z : ℝ × ℝ) (hz : z ∉ tsupport η) :
      w z * ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2 = 0 := by
    simp [floerLinearizationAdjoint_of_notMem_tsupport fun h ↦ hz (hθη h)]
  have hsupp :
      Function.support (fun z ↦ w z * ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2) ⊆
        tsupport η := fun z hz ↦ by_contra fun h ↦ hz (hzero z h)
  exact (ContinuousOn.continuous_of_tsupport_subset (hwc.mul hg.continuousOn) hS
    ((closure_minimal hsupp (isClosed_tsupport η)).trans hηS)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hηc.isCompact hzero)

/-- *The cost of a cutoff for the formal adjoint.* Let $`w \ge 0` be a continuous weight and
{lean}`β` a $`C^1` function with values in $`[0, 1]` whose derivative vanishes off a compact set
{lean}`K`. Then multiplying a $`C^1` covector field $`\eta` of compact support by {lean}`β` gives a
field whose formal adjoint has {lean}`w`-weighted squared $`L^2` norm at most twice that of
$`D^* \eta` plus a multiple of the squared $`L^2` norm of $`\eta` over {lean}`K`:
$`\int w \|D^* (\beta \eta)\|^2 \le 2 \int w \|D^* \eta\|^2 + C \int_K \|\eta\|^2`. This is the
weighted adjoint counterpart of {name}`exists_integral_norm_floerLinearization_smul_sq_le`. -/
theorem exists_integral_mul_norm_floerLinearizationAdjoint_smul_sq_le (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u)
    {w : ℝ × ℝ → ℝ} (hw : ∀ z, 0 ≤ w z) (hwc : Continuous w) {β : ℝ × ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβ1 : ∀ z, β z ∈ Icc 0 1) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hβK : ∀ z ∉ K, fderiv ℝ β z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 1 η → HasCompactSupport η →
      ∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u (fun z ↦ β z • η z) z‖ ^ 2 ≤
        2 * (∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) +
          C * ∫ z in K, ‖η z‖ ^ 2 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_comp_prodMk_of_continuousAt
    (fun z ↦ (hJ z).continuousAt) hu.continuous).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hβ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Λ, hΛ⟩ := hK.exists_bound_of_continuousOn hwc.continuousOn
  refine ⟨2 * (max M 0 * (1 + max B 0)) ^ 2 * max Λ 0, by positivity, fun η hη hηc ↦ ?_⟩
  have hint {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ) (hθη : tsupport θ ⊆ tsupport η) :
      Integrable fun z ↦ w z * ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2 :=
    ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_univ (fun z _ ↦ hJ z)
      (fun z _ ↦ hKs z) (fun z _ ↦ hKt z) (fun z _ ↦ hu.contDiffAt) hwc.continuousOn hθ hθη hηc
      (subset_univ _)
  refine integral_mul_norm_fun_smul_sq_le (D := ω.floerLinearizationAdjoint J Ks Kt u)
    (S := univ) (f := β) (b := fun z ↦ ‖J z (u z)‖) (ξ := η) hw hK
    (fun z _ h ↦ by_contra fun hz ↦ h (hβK z hz)) (fun z hz ↦ (hM z hz).trans (le_max_left _ _))
    (fun z hz ↦ (hB z hz).trans (le_max_left _ _))
    (fun z hz ↦ (Real.le_norm_self _).trans ((hΛ z hz).trans (le_max_left _ _))) hη.continuous
    (fun z _ _ _ hM' hB' ↦ ?_) (fun z hz ↦ (hz (mem_univ z)).elim) (hint hη subset_rfl)
    (hint (hβ.smul hη) (tsupport_smul_subset_right _ _))
  exact norm_floerLinearizationAdjoint_fun_smul_sq_le (hβ.differentiable one_ne_zero z)
    (hη.differentiable one_ne_zero z)
    (((hJ z).differentiableAt one_ne_zero).comp (f := fun w ↦ (w, u w)) z
      (differentiableAt_id.prodMk ((hu.differentiable one_ne_zero) z)))
    (abs_le.2 ⟨by linarith [(hβ1 z).1], (hβ1 z).2⟩) hM' hB'

/-- Off the common topological support of {lean}`η` and {lean}`ξ`, the pairings $`\eta(D \xi)`,
$`(D^* \eta)(\xi)`, $`\eta(\xi)` and $`(\eta \circ J)(\xi)` all vanish near the point. -/
private theorem eventually_notMem_tsupport_inter (hz : z ∉ tsupport η ∩ tsupport ξ) :
    ∀ᶠ w in 𝓝 z, η w (ω.floerLinearization J Ks Kt u ξ w) = 0 ∧
      ω.floerLinearizationAdjoint J Ks Kt u η w (ξ w) = 0 ∧ η w (ξ w) = 0 ∧
        (η w).comp (J w (u w)) (ξ w) = 0 := by
  filter_upwards [((isClosed_tsupport η).inter (isClosed_tsupport ξ)).isOpen_compl.mem_nhds hz]
    with w hw
  rcases not_and_or.1 hw with h | h
  · simp [floerLinearizationAdjoint_of_notMem_tsupport (ω := ω) (J := J) (Ks := Ks) (Kt := Kt)
      (u := u) h, image_eq_zero_of_notMem_tsupport h]
  · rw [ω.floerLinearization_congr_of_eventuallyEq J Ks Kt u
      (notMem_tsupport_iff_eventuallyEq.1 h)]
    simp [image_eq_zero_of_notMem_tsupport h]

/-- *Green's formula over the plane.* Let the common topological support of the covector field
{lean}`η` and the map {lean}`ξ` be compact, and on it let {lean}`u`, {lean}`η` and {lean}`ξ` be
$`C^1`, the coefficients {lean}`J` be $`C^1` and the Hamiltonians $`K_s`, $`K_t` be $`C^2` (at
$`(z, u(z))` for the coefficients). Then $`\int \eta(D \xi) = \int (D^* \eta)(\xi)` over the whole
plane. This covers both a compactly supported {lean}`ξ` paired with any {lean}`η` that is $`C^1`
near its support, and a compactly supported {lean}`η` paired with any {lean}`ξ` that is $`C^1` near
the support of {lean}`η`. -/
theorem integral_apply_floerLinearization_eq_integral_floerLinearizationAdjoint_apply
    (hJ : ∀ z ∈ tsupport η ∩ tsupport ξ, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ tsupport η ∩ tsupport ξ, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ tsupport η ∩ tsupport ξ, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ tsupport η ∩ tsupport ξ, ContDiffAt ℝ 1 u z)
    (hη : ∀ z ∈ tsupport η ∩ tsupport ξ, ContDiffAt ℝ 1 η z)
    (hξ : ∀ z ∈ tsupport η ∩ tsupport ξ, ContDiffAt ℝ 1 ξ z)
    (hc : IsCompact (tsupport η ∩ tsupport ξ)) :
    ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) =
      ∫ z, ω.floerLinearizationAdjoint J Ks Kt u η z (ξ z) := by
  set K := tsupport η ∩ tsupport ξ
  have hK : IsClosed K := (isClosed_tsupport η).inter (isClosed_tsupport ξ)
  have hev {z : ℝ × ℝ} (hz : z ∉ K) :=
    eventually_notMem_tsupport_inter (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (u := u) hz
  have hJu (z : ℝ × ℝ) (hz : z ∈ K) : ContDiffAt ℝ 1 (fun w ↦ J w (u w)) z :=
    (hJ z hz).comp₂ contDiffAt_id (hu z hz)
  -- The two divergence terms of the pointwise Green formula are derivatives of compactly
  -- supported `C¹` functions, so they integrate to zero.
  set F : ℝ × ℝ → ℝ := fun w ↦ η w (ξ w)
  set G : ℝ × ℝ → ℝ := fun w ↦ (η w).comp (J w (u w)) (ξ w)
  have hF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ K
    · exact (hη z hz).clm_apply (hξ z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq ((hev hz).mono fun _ hw ↦ hw.2.2.1)
  have hG : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ K
    · exact ((hη z hz).clm_comp (hJu z hz)).clm_apply (hξ z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq ((hev hz).mono fun _ hw ↦ hw.2.2.2)
  have hFc : HasCompactSupport F := .intro' hc hK fun _ hz ↦ (hev hz).self_of_nhds.2.2.1
  have hGc : HasCompactSupport G := .intro' hc hK fun _ hz ↦ (hev hz).self_of_nhds.2.2.2
  -- The term `(D^* η)(ξ)` is continuous with compact support.
  have hT : Integrable fun z ↦ ω.floerLinearizationAdjoint J Ks Kt u η z (ξ z) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z ↦ ?_)
      (.intro' hc hK fun _ hz ↦ (hev hz).self_of_nhds.2.1)
    by_cases hz : z ∈ K
    · exact (continuousAt_floerLinearizationAdjoint (hJ z hz) (hKs z hz) (hKt z hz) (hu z hz)
        (hη z hz)).clm_apply (hξ z hz).continuousAt
    · exact continuousAt_const.congr ((hev hz).mono fun _ hw ↦ hw.2.1.symm)
  -- The pointwise Green formula holds everywhere.
  have hpt (z : ℝ × ℝ) : η z (ω.floerLinearization J Ks Kt u ξ z) =
      ω.floerLinearizationAdjoint J Ks Kt u η z (ξ z) + fderiv ℝ F z stdComplexLineReal +
        fderiv ℝ G z stdComplexLineImag := by
    by_cases hz : z ∈ K
    · exact apply_floerLinearization_eq_floerLinearizationAdjoint_apply_add
        ((hξ z hz).differentiableAt one_ne_zero) ((hη z hz).differentiableAt one_ne_zero)
        ((hJu z hz).differentiableAt one_ne_zero)
    · have hF0 : F =ᶠ[𝓝 z] fun _ ↦ 0 := (hev hz).mono fun _ hw ↦ hw.2.2.1
      have hG0 : G =ᶠ[𝓝 z] fun _ ↦ 0 := (hev hz).mono fun _ hw ↦ hw.2.2.2
      rw [(hev hz).self_of_nhds.1, (hev hz).self_of_nhds.2.1, hF0.fderiv_eq, hG0.fderiv_eq]
      simp
  simp_rw [hpt]
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hdF : Integrable fun z ↦ fderiv ℝ F z stdComplexLineReal :=
    integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hF hFc _
  have hdG : Integrable fun z ↦ fderiv ℝ G z stdComplexLineImag :=
    integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hG hGc _
  rw [integral_add (hT.fun_add hdF) hdG, integral_add hT hdF,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hF hFc,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hG hGc, add_zero, add_zero]

/-- *Green's formula on a rectangle.* On the closed rectangle $`R = [a_1, b_1] \times [a_2, b_2]`
let {lean}`u`, the covector field {lean}`η` and the map {lean}`ξ` be $`C^1`, the coefficients
{lean}`J` be $`C^1` and the Hamiltonians $`K_s`, $`K_t` be $`C^2` (at $`(z, u(z))` for the
coefficients). If the pairing $`\eta(\xi)` takes equal values on the vertical sides $`s = a_1` and
$`s = b_1`, and $`(\eta \circ J)(\xi)` takes equal values on the horizontal sides $`t = a_2` and
$`t = b_2`, then $`\int \eta(D \xi) = \int (D^* \eta)(\xi)` over $`R`. On the fundamental domain
$`[a, b] \times [0, 1]` of the cylinder, both side conditions hold when {lean}`ξ` vanishes at
$`s = a, b` and {lean}`η`, {lean}`ξ` and $`J(\cdot, u \cdot)` have period one in $`t`. -/
theorem setIntegral_apply_floerLinearization_eq_setIntegral_floerLinearizationAdjoint_apply
    {a₁ b₁ a₂ b₂ : ℝ}
    (hJ : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 u z)
    (hη : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 η z)
    (hξ : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 ξ z)
    (hvert : ∀ t ∈ Icc a₂ b₂, η (b₁, t) (ξ (b₁, t)) = η (a₁, t) (ξ (a₁, t)))
    (hhor : ∀ s ∈ Icc a₁ b₁, η (s, b₂) (J (s, b₂) (u (s, b₂)) (ξ (s, b₂))) =
      η (s, a₂) (J (s, a₂) (u (s, a₂)) (ξ (s, a₂)))) :
    ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, η z (ω.floerLinearization J Ks Kt u ξ z) =
      ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, ω.floerLinearizationAdjoint J Ks Kt u η z (ξ z) := by
  rcases lt_or_ge b₁ a₁ with h₁ | h₁
  · simp [Icc_eq_empty_of_lt h₁]
  rcases lt_or_ge b₂ a₂ with h₂ | h₂
  · simp [Icc_eq_empty_of_lt h₂]
  set R := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hJu (z : ℝ × ℝ) (hz : z ∈ R) : ContDiffAt ℝ 1 (fun w ↦ J w (u w)) z :=
    (hJ z hz).comp₂ contDiffAt_id (hu z hz)
  set F : ℝ × ℝ → ℝ := fun w ↦ η w (ξ w)
  set G : ℝ × ℝ → ℝ := fun w ↦ (η w).comp (J w (u w)) (ξ w)
  have hF (z : ℝ × ℝ) (hz : z ∈ R) : ContDiffAt ℝ 1 F z := (hη z hz).clm_apply (hξ z hz)
  have hG (z : ℝ × ℝ) (hz : z ∈ R) : ContDiffAt ℝ 1 G z :=
    ((hη z hz).clm_comp (hJu z hz)).clm_apply (hξ z hz)
  have hT : ContinuousOn (fun z ↦ ω.floerLinearizationAdjoint J Ks Kt u η z (ξ z)) R :=
    fun z hz ↦ ((continuousAt_floerLinearizationAdjoint (hJ z hz) (hKs z hz) (hKt z hz)
      (hu z hz) (hη z hz)).clm_apply (hξ z hz).continuousAt).continuousWithinAt
  have hdiv : ContinuousOn
      (fun z ↦ fderiv ℝ F z stdComplexLineReal + fderiv ℝ G z stdComplexLineImag) R :=
    fun z hz ↦ ((((hF z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).add
      (((hG z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)).continuousWithinAt
  -- By the divergence theorem, the divergence terms integrate to the differences of the values on
  -- opposite sides, which vanish.
  have hint :
      ∫ z in R, (fderiv ℝ F z stdComplexLineReal + fderiv ℝ G z stdComplexLineImag) = 0 := by
    have hRI : R = Icc (a₁, a₂) (b₁, b₂) := Icc_prod_Icc a₁ b₁ a₂ b₂
    have hsub : Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ ⊆ R := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    rw [hRI] at hR hdiv ⊢
    rw [stdComplexLineReal_eq, stdComplexLineImag_eq,
      integral_divergence_prod_Icc_of_hasFDerivAt_of_le F G (fderiv ℝ F) (fderiv ℝ G) _ _ ⟨h₁, h₂⟩
        (fun z hz ↦ (hF z (hRI ▸ hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hG z (hRI ▸ hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ ((hF z (hsub hz)).differentiableAt one_ne_zero).hasFDerivAt)
        (fun z hz ↦ ((hG z (hsub hz)).differentiableAt one_ne_zero).hasFDerivAt)
        (hdiv.integrableOn_compact hR)]
    dsimp only
    rw [intervalIntegral.integral_congr (f := fun s ↦ G (s, b₂)) (g := fun s ↦ G (s, a₂))
        fun s hs ↦ hhor s (uIcc_of_le h₁ ▸ hs),
      intervalIntegral.integral_congr (f := fun t ↦ F (b₁, t)) (g := fun t ↦ F (a₁, t))
        fun t ht ↦ hvert t (uIcc_of_le h₂ ▸ ht)]
    simp
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
      (apply_floerLinearization_eq_floerLinearizationAdjoint_apply_add
        ((hξ z hz).differentiableAt one_ne_zero) ((hη z hz).differentiableAt one_ne_zero)
        ((hJu z hz).differentiableAt one_ne_zero)).trans (add_assoc _ _ _),
    integral_add (hT.integrableOn_compact hR) (hdiv.integrableOn_compact hR), hint, add_zero]

/-! ### Classical cokernel elements -/

/-- *$`C^1` cokernel elements solve the adjoint equation.* Let {lean}`U` be open, and let {lean}`u`
and the covector field {lean}`η` be $`C^1`, the coefficients {lean}`J` be $`C^1` and the
Hamiltonians $`K_s`, $`K_t` be $`C^2`, at each point of {lean}`U` (at $`(z, u(z))` for the
coefficients). Then {lean}`η` annihilates $`D \xi`, for the pairing $`\int \eta(D \xi)`, for every
smooth map $`\xi` compactly supported in {lean}`U`, exactly when $`D^* \eta = 0` on {lean}`U`. No
compatibility of {lean}`J` with {lean}`ω` is needed. -/
theorem forall_integral_apply_floerLinearization_eq_zero_iff {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) (hη : ∀ z ∈ U, ContDiffAt ℝ 1 η z) :
    (∀ ξ : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ U →
      ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = 0) ↔
      EqOn (ω.floerLinearizationAdjoint J Ks Kt u η) 0 U := by
  set f := ω.floerLinearizationAdjoint J Ks Kt u η
  have hGreen (ξ : ℝ × ℝ → V) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hξc : HasCompactSupport ξ)
      (hξU : tsupport ξ ⊆ U) :
      ∫ z, η z (ω.floerLinearization J Ks Kt u ξ z) = ∫ z, f z (ξ z) :=
    integral_apply_floerLinearization_eq_integral_floerLinearizationAdjoint_apply
      (fun z hz ↦ hJ z (hξU hz.2)) (fun z hz ↦ hKs z (hξU hz.2)) (fun z hz ↦ hKt z (hξU hz.2))
      (fun z hz ↦ hu z (hξU hz.2)) (fun z hz ↦ hη z (hξU hz.2))
      (fun _ _ ↦ (hξ.of_le (by simp)).contDiffAt) (hξc.isCompact.inter_left (isClosed_tsupport η))
  refine ⟨fun h ↦ ?_, fun h ξ hξ hξc hξU ↦ ?_⟩
  · have hf : ContinuousOn f U := fun z hz ↦
      (continuousAt_floerLinearizationAdjoint (hJ z hz) (hKs z hz) (hKt z hz) (hu z hz)
        (hη z hz)).continuousWithinAt
    -- Testing against `ξ = φ v` shows that each component `(D^* η)(v)` vanishes on `U`.
    have hv (v : V) : EqOn (fun z ↦ f z v) 0 U := by
      have hF : ContinuousOn (fun z ↦ f z v) U := hf.clm_apply continuousOn_const
      have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
        (hF.locallyIntegrableOn hU.measurableSet) fun φ hφ hφc hφU ↦ by
          have hξ : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ φ z • v := hφ.smul contDiff_const
          have hξc : HasCompactSupport fun z ↦ φ z • v := hφc.smul_right (f' := fun _ ↦ v)
          have hξU : tsupport (fun z ↦ φ z • v) ⊆ U :=
            (tsupport_smul_subset_left φ fun _ ↦ v).trans hφU
          have h₀ := h _ hξ hξc hξU
          rw [hGreen _ hξ hξc hξU] at h₀
          simpa [smul_eq_mul] using h₀
      exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae) hU
        hF continuousOn_const
    exact fun z hz ↦ ContinuousLinearMap.ext fun v ↦ hv v hz
  · rw [hGreen ξ hξ hξc hξU]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ tsupport ξ
    · simp [h (hξU hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]

/-! ### The zeroth-order coefficient for cylindrical data -/

/-- The zeroth-order coefficient $`A = \partial t J - C` of the Cauchy–Riemann form
{name}`floerLinearizationAdjoint_eq_neg` of the formal adjoint, for the cylindrical datum
$`(J_t, 0, H_t)`, as a function of the time $`t`, the value $`y = w(z)` and the slice velocity
$`d = \partial t w(z)` of the map:

$`A(t, y, d) = dJ_{(t, y)}(1, d) - (dJ_t(y) (\cdot)) (d - X_{H_t}(y)) + J_t(y) \, dX_{H_t}(y)`. -/
noncomputable def cylindricalAdjointCoeff (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (p : ℝ × V × V) : V →L[ℝ] V :=
  fderiv ℝ (Function.uncurry J) (p.1, p.2.1) (1, p.2.2) -
    ((fderiv ℝ (J p.1) p.2.1).flip (p.2.2 - ω.hamiltonianVectorField (H p.1) p.2.1) -
      (J p.1 p.2.1).comp (fderiv ℝ (ω.hamiltonianVectorField (H p.1)) p.2.1))

/-- The coordinate expression of {name}`cylindricalAdjointCoeff`. -/
theorem cylindricalAdjointCoeff_def (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (p : ℝ × V × V) :
    ω.cylindricalAdjointCoeff J H p =
      fderiv ℝ (Function.uncurry J) (p.1, p.2.1) (1, p.2.2) -
        ((fderiv ℝ (J p.1) p.2.1).flip (p.2.2 - ω.hamiltonianVectorField (H p.1) p.2.1) -
          (J p.1 p.2.1).comp (fderiv ℝ (ω.hamiltonianVectorField (H p.1)) p.2.1)) :=
  (rfl)

/-- For the cylindrical datum $`(J_t, 0, H_t)`, the zeroth-order coefficient $`\partial t J - C` of
the formal adjoint along {lean}`w` at {lean}`z` is {name}`cylindricalAdjointCoeff` at
$`(t, w z, \partial t w z)`. -/
theorem fderiv_sub_floerLinearizationCoeff_eq_cylindricalAdjointCoeff (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} (hJ : Differentiable ℝ (Function.uncurry J))
    {w : ℝ × ℝ → V} {z : ℝ × ℝ} (hw : DifferentiableAt ℝ w z) :
    fderiv ℝ (fun p ↦ J p.2 (w p)) z stdComplexLineImag -
        ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z =
      ω.cylindricalAdjointCoeff J H (z.2, w z, fderiv ℝ w z stdComplexLineImag) := by
  have hd := (hJ (z.2, w z)).hasFDerivAt.comp z (hasFDerivAt_snd.prodMk hw.hasFDerivAt)
  rw [show (fun p : ℝ × ℝ ↦ J p.2 (w p)) = Function.uncurry J ∘ fun p ↦ (p.2, w p) from
    funext fun p ↦ (Function.uncurry_apply_pair J p.2 (w p)).symm, hd.fderiv,
    cylindricalAdjointCoeff_def]
  congr 1
  ext y
  simp [floerLinearizationCoeff_apply]

/-- {name}`cylindricalAdjointCoeff` is continuous for $`C^1` structures and $`C^2` Hamiltonians. -/
theorem continuous_cylindricalAdjointCoeff (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V}
    {H : ℝ → V → ℝ} (hJ : ContDiff ℝ 1 (Function.uncurry J))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) :
    Continuous (ω.cylindricalAdjointCoeff J H) := by
  have hX := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hg : Continuous fun p : ℝ × V × V ↦ (p.1, p.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hdJ : Continuous fun p : ℝ × V × V ↦ fderiv ℝ (J p.1) p.2.1 :=
    (ContDiff.fderiv (f := fun p : ℝ × V × V ↦ J p.1) (g := fun p ↦ p.2.1) (n := 0)
      (hJ.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd.fst (by simp)).continuous
  have hdX : Continuous fun p : ℝ × V × V ↦ fderiv ℝ (ω.hamiltonianVectorField (H p.1)) p.2.1 :=
    (ContDiff.fderiv (f := fun (p : ℝ × V × V) y ↦ ω.hamiltonianVectorField (H p.1) y)
      (g := fun p ↦ p.2.1) (n := 0) (hX.comp (contDiff_fst.fst.prodMk contDiff_snd))
      contDiff_snd.fst (by simp)).continuous
  have hXp : Continuous fun p : ℝ × V × V ↦ ω.hamiltonianVectorField (H p.1) p.2.1 :=
    hX.continuous.comp hg
  have hJp : Continuous fun p : ℝ × V × V ↦ J p.1 p.2.1 := hJ.continuous.comp hg
  rw [show ω.cylindricalAdjointCoeff J H = _ from funext (ω.cylindricalAdjointCoeff_def J H)]
  exact (((hJ.continuous_fderiv one_ne_zero).comp hg).clm_apply
    (continuous_const.prodMk continuous_snd.snd)).sub
    ((((flipₗᵢ ℝ V V V).continuous.comp hdJ).clm_apply (continuous_snd.snd.sub hXp)).sub
      (hJp.clm_comp hdX))

/-- Near the curve $`t \mapsto (x t, X_{H_t}(x t))`, $`t \in [0, 1]`, of the stationary cylinder
over {lean}`x`, the values of $`J_t` and of {name}`cylindricalAdjointCoeff` are uniformly
continuous: for $`\varepsilon > 0` there is $`\delta > 0` such that two points $`\delta`-close to
the curve over the same $`t` have {lean}`ε`-close values. -/
theorem exists_pos_forall_norm_cylindricalAdjointCoeff_sub_le (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hx : Continuous x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q q' : V × V,
      ‖q - (x t, ω.hamiltonianVectorField (H t) (x t))‖ ≤ δ →
      ‖q' - (x t, ω.hamiltonianVectorField (H t) (x t))‖ ≤ δ →
      ‖J t q.1 - J t q'.1‖ ≤ ε ∧
        ‖ω.cylindricalAdjointCoeff J H (t, q) - ω.cylindricalAdjointCoeff J H (t, q')‖ ≤ ε := by
  have hc : Continuous fun t ↦ (x t, ω.hamiltonianVectorField (H t) (x t)) :=
    hx.prodMk ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous.comp
      (continuous_id.prodMk hx))
  -- Both values at once, as the pair `(J_t, cylindricalAdjointCoeff)` in the product space.
  have hΦ : Continuous fun p : ℝ × V × V ↦ (J p.1 p.2.1, ω.cylindricalAdjointCoeff J H p) :=
    (hJ.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (ω.continuous_cylindricalAdjointCoeff hJ hH)
  obtain ⟨δ, hδ, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_pos_forall_norm_sub_le
    hc.continuousOn (fun _ _ ↦ hΦ.continuousAt) (half_pos hε)
  refine ⟨δ, hδ, fun t ht q q' hq hq' ↦ ?_⟩
  have hb := h t ht q' hq'
  rw [norm_sub_rev] at hb
  simpa using norm_prod_le_iff.1
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h t ht q hq) hb))

end TauCeti.SymplecticForm
