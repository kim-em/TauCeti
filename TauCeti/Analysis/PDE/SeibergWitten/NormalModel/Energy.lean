/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic
public import TauCeti.Analysis.PDE.Vortex.Kernel.Coercivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.PDE.Vortex.Gauge.ComplexStructure
import TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts
import TauCeti.Analysis.PDE.Vortex.SpectralGap
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy identity and coercivity of the normal model with base dependence

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on $`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` by a plane vortex $`x`
in the normal factor, and the linearized equations at such a model act on a _normal family_ $`\Xi`
and a _paired family_ {forward_lean}`Η` of plane fields over the base
({module}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic`). Writing $`w = s + i t` for the
base coordinate and $`D_w` for the derivative along the base, the operator is given by the two rows

$`N = L_x \Xi(w, \cdot) + \operatorname{normalBaseCoupling}(D_w H)`,
$`P = L_x^* H(w, \cdot) + \operatorname{pairedBaseCoupling}(D_w \Xi)`,

where $`L_x` and $`L_x^*` ({name}`TauCeti.Vortex.gaugeFixedOperator`,
{name}`TauCeti.Vortex.gaugeFixedAdjoint`) act on the normal slices, and the couplings are
$`D(1) - J'(D(i))` and $`D(1) + J(D(i))` for the complex structures $`J'` on the target and $`J` on
variations of $`L_x` ({name}`TauCeti.Vortex.targetComplexStructure`,
{name}`TauCeti.Vortex.variationComplexStructure`). This file proves that the base dependence
contributes exactly the energy of the families along the base: for compactly supported $`C^2`
families and a continuous field $`x`,

$`\int (|N|^2 + |P|^2) = \int (|L_x \Xi|^2 + |L_x^* H|^2 + |\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2)`

({forward}`TauCeti.SeibergWitten.integral_norm_sq_add_norm_sq_familyNormalModel`), for any additive
Haar measures on the two factors. After a Fourier transform along the base, at base frequency $`\xi`
the right side is $`|L_x \hat{\Xi}|^2 + |L_x^* \hat{H}|^2 + |\xi|^2 (|\hat{\Xi}|^2 + |\hat{H}|^2)`.

Expanding the squares leaves three kinds of cross terms, each of which integrates to zero.

* $`\langle L_x \Xi, \partial_s H \rangle + \langle L_x^* H, \partial_s \Xi \rangle`. The
  coefficients of $`L_x` do not depend on the base, so $`L_x` commutes with the derivatives along
  the base, by the symmetry of second derivatives; this needs no regularity of $`x` beyond
  continuity, since only line derivatives along the base are taken. Integrating by parts along the
  base and then, by Fubini, along each normal slice
  ({name}`TauCeti.Vortex.integral_inner_gaugeFixedOperator`) turns the first pairing into minus the
  second.
* $`-\langle L_x \Xi, J' \partial_t H \rangle + \langle L_x^* H, J \partial_t \Xi \rangle`. The
  operator is complex linear, $`L_x(J y) = J'(L_x y)`
  ({name}`TauCeti.Vortex.gaugeFixedOperator_variationComplexStructure`), and $`J'` is skew, so this
  is the previous cross term along $`t` for the family $`J \Xi`.
* $`-\langle \partial_s H, J' \partial_t H \rangle` and
  $`\langle \partial_s \Xi, J \partial_t \Xi \rangle`. Since $`J'` and $`J` are skew, these are
  alternating forms evaluated on two derivatives of a compactly supported map, which integrate to
  zero ({name}`TauCeti.integral_bilinForm_fderiv_apply_eq_zero_of_isAlt`).

Consequently the energy of the families along the base is bounded by $`\int (|N|^2 + |P|^2)`
({forward (full := TauCeti.SeibergWitten.integral_norm_sq_fderiv_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`integral_norm_sq_fderiv_le_integral_norm_sq_add_norm_sq_familyNormalModel`),
and a lower bound $`c \int |\eta|^2 \le \int |L_x^* \eta|^2` on the normal plane gives
$`c \int |H|^2 \le \int (|N|^2 + |P|^2)` for the paired family
({forward (full := TauCeti.SeibergWitten.mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel`).
At a plane vortex with $`|\alpha| \to 1` the spectral gap of $`L_x L_x^*` supplies such a bound
({forward (full := TauCeti.SeibergWitten.exists_pos_mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`exists_pos_mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel`).
The normal family is not controlled in this way: at a vortex of degree $`m \ge 1`, $`L_x` has a
kernel of dimension $`2m`. It is controlled slice by slice modulo that kernel. The same lower bound
on $`L_x^*` bounds $`L_x` below on the $`L^2`-orthogonal complement of its weak kernel
({name}`TauCeti.Vortex.mul_norm_sub_starProjection_sq_le_integral_norm_sq_gaugeFixedOperator`), so
with $`u(w)` the $`L^2` class of the normal slice $`\Xi (w, \cdot)` and $`\Pi` the orthogonal
projection onto the weak kernel,

$`c \left(\int \|u(w) - \Pi u(w)\|^2 \, dw + \int |H|^2\right) + \int (|\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) \le \int (|N|^2 + |P|^2)`

({forward (full := TauCeti.SeibergWitten.mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel`).
At a plane vortex the spectral gap supplies $`c`
({forward (full := TauCeti.SeibergWitten.exists_pos_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`exists_pos_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel`),
and one constant serves for all smooth framed vortices of degree $`m`
({forward (full := TauCeti.SeibergWitten.exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel`).
Thus the frozen normal model is coercive once the slicewise kernel component of the normal family is
removed; that component is controlled only through its derivatives along the base.

*A moving field.* Near a curve the vortex in the normal factor moves with the base point, so the
operator is $`L_{X (w, \cdot)}` for a family $`X` of plane fields over the base. The first cross
term then picks up the commutator of the base derivatives with $`L_x`. Since $`L_x y` is the
first-order part of $`y` plus $`Z(x, y)`, with $`Z` bilinear
({name}`TauCeti.Vortex.gaugeFixedZerothOrder`), this commutator is multiplication by
$`Z(\partial_v X, \cdot)`, and for families $`X` whose base slices are differentiable with
continuous derivative

$`\int (|N|^2 + |P|^2) = \int (|L_x \Xi|^2 + |L_x^* H|^2 + |\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) - 2 \int (\langle Z(\partial_s X, \Xi), H \rangle + \langle Z(\partial_t X, J \Xi), H \rangle)`

({forward}`TauCeti.SeibergWitten.integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub`). The
identity for a fixed field above is its case $`\partial_s X = \partial_t X = 0`. When
$`\|D_w X\| \le M` on the support of {forward_lean}`Η` the correction is at most
$`2 \|Z\| M \int (|\Xi|^2 + |H|^2)`
({forward (full := TauCeti.SeibergWitten.abs_integral_inner_gaugeFixedZerothOrder_add_le)}`abs_integral_inner_gaugeFixedZerothOrder_add_le`
bounds the integral it doubles), so the coercivity of the paired block and the bound on the energy
along the base survive the motion of the field up to that cost
({forward (full := TauCeti.SeibergWitten.mul_integral_norm_sq_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add)}`mul_integral_norm_sq_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`).
The same holds modulo the kernel, which now moves with the base point: with $`\Pi_w` the orthogonal
projection onto the weak kernel of $`L_{X (w, \cdot)}` and $`c` a lower bound for every
$`L_{X (w, \cdot)}^*`,

$`c \left(\int \|u(w) - \Pi_w u(w)\|^2 \, dw + \int |H|^2\right) + \int (|\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) \le \int (|N|^2 + |P|^2) + 2 \|Z\| M \int (|\Xi|^2 + |H|^2)`

({forward (full := TauCeti.SeibergWitten.mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add)}`mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`),
since the plane estimate modulo the kernel holds slice by slice. Its case of a fixed field is the
coercivity modulo the kernel above. Controlling the kernel component itself through its base
derivatives also needs the commutator of those derivatives with the moving projection, which is not
treated here. In Taubes's coordinates rescaled by $`h = (2r)^{-1/2}`, the vortices with a divisor
varying smoothly along the curve are expected to supply such a family, with base derivative of order
$`h` on a compact window of divisors. The flat moving-divisor family $`X (w, z) = y_{\sigma w}(z)`
of normalized vortices is treated in
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingKernel`, with cost
$`K \delta` for $`\delta` a bound on $`\|D\sigma\|`. The commutator of base derivatives with the
moving projection is bounded in {module -checked}`TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric`
({name (scope := "TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric")}`TauCeti.Vortex.exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le`),
and {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingKernel` uses it to bound
the base energy of the kernel component by the normal model.

## Main results

All in the namespace TauCeti.SeibergWitten:

* {forward (full := TauCeti.SeibergWitten.integral_norm_sq_add_norm_sq_familyNormalModel)}`integral_norm_sq_add_norm_sq_familyNormalModel`:
  the energy identity.
* {forward (full := TauCeti.SeibergWitten.integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub)}`integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub`:
  the energy identity along a moving family of fields, with the commutator correction.
* {forward (full := TauCeti.SeibergWitten.abs_integral_inner_gaugeFixedZerothOrder_add_le)}`abs_integral_inner_gaugeFixedZerothOrder_add_le`:
  the size of that correction.
* {forward (full := TauCeti.SeibergWitten.mul_integral_norm_sq_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add)}`mul_integral_norm_sq_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`:
  coercivity of the paired block and of the energy along the base for a moving field.
* {forward (full := TauCeti.SeibergWitten.integral_norm_sq_fderiv_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`integral_norm_sq_fderiv_le_integral_norm_sq_add_norm_sq_familyNormalModel`:
  the bound on the energy along the base.
* {forward (full := TauCeti.SeibergWitten.mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel`
  and
  {forward (full := TauCeti.SeibergWitten.exists_pos_mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`exists_pos_mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel`:
  coercivity of the paired family.
* {forward (full := TauCeti.SeibergWitten.mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel`,
  {forward (full := TauCeti.SeibergWitten.exists_pos_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`exists_pos_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel`
  and
  {forward (full := TauCeti.SeibergWitten.exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel)}`exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel`:
  coercivity of the normal model modulo the kernel of the normal slices.
* {forward (full := TauCeti.SeibergWitten.mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add)}`mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`:
  coercivity modulo the moving kernel of the normal slices along a moving family of fields.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Filter MeasureTheory Complex
open scoped Topology
open scoped RealInnerProductSpace InnerProductSpace

/-! ### Slices of families of plane fields -/

section Slice

variable {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {p : ℂ × ℂ}

/-- The derivative of a base slice is read off the derivative of the family. -/
private theorem fderiv_slice_fst_apply (hΦ : DifferentiableAt ℝ Φ p) (v : ℂ) :
    fderiv ℝ (fun w ↦ Φ (w, p.2)) p.1 v = fderiv ℝ Φ p (v, 0) := by
  rw [hΦ.hasFDerivAt_slice_fst.fderiv]
  simp

/-- The gradients of the four coordinates of the normal slice, as a linear function of the
derivative $`D` of a family at a point: the gradient of the coordinate $`j` is dual to
$`u \mapsto D (0, u) j`. -/
private def sliceGradients : (ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun D j := (InnerProductSpace.toDual ℝ ℂ).symm
        ((EuclideanSpace.proj j).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)))
      map_add' D D' := by
        funext j; simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' c D := by
        funext j; simp [ContinuousLinearMap.smul_comp] }

/-- The gauge-fixed operator on the normal slices, as a linear function of the first jet $`(D, c)`
of a family at a point, for the field value {lean}`a`: the first-order part
{name}`TauCeti.Vortex.gaugeFixedFirstOrder` on the gradients of the slice coordinates plus the
zeroth-order part {forward_lean}`TauCeti.Vortex.gaugeFixedZerothOrder a c`. -/
private def jetOperator (a : EuclideanSpace ℝ (Fin 4)) :
    ((ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
  Vortex.gaugeFixedFirstOrder ∘L sliceGradients ∘L ContinuousLinearMap.fst ℝ _ _ +
    Vortex.gaugeFixedZerothOrder a ∘L ContinuousLinearMap.snd ℝ _ _

private theorem sliceGradients_apply (D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    sliceGradients D j = (InnerProductSpace.toDual ℝ ℂ).symm
      ((EuclideanSpace.proj j).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) :=
  (rfl)

private theorem jetOperator_apply (a : EuclideanSpace ℝ (Fin 4))
    (q : (ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 4)) :
    jetOperator a q =
      Vortex.gaugeFixedFirstOrder (sliceGradients q.1) + Vortex.gaugeFixedZerothOrder a q.2 :=
  (rfl)

variable (X : ℂ × ℂ → EuclideanSpace ℝ (Fin 4))

/-- On the normal slice through a point {lean}`p`, $`L_x` at the slice $`X(p_1, \cdot)` of a family
of fields is the jet operator of the family there, at the field value {lean}`X p`. -/
private theorem gaugeFixedOperator_slice_eq_jetOperator (hΦ : DifferentiableAt ℝ Φ p) :
    Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 =
      jetOperator (X p) (fderiv ℝ Φ p, Φ p) := by
  rw [Vortex.gaugeFixedOperator_eq_gaugeFixedFirstOrder_add, jetOperator_apply]
  congr 2
  funext j
  rw [gradient, sliceGradients_apply]
  congr 1
  ext u
  simpa using hΦ.fderiv_slice_snd_piLp_apply j u

variable {X}

/-- $`L_x` on the normal slices of a $`C^1` family, at the slices of a continuous family of fields,
is jointly continuous. -/
private theorem continuous_gaugeFixedOperator_slice (hX : Continuous X) (hΦ : ContDiff ℝ 1 Φ) :
    Continuous fun p : ℂ × ℂ ↦
      Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 := by
  have h : (fun p : ℂ × ℂ ↦
      Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2) =
      fun p ↦ jetOperator (X p) (fderiv ℝ Φ p, Φ p) :=
    funext fun p ↦ gaugeFixedOperator_slice_eq_jetOperator X (hΦ.differentiable one_ne_zero p)
  have hc := hΦ.continuous
  simp only [h, jetOperator_apply]
  fun_prop

/-- $`L_x^*` on the normal slices of a $`C^1` family, at the slices of a continuous family of
fields, is jointly continuous. -/
private theorem continuous_gaugeFixedAdjoint_slice (hX : Continuous X) (hΦ : ContDiff ℝ 1 Φ) :
    Continuous fun p : ℂ × ℂ ↦
      Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 := by
  have hc := hΦ.continuous
  have hd (i : Fin 4) (u : ℂ) :
      Continuous fun p : ℂ × ℂ ↦ fderiv ℝ (fun z ↦ Φ (p.1, z) i) p.2 u := by
    simp_rw [fun p : ℂ × ℂ ↦ (hΦ.differentiable one_ne_zero p).fderiv_slice_snd_piLp_apply i u]
    fun_prop
  have h₀ : Continuous fun p : ℂ × ℂ ↦
      Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 0 := by
    simp only [Vortex.gaugeFixedAdjoint_apply_zero]; fun_prop
  have h₁ : Continuous fun p : ℂ × ℂ ↦
      Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 1 := by
    simp only [Vortex.gaugeFixedAdjoint_apply_one]; fun_prop
  have h₂ : Continuous fun p : ℂ × ℂ ↦
      Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 2 := by
    simp only [Vortex.gaugeFixedAdjoint_apply_two]; fun_prop
  have h₃ : Continuous fun p : ℂ × ℂ ↦
      Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 3 := by
    simp only [Vortex.gaugeFixedAdjoint_apply_three]; fun_prop
  refine contDiff_zero.mp (contDiff_euclidean.mpr fun i ↦ contDiff_zero.mpr ?_)
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

/-- $`L_x` on the normal slices vanishes off the support of a differentiable family. -/
private theorem gaugeFixedOperator_slice_eq_zero (hΦ : Differentiable ℝ Φ) (hp : p ∉ tsupport Φ) :
    Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 = 0 := by
  rw [gaugeFixedOperator_slice_eq_jetOperator X (hΦ p), fderiv_of_notMem_tsupport ℝ hp,
    image_eq_zero_of_notMem_tsupport hp, Prod.mk_zero_zero, map_zero]

/-- $`L_x^*` on the normal slices vanishes off the support of a family. -/
private theorem gaugeFixedAdjoint_slice_eq_zero (hp : p ∉ tsupport Φ) :
    Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Φ (p.1, z)) p.2 = 0 := by
  refine Vortex.gaugeFixedAdjoint_eq_zero_of_notMem_tsupport fun hz ↦ hp ?_
  simpa using tsupport_comp_subset_preimage (f := fun z ↦ (p.1, z)) Φ (by fun_prop) hz

/-- *$`L_x` commutes with derivatives along the base, up to the motion of the field.* For a $`C^2`
family {lean}`Φ`, a base direction {lean}`v` and a family of fields {lean}`X` whose slice
{lean}`fun w ↦ X (w, p.2)` has derivative {lean}`X' p` at {lean}`p.1`, the line derivative along
$`(v, 0)` at {lean}`p` of $`L_x` at the slices of {lean}`X`, applied to the normal slices of
{lean}`Φ`, is $`L_x` applied to the normal slices of the base derivative $`\partial_v \Phi`, plus
the zeroth-order part $`Z(\partial_v X, \Phi)` of the derivative of the field. -/
private theorem hasLineDerivAt_gaugeFixedOperator_slice
    {X' : ℂ × ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hXd : HasFDerivAt (fun w ↦ X (w, p.2)) (X' p) p.1) (hΦ : ContDiff ℝ 2 Φ) (v : ℂ) :
    HasLineDerivAt ℝ (fun q : ℂ × ℂ ↦
        Vortex.gaugeFixedOperator (fun z ↦ X (q.1, z)) (fun z ↦ Φ (q.1, z)) q.2)
      (Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ fderiv ℝ Φ (p.1, z) (v, 0)) p.2 +
        Vortex.gaugeFixedZerothOrder (X' p v) (Φ p)) p (v, 0) := by
  set a : ℂ × ℂ := (v, 0)
  have hd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ Φ) := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero
  -- Along the line `t ↦ p + t a` only the base coordinate moves.
  have hline (t : ℝ) : p + t • a = (p.1 + t • v, p.2) := by ext <;> simp [a]
  have hℓ : HasDerivAt (fun t : ℝ ↦ p + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
  have h₁ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (p + t • a)) (fderiv ℝ (fderiv ℝ Φ) p a) 0 :=
    (hD p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have h₂ : HasDerivAt (fun t : ℝ ↦ Φ (p + t • a)) (fderiv ℝ Φ p a) 0 :=
    (hd p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have hX : HasDerivAt (fun t : ℝ ↦ X (p + t • a)) (X' p v) 0 := by
    simp_rw [hline]
    have hℓ₁ : HasDerivAt (fun t : ℝ ↦ p.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1
    exact hXd.comp_hasDerivAt_of_eq (f := fun t : ℝ ↦ p.1 + t • v) 0 hℓ₁ (by simp)
  -- The jet operator is the first-order part of the jet plus `Z(X, Φ)`, bilinear in the field
  -- value and the variation.
  have h₃ : HasDerivAt
      (fun t : ℝ ↦ jetOperator (X (p + t • a)) (fderiv ℝ Φ (p + t • a), Φ (p + t • a)))
      (jetOperator (X p) (fderiv ℝ (fderiv ℝ Φ) p a, fderiv ℝ Φ p a) +
        Vortex.gaugeFixedZerothOrder (X' p v) (Φ p)) 0 := by
    have hf := (Vortex.gaugeFixedFirstOrder ∘L sliceGradients).hasFDerivAt.comp_hasDerivAt 0 h₁
    have hz := (Vortex.gaugeFixedZerothOrder.hasFDerivAt.comp_hasDerivAt 0 hX).clm_apply h₂
    convert hf.add hz using 1
    · funext t
      simp only [jetOperator_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        Pi.add_apply]
    · simp only [jetOperator_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, zero_smul,
        add_zero]
      abel
  -- The base derivative of the first jet is the first jet of the base derivative, by the symmetry
  -- of the second derivative.
  have hsymm : fderiv ℝ (fun q ↦ fderiv ℝ Φ q a) p = fderiv ℝ (fderiv ℝ Φ) p a := by
    refine ContinuousLinearMap.ext fun b ↦ ?_
    rw [fderiv_clm_apply (hD p) (differentiableAt_const _)]
    simpa using (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)) b a
  have hΨ : DifferentiableAt ℝ (fun q ↦ fderiv ℝ Φ q a) p :=
    (hD p).clm_apply (differentiableAt_const _)
  rw [HasLineDerivAt, gaugeFixedOperator_slice_eq_jetOperator (Φ := fun q ↦ fderiv ℝ Φ q a) X hΨ,
    hsymm]
  convert h₃ using 1
  funext t
  exact gaugeFixedOperator_slice_eq_jetOperator X (hd _)

end Slice

/-! ### The cross terms -/

section Cross

variable {μ ν : Measure ℂ} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  {X : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {X' : ℂ × ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- A continuous function vanishing off the support of a compactly supported family is
integrable. -/
private theorem integrable_of_forall_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    {f : ℂ × ℂ → E} (hf : Continuous f) (hΗc : HasCompactSupport Η)
    (h : ∀ p ∉ tsupport Η, f p = 0) : Integrable f (μ.prod ν) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hΗc.isCompact h)

/-- The pairing $`\langle Z(\partial_v X, \Phi), H \rangle` of the zeroth-order part at the base
derivative of a family of fields with a compactly supported family {lean}`Η` is integrable. -/
private theorem integrable_inner_gaugeFixedZerothOrder {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hX' : Continuous X') (hΦ : Continuous Φ) (hΗ : Continuous Η) (hΗc : HasCompactSupport Η)
    (v : ℂ) :
    Integrable (fun p ↦ ⟪Vortex.gaugeFixedZerothOrder (X' p v) (Φ p), Η p⟫) (μ.prod ν) :=
  integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun p hp ↦ by
    simp [image_eq_zero_of_notMem_tsupport hp]

/-- *Integration by parts along the base.* For a $`C^2` family {lean}`Ξ`, a compactly supported
$`C^1` family {lean}`Η`, a base direction {lean}`v` and a continuous family of fields {lean}`X` with
continuous base derivative {lean}`X'`,
$`\int \langle L_x \Xi, \partial_v H \rangle = -\int \langle L_x(\partial_v \Xi) + Z(\partial_v X, \Xi), H \rangle`.
-/
private theorem integral_inner_gaugeFixedOperator_slice_fderiv_apply (hX : Continuous X)
    (hXd : ∀ p, HasFDerivAt (fun w ↦ X (w, p.2)) (X' p) p.1) (hX' : Continuous X')
    (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 1 Η) (hΗc : HasCompactSupport Η) (v : ℂ) :
    ∫ p, ⟪Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2,
        fderiv ℝ Η p (v, 0)⟫ ∂μ.prod ν =
      -∫ p, ⟪Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z))
          (fun z ↦ fderiv ℝ Ξ (p.1, z) (v, 0)) p.2 +
        Vortex.gaugeFixedZerothOrder (X' p v) (Ξ p), Η p⟫ ∂μ.prod ν := by
  have hΨ : ContDiff ℝ 1 fun q ↦ fderiv ℝ Ξ q (v, 0) :=
    (hΞ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hLΞ := continuous_gaugeFixedOperator_slice hX (hΞ.of_le (by norm_num))
  have hLΨ := continuous_gaugeFixedOperator_slice hX hΨ
  have hc := hΗ.continuous
  have hcΞ := hΞ.continuous
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := innerSL ℝ)
    (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
      simp [image_eq_zero_of_notMem_tsupport hq])
    (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
      simp [fderiv_of_notMem_tsupport ℝ hq])
    (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
      simp [image_eq_zero_of_notMem_tsupport hq])
    (fun q _ ↦ hasLineDerivAt_gaugeFixedOperator_slice (hXd q) hΞ v)
    (fun q _ ↦ ((hΗ.differentiable one_ne_zero) q).hasFDerivAt.hasLineDerivAt (v, 0))

/-- *Integration by parts along the normal slices.* For a $`C^1` family {lean}`Ψ`, a compactly
supported $`C^1` family {lean}`Η` and a continuous family of fields {lean}`X`,
$`\int \langle L_x \Psi, H \rangle = \int \langle \Psi, L_x^* H \rangle` over
$`\mathbb{C} \times \mathbb{C}`, by Fubini and the integration by parts
{name}`TauCeti.Vortex.integral_inner_gaugeFixedOperator` on each normal slice. -/
private theorem integral_inner_gaugeFixedOperator_slice (hX : Continuous X)
    {Ψ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΨ : ContDiff ℝ 1 Ψ) (hΗ : ContDiff ℝ 1 Η)
    (hΗc : HasCompactSupport Η) :
    ∫ p, ⟪Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ψ (p.1, z)) p.2, Η p⟫
        ∂μ.prod ν =
      ∫ p, ⟪Ψ p, Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2⟫
        ∂μ.prod ν := by
  have hLΨ := continuous_gaugeFixedOperator_slice hX hΨ
  have hAΗ := continuous_gaugeFixedAdjoint_slice hX hΗ
  have hc := hΗ.continuous
  have hcΨ := hΨ.continuous
  rw [integral_prod _ (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
      simp [image_eq_zero_of_notMem_tsupport hq]),
    integral_prod _ (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
      simp [gaugeFixedAdjoint_slice_eq_zero (X := X) hq])]
  exact integral_congr_ae (.of_forall fun w ↦ Vortex.integral_inner_gaugeFixedOperator (μ := ν)
    (x := fun z ↦ X (w, z)) (y := fun z ↦ Ψ (w, z)) (η := fun z ↦ Η (w, z))
    (hΨ.comp (contDiff_const.prodMk contDiff_id)) (hΗ.comp (contDiff_const.prodMk contDiff_id))
    (Or.inr (hΗc.comp_prodMk_right w)))

/-- *The cross term along a base direction.* For $`C^2` families {lean}`Ξ`, {lean}`Η`, with
{lean}`Η` compactly supported, a base direction {lean}`v` and a continuous family of fields
{lean}`X` with continuous base derivative {lean}`X'`, the pairing of $`L_x \Xi` with $`\partial_v H`
plus the pairing of $`L_x^* H` with $`\partial_v \Xi` integrates to
$`-\int \langle Z(\partial_v X, \Xi), H \rangle`. -/
private theorem integral_inner_gaugeFixedOperator_slice_add_inner_gaugeFixedAdjoint_slice
    (hX : Continuous X) (hXd : ∀ p, HasFDerivAt (fun w ↦ X (w, p.2)) (X' p) p.1)
    (hX' : Continuous X') (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΗc : HasCompactSupport Η)
    (v : ℂ) :
    ∫ p, (⟪Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2,
          fderiv ℝ Η p (v, 0)⟫ +
        ⟪Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2,
          fderiv ℝ Ξ p (v, 0)⟫) ∂μ.prod ν =
      -∫ p, ⟪Vortex.gaugeFixedZerothOrder (X' p v) (Ξ p), Η p⟫ ∂μ.prod ν := by
  have hΞ₁ : ContDiff ℝ 1 Ξ := hΞ.of_le (by norm_num)
  have hΗ₁ : ContDiff ℝ 1 Η := hΗ.of_le (by norm_num)
  have hΨ : ContDiff ℝ 1 fun q ↦ fderiv ℝ Ξ q (v, 0) :=
    (hΞ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hLΞ := continuous_gaugeFixedOperator_slice hX hΞ₁
  have hLΨ := continuous_gaugeFixedOperator_slice hX hΨ
  have hAΗ := continuous_gaugeFixedAdjoint_slice hX hΗ₁
  have hc := hΗ₁.continuous
  have hZ := integrable_inner_gaugeFixedZerothOrder (μ := μ) (ν := ν) hX' hΞ.continuous hc hΗc v
  rw [integral_add
      (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
        simp [fderiv_of_notMem_tsupport ℝ hq])
      (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
        simp [gaugeFixedAdjoint_slice_eq_zero (X := X) hq]),
    integral_inner_gaugeFixedOperator_slice_fderiv_apply hX hXd hX' hΞ hΗ₁ hΗc v]
  simp_rw [inner_add_left]
  rw [integral_add (integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun q hq ↦ by
      simp [image_eq_zero_of_notMem_tsupport hq]) hZ,
    integral_inner_gaugeFixedOperator_slice hX hΨ hΗ₁ hΗc]
  have h : ∫ p, ⟪Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2,
      fderiv ℝ Ξ p (v, 0)⟫ ∂μ.prod ν =
      ∫ p, ⟪fderiv ℝ Ξ p (v, 0),
        Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2⟫ ∂μ.prod ν :=
    integral_congr_ae (.of_forall fun p ↦ real_inner_comm _ _)
  rw [h]
  ring

end Cross

/-! ### The energy identity -/

section Energy

variable {μ ν : Measure ℂ} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  {X : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {X' : ℂ × ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {x : ℂ → EuclideanSpace ℝ (Fin 4)} {Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The right side of the energy identity is integrable. -/
private theorem integrable_energy_familyNormalModel (hX : Continuous X) (hΞ : ContDiff ℝ 1 Ξ)
    (hΗ : ContDiff ℝ 1 Η) (hΞc : HasCompactSupport Ξ) (hΗc : HasCompactSupport Η) :
    Integrable (fun p ↦
      ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2 +
      ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2 +
      ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
      ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2)
      (μ.prod ν) := by
  have hdΞ := hΞ.differentiable one_ne_zero
  have hdΗ := hΗ.differentiable one_ne_zero
  have hcLΞ := continuous_gaugeFixedOperator_slice hX hΞ
  have hcAΗ := continuous_gaugeFixedAdjoint_slice hX hΗ
  simp_rw [fun p ↦ fderiv_slice_fst_apply (hdΞ p), fun p ↦ fderiv_slice_fst_apply (hdΗ p)]
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) <|
    HasCompactSupport.intro (hΞc.isCompact.union hΗc.isCompact) fun p hp ↦ ?_
  have hpΞ : p ∉ tsupport Ξ := fun h ↦ hp (Or.inl h)
  have hpΗ : p ∉ tsupport Η := fun h ↦ hp (Or.inr h)
  simp [gaugeFixedOperator_slice_eq_zero hdΞ hpΞ, gaugeFixedAdjoint_slice_eq_zero hpΗ,
    fderiv_of_notMem_tsupport ℝ hpΞ, fderiv_of_notMem_tsupport ℝ hpΗ]

/-- The pairing of $`L_x \Xi` with $`\partial_v H` plus that of $`L_x^* H` with $`\partial_v \Xi` is
integrable. -/
private theorem integrable_inner_gaugeFixedOperator_slice_add_inner_gaugeFixedAdjoint_slice
    (hX : Continuous X) (hΞ : ContDiff ℝ 1 Ξ) (hΗ : ContDiff ℝ 1 Η) (hΗc : HasCompactSupport Η)
    (v : ℂ) :
    Integrable (fun p ↦
      ⟪Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2,
          fderiv ℝ Η p (v, 0)⟫ +
        ⟪Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2,
          fderiv ℝ Ξ p (v, 0)⟫) (μ.prod ν) := by
  have hcLΞ := continuous_gaugeFixedOperator_slice hX hΞ
  have hcAΗ := continuous_gaugeFixedAdjoint_slice hX hΗ
  exact integrable_of_forall_notMem_tsupport (by fun_prop) hΗc fun p hp ↦ by
    simp [fderiv_of_notMem_tsupport ℝ hp, gaugeFixedAdjoint_slice_eq_zero hp]

/-- The pairing $`\langle \partial_s \Phi, T(\partial_t \Phi) \rangle` of two base derivatives of a
compactly supported $`C^1` family is integrable. -/
private theorem integrable_inner_fderiv_apply {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hΦ : ContDiff ℝ 1 Φ) (hΦc : HasCompactSupport Φ)
    (T : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Integrable (fun p ↦ ⟪fderiv ℝ Φ p (1, 0), T (fderiv ℝ Φ p (I, 0))⟫) (μ.prod ν) := by
  have hT := T.continuous
  exact integrable_of_forall_notMem_tsupport (by fun_prop) hΦc fun p hp ↦ by
    simp [fderiv_of_notMem_tsupport ℝ hp]

/-- *The pointwise expansion of the two rows of the normal model.* The squared rows are the squared
normal operators plus the energy along the base, up to twice four cross terms: the pairings of
$`L_x \Xi` with $`\partial_s H` and of $`L_x^* H` with $`\partial_s \Xi`, the same along $`t` for
the family $`J \Xi`, and the pairings $`-\langle \partial_s H, J' \partial_t H \rangle`,
$`\langle \partial_s \Xi, J \partial_t \Xi \rangle`. -/
private theorem norm_sq_add_norm_sq_familyNormalModel_eq (hΞ : Differentiable ℝ Ξ)
    (hΗ : Differentiable ℝ Η) (p : ℂ × ℂ) :
    ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2 =
      (‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) +
      2 * ((⟪Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2,
            fderiv ℝ Η p (1, 0)⟫ +
          ⟪Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2,
            fderiv ℝ Ξ p (1, 0)⟫) +
        (⟪Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z))
            (fun z ↦ Vortex.variationComplexStructure (Ξ (p.1, z))) p.2, fderiv ℝ Η p (I, 0)⟫ +
          ⟪Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2,
            fderiv ℝ (fun q ↦ Vortex.variationComplexStructure (Ξ q)) p (I, 0)⟫) -
        ⟪fderiv ℝ Η p (1, 0), Vortex.targetComplexStructure (fderiv ℝ Η p (I, 0))⟫ +
        ⟪fderiv ℝ Ξ p (1, 0), Vortex.variationComplexStructure (fderiv ℝ Ξ p (I, 0))⟫) := by
  have hdΞ' : fderiv ℝ (fun q ↦ Vortex.variationComplexStructure (Ξ q)) p (I, 0) =
      Vortex.variationComplexStructure (fderiv ℝ Ξ p (I, 0)) :=
    congrArg (fun L ↦ L (I, 0)) (Vortex.variationComplexStructure.comp_fderiv (f := Ξ))
  rw [normalBaseCoupling_apply, pairedBaseCoupling_apply,
    Vortex.gaugeFixedOperator_variationComplexStructure, hdΞ', fderiv_slice_fst_apply (hΞ p),
    fderiv_slice_fst_apply (hΞ p), fderiv_slice_fst_apply (hΗ p), fderiv_slice_fst_apply (hΗ p)]
  simp only [norm_add_sq_real, norm_sub_sq_real, LinearIsometryEquiv.norm_map, inner_add_right,
    inner_sub_right, Vortex.inner_targetComplexStructure_left]
  ring

/-- *The energy identity of the normal model along a moving family of fields.* Let {lean}`X` be a
continuous family of plane fields over the base, $`X (w, \cdot)` being the field over the base point
$`w`, whose base slices $`w \mapsto X (w, z)` are differentiable with derivative $`X'(w, z)`
continuous in $`(w, z)`. Let {lean}`Ξ`, $`H : \mathbb{C} \times \mathbb{C} \to \mathbb{R}^4` be
compactly supported $`C^2` families of plane fields over the base, the normal and the paired block
of the normal model, with rows
$`N = L_{X(w, \cdot)} \Xi(w, \cdot) + \operatorname{normalBaseCoupling}(D_w H)` and
$`P = L_{X(w, \cdot)}^* H(w, \cdot) + \operatorname{pairedBaseCoupling}(D_w \Xi)`. Then, for any
additive Haar measures {lean}`μ` on the base and {lean}`ν` on the normal plane, with $`w = s + i t`,

$`\int (|N|^2 + |P|^2) = \int (|L_x \Xi|^2 + |L_x^* H|^2 + |\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) - 2 \int (\langle Z(\partial_s X, \Xi), H \rangle + \langle Z(\partial_t X, J \Xi), H \rangle)`,

where $`Z` is the zeroth-order part of the gauge-fixed operator
({name}`TauCeti.Vortex.gaugeFixedZerothOrder`) and $`J` the complex structure of variations
({name}`TauCeti.Vortex.variationComplexStructure`). The correction is the commutator of the base
derivatives with $`L_x`, which is multiplication by $`Z(\partial_v X, \cdot)` since $`L_x` is affine
in $`x`; it vanishes when the field does not move. -/
theorem integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub (hX : Continuous X)
    (hXd : ∀ p, HasFDerivAt (fun w ↦ X (w, p.2)) (X' p) p.1) (hX' : Continuous X')
    (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) :
    ∫ p, (‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod ν =
      ∫ p, (‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2)
        ∂μ.prod ν -
      2 * ∫ p, (⟪Vortex.gaugeFixedZerothOrder (X' p 1) (Ξ p), Η p⟫ +
        ⟪Vortex.gaugeFixedZerothOrder (X' p I) (Vortex.variationComplexStructure (Ξ p)), Η p⟫)
        ∂μ.prod ν := by
  have hΞ₁ : ContDiff ℝ 1 Ξ := hΞ.of_le (by norm_num)
  have hΗ₁ : ContDiff ℝ 1 Η := hΗ.of_le (by norm_num)
  -- The family `J Ξ` carries the cross term along `t`.
  have hΞ' : ContDiff ℝ 2 fun q ↦ Vortex.variationComplexStructure (Ξ q) :=
    Vortex.variationComplexStructure.contDiff.comp hΞ
  -- The four cross terms are integrable; the first two integrate to the pairings with the
  -- zeroth-order part, the last two to zero.
  have i₁ := integrable_inner_gaugeFixedOperator_slice_add_inner_gaugeFixedAdjoint_slice
    (μ := μ) (ν := ν) hX hΞ₁ hΗ₁ hΗc 1
  have i₂ := integrable_inner_gaugeFixedOperator_slice_add_inner_gaugeFixedAdjoint_slice
    (μ := μ) (ν := ν) hX (hΞ'.of_le (by norm_num)) hΗ₁ hΗc I
  have i₃ := integrable_inner_fderiv_apply (μ := μ) (ν := ν) hΗ₁ hΗc
    Vortex.targetComplexStructure
  have i₄ := integrable_inner_fderiv_apply (μ := μ) (ν := ν) hΞ₁ hΞc
    Vortex.variationComplexStructure
  have j₁ := integrable_inner_gaugeFixedZerothOrder (μ := μ) (ν := ν) hX' hΞ.continuous
    hΗ.continuous hΗc 1
  have j₂ := integrable_inner_gaugeFixedZerothOrder (μ := μ) (ν := ν) hX' hΞ'.continuous
    hΗ.continuous hΗc I
  have h₁ := integral_inner_gaugeFixedOperator_slice_add_inner_gaugeFixedAdjoint_slice
    (μ := μ) (ν := ν) hX hXd hX' hΞ hΗ hΗc 1
  have h₂ := integral_inner_gaugeFixedOperator_slice_add_inner_gaugeFixedAdjoint_slice
    (μ := μ) (ν := ν) hX hXd hX' hΞ' hΗ hΗc I
  have h₃ : ∫ p, ⟪fderiv ℝ Η p (1, 0), Vortex.targetComplexStructure (fderiv ℝ Η p (I, 0))⟫
      ∂μ.prod ν = 0 := by
    simpa only [LinearMap.compl₂_apply, innerₗ_apply_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv] using
      integral_bilinForm_fderiv_apply_eq_zero_of_isAlt (μ := μ.prod ν)
        Vortex.isAlt_compl₂_targetComplexStructure hΗ hΗc (1, 0) (I, 0)
  have h₄ : ∫ p, ⟪fderiv ℝ Ξ p (1, 0), Vortex.variationComplexStructure (fderiv ℝ Ξ p (I, 0))⟫
      ∂μ.prod ν = 0 := by
    simpa only [LinearMap.compl₂_apply, innerₗ_apply_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv] using
      integral_bilinForm_fderiv_apply_eq_zero_of_isAlt (μ := μ.prod ν)
        Vortex.isAlt_compl₂_variationComplexStructure hΞ hΞc (1, 0) (I, 0)
  rw [integral_congr_ae (.of_forall (norm_sq_add_norm_sq_familyNormalModel_eq
      (hΞ₁.differentiable one_ne_zero) (hΗ₁.differentiable one_ne_zero))),
    integral_add (integrable_energy_familyNormalModel hX hΞ₁ hΗ₁ hΞc hΗc)
      ((((i₁.fun_add i₂).sub' i₃).fun_add i₄).const_mul 2), integral_const_mul,
    integral_add ((i₁.fun_add i₂).sub' i₃) i₄, integral_sub (i₁.fun_add i₂) i₃, integral_add i₁ i₂,
    h₁, h₂, h₃, h₄, integral_add j₁ j₂]
  ring

/-- A field {lean}`x` on the normal plane is the family $`X(w, z) = x(z)` of fields over the base
that does not move: its base slices have derivative zero. -/
private theorem hasFDerivAt_slice_of_fixed (x : ℂ → EuclideanSpace ℝ (Fin 4)) (p : ℂ × ℂ) :
    HasFDerivAt (fun w ↦ (fun q : ℂ × ℂ ↦ x q.2) (w, p.2))
      ((0 : ℂ × ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) p) p.1 := by
  simpa using hasFDerivAt_const (x p.2) p.1

/-- *The energy identity of the normal model with base dependence.* Let {lean}`x` be a continuous
plane field and {lean}`Ξ`, $`H : \mathbb{C} \times \mathbb{C} \to \mathbb{R}^4` compactly supported
$`C^2` families of plane fields over the base, the normal and the paired block of the normal model.
Write $`N` and $`P` for its two rows,
$`N = L_x \Xi(w, \cdot) + \operatorname{normalBaseCoupling}(D_w H)` and
$`P = L_x^* H(w, \cdot) + \operatorname{pairedBaseCoupling}(D_w \Xi)`, with $`D_w` the derivative
along the base. Then, for any additive Haar measures {lean}`μ` on the base and {lean}`ν` on the
normal plane,

$`\int (|N|^2 + |P|^2) = \int (|L_x \Xi|^2 + |L_x^* H|^2 + |\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2)`,

where $`w = s + i t`: the base couplings contribute exactly the energy of the families along the
base, with no cross terms. This is the case of a field that does not move along the base in
{name}`TauCeti.SeibergWitten.integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub`. -/
theorem integral_norm_sq_add_norm_sq_familyNormalModel (hx : Continuous x)
    (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) :
    ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod ν =
      ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2)
        ∂μ.prod ν := by
  simpa using integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub (μ := μ) (ν := ν)
    (X := fun q ↦ x q.2) (X' := 0) (by fun_prop) (hasFDerivAt_slice_of_fixed x)
    continuous_const hΞ hΗ hΞc hΗc

/-- The three parts of the right side of the energy identity, $`|L_x \Xi|^2`, $`|L_x^* H|^2` and the
energy along the base, are integrable. -/
private theorem integrable_parts_familyNormalModel (hX : Continuous X) (hΞ : ContDiff ℝ 1 Ξ)
    (hΗ : ContDiff ℝ 1 Η) (hΞc : HasCompactSupport Ξ) (hΗc : HasCompactSupport Η) :
    Integrable (fun p ↦
        ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2)
        (μ.prod ν) ∧
      Integrable (fun p ↦
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2)
        (μ.prod ν) ∧
      Integrable (fun p ↦ ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) (μ.prod ν) := by
  set a : ℂ × ℂ → ℝ := fun p ↦
    ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2
  set b : ℂ × ℂ → ℝ := fun p ↦
    ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2
  set d : ℂ × ℂ → ℝ := fun p ↦ ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
    ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
    ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2
  -- The integrable right side of the energy identity is `a + b + d`.
  have hR : Integrable (fun p ↦ a p + b p + d p) (μ.prod ν) :=
    (integrable_energy_familyNormalModel hX hΞ hΗ hΞc hΗc).congr
      (.of_forall fun p ↦ by simp only [a, b, d]; ring)
  have ha (p : ℂ × ℂ) : 0 ≤ a p := by positivity
  have hb (p : ℂ × ℂ) : 0 ≤ b p := by positivity
  have hd (p : ℂ × ℂ) : 0 ≤ d p := by positivity
  have hai : Integrable a (μ.prod ν) :=
    hR.mono' ((continuous_gaugeFixedOperator_slice hX hΞ).norm.pow 2).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (ha p)]; linarith [hb p, hd p])
  have hbi : Integrable b (μ.prod ν) :=
    hR.mono' ((continuous_gaugeFixedAdjoint_slice hX hΗ).norm.pow 2).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hb p)]; linarith [ha p, hd p])
  exact ⟨hai, hbi, ((hR.sub hai).sub hbi).congr (.of_forall fun p ↦ by
    simp only [Pi.sub_apply]; ring)⟩

/-- The right side of the energy identity, split into $`\int |L_x \Xi|^2`, $`\int |L_x^* H|^2` and
the energy along the base. -/
private theorem integral_energy_familyNormalModel_eq_add (hX : Continuous X)
    (hΞ : ContDiff ℝ 1 Ξ) (hΗ : ContDiff ℝ 1 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) :
    ∫ p, (‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2)
        ∂μ.prod ν =
      ∫ p, ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2
          ∂μ.prod ν +
        ∫ p, ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2
          ∂μ.prod ν +
        ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod ν := by
  obtain ⟨hai, hbi, hdi⟩ := integrable_parts_familyNormalModel (μ := μ) (ν := ν) hX hΞ hΗ hΞc hΗc
  rw [← (integral_add (hai.add hbi) hdi).trans (congrArg (· + _) (integral_add hai hbi))]
  exact integral_congr_ae (.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)

/-- Integrating lower bounds $`c \int |\eta|^2 \le \int |L_x^* \eta|^2` at the fields
$`X (w, \cdot)` along the normal slices bounds the paired family:
$`c \int |H|^2 \le \int |L_x^* H|^2`. -/
private theorem mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint_slice
    (hΗ : ContDiff ℝ 2 Η) (hΗc : HasCompactSupport Η) {c : ℝ}
    (hgap : ∀ w, ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ∂ν ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (w, z)) η z‖ ^ 2 ∂ν)
    (hbi : Integrable (fun p ↦
      ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2) (μ.prod ν)) :
    c * ∫ p, ‖Η p‖ ^ 2 ∂μ.prod ν ≤
      ∫ p, ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2‖ ^ 2
        ∂μ.prod ν := by
  have hΗi : Integrable (fun p ↦ ‖Η p‖ ^ 2) (μ.prod ν) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hΗc.comp_left (g := fun v : EuclideanSpace ℝ (Fin 4) ↦ ‖v‖ ^ 2) (by simp))
  rw [integral_prod _ hΗi]
  exact mul_integral_le_integral_prod_of_forall hΗi.integral_prod_left hbi fun w ↦
    hgap w _ (hΗ.comp (contDiff_const.prodMk contDiff_id)) (hΗc.comp_prodMk_right w)

/-- *The size of the correction for a moving field.* If the base derivative of the family of fields
is bounded on the support of {lean}`Η`, $`\|X' p\| \le M` there with $`0 \le M`, then the integral
$`\int (\langle Z(\partial_s X, \Xi), H \rangle + \langle Z(\partial_t X, J \Xi), H \rangle)`, half
the correction term of the energy identity along a moving family of fields
({name}`TauCeti.SeibergWitten.integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub`), is bounded by
$`\|Z\| M \int (|\Xi|^2 + |H|^2)`, with $`Z` the zeroth-order part of the gauge-fixed operator. So
the correction term itself is at most $`2 \|Z\| M \int (|\Xi|^2 + |H|^2)`. -/
theorem abs_integral_inner_gaugeFixedZerothOrder_add_le {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ p ∈ tsupport Η, ‖X' p‖ ≤ M)
    (hΞ : Continuous Ξ) (hΗ : Continuous Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) :
    |∫ p, (⟪Vortex.gaugeFixedZerothOrder (X' p 1) (Ξ p), Η p⟫ +
        ⟪Vortex.gaugeFixedZerothOrder (X' p I) (Vortex.variationComplexStructure (Ξ p)), Η p⟫)
        ∂μ.prod ν| ≤
      ‖Vortex.gaugeFixedZerothOrder‖ * M * ∫ p, (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) ∂μ.prod ν := by
  set K := ‖Vortex.gaugeFixedZerothOrder‖
  have hKM : 0 ≤ K * M := mul_nonneg (norm_nonneg Vortex.gaugeFixedZerothOrder) hM₀
  -- One pairing with the zeroth-order part at a base derivative of norm at most `M`.
  have hZ (u v w : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ ≤ M) :
      |⟪Vortex.gaugeFixedZerothOrder u v, w⟫| ≤ K * M * ‖v‖ * ‖w‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (Vortex.gaugeFixedZerothOrder.le_opNorm₂ u v).trans ?_
    gcongr
  have hpt (p : ℂ × ℂ) :
      ‖⟪Vortex.gaugeFixedZerothOrder (X' p 1) (Ξ p), Η p⟫ +
        ⟪Vortex.gaugeFixedZerothOrder (X' p I) (Vortex.variationComplexStructure (Ξ p)), Η p⟫‖ ≤
        K * M * (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) := by
    -- Off the support of `Η` both pairings vanish.
    by_cases hp : p ∉ tsupport Η
    · simp only [image_eq_zero_of_notMem_tsupport hp, inner_zero_right, add_zero, norm_zero]
      positivity
    rw [not_not] at hp
    have h₁ := hZ (X' p 1) (Ξ p) (Η p) (((X' p).le_opNorm 1).trans (by simpa using hM p hp))
    have h₂ := hZ (X' p I) (Vortex.variationComplexStructure (Ξ p)) (Η p)
      (((X' p).le_opNorm I).trans (by simpa using hM p hp))
    rw [LinearIsometryEquiv.norm_map] at h₂
    rw [Real.norm_eq_abs]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ K * M * ‖Ξ p‖ * ‖Η p‖ + K * M * ‖Ξ p‖ * ‖Η p‖ := add_le_add h₁ h₂
      _ = K * M * (2 * ‖Ξ p‖ * ‖Η p‖) := by ring
      _ ≤ K * M * (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (two_mul_le_add_sq _ _) hKM
  have hi : Integrable (fun p ↦ ‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) (μ.prod ν) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) <|
      HasCompactSupport.intro (hΞc.isCompact.union hΗc.isCompact) fun p hp ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hp (Or.inl h),
          image_eq_zero_of_notMem_tsupport fun h ↦ hp (Or.inr h)]
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall hpt)

/-- *Coercivity of the normal model along a moving family of fields.* Let {lean}`X` be a continuous
family of plane fields over the base whose base slices are differentiable with continuous derivative
{lean}`X'`, bounded by $`\|X' p\| \le M` on the support of {lean}`Η` with $`0 \le M`, and suppose
that $`L_x^*` at every field $`X (w, \cdot)` is bounded below on the normal plane,
$`c \int |\eta|^2 \le \int |L_x^* \eta|^2` for every compactly supported $`C^2` field $`\eta`. Then
every pair of compactly supported $`C^2` families {lean}`Ξ`, {lean}`Η` with normal-model rows $`N`
and $`P` satisfies, with $`w = s + i t`,

$`c \int |H|^2 + \int (|\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) \le \int (|N|^2 + |P|^2) + 2 \|Z\| M \int (|\Xi|^2 + |H|^2)`,

with $`Z` the zeroth-order part of the gauge-fixed operator. The motion of the field costs only a
multiple of its base derivative times the $`L^2` norms of the families. For $`c = 0` the lower bound
holds trivially, and this bounds the energy along the base. -/
theorem mul_integral_norm_sq_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add
    (hX : Continuous X) (hXd : ∀ p, HasFDerivAt (fun w ↦ X (w, p.2)) (X' p) p.1)
    (hX' : Continuous X') {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ tsupport Η, ‖X' p‖ ≤ M) {c : ℝ}
    (hgap : ∀ w, ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ∂ν ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (w, z)) η z‖ ^ 2 ∂ν)
    (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) :
    c * ∫ p, ‖Η p‖ ^ 2 ∂μ.prod ν +
        ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod ν ≤
      ∫ p, (‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod ν +
        2 * ‖Vortex.gaugeFixedZerothOrder‖ * M * ∫ p, (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) ∂μ.prod ν := by
  obtain ⟨-, hbi, -⟩ := integrable_parts_familyNormalModel (μ := μ) (ν := ν) hX
    (hΞ.of_le (by norm_num)) (hΗ.of_le (by norm_num)) hΞc hΗc
  have hsplit := integral_energy_familyNormalModel_eq_add (μ := μ) (ν := ν) hX
    (hΞ.of_le (by norm_num)) (hΗ.of_le (by norm_num)) hΞc hΗc
  have hid := integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub (μ := μ) (ν := ν) hX hXd hX'
    hΞ hΗ hΞc hΗc
  have hR := abs_integral_inner_gaugeFixedZerothOrder_add_le (μ := μ) (ν := ν) hM₀ hM
    hΞ.continuous hΗ.continuous hΞc hΗc
  have hB := mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint_slice hΗ hΗc hgap hbi
  have hA : 0 ≤ ∫ p,
      ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2 ∂μ.prod ν :=
    integral_nonneg fun p ↦ by positivity
  rw [abs_le] at hR
  linarith

/-- *The base energy is controlled by the normal model.* For a continuous plane field {lean}`x` and
compactly supported $`C^2` families {lean}`Ξ`, {lean}`Η`, the energy of the families along the base
is at most the squared $`L^2` norm $`\int (|N|^2 + |P|^2)` of the two rows of the normal model. -/
theorem integral_norm_sq_fderiv_le_integral_norm_sq_add_norm_sq_familyNormalModel
    (hx : Continuous x) (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) :
    ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2)
        ∂μ.prod ν ≤
      ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod ν := by
  simpa using
    mul_integral_norm_sq_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add
      (μ := μ) (ν := ν) (X := fun q ↦ x q.2) (X' := 0) (c := 0) (by fun_prop)
      (hasFDerivAt_slice_of_fixed x) continuous_const le_rfl (fun _ _ ↦ norm_zero.le)
      (fun _ _ _ _ ↦ by rw [zero_mul]; exact integral_nonneg fun _ ↦ by positivity) hΞ hΗ hΞc
      hΗc

/-- *Coercivity of the paired block.* Suppose that $`L_x^*` is bounded below on the normal plane,
$`c \int |\eta|^2 \le \int |L_x^* \eta|^2` for every compactly supported $`C^2` field $`\eta`. Then
the same constant bounds the paired family of the normal model:
$`c \int |H|^2 \le \int (|N|^2 + |P|^2)`. -/
theorem mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel
    (hx : Continuous x) (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) {c : ℝ}
    (hgap : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ∂ν ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint x η z‖ ^ 2 ∂ν) :
    c * ∫ p, ‖Η p‖ ^ 2 ∂μ.prod ν ≤
      ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod ν := by
  have h := mul_integral_norm_sq_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add
    (μ := μ) (ν := ν) (X := fun q ↦ x q.2) (X' := 0) (by fun_prop)
    (hasFDerivAt_slice_of_fixed x) continuous_const le_rfl (fun _ _ ↦ norm_zero.le)
    (fun _ ↦ hgap) hΞ hΗ hΞc hΗc
  have hd : 0 ≤ ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
      ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
      ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod ν :=
    integral_nonneg fun p ↦ by positivity
  simp only [mul_zero, zero_mul, add_zero] at h
  linarith

/-- *Coercivity of the paired block at a plane vortex.* At a $`C^1` plane vortex {lean}`x` whose
section has modulus tending to one at infinity there is $`c > 0` such that every pair of compactly
supported $`C^2` families satisfies $`c \int |H|^2 \le \int (|N|^2 + |P|^2)`, by the spectral gap of
$`L_x L_x^*`
({name}`TauCeti.Vortex.exists_pos_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint`). -/
theorem exists_pos_mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel
    (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ c > 0, ∀ Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 Ξ → ContDiff ℝ 2 Η →
      HasCompactSupport Ξ → HasCompactSupport Η →
      c * ∫ p, ‖Η p‖ ^ 2 ∂μ.prod ν ≤
        ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2 +
            normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
          ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2 +
            pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod ν := by
  obtain ⟨c, hc, hgap⟩ :=
    Vortex.exists_pos_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint (μ := ν) hx hsol
      hlim
  exact ⟨c, hc, fun Ξ Η hΞ hΗ hΞc hΗc ↦
    mul_integral_norm_sq_le_integral_norm_sq_add_norm_sq_familyNormalModel hx.continuous hΞ hΗ hΞc
      hΗc hgap⟩

end Energy

/-! ### Coercivity modulo the kernel of the normal slices -/

section Kernel

open scoped ContDiff

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure] {x : ℂ → EuclideanSpace ℝ (Fin 4)}
  {Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- *The normal family modulo the moving slicewise kernel.* Suppose that at every field
$`X (w, \cdot)` of a continuous family over the base,
$`c \int |\eta|^2 \le \int |L_{X(w, \cdot)}^* \eta|^2`. Then the $`L^2` classes $`u(w)` of the
normal slices $`\Xi (w, \cdot)` of a compactly supported $`C^1` family satisfy
$`c \int \|u(w) - \Pi_w u(w)\|^2 \, dw \le \int |L_X \Xi|^2`, with $`\Pi_w` the orthogonal
projection onto the weak kernel of $`L_{X (w, \cdot)}`. The plane estimate holds slice by slice. If
$`w \mapsto \|u(w) - \Pi_w u(w)\|^2` is not integrable, its integral is zero by convention, so the
bound holds whether or not the moving projection is measurable in $`w`. -/
private theorem mul_integral_norm_sub_starProjection_sq_le_integral_norm_sq_slice
    {X : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hX : Continuous X) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ w, ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (w, z)) η z‖ ^ 2)
    (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ)
    (hai : Integrable (fun p ↦
      ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2)
      (μ.prod volume))
    {u : ℂ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) :
    c * ∫ w, ‖u w - (Vortex.weakGaugeFixedKernel fun z ↦ X (w, z)).starProjection (u w)‖ ^ 2
        ∂μ ≤
      ∫ p, ‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2‖ ^ 2
        ∂μ.prod volume := by
  by_cases hi : Integrable (fun w ↦
      ‖u w - (Vortex.weakGaugeFixedKernel fun z ↦ X (w, z)).starProjection (u w)‖ ^ 2) μ
  · -- Integrate the plane estimate at each field `X (w, ·)` over the base.
    exact mul_integral_le_integral_prod_of_forall hi hai fun w ↦
      Vortex.mul_norm_sub_starProjection_sq_le_integral_norm_sq_gaugeFixedOperator
        (hX.comp (continuous_const.prodMk continuous_id)) hc (hgap w)
        (hΞ.comp (contDiff_const.prodMk contDiff_id)) (hΞc.comp_prodMk_right w) (hu w)
  · rw [integral_undef hi, mul_zero]
    exact integral_nonneg fun p ↦ by positivity

/-- *Coercivity of the normal model modulo the moving kernel along a moving family of fields.* Let
{lean}`X` be a continuous family of plane fields over the base whose base slices are differentiable
with continuous derivative {lean}`X'`, bounded by $`\|X' p\| \le M` on the support of {lean}`Η` with
$`0 \le M`, and suppose that $`L_x^*` at every field $`X (w, \cdot)` is bounded below on the normal
plane, $`c \int |\eta|^2 \le \int |L_x^* \eta|^2` for every compactly supported $`C^2` field
$`\eta`, with $`c > 0`. Let {lean}`Ξ`, {lean}`Η` be compactly supported $`C^2` families with
normal-model rows $`N` and $`P`, and let $`u(w) \in L^2(\mathbb{C}; \mathbb{R}^4)` be the class of
the normal slice $`\Xi (w, \cdot)`. With $`\Pi_w` the orthogonal projection onto the weak kernel of
$`L_{X (w, \cdot)}`, which moves with the base point,

$`c \left(\int \|u(w) - \Pi_w u(w)\|^2 \, dw + \int |H|^2\right) + \int (|\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) \le \int (|N|^2 + |P|^2) + 2 \|Z\| M \int (|\Xi|^2 + |H|^2)`,

where $`w = s + i t` and $`Z` is the zeroth-order part of the gauge-fixed operator. Removing the
moving slicewise kernel costs nothing beyond the motion of the field itself. The kernel term is
meaningful only when $`w \mapsto \|u(w) - \Pi_w u(w)\|^2` is integrable: otherwise its integral is
zero by convention and the estimate says nothing about it. Along the normalized vortices of a
continuous moving divisor it is integrable
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingKernel")}`TauCeti.SeibergWitten.integrable_norm_sub_starProjection_weakGaugeFixedKernel_normalizedVortex_sq`
in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingKernel`). That kernel
component is not controlled here. Bounding it through its base derivatives also needs the commutator
of those derivatives with $`\Pi_w`, which is bounded in
{module -checked}`TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric`. Along a moving divisor, the
resulting control of the kernel component by the normal model is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingKernel")}`TauCeti.SeibergWitten.exists_forall_integral_norm_fderiv_starProjection_sq_le_familyNormalModel_add`
in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingKernel`. -/
theorem mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add
    {X : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {X' : ℂ × ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hX : Continuous X) (hXd : ∀ p, HasFDerivAt (fun w ↦ X (w, p.2)) (X' p) p.1)
    (hX' : Continuous X') {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ tsupport Η, ‖X' p‖ ≤ M) {c : ℝ}
    (hc : 0 < c)
    (hgap : ∀ w, ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (w, z)) η z‖ ^ 2)
    (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) {u : ℂ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) :
    c * (∫ w, ‖u w - (Vortex.weakGaugeFixedKernel fun z ↦ X (w, z)).starProjection (u w)‖ ^ 2
          ∂μ +
        ∫ p, ‖Η p‖ ^ 2 ∂μ.prod volume) +
      ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume ≤
      ∫ p, (‖Vortex.gaugeFixedOperator (fun z ↦ X (p.1, z)) (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint (fun z ↦ X (p.1, z)) (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod volume +
        2 * ‖Vortex.gaugeFixedZerothOrder‖ * M * ∫ p, (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) ∂μ.prod volume := by
  obtain ⟨hai, hbi, -⟩ := integrable_parts_familyNormalModel (μ := μ) (ν := volume) hX
    (hΞ.of_le (by norm_num)) (hΗ.of_le (by norm_num)) hΞc hΗc
  have hsplit := integral_energy_familyNormalModel_eq_add (μ := μ) (ν := volume) hX
    (hΞ.of_le (by norm_num)) (hΗ.of_le (by norm_num)) hΞc hΗc
  have hid := integral_norm_sq_add_norm_sq_familyNormalModel_eq_sub (μ := μ) (ν := volume) hX hXd
    hX' hΞ hΗ hΞc hΗc
  have hR := abs_integral_inner_gaugeFixedZerothOrder_add_le (μ := μ) (ν := volume) hM₀ hM
    hΞ.continuous hΗ.continuous hΞc hΗc
  have hA := mul_integral_norm_sub_starProjection_sq_le_integral_norm_sq_slice hX hc hgap
    (hΞ.of_le (by norm_num)) hΞc hai hu
  have hB := mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint_slice hΗ hΗc hgap hbi
  rw [abs_le] at hR
  linarith

/-- *Coercivity of the normal model modulo the kernel of the normal slices.* Suppose that $`L_x^*`
is bounded below on the normal plane, $`c \int |\eta|^2 \le \int |L_x^* \eta|^2` for every compactly
supported $`C^2` field $`\eta`, with $`c > 0`. Let {lean}`Ξ`, {lean}`Η` be compactly supported
$`C^2` families of plane fields over the base, with normal-model rows $`N` and $`P`, and let
$`u(w) \in L^2(\mathbb{C}; \mathbb{R}^4)` be the class of the normal slice $`\Xi (w, \cdot)`. With
$`\Pi` the orthogonal projection onto the weak kernel of $`L_x`,

$`c \left(\int \|u(w) - \Pi u(w)\|^2 \, dw + \int |H|^2\right) + \int (|\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) \le \int (|N|^2 + |P|^2)`,

where $`w = s + i t`. Thus the normal model controls the families along the base, the paired family,
and the normal family up to its slicewise component in the kernel of $`L_x`; the function
$`w \mapsto \|u(w) - \Pi u(w)\|^2` is continuous and compactly supported. This is the case of a
fixed field in
{name}`TauCeti.SeibergWitten.mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`.
-/
theorem mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel (hx : Continuous x)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint x η z‖ ^ 2)
    (hΞ : ContDiff ℝ 2 Ξ) (hΗ : ContDiff ℝ 2 Η) (hΞc : HasCompactSupport Ξ)
    (hΗc : HasCompactSupport Η) {u : ℂ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) :
    c * (∫ w, ‖u w - (Vortex.weakGaugeFixedKernel x).starProjection (u w)‖ ^ 2 ∂μ +
        ∫ p, ‖Η p‖ ^ 2 ∂μ.prod volume) +
      ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume ≤
      ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2 +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
        ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2 +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod volume := by
  simpa using mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add (μ := μ)
    (X := fun q ↦ x q.2) (X' := 0) (by fun_prop) (hasFDerivAt_slice_of_fixed x) continuous_const
    le_rfl (fun _ _ ↦ norm_zero.le) hc (fun _ ↦ hgap) hΞ hΗ hΞc hΗc hu

/-- *Coercivity of the normal model modulo the kernel at a plane vortex.* At a $`C^1` plane vortex
{lean}`x` whose section has modulus tending to one at infinity there is $`c > 0` such that every
pair of compactly supported $`C^2` families $`\Xi`, {forward_lean}`Η`, with $`u(w)` the $`L^2` class
of the normal slice $`\Xi (w, \cdot)` and $`\Pi` the orthogonal projection onto the weak kernel of
$`L_x`, satisfies
$`c \left(\int \|u(w) - \Pi u(w)\|^2 \, dw + \int |H|^2\right) + \int (|\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) \le \int (|N|^2 + |P|^2)`.
-/
theorem exists_pos_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel
    (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ c > 0, ∀ Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 Ξ → ContDiff ℝ 2 Η →
      HasCompactSupport Ξ → HasCompactSupport Η →
      ∀ u : ℂ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        (∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) →
        c * (∫ w, ‖u w - (Vortex.weakGaugeFixedKernel x).starProjection (u w)‖ ^ 2 ∂μ +
            ∫ p, ‖Η p‖ ^ 2 ∂μ.prod volume) +
          ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume ≤
          ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2 +
              normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
            ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2 +
              pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod volume := by
  obtain ⟨c, hc, hgap⟩ :=
    Vortex.exists_pos_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint (μ := volume) hx
      hsol hlim
  exact ⟨c, hc, fun Ξ Η hΞ hΗ hΞc hΗc u hu ↦
    mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel hx.continuous hc hgap hΞ hΗ
      hΞc hΗc hu⟩

/-- *Uniform coercivity of the normal model over the vortices of degree {lean}`m`.* There is
$`c > 0`, depending only on {lean}`m`, such that at every smooth plane vortex $`x` with the
degree-{lean}`m` end framing and zero divisor $`D`, every pair of compactly supported $`C^2`
families $`\Xi`, {forward_lean}`Η`, with $`u(w)` the $`L^2` class of the normal slice
$`\Xi (w, \cdot)` and $`\Pi` the orthogonal projection onto the weak kernel of $`L_x`, satisfies
$`c \left(\int \|u(w) - \Pi u(w)\|^2 \, dw + \int |H|^2\right) + \int (|\partial_s \Xi|^2 + |\partial_t \Xi|^2 + |\partial_s H|^2 + |\partial_t H|^2) \le \int (|N|^2 + |P|^2)`.
The constant is uniform over the whole moduli space $`\operatorname{Sym}^m \mathbb{C}` of the frozen
vortex. -/
theorem exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel
    (m : ℕ) :
    ∃ c > 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, Vortex.equation x z = 0) →
      Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ)
        (𝓝 1) →
      IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z) →
      ∀ Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 Ξ → ContDiff ℝ 2 Η →
      HasCompactSupport Ξ → HasCompactSupport Η →
      ∀ u : ℂ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        (∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) →
        c * (∫ w, ‖u w - (Vortex.weakGaugeFixedKernel x).starProjection (u w)‖ ^ 2 ∂μ +
            ∫ p, ‖Η p‖ ^ 2 ∂μ.prod volume) +
          ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume ≤
          ∫ p, (‖Vortex.gaugeFixedOperator x (fun z ↦ Ξ (p.1, z)) p.2 +
              normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
            ‖Vortex.gaugeFixedAdjoint x (fun z ↦ Η (p.1, z)) p.2 +
              pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod volume := by
  obtain ⟨c, hc, hgap⟩ :=
    Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint
      (μ := volume) m
  exact ⟨c, hc, fun x D hx hsol hlim hD Ξ Η hΞ hΗ hΞc hΗc u hu ↦
    mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel hx.continuous hc
      (hgap x D hx hsol hlim hD) hΞ hΗ hΞc hΗc hu⟩

end Kernel

end TauCeti.SeibergWitten
