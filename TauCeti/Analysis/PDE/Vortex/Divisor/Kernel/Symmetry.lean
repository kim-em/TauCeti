/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
public import TauCeti.Analysis.PDE.Vortex.Divisor.Symmetry
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.WeakKernel
public import TauCeti.Analysis.Complex.RigidMotion
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.AffineIsometry
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.PDE.Vortex.FramedGauge.Linearization
import TauCeti.RingTheory.Polynomial.SymmetricPower
import scripts.DocRoles

set_option doc.verso true

/-!
# Translation and rotation laws of the kernel frame and the $`L^2` metric of plane vortices

For $`c \in \mathbb{C}^m`, $`m \ge 1`, let $`y_c` be the normalized plane vortex whose zero divisor
has the symmetric coordinates $`c` ({name}`TauCeti.Vortex.normalizedVortex`), let
$`E_c : \ker L_{y_c} \simeq \mathbb{C}^m` be the divisor coordinates on the kernel of its
gauge-fixed operator ({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`),
$`F_c : v \mapsto [E_c^{-1} v]` the kernel frame with values in $`L^2(\mathbb{C}; \mathbb{R}^4)`
({name}`TauCeti.Vortex.normalizedVortexKernelFrame`) and $`g_c(v, w) = \langle F_c v, F_c w \rangle`
the $`L^2` metric of the kernel bundle in divisor coordinates
({name}`TauCeti.Vortex.normalizedVortexKernelMetric`). The normalized vortices move with the
symmetries of the plane up to explicit framed gauges
({module}`TauCeti.Analysis.PDE.Vortex.Divisor.Symmetry`):

* $`y_{c^u} = u^{-m} \cdot R_u y_c` for a rotation $`u`
  ({name}`TauCeti.Vortex.normalizedVortex_rotateCoeff`), where
  $`c^u = \operatorname{rotateCoeff}(u, c)` ({name}`TauCeti.Vortex.rotateCoeff`) are the
  coefficients of $`u^{-m} P_c(u \cdot)`;
* $`y_{c + a} = h \cdot T_a y_c` for a translation $`a`
  ({name}`TauCeti.Vortex.normalizedVortex_translateCoeff`), where
  $`c + a = \operatorname{translateCoeff}(a, c)` ({name}`TauCeti.Polynomial.translateCoeff`) are the
  coefficients of $`P_c(\cdot + a)` and $`h` is the normalizing translation gauge
  ({name}`TauCeti.Vortex.normalizingTranslationGauge`).

This file shows that the kernel frames, the divisor coordinates and the metric move in the same
way, so that the moving kernel bundle over the divisor space, with its metric, is equivariant
under the rigid motions of the plane.

*Divisor variations.* A kernel element $`y` of $`L_x` has divisor variation $`R` at the zero divisor
$`D` of $`x` when $`P_D \alpha_y = \alpha_x (P_D G + R)` for a continuous $`G`
({name}`TauCeti.Vortex.IsDivisorVariation`), where $`\alpha` denotes the section and
$`P_D = \prod_{a \in D} (X - a)`. This relation is preserved by the symmetries:

* a gauge transformation $`u` of $`x` together with the linear gauge action of $`u` on $`y` keeps
  $`D` and $`R`, since $`\alpha_y` and $`\alpha_x` are both multiplied by $`u`
  ({forward}`TauCeti.Vortex.IsDivisorVariation.gaugeTransform`);
* translating $`x` and $`y` by $`a` moves $`D` by $`-a` and replaces $`R` by $`R(\cdot + a)`
  ({forward}`TauCeti.Vortex.IsDivisorVariation.translateField`);
* rotating $`x` and $`y` by $`u` multiplies $`D` by $`u^{-1}` and replaces $`R` by
  $`u^{-m} R(u \cdot)`, with $`m` the degree of $`D`, since
  $`\prod_{a \in D} (w - u^{-1} a) = u^{-m} P_D(u w)`
  ({forward}`TauCeti.Vortex.IsDivisorVariation.rotateField`).

The gauge-fixed kernel itself moves with the field: gauge transformations, translations and
rotations of $`x` carry {forward_lean (ns := TauCeti.Vortex.IsDivisorVariation)}`gaugeFixedKernel x`
into the kernel at the moved field ({name}`TauCeti.Vortex.gaugeLinearAction_mem_gaugeFixedKernel`,
{name}`TauCeti.Vortex.translateField_mem_gaugeFixedKernel`,
{name}`TauCeti.Vortex.rotateField_mem_gaugeFixedKernel`).

*The divisor coordinates.* Since $`E_c` is characterized by divisor variations
({name}`TauCeti.Vortex.normalizedVortexKernelEquiv_eq_iff`), the kernel field with rotated
coordinates is the rotated kernel field in the changed line frame, and the kernel field with
translated coordinates is the translated kernel field transformed by $`h`:

$`E_{c^u}^{-1}(v^u) = u^{-m} \cdot R_u (E_c^{-1} v)`,
$`E_{c + a}^{-1}(\Lambda_a v) = h \cdot T_a (E_c^{-1} v)`

({forward}`TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_rotateCoeff`,
{forward}`TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_translateCoeff`). Here
$`v^u = \operatorname{rotateCoeff}(u, v)` are the coefficients of $`u^{-m} R_v(u \cdot)`
({name}`TauCeti.Vortex.coe_degreeLTEquiv_symm_rotateCoeff`), and
$`\Lambda_a v = \operatorname{translateCoeffLinearEquiv}(a, v)`
({name}`TauCeti.Polynomial.translateCoeffLinearEquiv`) are the coefficients of $`R_v(\cdot + a)`
({name}`TauCeti.Polynomial.coe_degreeLTEquiv_symm_translateCoeffLinearEquiv`): the linear part of
the affine map $`c \mapsto c + a` ({name}`TauCeti.Polynomial.translateCoeff_add_right`).

*The frame and the metric.* On $`L^2`, the rotation acts by the rigid motion
{name (full := MeasureTheory.Lp.rigidMotionₗᵢ)}`Lp.rigidMotionₗᵢ` of the rotation followed by the
constant change of line frame $`u^{-m}`, and the translation by the rigid motion of the translation
followed by the gauge action {forward_lean (ns := TauCeti.Vortex.IsDivisorVariation)}`gaugeLp` of
$`h`. All of these are linear isometries of $`L^2(\mathbb{C}; \mathbb{R}^4)`, so

$`F_{c^u}(v^u) = u^{-m} \cdot R_u (F_c v)`,  $`F_{c + a}(\Lambda_a v) = h \cdot T_a (F_c v)`

({forward}`TauCeti.Vortex.normalizedVortexKernelFrame_rotateCoeff`,
{forward}`TauCeti.Vortex.normalizedVortexKernelFrame_translateCoeff`), and the $`L^2` metric on the
moduli space of vortices is invariant under the rigid motions of the plane:

$`g_{c^u}(v^u, w^u) = g_c(v, w)`,  $`g_{c + a}(\Lambda_a v, \Lambda_a w) = g_c(v, w)`

({forward}`TauCeti.Vortex.normalizedVortexKernelMetric_rotateCoeff`,
{forward}`TauCeti.Vortex.normalizedVortexKernelMetric_translateCoeff`). The kernel coordinates
$`\kappa_c`, the orthogonal left inverse of $`F_c`, move in the same way,
$`\kappa_{c^u} (u^{-m} \cdot R_u f) = (\kappa_c f)^u` and
$`\kappa_{c + a}(h \cdot T_a f) = \Lambda_a (\kappa_c f)`
({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_rotateCoeff`,
{forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_translateCoeff`), since
the moves are isometries carrying the kernel at $`y_c` onto the kernel at the moved vortex. These
laws move the bundle charts of the kernel bundle, and their bounds over a compact window of
divisors, to every translate and rotation of the window.

## Main results

* {forward}`TauCeti.Vortex.IsDivisorVariation.gaugeTransform`,
  {forward}`TauCeti.Vortex.IsDivisorVariation.translateField`,
  {forward}`TauCeti.Vortex.IsDivisorVariation.rotateField`: divisor variations under the symmetries.
* {forward}`TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_rotateCoeff`,
  {forward}`TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_translateCoeff`: the rotation and
  translation laws of the divisor coordinates.
* {forward}`TauCeti.Vortex.normalizedVortexKernelFrame_rotateCoeff`,
  {forward}`TauCeti.Vortex.normalizedVortexKernelFrame_translateCoeff`: the laws of the kernel
  frame.
* {forward}`TauCeti.Vortex.normalizedVortexKernelMetric_rotateCoeff`,
  {forward}`TauCeti.Vortex.normalizedVortexKernelMetric_translateCoeff`: the invariance of the
  $`L^2` metric.
* {forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_rotateCoeff`,
  {forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_translateCoeff`: the
  laws of the kernel coordinates.

## References

* T. M. Samols, _Vortex scattering_, Comm. Math. Phys. 145 (1992), 149–179 (the $`L^2` metric on
  the moduli space of vortices).
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial
open TauCeti.Polynomial
open scoped ContDiff

namespace TauCeti.Vortex

/-! ### Divisor variations under the symmetries -/

section DivisorVariation

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {D : Multiset ℂ} {R : ℂ[X]}

/-- *Divisor variations are gauge invariant.* Transforming the field by a gauge {lean}`u` and the
variation by the linear gauge action of {lean}`u` keeps the divisor variation. -/
theorem IsDivisorVariation.gaugeTransform (h : IsDivisorVariation x y D R) (u : ℂ → Circle) :
    IsDivisorVariation (gaugeTransform u x) (gaugeLinearAction u y) D R := by
  obtain ⟨G, hG, hxy⟩ := isDivisorVariation_iff.1 h
  refine isDivisorVariation_iff.2 ⟨G, hG, fun w ↦ ?_⟩
  rw [sectionValue_gaugeLinearAction, sectionValue_gaugeTransform, mul_left_comm, hxy w]
  ring

/-- *Divisor variations under translations.* Translating the field and the variation by {lean}`a`
moves the divisor by $`-a` and translates the divisor variation: {lean}`R` becomes $`R(\cdot + a)`.
-/
theorem IsDivisorVariation.translateField (h : IsDivisorVariation x y D R) (a : ℂ) :
    IsDivisorVariation (translateField a x) (translateField a y) (D.map (· - a)) (taylor a R) := by
  obtain ⟨G, hG, hxy⟩ := isDivisorVariation_iff.1 h
  refine isDivisorVariation_iff.2
    ⟨fun w ↦ G (w + a), hG.comp (continuous_id.add continuous_const), fun w ↦ ?_⟩
  have hP : ((D.map (· - a)).map fun b ↦ X - C b).prod.eval w =
      (D.map fun b ↦ X - C b).prod.eval (w + a) := by
    rw [multiset_prod_X_sub_C_map_sub, taylor_eval]
  rw [sectionValue_translateField, sectionValue_translateField, hP, hxy (w + a), taylor_eval]

/-- *Divisor variations under rotations.* Rotating the field and the variation by {lean}`u`
multiplies the divisor by $`u^{-1}` and rotates the divisor variation: {lean}`R` becomes
$`u^{-m} R(u \cdot)`, where $`m` is the degree of the divisor. -/
theorem IsDivisorVariation.rotateField (h : IsDivisorVariation x y D R) (u : Circle) :
    IsDivisorVariation (rotateField u x) (rotateField u y) (D.map ((u : ℂ)⁻¹ * ·))
      (C ((u : ℂ)⁻¹ ^ Multiset.card D) * R.comp (C (u : ℂ) * X)) := by
  obtain ⟨G, hG, hxy⟩ := isDivisorVariation_iff.1 h
  refine isDivisorVariation_iff.2
    ⟨fun w ↦ G (u * w), hG.comp (continuous_const.mul continuous_id), fun w ↦ ?_⟩
  have hP := congrArg (eval ((u : ℂ) * w)) (multiset_prod_X_sub_C_map_mul_comp D (u : ℂ)⁻¹)
  simp only [eval_comp, eval_mul, eval_C, eval_X,
    inv_mul_cancel_left₀ (Circle.coe_ne_zero u)] at hP
  rw [sectionValue_rotateField, sectionValue_rotateField, hP, mul_assoc, hxy (u * w), eval_mul,
    eval_C, eval_comp, eval_mul, eval_C, eval_X]
  ring

end DivisorVariation

/-! ### The divisor coordinates -/

section DivisorCoordinates

variable {m : ℕ} (hm : 0 < m)

/-- *The rotation law of the divisor coordinates.* The kernel field at $`y_{c^u}` with the rotated
divisor coordinates $`v^u = \operatorname{rotateCoeff}(u, v)` is the rotation by {lean}`u` of the
kernel field at $`y_c` with divisor coordinates {lean}`v`, in the line frame changed by $`u^{-m}`:
$`E_{c^u}^{-1}(v^u) = u^{-m} \cdot R_u (E_c^{-1} v)`. -/
theorem coe_normalizedVortexKernelEquiv_symm_rotateCoeff (u : Circle) (c v : Fin m → ℂ) :
    ((normalizedVortexKernelEquiv hm (rotateCoeff u c)).symm (rotateCoeff u v) :
        ℂ → EuclideanSpace ℝ (Fin 4)) =
      gaugeLinearAction (fun _ ↦ u⁻¹ ^ m)
        (rotateField u ((normalizedVortexKernelEquiv hm c).symm v)) := by
  set k := (normalizedVortexKernelEquiv hm c).symm v
  have hk : gaugeLinearAction (fun _ ↦ u⁻¹ ^ m) (rotateField u k) ∈
      gaugeFixedKernel (normalizedVortex (rotateCoeff u c)) := by
    rw [normalizedVortex_rotateCoeff]
    exact gaugeLinearAction_mem_gaugeFixedKernel contDiff_const
      (rotateField_mem_gaugeFixedKernel u k.property)
  suffices h : (normalizedVortexKernelEquiv hm (rotateCoeff u c)).symm (rotateCoeff u v) =
      ⟨_, hk⟩ from congrArg Subtype.val h
  rw [LinearEquiv.symm_apply_eq, eq_comm, normalizedVortexKernelEquiv_eq_iff]
  have h := ((isDivisorVariation_normalizedVortexKernelEquiv_symm hm c v).rotateField
    u).gaugeTransform fun _ ↦ u⁻¹ ^ m
  rw [← normalizedVortex_rotateCoeff] at h
  convert h using 1
  · rw [coeffEquiv_symm_rotateCoeff, Sym.coe_map]
  · rw [coe_degreeLTEquiv_symm_rotateCoeff, Sym.card_coe]

/-- *The translation law of the divisor coordinates.* The kernel field at $`y_{c + a}` whose divisor
coordinates are those of the translated polynomial $`R_v(\cdot + a)` is the translate by {lean}`a`
of the kernel field at $`y_c` with divisor coordinates {lean}`v`, transformed by the normalizing
translation gauge $`h`: $`E_{c + a}^{-1}(\Lambda_a v) = h \cdot T_a (E_c^{-1} v)`. -/
theorem coe_normalizedVortexKernelEquiv_symm_translateCoeff (a : ℂ) (c v : Fin m → ℂ) :
    ((normalizedVortexKernelEquiv hm (translateCoeff a c)).symm
        (translateCoeffLinearEquiv a v) :
        ℂ → EuclideanSpace ℝ (Fin 4)) =
      gaugeLinearAction (normalizingTranslationGauge a c)
        (translateField a ((normalizedVortexKernelEquiv hm c).symm v)) := by
  set k := (normalizedVortexKernelEquiv hm c).symm v
  have hk : gaugeLinearAction (normalizingTranslationGauge a c) (translateField a k) ∈
      gaugeFixedKernel (normalizedVortex (translateCoeff a c)) := by
    rw [normalizedVortex_translateCoeff]
    exact gaugeLinearAction_mem_gaugeFixedKernel
      ((contDiff_normalizingTranslationGauge a c).of_le (by simp))
      (translateField_mem_gaugeFixedKernel a k.property)
  suffices h : (normalizedVortexKernelEquiv hm (translateCoeff a c)).symm
      (translateCoeffLinearEquiv a v) = ⟨_, hk⟩ from
    congrArg Subtype.val h
  rw [LinearEquiv.symm_apply_eq, eq_comm, normalizedVortexKernelEquiv_eq_iff,
    coe_degreeLTEquiv_symm_translateCoeffLinearEquiv]
  have h := ((isDivisorVariation_normalizedVortexKernelEquiv_symm hm c v).translateField
    a).gaugeTransform (normalizingTranslationGauge a c)
  rw [← normalizedVortex_translateCoeff] at h
  convert h using 2
  rw [Sym.coeffEquiv_symm_translateCoeff, Sym.coe_map]

end DivisorCoordinates

/-! ### The kernel frame and the metric -/

section Frame

variable {m : ℕ} (hm : 0 < m)

/-- *The rotation law of the kernel frame.* The kernel frame at $`y_{c^u}` on the rotated divisor
coordinates $`v^u = \operatorname{rotateCoeff}(u, v)` is the kernel frame at $`y_c` on {lean}`v`,
moved by the rotation {lean}`u` of the plane and the change of line frame by $`u^{-m}`:
$`F_{c^u}(v^u) = u^{-m} \cdot R_u (F_c v)`. -/
theorem normalizedVortexKernelFrame_rotateCoeff (u : Circle) (c v : Fin m → ℂ) :
    normalizedVortexKernelFrame hm (rotateCoeff u c) (rotateCoeff u v) =
      (gaugeFrame (u⁻¹ ^ m)).compLpₗᵢ 2 volume
        (Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0)
          (normalizedVortexKernelFrame hm c v)) := by
  set k := (normalizedVortexKernelEquiv hm c).symm v
  have hmp := (u.rigidMotion 0).measurePreserving_addHaar (volume : Measure ℂ)
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeFixedKernelToLp
      ((normalizedVortexKernelEquiv hm (rotateCoeff u c)).symm (rotateCoeff u v)),
    (gaugeFrame (u⁻¹ ^ m)).coeFn_compLpₗᵢ (p := 2) (μ := volume)
      (Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0)
        (normalizedVortexKernelFrame hm c v)),
    Lp.coeFn_rigidMotionₗᵢ (fieldRotation u) (u.rigidMotion 0)
      (normalizedVortexKernelFrame hm c v),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_gaugeFixedKernelToLp k)] with z h₁ h₂ h₃ h₄
  rw [normalizedVortexKernelFrame_apply, h₁, coe_normalizedVortexKernelEquiv_symm_rotateCoeff,
    h₂, h₃, normalizedVortexKernelFrame_apply]
  simp only [Function.comp_apply] at h₄
  rw [h₄, gaugeLinearAction_apply_eq_gaugeFrame, rotateField_apply_eq_fieldRotation,
    Circle.rigidMotion_apply, add_zero]

/-- *The translation law of the kernel frame.* The kernel frame at $`y_{c + a}` on the coordinates
$`\Lambda_a v` of the translated polynomial $`R_v(\cdot + a)` is the kernel frame at $`y_c` on
{lean}`v`, moved by the translation {lean}`a` of the plane and the normalizing translation gauge
$`h`, bundled as a continuous map: $`F_{c + a}(\Lambda_a v) = h \cdot T_a (F_c v)`. -/
theorem normalizedVortexKernelFrame_translateCoeff (a : ℂ) (c v : Fin m → ℂ) :
    normalizedVortexKernelFrame hm (translateCoeff a c)
        (translateCoeffLinearEquiv a v) =
      gaugeLp volume ⟨_, continuous_normalizingTranslationGauge a c⟩
        (Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a)
          (normalizedVortexKernelFrame hm c v)) := by
  have hmp := ((1 : Circle).rigidMotion a).measurePreserving_addHaar (volume : Measure ℂ)
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeFixedKernelToLp
      ((normalizedVortexKernelEquiv hm (translateCoeff a c)).symm
        (translateCoeffLinearEquiv a v)),
    coeFn_gaugeLp _ (Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a)
      (normalizedVortexKernelFrame hm c v)),
    Lp.coeFn_rigidMotionₗᵢ (.refl ℝ (EuclideanSpace ℝ (Fin 4))) ((1 : Circle).rigidMotion a)
      (normalizedVortexKernelFrame hm c v),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (coeFn_gaugeFixedKernelToLp ((normalizedVortexKernelEquiv hm c).symm v))] with z h₁ h₂ h₃ h₄
  rw [normalizedVortexKernelFrame_apply, h₁, coe_normalizedVortexKernelEquiv_symm_translateCoeff,
    h₂, gaugeLinearAction_apply_eq_gaugeFrame, gaugeLinearAction_apply_eq_gaugeFrame, h₃,
    ContinuousMap.coe_mk, normalizedVortexKernelFrame_apply]
  simp only [Function.comp_apply, Circle.rigidMotion_apply, Circle.coe_one, one_mul,
    LinearIsometryEquiv.coe_refl, id_eq] at h₄ ⊢
  rw [h₄, translateField_apply]

/-- *The $`L^2` metric is rotation invariant.* The $`L^2` metric of the vortex kernel bundle at the
rotated divisor $`c^u`, on the rotated divisor coordinates, is the metric at {lean}`c`:
$`g_{c^u}(v^u, w^u) = g_c(v, w)`. -/
theorem normalizedVortexKernelMetric_rotateCoeff (u : Circle) (c v w : Fin m → ℂ) :
    normalizedVortexKernelMetric hm (rotateCoeff u c) (rotateCoeff u v) (rotateCoeff u w) =
      normalizedVortexKernelMetric hm c v w := by
  simp only [normalizedVortexKernelMetric_apply, normalizedVortexKernelFrame_rotateCoeff,
    LinearIsometryEquiv.inner_map_map]

/-- *The $`L^2` metric is translation invariant.* The $`L^2` metric of the vortex kernel bundle at
the translated divisor $`c + a`, on the coordinates of the translated polynomials, is the metric
at {lean}`c`: $`g_{c + a}(\Lambda_a v, \Lambda_a w) = g_c(v, w)`. -/
theorem normalizedVortexKernelMetric_translateCoeff (a : ℂ) (c v w : Fin m → ℂ) :
    normalizedVortexKernelMetric hm (translateCoeff a c)
        (translateCoeffLinearEquiv a v)
        (translateCoeffLinearEquiv a w) =
      normalizedVortexKernelMetric hm c v w := by
  simp only [normalizedVortexKernelMetric_apply, normalizedVortexKernelFrame_translateCoeff,
    LinearIsometryEquiv.inner_map_map]

/-- *The rotation law of the kernel coordinates.* The kernel coordinates $`\kappa_c`, the orthogonal
left inverse of the kernel frame $`F_c`, move with the rotations as the frame does: the kernel
coordinates at $`y_{c^u}` of the moved field $`u^{-m} \cdot R_u f` are the rotated kernel
coordinates of {lean}`f` at $`y_c`, $`\kappa_{c^u} (u^{-m} \cdot R_u f) = (\kappa_c f)^u`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_rotateCoeff (u : Circle)
    (c : Fin m → ℂ) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :
    (normalizedVortexKernelFrame hm (rotateCoeff u c)).orthogonalLeftInverse
        ((gaugeFrame (u⁻¹ ^ m)).compLpₗᵢ 2 volume
          (Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0) f)) =
      rotateCoeff u ((normalizedVortexKernelFrame hm c).orthogonalLeftInverse f) := by
  have h := (normalizedVortexKernelFrame hm c).orthogonalLeftInverse_apply_of_apply_eq
    (hasLeftInverse_normalizedVortexKernelFrame hm c)
    (hasLeftInverse_normalizedVortexKernelFrame hm (rotateCoeff u c))
    ((rotateCoeffLinearEquiv u).restrictScalars ℝ)
    ((Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0)).trans
      ((gaugeFrame (u⁻¹ ^ m)).compLpₗᵢ 2 volume))
    (fun v ↦ by
      rw [LinearEquiv.restrictScalars_apply, rotateCoeffLinearEquiv_apply,
        normalizedVortexKernelFrame_rotateCoeff hm u c v, LinearIsometryEquiv.trans_apply]) f
  rwa [LinearEquiv.restrictScalars_apply, rotateCoeffLinearEquiv_apply,
    LinearIsometryEquiv.trans_apply] at h

/-- *The translation law of the kernel coordinates.* The kernel coordinates $`\kappa_c`, the
orthogonal left inverse of the kernel frame $`F_c`, move with the translations as the frame does:
the kernel coordinates at $`y_{c + a}` of the moved field $`h \cdot T_a f` are the coordinates
$`\Lambda_a` of the translated polynomial of the kernel coordinates of {lean}`f` at $`y_c`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_translateCoeff (a : ℂ) (c : Fin m → ℂ)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :
    (normalizedVortexKernelFrame hm (translateCoeff a c)).orthogonalLeftInverse
        (gaugeLp volume ⟨_, continuous_normalizingTranslationGauge a c⟩
          (Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a) f)) =
      translateCoeffLinearEquiv a ((normalizedVortexKernelFrame hm c).orthogonalLeftInverse f) :=
  (normalizedVortexKernelFrame hm c).orthogonalLeftInverse_apply_of_apply_eq
    (hasLeftInverse_normalizedVortexKernelFrame hm c)
    (hasLeftInverse_normalizedVortexKernelFrame hm _)
    ((translateCoeffLinearEquiv a).restrictScalars ℝ)
    ((Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a)).trans
      (gaugeLp volume ⟨_, continuous_normalizingTranslationGauge a c⟩))
    (normalizedVortexKernelFrame_translateCoeff hm a c) f

end Frame

end TauCeti.Vortex
