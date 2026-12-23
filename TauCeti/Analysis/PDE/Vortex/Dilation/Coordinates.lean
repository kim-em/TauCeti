/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Sobolev
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.FieldTopology
public import TauCeti.Analysis.Sobolev.BesselPotential.Dilation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Dilations in the coordinates of the affine Sobolev field space

The continuous framed degree-$`m` plane vortex fields of
$`A_m^s = x_m + H^s(\mathbb{C}; \mathbb{R}^4)` form the topological space
{forward_lean}`TauCeti.Vortex.SobolevFieldSpace f m s`, whose topology is that of the four
coordinates of $`x - x_m` in the complex Bessel-potential space $`H^s(\mathbb{C})`
({name}`TauCeti.Vortex.SobolevFieldSpace.subRef`). Pulling a field back by the dilation
$`z \mapsto t \cdot z`, $`t > 0`, maps $`A_m^s` to itself
({name}`TauCeti.Vortex.dilateFramedField`): it composes each component with the dilation and
multiplies the two connection components $`b_1, b_2` by $`t`. This file computes the dilation in
these coordinates and the Sobolev norm factors it introduces.

* *Dilation of the continuous fields.* For $`t > 0`, $`x \mapsto \operatorname{dilateField}(t, x)`
  is a map {forward}`TauCeti.Vortex.SobolevFieldSpace.dilate` of the continuous fields of $`A_m^s`,
  with
  $`\operatorname{dilate}(t, \operatorname{dilate}(t', x)) = \operatorname{dilate}(t \cdot t', x)`.
* *Coordinates.* For $`s \ge 0` the coordinates of the dilated field are
  $`\operatorname{subRef}(\operatorname{dilate}(t, x), j) = c_j \cdot D_t(\operatorname{subRef}(x, j)) + \operatorname{subRef}(\operatorname{dilate}(t, x_m), j)`,
  where $`D_t` is the dilation $`u \mapsto u (t \cdot \cdot)` of $`H^s(\mathbb{C})`
  ({name}`BesselPotentialSpace.dilate`), $`c_j = (t, t, 1, 1)_j` is the factor of the connection
  components, and the last term, the coordinates of the dilated reference field $`x_m(t \cdot)`, is
  constant: $`x_m(t \cdot) - x_m` is a compactly supported smooth field
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate`). So in the coordinates of $`A_m^s` the
  dilation is a continuous affine map, and the dilation is a homeomorphism of $`A_m^s`
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.dilateHomeomorph`).
* *Norm factors.* Differences of coordinates are dilated linearly
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate_sub_subRef_dilate`). Since the plane has
  real dimension $`2`, the two-sided bound of the $`H^s` norm of a dilate gives, for every
  coordinate $`j`,

  $`c_j^2 t^{-2} \min(1, t^{2s}) \|u_j\|^2 \le \|c_j D_t u_j\|^2 \le c_j^2 t^{-2} \max(1, t^{2s}) \|u_j\|^2`

  for the difference $`u_j = \operatorname{subRef}(x, j) - \operatorname{subRef}(y, j)` of two
  fields ({forward}`TauCeti.Vortex.SobolevFieldSpace.norm_subRef_dilate_sub_subRef_dilate_sq_le`,
  {forward}`TauCeti.Vortex.SobolevFieldSpace.le_norm_subRef_dilate_sub_subRef_dilate_sq`). The
  factor $`t^{-2}` is the change of area, $`t^{2s}` the scaling of $`s` derivatives and
  $`c_j^2 = t^2` on the connection components the weight of the connection one-form.

For the large parameter $`r` of the Seiberg–Witten equations, the plane vortex equations arise in
the coordinate $`w = \sqrt{2r} y` normal to a curve
({name}`TauCeti.Vortex.equation_dilateField_inv_sqrt`), so these are the factors by which a field of
$`A_m^s` in the vortex coordinate $`w` and its pullback to the physical coordinate $`y`, the
dilation by $`t = \sqrt{2r}`, are compared in the same Sobolev norm.

## Main declarations

* {forward}`TauCeti.Vortex.SobolevFieldSpace.dilate`: the dilation of a continuous field of
  $`A_m^s`.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate`: its coordinates.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.norm_subRef_dilate_sub_subRef_dilate_sq_le`,
  {forward}`TauCeti.Vortex.SobolevFieldSpace.le_norm_subRef_dilate_sub_subRef_dilate_sq`: the norm
  factors.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.dilateHomeomorph`: the dilation as a homeomorphism of
  $`A_m^s`.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334 (the rescaling to the vortex coordinate).
-/

public section

noncomputable section

open MeasureTheory Module BesselPotentialSpace
open scoped BesselPotentialSpace ENNReal

namespace TauCeti.Vortex

namespace SobolevFieldSpace

variable {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s t t' : ℝ}

/-! ### Dilation of the continuous fields -/

/-- *Dilation of the continuous fields of $`A_m^s`.* For $`t > 0`, the pullback
{lean}`dilateField t x` of a continuous field {lean}`x` of $`A_m^s` by $`z \mapsto t \cdot z`, which
multiplies the connection components by {lean}`t`, is a continuous field of $`A_m^s`. -/
def dilate (ht : 0 < t) (x : SobolevFieldSpace f m s) : SobolevFieldSpace f m s :=
  ⟨dilateField t x, dilateField_mem_framedFieldSpace ht x.mem_framedFieldSpace,
    x.continuous.dilateField t⟩

@[simp]
theorem coe_dilate (ht : 0 < t) (x : SobolevFieldSpace f m s) : ⇑(dilate ht x) = dilateField t x :=
  (rfl)

/-- As an element of $`A_m^s`, the dilate of {lean}`x` is {name}`TauCeti.Vortex.dilateFramedField`.
-/
@[simp]
theorem toFramedFieldSpace_dilate (ht : 0 < t) (x : SobolevFieldSpace f m s) :
    (dilate ht x).toFramedFieldSpace = dilateFramedField ht x.toFramedFieldSpace :=
  Subtype.ext (by simp)

/-- Successive dilations multiply their factors. -/
@[simp]
theorem dilate_dilate (ht : 0 < t) (ht' : 0 < t') (x : SobolevFieldSpace f m s) :
    dilate ht' (dilate ht x) = dilate (mul_pos ht' ht) x :=
  ext (by simp)

/-- The dilation by $`1` is the identity. -/
@[simp]
theorem dilate_one (x : SobolevFieldSpace f m s) : dilate one_pos x = x :=
  ext (by simp)

/-! ### Coordinates and norm factors -/

/-- *The coordinates of a dilated field.* For $`s \ge 0` and $`t > 0`, the coordinate {lean}`j` of
$`x(t \cdot) - x_m` in $`H^s(\mathbb{C})` is $`c_j` times the dilate $`u \mapsto u (t \cdot \cdot)`
of the coordinate {lean}`j` of $`x - x_m`, plus the coordinate {lean}`j` of the dilated reference
field, where $`c_j = t` on the connection components $`j = 0, 1` and $`c_j = 1` on the section
components $`j = 2, 3`. -/
theorem subRef_dilate (h : 0 ≤ s) (ht : 0 < t) (x : SobolevFieldSpace f m s) (j : Fin 4) :
    subRef (dilate ht x) j =
      (![t, t, 1, 1] j : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top s ht.ne' (subRef x j) + subRef (dilate ht (reference f m s)) j := by
  rw [subRef_eq_iff h, toLp_inclusion]
  -- The `L²` function of the dilated coordinate is the coordinate of `x - x_m` at `t • z`.
  have hx : (fun z ↦ inclusionLp h (subRef x j) (t • z)) =ᵐ[volume]
      fun z ↦ ((x (t • z) j - referenceField f m (t • z) j : ℝ) : ℂ) :=
    (Measure.quasiMeasurePreserving_smul volume ht.ne').ae_eq_comp
      (coeFn_inclusionLp_subRef h x j)
  refine (coeFn_inclusionLp_add_ae_eq h (coeFn_inclusionLp_smul_ae_eq h _
    ((coeFn_inclusionLp_dilate h (subRef x j)).trans hx))
    (coeFn_inclusionLp_subRef h (dilate ht (reference f m s)) j)).trans (.of_forall fun z ↦ ?_)
  fin_cases j <;> simp <;> ring

/-- *Differences of coordinates are dilated linearly.* For $`s \ge 0` and $`t > 0`, the difference
of the coordinates {lean}`j` of two dilated fields is $`c_j` times the dilate of the difference of
their coordinates, with $`c_j = (t, t, 1, 1)_j`. -/
theorem subRef_dilate_sub_subRef_dilate (h : 0 ≤ s) (ht : 0 < t) (x y : SobolevFieldSpace f m s)
    (j : Fin 4) :
    subRef (dilate ht x) j - subRef (dilate ht y) j =
      (![t, t, 1, 1] j : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top s ht.ne' (subRef x j - subRef y j) := by
  rw [subRef_dilate h ht x, subRef_dilate h ht y, map_sub, smul_sub, add_sub_add_right_eq_sub]

/-- *The norm of a dilated difference of coordinates.* For $`s \ge 0` and $`t > 0`, the squared
$`H^s` norm of the difference of the coordinates {lean}`j` of two dilated fields is $`c_j^2` times
that of the dilate of the difference of their coordinates, with $`c_j = (t, t, 1, 1)_j`. -/
theorem norm_subRef_dilate_sub_subRef_dilate_sq (h : 0 ≤ s) (ht : 0 < t)
    (x y : SobolevFieldSpace f m s) (j : Fin 4) :
    ‖subRef (dilate ht x) j - subRef (dilate ht y) j‖ ^ 2 =
      ![t, t, 1, 1] j ^ 2 * ‖BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top s ht.ne' (subRef x j - subRef y j)‖ ^ 2 := by
  rw [subRef_dilate_sub_subRef_dilate h ht, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- *Upper norm factor of a dilation.* For $`s \ge 0` and $`t > 0`, the coordinates {lean}`j` of two
dilated fields satisfy
$`\|x(t \cdot)_j - y(t \cdot)_j\|_{H^s}^2 \le c_j^2 t^{-2} \max(1, t^{2s}) \|x_j - y_j\|_{H^s}^2`,
with $`c_j = (t, t, 1, 1)_j`. -/
theorem norm_subRef_dilate_sub_subRef_dilate_sq_le (h : 0 ≤ s) (ht : 0 < t)
    (x y : SobolevFieldSpace f m s) (j : Fin 4) :
    ‖subRef (dilate ht x) j - subRef (dilate ht y) j‖ ^ 2 ≤
      ![t, t, 1, 1] j ^ 2 * (t ^ 2)⁻¹ * max 1 (t ^ (2 * s)) * ‖subRef x j - subRef y j‖ ^ 2 := by
  rw [norm_subRef_dilate_sub_subRef_dilate_sq h ht, mul_assoc (_ ^ 2), mul_assoc (_ ^ 2)]
  gcongr
  simpa [abs_of_pos ht] using norm_dilate_sq_le (E := ℂ) (F := ℂ) (hp := ENNReal.one_lt_two)
    (hp_top := ENNReal.ofNat_ne_top) (hc := ht.ne') (subRef x j - subRef y j)

/-- *Lower norm factor of a dilation.* For $`s \ge 0` and $`t > 0`, the coordinates {lean}`j` of two
dilated fields satisfy
$`c_j^2 t^{-2} \min(1, t^{2s}) \|x_j - y_j\|_{H^s}^2 \le \|x(t \cdot)_j - y(t \cdot)_j\|_{H^s}^2`,
with $`c_j = (t, t, 1, 1)_j`. -/
theorem le_norm_subRef_dilate_sub_subRef_dilate_sq (h : 0 ≤ s) (ht : 0 < t)
    (x y : SobolevFieldSpace f m s) (j : Fin 4) :
    ![t, t, 1, 1] j ^ 2 * (t ^ 2)⁻¹ * min 1 (t ^ (2 * s)) * ‖subRef x j - subRef y j‖ ^ 2 ≤
      ‖subRef (dilate ht x) j - subRef (dilate ht y) j‖ ^ 2 := by
  rw [norm_subRef_dilate_sub_subRef_dilate_sq h ht, mul_assoc (_ ^ 2), mul_assoc (_ ^ 2)]
  gcongr
  simpa [abs_of_pos ht] using min_mul_norm_sq_le_norm_dilate_sq (E := ℂ) (F := ℂ)
    (hp := ENNReal.one_lt_two) (hp_top := ENNReal.ofNat_ne_top) (hc := ht.ne')
    (subRef x j - subRef y j)

/-! ### The dilation as a homeomorphism -/

/-- For $`s \ge 0` and $`t > 0`, the dilation of the continuous fields of $`A_m^s` is continuous: in
the coordinates of $`A_m^s` it is a continuous affine map ({name}`SobolevFieldSpace.subRef_dilate`).
-/
theorem continuous_dilate (h : 0 ≤ s) (ht : 0 < t) :
    Continuous (dilate (f := f) (m := m) (s := s) ht) := by
  refine continuous_induced_rng.2 (continuous_pi fun j ↦ ?_)
  rw [Function.comp_def, funext fun x ↦ subRef_dilate h ht x j]
  exact ((continuous_const_smul _).comp ((BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
    ENNReal.ofNat_ne_top s ht.ne').continuous.comp
      ((continuous_apply j).comp continuous_subRef))).add continuous_const

/-- *Dilation as a homeomorphism of $`A_m^s`.* For $`s \ge 0` and $`t > 0`, the dilation of the
continuous fields of $`A_m^s` by {lean}`t`, with inverse the dilation by $`t^{-1}`. -/
def dilateHomeomorph (h : 0 ≤ s) (ht : 0 < t) :
    SobolevFieldSpace f m s ≃ₜ SobolevFieldSpace f m s where
  toFun := dilate ht
  invFun := dilate (inv_pos.2 ht)
  left_inv x := ext (by simp [inv_mul_cancel₀ ht.ne'])
  right_inv x := ext (by simp [mul_inv_cancel₀ ht.ne'])
  continuous_toFun := continuous_dilate h ht
  continuous_invFun := continuous_dilate h (inv_pos.2 ht)

@[simp]
theorem coe_dilateHomeomorph (h : 0 ≤ s) (ht : 0 < t) :
    ⇑(dilateHomeomorph (f := f) (m := m) h ht) = dilate ht :=
  (rfl)

@[simp]
theorem coe_dilateHomeomorph_symm (h : 0 ≤ s) (ht : 0 < t) :
    ⇑(dilateHomeomorph (f := f) (m := m) h ht).symm = dilate (inv_pos.2 ht) :=
  (rfl)

end SobolevFieldSpace

end TauCeti.Vortex
