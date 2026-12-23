/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Coupled.GaugeAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The coupled gauge-fixed vortex operator on the Sobolev scale and its dilation

A field $`x = (b_1, b_2, p, q)` represents the connection $`a = i (b_1 \, ds + b_2 \, dt)` and the
section $`\alpha = 2 (p + i q)`. At coupling $`c`, the plane vortex equation is
$`\bar\partial_a \alpha = 0`, $`\ast i F_a = c (1 - |\alpha|^2) / 8`
({forward_lean}`TauCeti.Vortex.coupledEquation c`), and its gauge-fixed linearization
{forward_lean}`TauCeti.Vortex.coupledGaugeFixedOperator c` consists of the gauge-fixing row
$`{d_0^\ast}_c`, the formal adjoint of the gauge action for the coefficient metric
$`|\delta b|^2 + c |\delta \alpha|^2 / 4`, followed by the three rows of the first variation
$`d_1,c` of the coupled equation ({name}`TauCeti.Vortex.hasDerivAt_coupledEquation`). Only the
curvature row of $`d_1,c` depends on the coupling: it is
$`\partial_2 h_0 - \partial_1 h_1 + c (p h_2 + q h_3)`, the variation of
$`\ast i F_a - c (1 - |\alpha|^2) / 8`, while the two $`\bar\partial` rows are those of the
normalized equation. On the normal plane of a pseudoholomorphic curve the equation arises at
coupling $`c = 2 r`, and the dilation $`w = \sqrt{2 r} z` normalizes it to coupling one
({name}`TauCeti.Vortex.equation_dilateField_inv_sqrt`).

The gauge-fixing row $`{d_0^\ast}_c` is realized on the affine Sobolev field spaces
$`A_m^{k+1} = x_m + H^{k+1}(\mathbb{C})^4` by {name}`TauCeti.Vortex.sobolevCoupledGaugeAdjoint`,
with its dilation law. This file does the same for the three linearized rows and for the whole
operator.

* *The Sobolev realization.* For $`k \ge 1` and complexified coordinates
  $`y \in H^{k+1}(\mathbb{C})^4` of $`x_m + y`,
  {forward}`TauCeti.Vortex.sobolevCoupledLinearizedEquation` applied to $`f`, $`m`, $`c`, the
  hypothesis hk and $`y` is the bounded operator
  $`d_1,c : H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`, and
  {forward}`TauCeti.Vortex.sobolevScaleCoupledGaugeFixedOperator` applied to the same arguments
  is the operator $`{d_0^\ast}_c \oplus d_{1,c} : H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^4`.
  At $`c = 1` they are the operators
  {name}`TauCeti.Vortex.sobolevLinearizedEquation` and
  {name}`TauCeti.Vortex.sobolevScaleGaugeFixedOperator` of the normalized equation
  ({forward}`TauCeti.Vortex.sobolevCoupledLinearizedEquation_one`,
  {forward}`TauCeti.Vortex.sobolevScaleCoupledGaugeFixedOperator_one`), and on complexified
  coordinates of real fields they compute the pointwise operator
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`coupledGaugeFixedOperator c` almost
  everywhere ({forward}`TauCeti.Vortex.coeFn_inclusionLp_sobolevCoupledLinearizedEquation_ae_eq`,
  {forward}`TauCeti.Vortex.coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedOperator_ae_eq`).
* *Dilation.* For $`t > 0`, the dilation $`z \mapsto t \cdot z` of fields
  ({name}`TauCeti.Vortex.SobolevFieldSpace.dilate`) acts on the coordinates of a variation by
  $`h_j \mapsto c_j D_t h_j`, where $`D_t` is the dilation $`u \mapsto u (t \cdot \cdot)` of
  $`H^s(\mathbb{C})` ({name}`BesselPotentialSpace.dilate`) and $`c_j = (t, t, 1, 1)_j` is the weight
  of the connection components. Each derivative contributes a factor $`t`
  ({name}`BesselPotentialSpace.lineDerivCLM_dilate`) and multiplication by a coordinate of the
  dilated field the weight of that coordinate
  ({name}`TauCeti.Vortex.SobolevFieldSpace.fieldMulCLM_subRef_dilate`). Hence, changing the coupling
  from $`c` to $`t^2 c`, the curvature row of $`d_1` scales by $`t^2` and the two $`\bar\partial`
  rows by $`t`
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledLinearizedEquation_subRef_dilate`):

  $`d_1,(t^2 c)(x(t \cdot)) (c_j D_t h_j) = (t^2 D_t (d_1,c(x) h)_0, t D_t (d_1,c(x) h)_1, t D_t (d_1,c(x) h)_2)`,

  and the gauge-fixed operator has the row weights $`(t^2, t^2, t, t)`
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedOperator_subRef_dilate`).
  These are the Sobolev counterparts of the pointwise scaling
  {name}`TauCeti.Vortex.coupledGaugeFixedOperator_dilateField`. For a field at coupling one, such as
  a plane vortex in the coordinate $`w`, its dilate is a field at coupling $`t^2`, and its operator
  there is obtained from the normalized operators
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`sobolevLinearizedEquation` and
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`sobolevScaleGaugeFixedOperator` with these
  weights
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledLinearizedEquation_sq_subRef_dilate`,
  {forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedOperator_sq_subRef_dilate`).
  For $`t = \sqrt{2 r}` this compares the gauge-fixed operator of the coupled equation in the
  physical coordinate with that of the plane vortex.

## Main definitions

* {forward}`TauCeti.Vortex.sobolevCoupledLinearizedEquation`: the linearized coupled vortex equation
  $`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`.
* {forward}`TauCeti.Vortex.sobolevScaleCoupledGaugeFixedOperator`: the coupled gauge-fixed operator
  $`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^4`.

## Main results

* {forward}`TauCeti.Vortex.coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedOperator_ae_eq`: on real
  fields, the Sobolev operator computes
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`coupledGaugeFixedOperator c`.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedOperator_subRef_dilate`:
  the dilation law with row weights $`(t^2, t^2, t, t)`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334 (the rescaling to the vortex coordinate).
-/

public section

noncomputable section

open BesselPotentialSpace Complex ContinuousLinearMap MeasureTheory
open scoped BesselPotentialSpace

namespace TauCeti.Vortex

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ} {t : ℝ}

/-! ### The linearized coupled equation between Sobolev spaces -/

variable (f m) in
/-- *The linearized coupled vortex equation between Sobolev spaces.* For $`k \ge 1` and complexified
coordinates $`y \in H^{k+1}(\mathbb{C})^4`, the complexified first variation $`d_1,c` of the coupled
equation {lean}`TauCeti.Vortex.coupledEquation c` at $`x_m + y`, the last three rows of
{lean}`TauCeti.Vortex.coupledGaugeFixedOperator c`, as a bounded operator
$`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`. The curvature row sends $`h` to
$`\partial_2 h_0 - \partial_1 h_1 + c ((x_m + y)_2 h_2 + (x_m + y)_3 h_3)`; the two $`\bar\partial`
rows do not depend on {lean}`c` and are those of {name}`TauCeti.Vortex.sobolevLinearizedEquation`,
which is the case $`c = 1` ({forward}`sobolevCoupledLinearizedEquation_one`). -/
def sobolevCoupledLinearizedEquation (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] (Fin 3 → H^{(k : ℝ)}(ℂ)) :=
  pi ![(lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I).comp (proj 0) -
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1).comp (proj 1) +
      (c : ℂ) • ((fieldMulCLM f m hk y 2).comp (proj 2) + (fieldMulCLM f m hk y 3).comp (proj 3)),
    (proj 1).comp (sobolevLinearizedEquation f m hk y),
    (proj 2).comp (sobolevLinearizedEquation f m hk y)]

section apply

variable (c : ℝ) (hk : 1 ≤ k) (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ))

/-- The curvature row of {name}`sobolevCoupledLinearizedEquation`, the variation of
$`\ast i F_a - c (1 - |\alpha|^2) / 8`. -/
@[simp]
theorem sobolevCoupledLinearizedEquation_apply_zero :
    sobolevCoupledLinearizedEquation f m c hk y h 0 =
      lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (h 0) -
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (h 1) +
        (c : ℂ) • (fieldMulCLM f m hk y 2 (h 2) + fieldMulCLM f m hk y 3 (h 3)) :=
  (rfl)

/-- The real $`\bar\partial` row of {name}`sobolevCoupledLinearizedEquation` does not depend on the
coupling.
-/
@[simp]
theorem sobolevCoupledLinearizedEquation_apply_one :
    sobolevCoupledLinearizedEquation f m c hk y h 1 = sobolevLinearizedEquation f m hk y h 1 :=
  (rfl)

/-- The imaginary $`\bar\partial` row of {name}`sobolevCoupledLinearizedEquation` does not depend on
the coupling. -/
@[simp]
theorem sobolevCoupledLinearizedEquation_apply_two :
    sobolevCoupledLinearizedEquation f m c hk y h 2 = sobolevLinearizedEquation f m hk y h 2 :=
  (rfl)

end apply

/-- At coupling one, the linearized coupled equation is the linearized equation
{name}`sobolevLinearizedEquation` of the normalized vortex equation. -/
@[simp]
theorem sobolevCoupledLinearizedEquation_one (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledLinearizedEquation f m 1 hk y = sobolevLinearizedEquation f m hk y := by
  ext1 h
  funext i
  fin_cases i
  · simp [sobolevLinearizedEquation_apply_zero, add_assoc]
  · simp
  · simp

/-- *The Sobolev linearized coupled equation computes the pointwise one.* If the coordinates of
{lean}`u` and {lean}`w` are almost everywhere those of the real fields {lean}`y` and {lean}`h`, with
{lean}`h` of class $`C^1`, then row {lean}`i` of
{lean}`sobolevCoupledLinearizedEquation f m c hk u w` is almost everywhere row $`i + 1` of
$`\operatorname{coupledGaugeFixedOperator}(c, x_m + y, h)`, the first variation of
{lean}`coupledEquation c`. -/
theorem coeFn_inclusionLp_sobolevCoupledLinearizedEquation_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y h : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (h z a : ℂ))
    (hh : ContDiff ℝ 1 h) (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevCoupledLinearizedEquation f m c hk u w i))
      =ᵐ[volume] fun z ↦ (coupledGaugeFixedOperator c (referenceField f m + y) h z i.succ : ℂ) := by
  have hs : (0 : ℝ) ≤ k := k.cast_nonneg
  have hd := coeFn_inclusionLp_sobolevLinearizedEquation_ae_eq (f := f) (m := m) hk hu hw hh
  fin_cases i
  · have hd₀ (b : Fin 4) (v : ℂ) := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two
      ENNReal.ofNat_ne_top hs (contDiff_euclidean.1 hh b) (hw b) v
    have hX (a b : Fin 4) := coeFn_inclusionLp_fieldMulCLM_ae_eq (f := f) (m := m) hk hu a (hw b)
    rw [Fin.zero_eta, sobolevCoupledLinearizedEquation_apply_zero]
    refine (coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_sub_ae_eq hs (hd₀ 0 I) (hd₀ 1 1))
      (coeFn_inclusionLp_smul_ae_eq hs _ (coeFn_inclusionLp_add_ae_eq hs (hX 2 2) (hX 3 3)))).trans
      (.of_forall fun z ↦ ?_)
    simp [coupledGaugeFixedOperator_apply, linearizedEquation_apply_zero]
    ring
  · simpa [coupledGaugeFixedOperator_apply] using hd 1
  · simpa [coupledGaugeFixedOperator_apply] using hd 2

/-! ### The coupled gauge-fixed operator between Sobolev spaces -/

variable (f m) in
/-- *The coupled gauge-fixed vortex operator between Sobolev spaces.* For $`k \ge 1` and
complexified coordinates $`y \in H^{k+1}(\mathbb{C})^4`, the complexified gauge-fixed operator
$`{d_0^\ast}_c \oplus d_{1,c}` ({lean}`TauCeti.Vortex.coupledGaugeFixedOperator c`) at $`x_m + y`,
as a bounded operator $`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^4`: the gauge-fixing row
{name}`sobolevCoupledGaugeAdjoint` followed by the three rows of
{name}`sobolevCoupledLinearizedEquation`. At $`c = 1` it is {name}`sobolevScaleGaugeFixedOperator`
({forward}`sobolevScaleCoupledGaugeFixedOperator_one`). -/
def sobolevScaleCoupledGaugeFixedOperator (c : ℝ) (hk : 1 ≤ k)
    (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] (Fin 4 → H^{(k : ℝ)}(ℂ)) :=
  pi ![sobolevCoupledGaugeAdjoint f m c hk y,
    (proj 0).comp (sobolevCoupledLinearizedEquation f m c hk y),
    (proj 1).comp (sobolevCoupledLinearizedEquation f m c hk y),
    (proj 2).comp (sobolevCoupledLinearizedEquation f m c hk y)]

section apply

variable (c : ℝ) (hk : 1 ≤ k) (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ))

/-- The gauge-fixing row of {name}`sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_zero :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 0 =
      sobolevCoupledGaugeAdjoint f m c hk y h :=
  (rfl)

/-- The curvature row of {name}`sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_one :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 1 =
      sobolevCoupledLinearizedEquation f m c hk y h 0 :=
  (rfl)

/-- The real $`\bar\partial` row of {name}`sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_two :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 2 =
      sobolevCoupledLinearizedEquation f m c hk y h 1 :=
  (rfl)

/-- The imaginary $`\bar\partial` row of {name}`sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_three :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 3 =
      sobolevCoupledLinearizedEquation f m c hk y h 2 :=
  (rfl)

end apply

/-- At coupling one, the coupled gauge-fixed operator is the gauge-fixed operator
{name}`sobolevScaleGaugeFixedOperator` of the normalized vortex equation. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_one (hk : 1 ≤ k)
    (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedOperator f m 1 hk y = sobolevScaleGaugeFixedOperator f m hk y := by
  ext1 h
  funext a
  fin_cases a <;> simp

/-- *The Sobolev coupled gauge-fixed operator computes the pointwise one.* If the coordinates of
{lean}`u` and {lean}`w` are almost everywhere those of the real fields {lean}`y` and {lean}`h`, with
{lean}`h` of class $`C^1`, then {lean}`sobolevScaleCoupledGaugeFixedOperator f m c hk u w` is almost
everywhere the gauge-fixed operator $`\operatorname{coupledGaugeFixedOperator}(c, x_m + y, h)`. -/
theorem coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedOperator_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y h : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (h z a : ℂ))
    (hh : ContDiff ℝ 1 h) (a : Fin 4) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k)
        (sobolevScaleCoupledGaugeFixedOperator f m c hk u w a))
      =ᵐ[volume] fun z ↦ (coupledGaugeFixedOperator c (referenceField f m + y) h z a : ℂ) := by
  have hd := coeFn_inclusionLp_sobolevCoupledLinearizedEquation_ae_eq (f := f) (m := m) c hk hu
    hw hh
  fin_cases a
  · simpa using coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq (f := f) (m := m) c hk hu hw
      (contDiff_euclidean.1 hh 0) (contDiff_euclidean.1 hh 1)
  · simpa using hd 0
  · simpa using hd 1
  · simpa using hd 2

namespace SobolevFieldSpace

/-! ### Dilation of the coupled gauge-fixed operator -/

/-- *The dilation of the linearized coupled equation.* For $`t > 0`, the linearized coupled equation
at coupling $`t^2 c`, at the coordinates of the dilated field $`x(t \cdot)` and on the dilated
variation $`c_j D_t h_j` (with $`c_j = (t, t, 1, 1)_j`), is the dilate of the linearized equation at
coupling {lean}`c` at {lean}`x` on {lean}`h`, with its curvature row multiplied by $`t^2` and its
two $`\bar\partial` rows by {lean}`t`. -/
theorem sobolevCoupledLinearizedEquation_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledLinearizedEquation f m (t ^ 2 * c) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun i ↦ (![t ^ 2, t, t] i : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne'
          (sobolevCoupledLinearizedEquation f m c hk (subRef x) h i) := by
  funext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      sobolevCoupledLinearizedEquation_apply_zero, sobolevCoupledLinearizedEquation_apply_one,
      sobolevCoupledLinearizedEquation_apply_two, sobolevLinearizedEquation_apply_one,
      sobolevLinearizedEquation_apply_two, map_smul, map_add, map_sub, fieldMulCLM_subRef_dilate,
      lineDerivCLM_dilate] <;>
    simp only [Matrix.cons_val] <;>
    push_cast <;>
    module

/-- *The dilation of the coupled gauge-fixed operator.* For $`t > 0`, the coupled gauge-fixed
operator at coupling $`t^2 c`, at the coordinates of the dilated field $`x(t \cdot)` and on the
dilated variation $`c_j D_t h_j` (with $`c_j = (t, t, 1, 1)_j`), is the dilate of the operator at
coupling {lean}`c` at {lean}`x` on {lean}`h`, with its gauge-fixing and curvature rows multiplied by
$`t^2` and its two $`\bar\partial` rows by {lean}`t`. This is the Sobolev counterpart of
{name}`coupledGaugeFixedOperator_dilateField`. -/
theorem sobolevScaleCoupledGaugeFixedOperator_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedOperator f m (t ^ 2 * c) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun a ↦ (![t ^ 2, t ^ 2, t, t] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne'
          (sobolevScaleCoupledGaugeFixedOperator f m c hk (subRef x) h a) := by
  have hd := sobolevCoupledLinearizedEquation_subRef_dilate c hk ht x h
  funext a
  fin_cases a
  · simpa using sobolevCoupledGaugeAdjoint_subRef_dilate c hk ht x h
  · simpa using congrFun hd 0
  · simpa using congrFun hd 1
  · simpa using congrFun hd 2

/-- *The linearized coupled equation of a dilated field at coupling one.* For $`t > 0`, the
linearized coupled equation at coupling $`t^2`, at the coordinates of the dilated field
$`x(t \cdot)` and on the dilated variation $`c_j D_t h_j`, is the dilate of the normalized
linearized equation {name}`sobolevLinearizedEquation` at {lean}`x` on {lean}`h`, with row weights
$`(t^2, t, t)`. -/
theorem sobolevCoupledLinearizedEquation_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledLinearizedEquation f m (t ^ 2) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun i ↦ (![t ^ 2, t, t] i : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (sobolevLinearizedEquation f m hk (subRef x) h i) := by
  simpa using sobolevCoupledLinearizedEquation_subRef_dilate 1 hk ht x h

/-- *The coupled gauge-fixed operator of a dilated field at coupling one.* For $`t > 0`, the coupled
gauge-fixed operator at coupling $`t^2`, at the coordinates of the dilated field $`x(t \cdot)` and
on the dilated variation $`c_j D_t h_j`, is the dilate of the normalized gauge-fixed operator
{name}`sobolevScaleGaugeFixedOperator` at {lean}`x` on {lean}`h`, with row weights
$`(t^2, t^2, t, t)`. For $`t = \sqrt{2 r}` this compares the gauge-fixed operator at coupling $`2 r`
in the physical coordinate with that of the plane vortex equation. -/
theorem sobolevScaleCoupledGaugeFixedOperator_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedOperator f m (t ^ 2) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun a ↦ (![t ^ 2, t ^ 2, t, t] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (sobolevScaleGaugeFixedOperator f m hk (subRef x) h a) := by
  simpa using sobolevScaleCoupledGaugeFixedOperator_subRef_dilate 1 hk ht x h

end SobolevFieldSpace

end TauCeti.Vortex
