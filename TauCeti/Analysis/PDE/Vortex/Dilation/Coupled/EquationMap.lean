/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Coupled.GaugeFixedOperator
import scripts.DocRoles

set_option doc.verso true

/-!
# The coupled vortex equation on the Sobolev scale and its dilation

A field $`x = (b_1, b_2, p, q)` represents the connection $`a = i (b_1 \, ds + b_2 \, dt)` and the
section $`\alpha = 2 (p + i q)`. At coupling $`c`, the plane vortex equation is
$`\bar\partial_a \alpha = 0`, $`{*}iF_a = c (1 - |\alpha|^2) / 8`
({forward_lean}`TauCeti.Vortex.coupledEquation c`). On the normal plane of a pseudoholomorphic curve
the equation arises at coupling $`c = 2 r`, and the dilation $`w = \sqrt{2 r} z` normalizes it to
coupling one ({name}`TauCeti.Vortex.equation_dilateField_inv_sqrt`). The normalized equation is
realized on the affine Sobolev field spaces $`A_m^{k+1} = x_m + H^{k+1}(\mathbb{C})^4` by the smooth
map {name}`TauCeti.Vortex.sobolevEquation`, and the linearization and the gauge-fixing row of the
coupled equation by {name}`TauCeti.Vortex.sobolevCoupledLinearizedEquation` and
{name}`TauCeti.Vortex.sobolevCoupledGaugeAdjoint`, with their dilation laws. This file does the same
for the coupled equation itself.

* *The reference field.* Off the cutoff disc the reference field $`x_m` is the exact vortex
  $`(-i m \, d\theta, (z / |z|)^m)`, whose section has unit modulus, so it solves the equation at
  every coupling there ({forward}`TauCeti.Vortex.coupledEquation_referenceField_eq_zero`). Its
  coupled defect is smooth with compact support, an element
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`sobolevCoupledReferenceDefect f m k c` of
  $`H^k(\mathbb{C})^3`.
* *The equation map.* For $`k \ge 1`,
  $`\operatorname{sobolevCoupledEquation}(f, m, c, hk) : H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`
  is the coupled equation in the chart $`y \mapsto x_m + y`: the reference defect, plus the
  linearization {name}`TauCeti.Vortex.sobolevCoupledLinearizedEquation` applied to $`f`, $`m`, $`c`,
  hk and $`0` at $`x_m`, plus the quadratic term {name}`TauCeti.Vortex.sobolevQuadraticTerm` with
  its curvature row multiplied by $`c`. At $`c = 1` it is
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`sobolevEquation`
  ({forward (full := TauCeti.Vortex.sobolevCoupledEquation_one)}`sobolevCoupledEquation_one`). It is
  a polynomial of degree two with the exact expansion $`E_c(y + v) = E_c(y) + d_1,c(y) v + Q_c(v)`
  about every point
  ({forward (full := TauCeti.Vortex.sobolevCoupledEquation_add)}`sobolevCoupledEquation_add`), so it
  is analytic
  ({forward (full := TauCeti.Vortex.contDiff_sobolevCoupledEquation)}`contDiff_sobolevCoupledEquation`)
  with derivative the linearized coupled equation $`d_1,c(y)` at $`x_m + y`
  ({forward (full := TauCeti.Vortex.hasFDerivAt_sobolevCoupledEquation)}`hasFDerivAt_sobolevCoupledEquation`).
  On coordinates of real $`C^1` fields it computes the pointwise coupled defect almost everywhere
  ({forward (full := TauCeti.Vortex.coeFn_inclusionLp_sobolevCoupledEquation_ae_eq)}`coeFn_inclusionLp_sobolevCoupledEquation_ae_eq`),
  and its zeros there are the solutions of the coupled equation
  ({forward (full := TauCeti.Vortex.sobolevCoupledEquation_eq_zero_iff)}`sobolevCoupledEquation_eq_zero_iff`).
* *Dilation.* For $`t > 0`, the dilation $`z \mapsto t \cdot z` of fields
  ({name}`TauCeti.Vortex.SobolevFieldSpace.dilate`) acts on the coordinates of $`A_m^{k+1}` by an
  affine map whose linear part is $`u_j \mapsto c_j D_t u_j`, where $`D_t` is the dilation
  $`u \mapsto u (t \cdot \cdot)` of $`H^s(\mathbb{C})` and $`c_j = (t, t, 1, 1)_j`
  ({name}`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate`). Expanding the coupled equation at the
  coordinates of the dilated reference field, the three terms scale with the row weights
  $`(t^2, t, t)` while the coupling changes from $`c` to $`t^2 c`: the defect of the dilated
  reference field by the pointwise law {name}`TauCeti.Vortex.coupledEquation_dilateField`, the
  linearization by
  {name}`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledLinearizedEquation_subRef_dilate`, and the
  quadratic term because $`D_t` is multiplicative ({name}`BesselPotentialSpace.mulCLM_dilate`).
  Hence ({forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledEquation_subRef_dilate`)

  $`E_{t^2 c}(x(t \cdot)) = (t^2 D_t E_c(x)_0, t D_t E_c(x)_1, t D_t E_c(x)_2)`

  for every continuous field $`x` of $`A_m^{k+1}`, with no differentiability beyond $`H^{k+1}`. In
  particular the dilation carries the zeros of $`E_c` exactly onto those of $`E_{t^2 c}`
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledEquation_subRef_dilate_eq_zero_iff`),
  and a field at coupling one, such as a plane vortex in the coordinate $`w`, dilates to a field
  whose equation at coupling $`t^2` is the weighted dilate of
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`sobolevEquation`
  ({forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledEquation_sq_subRef_dilate`); for
  $`t = \sqrt{2 r}` this compares the equation $`{*}iF_a = (r / 4) (1 - |\alpha|^2)` in the physical
  coordinate with the plane vortex equation on the Sobolev scale.

## Main definitions

* {forward}`TauCeti.Vortex.sobolevCoupledReferenceDefect`: the coupled defect of the reference field
  in $`H^k(\mathbb{C})^3`.
* {forward}`TauCeti.Vortex.sobolevCoupledEquation`: the coupled vortex equation
  $`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`.

## Main results

* {forward}`TauCeti.Vortex.sobolevCoupledEquation_add`: its exact second-order expansion.
* {forward}`TauCeti.Vortex.hasFDerivAt_sobolevCoupledEquation`: its derivative is
  {forward_lean (ns := TauCeti.Vortex.SobolevFieldSpace)}`sobolevCoupledLinearizedEquation`.
* {forward}`TauCeti.Vortex.sobolevCoupledEquation_eq_zero_iff`: its zeros at real $`C^1` fields are
  the solutions of the coupled equation.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledEquation_subRef_dilate`: the dilation law
  with row weights $`(t^2, t, t)`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334 (the rescaling to the vortex coordinate).
-/

public section

noncomputable section

open BesselPotentialSpace Complex ContinuousLinearMap MeasureTheory
open scoped BesselPotentialSpace ContDiff

namespace TauCeti.Vortex

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ} {t : ℝ}

/-! ### The coupled defect of the reference field -/

/-- *The reference field solves the coupled equation off a disc.* Off the disc of squared radius
{lean}`f.rOut`, where the reference field is the vortex $`(-i m \, d\theta, (z / |z|)^m)` with
section of unit modulus, it solves the plane vortex equation at every coupling {lean}`c`. -/
theorem coupledEquation_referenceField_eq_zero (f : ContDiffBump (0 : ℝ)) (m : ℕ) (c : ℝ)
    {z : ℂ} (hz : f.rOut < ‖z‖ ^ 2) : coupledEquation c (referenceField f m) z = 0 := by
  have he := equation_referenceField_eq_zero f m hz
  -- The section `(z / |z|) ^ m` has unit modulus.
  have hmod : 4 * (referenceField f m z 2 ^ 2 + referenceField f m z 3 ^ 2) = 1 := by
    rw [← sq_norm_sectionValue, sectionValue_referenceField, norm_referenceSection f m hz.le,
      one_pow]
  have he' (j : Fin 3) : equation (referenceField f m) z j = 0 := by simp [he]
  ext i
  fin_cases i
  · rw [Fin.zero_eta, coupledEquation_apply_zero_eq_equation, he' 0, hmod]
    simp
  · simpa using he' 1
  · simpa using he' 2

/-- *The coupled defect of the reference field is compactly supported.* It vanishes off the disc
of squared radius {name}`ContDiffBump.rOut` of $`f`. -/
theorem hasCompactSupport_coupledEquation_referenceField (f : ContDiffBump (0 : ℝ)) (m : ℕ)
    (c : ℝ) : HasCompactSupport (coupledEquation c (referenceField f m)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (√f.rOut)) fun _ hz ↦
    coupledEquation_referenceField_eq_zero f m c (Real.lt_sq_of_sqrt_lt (by simpa using hz))

variable (f m k) in
/-- The coupled defect $`\operatorname{coupledEquation}(c, x_m)` of the reference field, as an
element of $`H^k(\mathbb{C})^3`. The reference field solves the coupled equation off a disc, so its
defect is smooth with compact support. -/
def sobolevCoupledReferenceDefect (c : ℝ) (i : Fin 3) : H^{(k : ℝ)}(ℂ) :=
  SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
    (((hasCompactSupport_coupledEquation_referenceField f m c).comp_left
      (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ (v i : ℂ)) (by simp)).toSchwartzMap
      (ofRealCLM.contDiff.comp (contDiff_euclidean.1
        (contDiff_coupledEquation c (contDiff_referenceField f m) ENat.coe_top_add_one.le) i)))

/-- The coupled defect of the reference field is, as an $`L^2` function, the pointwise defect
$`\operatorname{coupledEquation}(c, x_m)`. -/
theorem coeFn_inclusionLp_sobolevCoupledReferenceDefect_ae_eq (c : ℝ) (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevCoupledReferenceDefect f m k c i))
      =ᵐ[volume] fun z ↦ (coupledEquation c (referenceField f m) z i : ℂ) := by
  rw [sobolevCoupledReferenceDefect, inclusionLp_toBesselPotentialSpaceCLM]
  exact SchwartzMap.coeFn_toLp _ two_ne_zero volume

/-- At coupling one, the coupled defect of the reference field is {name}`sobolevReferenceDefect`. -/
@[simp]
theorem sobolevCoupledReferenceDefect_one :
    sobolevCoupledReferenceDefect f m k 1 = sobolevReferenceDefect f m k := by
  funext i
  refine ext_of_ae_eq_inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) ?_
  filter_upwards [coeFn_inclusionLp_sobolevCoupledReferenceDefect_ae_eq (f := f) (m := m) 1 i,
    coeFn_inclusionLp_sobolevReferenceDefect_ae_eq (f := f) (m := m) (k := k) i] with z h₁ h₂
  rw [h₁, h₂, coupledEquation_one]

/-! ### The coupled equation between Sobolev spaces -/

variable (f m) in
/-- *The coupled vortex equation between Sobolev spaces.* For $`k \ge 1`, the coupled vortex
equation {lean}`TauCeti.Vortex.coupledEquation c` in the affine chart $`y \mapsto x_m + y` of
$`A_m^{k+1}` centred at the reference field, on complexified coordinates: a map
$`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`. It is the exact expansion about the reference field:
its defect, plus the linearized coupled equation at $`x_m`, plus the quadratic term
{name}`sobolevQuadraticTerm` with its curvature row, which carries the coupling, multiplied by
{lean}`c`. At $`c = 1` it is {name}`sobolevEquation` ({forward}`sobolevCoupledEquation_one`). -/
def sobolevCoupledEquation (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    Fin 3 → H^{(k : ℝ)}(ℂ) :=
  sobolevCoupledReferenceDefect f m k c + sobolevCoupledLinearizedEquation f m c hk 0 y +
    fun i ↦ (![(c : ℂ), 1, 1] i) • sobolevQuadraticTerm hk y i

/-- {name}`sobolevCoupledEquation` is the exact expansion about the reference field. -/
theorem sobolevCoupledEquation_def (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledEquation f m c hk y =
      sobolevCoupledReferenceDefect f m k c + sobolevCoupledLinearizedEquation f m c hk 0 y +
        fun i ↦ (![(c : ℂ), 1, 1] i) • sobolevQuadraticTerm hk y i :=
  (rfl)

/-- At coupling one, the coupled equation map is the equation map {name}`sobolevEquation` of the
normalized vortex equation. -/
@[simp]
theorem sobolevCoupledEquation_one (hk : 1 ≤ k) :
    sobolevCoupledEquation f m 1 hk = sobolevEquation f m hk := by
  funext y i
  rw [sobolevCoupledEquation_def, sobolevEquation_def, sobolevCoupledReferenceDefect_one,
    sobolevCoupledLinearizedEquation_one]
  fin_cases i <;> simp

/-- The linearized coupled equation at $`x_m + y` differs from that at $`x_m` by the variation of
the multiplications by the coordinates of the field, which enter its curvature row with the
coupling {lean}`c`. -/
private theorem sobolevCoupledLinearizedEquation_sub (c : ℝ) (hk : 1 ≤ k)
    (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) (i : Fin 3) :
    sobolevCoupledLinearizedEquation f m c hk y h i -
        sobolevCoupledLinearizedEquation f m c hk 0 h i =
      (![(c : ℂ), 1, 1] i) • (sobolevLinearizedEquation f m hk y h i -
        sobolevLinearizedEquation f m hk 0 h i) := by
  fin_cases i
  · simp only [Fin.zero_eta, sobolevCoupledLinearizedEquation_apply_zero,
      sobolevLinearizedEquation_apply_zero, Matrix.cons_val_zero]
    module
  · simp
  · simp

/-- *The exact expansion of the coupled equation map.* As a polynomial of degree two,
{name}`sobolevCoupledEquation` expands exactly about every point {lean}`y`:
$`E_c(y + v) = E_c(y) + d_1,c(y) v + Q_c(v)`, where $`d_1,c(y)` is the linearized coupled equation
at $`x_m + y` and $`Q_c` the quadratic term with its curvature row multiplied by {lean}`c`. -/
theorem sobolevCoupledEquation_add (c : ℝ) (hk : 1 ≤ k) (y v : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledEquation f m c hk (y + v) =
      sobolevCoupledEquation f m c hk y + sobolevCoupledLinearizedEquation f m c hk y v +
        fun i ↦ (![(c : ℂ), 1, 1] i) • sobolevQuadraticTerm hk v i := by
  funext i
  have hL := sobolevCoupledLinearizedEquation_sub (f := f) (m := m) c hk y v i
  simp only [sobolevCoupledEquation_def, Pi.add_apply, map_add,
    sobolevQuadraticTerm_add (f := f) (m := m) hk y v, Pi.sub_apply, smul_add] at hL ⊢
  rw [sub_eq_iff_eq_add.1 hL]
  abel

/-! #### Smoothness and the derivative -/

/-- *The derivative of the coupled equation map.* The derivative of {name}`sobolevCoupledEquation`
at {lean}`y` is the linearized coupled equation at $`x_m + y`. -/
theorem hasFDerivAt_sobolevCoupledEquation (c : ℝ) (hk : 1 ≤ k)
    (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    HasFDerivAt (sobolevCoupledEquation f m c hk)
      (sobolevCoupledLinearizedEquation f m c hk y) y := by
  -- The coupling enters the quadratic part through the diagonal weights `(c, 1, 1)`.
  let W : (Fin 3 → H^{(k : ℝ)}(ℂ)) →L[ℂ] (Fin 3 → H^{(k : ℝ)}(ℂ)) :=
    pi fun i ↦ (![(c : ℂ), 1, 1] i) • proj i
  have hQ := W.hasFDerivAt.comp y (hasFDerivAt_sobolevQuadraticTerm (f := f) (m := m) hk y)
  have h := ((hasFDerivAt_const (sobolevCoupledReferenceDefect f m k c) y).add
    (sobolevCoupledLinearizedEquation f m c hk 0).hasFDerivAt).add hQ
  refine (h.congr_of_eventuallyEq (.of_forall fun v ↦ ?_)).congr_fderiv ?_
  · funext i
    simp [sobolevCoupledEquation_def, W]
  ext1 v
  funext i
  have hL := sobolevCoupledLinearizedEquation_sub (f := f) (m := m) c hk y v i
  simp only [add_apply, zero_add, comp_apply, Pi.add_apply, W, pi_apply, smul_apply, proj_apply,
    sub_apply] at hL ⊢
  rw [sub_eq_iff_eq_add.1 hL]
  abel

/-- The derivative of {name}`sobolevCoupledEquation` at {lean}`y` is the linearized coupled equation
at $`x_m + y`. -/
theorem fderiv_sobolevCoupledEquation (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    fderiv ℂ (sobolevCoupledEquation f m c hk) y = sobolevCoupledLinearizedEquation f m c hk y :=
  (hasFDerivAt_sobolevCoupledEquation c hk y).fderiv

/-- *The coupled equation map is smooth.* As a polynomial map of degree two between the Hilbert
spaces $`H^{k+1}(\mathbb{C})^4` and $`H^k(\mathbb{C})^3`, {name}`sobolevCoupledEquation` is
analytic. -/
theorem contDiff_sobolevCoupledEquation (c : ℝ) (hk : 1 ≤ k) :
    ContDiff ℂ ω (sobolevCoupledEquation f m c hk) := by
  exact (contDiff_const.add (sobolevCoupledLinearizedEquation f m c hk 0).contDiff).add
    (contDiff_pi.2 fun i ↦
      ((contDiff_apply ℂ _ i).comp (contDiff_sobolevQuadraticTerm hk)).const_smul _)

/-! #### Comparison with the pointwise equation -/

/-- *The Sobolev coupled equation map computes the coupled equation.* For $`k \ge 1`, if the
coordinates of {lean}`(u : Fin 4 → H^{(k : ℝ) + 1}(ℂ))` are almost everywhere those of a real $`C^1`
field {lean}`y`, then {lean}`sobolevCoupledEquation f m c hk u` is almost everywhere the coupled
defect $`\operatorname{coupledEquation}(c, x_m + y)` of the field $`x_m + y \in A_m^{k+1}`. -/
theorem coeFn_inclusionLp_sobolevCoupledEquation_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hy : ContDiff ℝ 1 y) (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevCoupledEquation f m c hk u i)) =ᵐ[volume]
      fun z ↦ (coupledEquation c (referenceField f m + y) z i : ℂ) := by
  have hs : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [sobolevCoupledEquation_def, Pi.add_apply, Pi.add_apply]
  filter_upwards [coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_add_ae_eq hs
    (coeFn_inclusionLp_sobolevCoupledReferenceDefect_ae_eq c i)
    (coeFn_inclusionLp_sobolevCoupledLinearizedEquation_ae_eq c hk
      (coeFn_inclusionLp_zero_field_ae_eq (by positivity)) hu hy i))
    (coeFn_inclusionLp_smul_ae_eq hs _ (coeFn_inclusionLp_sobolevQuadraticTerm_ae_eq hk hu i))]
    with z hz
  rw [hz, coupledEquation_add c
    (fun j ↦ (contDiff_euclidean.1 (contDiff_referenceField f m) j).differentiable (by simp) z)
    (fun j ↦ (contDiff_euclidean.1 hy j).differentiable one_ne_zero z) i]
  fin_cases i <;> simp

/-- *Solutions of the coupled equation are the zeros of the Sobolev map.* Let $`k \ge 1` and let
{lean}`x` be a $`C^1` field whose difference with the reference field has coordinates almost
everywhere those of {lean}`(u : Fin 4 → H^{(k : ℝ) + 1}(ℂ))`, so that $`x \in A_m^{k+1}`. Then
{lean}`x` solves the coupled vortex equation exactly when
{lean}`sobolevCoupledEquation f m c hk u = 0`. -/
theorem sobolevCoupledEquation_eq_zero_iff (c : ℝ) (hk : 1 ≤ k) {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
      fun z ↦ ((x - referenceField f m) z a : ℂ))
    (hx : ContDiff ℝ 1 x) : sobolevCoupledEquation f m c hk u = 0 ↔ coupledEquation c x = 0 := by
  have hy : ContDiff ℝ 1 (x - referenceField f m) :=
    hx.sub ((contDiff_referenceField f m).of_le (by simp))
  have he (i : Fin 3) := coeFn_inclusionLp_sobolevCoupledEquation_ae_eq (f := f) (m := m) c hk hu
    hy i
  simp only [add_sub_cancel] at he
  exact eq_zero_iff_of_coeFn_inclusionLp_ae_eq
    (contDiff_coupledEquation (l := 0) c hx (by simp)).continuous he

namespace SobolevFieldSpace

/-! ### Dilation of the coupled equation -/

/-- *The coupled defect of the dilated reference field.* For $`t > 0`, the coupled equation at
coupling $`t^2 c`, at the coordinates of the dilated reference field $`x_m(t \cdot)`, is the dilate
of the coupled defect of the reference field at coupling {lean}`c`, with its curvature row
multiplied by $`t^2` and its two $`\bar\partial` rows by {lean}`t`. -/
private theorem sobolevCoupledEquation_subRef_dilate_reference (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t) :
    sobolevCoupledEquation f m (t ^ 2 * c) hk (subRef (dilate ht (reference f m ((k : ℝ) + 1)))) =
      fun i ↦ (![t ^ 2, t, t] i : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (sobolevCoupledReferenceDefect f m k c i) := by
  have hs : (0 : ℝ) ≤ k := k.cast_nonneg
  have h₀ : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  set X := dilate ht (reference f m ((k : ℝ) + 1))
  -- The dilated reference field is smooth, and its coordinates are those of `x_m(t •) - x_m`.
  have hX : ContDiff ℝ 1 (⇑X - referenceField f m) := by
    have hr := contDiff_referenceField f m
    simp only [X, coe_dilate, coe_reference]
    exact ((contDiff_dilateField hr t).sub hr).of_le (by simp)
  have hu (j : Fin 4) : ⇑(inclusionLp h₀ (subRef X j)) =ᵐ[volume]
      fun z ↦ (((⇑X - referenceField f m) z j : ℝ) : ℂ) :=
    (coeFn_inclusionLp_subRef h₀ X j).trans (.of_forall fun z ↦ by simp)
  funext i
  refine ext_of_ae_eq_inclusionLp hs ?_
  filter_upwards [coeFn_inclusionLp_sobolevCoupledEquation_ae_eq (f := f) (m := m) (t ^ 2 * c) hk
      hu hX i,
    coeFn_inclusionLp_smul_ae_eq hs (![t ^ 2, t, t] i : ℂ)
      ((coeFn_inclusionLp_dilate (hp := ENNReal.one_lt_two) (hp_top := ENNReal.ofNat_ne_top)
        (hc := ht.ne') hs (sobolevCoupledReferenceDefect f m k c i)).trans
        ((Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) ht.ne').ae_eq_comp
          (coeFn_inclusionLp_sobolevCoupledReferenceDefect_ae_eq (f := f) (m := m) c i)))]
    with z h₁ h₂
  rw [h₁, h₂, add_sub_cancel, coe_dilate, coe_reference, coupledEquation_dilateField]
  fin_cases i <;> simp

/-- *The dilation of the coupled equation.* For $`t > 0`, the coupled equation map at coupling
$`t^2 c`, at the coordinates of the dilated field $`x(t \cdot)`, is the dilate of the map at
coupling {lean}`c` at the coordinates of {lean}`x`, with its curvature row multiplied by $`t^2` and
its two $`\bar\partial` rows by {lean}`t`. This is the Sobolev counterpart of
{name}`TauCeti.Vortex.coupledEquation_dilateField`, for every continuous field of $`A_m^{k+1}`. -/
theorem sobolevCoupledEquation_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) :
    sobolevCoupledEquation f m (t ^ 2 * c) hk (subRef (dilate ht x)) =
      fun i ↦ (![t ^ 2, t, t] i : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (sobolevCoupledEquation f m c hk (subRef x) i) := by
  have h₀ : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hs : (Module.finrank ℝ ℂ : ℝ) < 2 * ((k : ℝ) + 1) :=
    finrank_real_complex_lt_two_mul (by linarith [show (1 : ℝ) ≤ k from mod_cast hk])
  set D := BesselPotentialSpace.dilate (E := ℂ) ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top
    ((k : ℝ) + 1) ht.ne'
  set R := reference f m ((k : ℝ) + 1)
  -- In coordinates the dilation is affine, centred at the coordinates of the dilated reference.
  have hx : subRef (dilate ht x) =
      subRef (dilate ht R) + fun j ↦ (![t, t, 1, 1] j : ℂ) • D (subRef x j) := by
    funext j
    rw [subRef_dilate h₀ ht x j, Pi.add_apply]
    exact add_comm _ _
  -- The linearization at the dilated reference scales by the weights `(t², t, t)`.
  have hL := sobolevCoupledLinearizedEquation_subRef_dilate c hk ht R (subRef x)
  rw [show subRef R = 0 from funext (subRef_reference h₀)] at hL
  rw [hx, sobolevCoupledEquation_add, sobolevCoupledEquation_subRef_dilate_reference c hk ht, hL]
  funext i
  simp only [Pi.add_apply, sobolevCoupledEquation_def, map_add, smul_add]
  congr 1
  -- The quadratic term scales by the same weights, since the dilation is multiplicative.
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sobolevQuadraticTerm_apply_zero hk hs,
      sobolevQuadraticTerm_apply_one hk hs, sobolevQuadraticTerm_apply_two hk hs, D,
      Matrix.cons_val, ofReal_one, one_smul, map_smul, smul_apply, mulCLM_dilate, map_add,
      map_sub, map_neg, inclusion_dilate] <;>
    push_cast <;>
    module

/-- *The dilation carries solutions to solutions.* For $`t > 0`, the coordinates of the dilated
field $`x(t \cdot)` are a zero of the coupled equation map at coupling $`t^2 c` exactly when those
of {lean}`x` are a zero of the map at coupling {lean}`c`. -/
theorem sobolevCoupledEquation_subRef_dilate_eq_zero_iff (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) :
    sobolevCoupledEquation f m (t ^ 2 * c) hk (subRef (dilate ht x)) = 0 ↔
      sobolevCoupledEquation f m c hk (subRef x) = 0 := by
  rw [sobolevCoupledEquation_subRef_dilate c hk ht x]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ by simp [h]⟩
  have hw : ![t ^ 2, t, t] i ≠ 0 := by
    fin_cases i <;> simp [ht.ne']
  simpa [hw] using congrFun h i

/-- *The coupled equation of a dilated field at coupling one.* For $`t > 0`, the coupled equation
map at coupling $`t^2`, at the coordinates of the dilated field $`x(t \cdot)`, is the dilate of the
normalized equation map {name}`sobolevEquation` at {lean}`x`, with row weights $`(t^2, t, t)`. For
$`t = \sqrt{2 r}` this compares the equation $`{*}iF_a = (r / 4) (1 - |\alpha|^2)` in the physical
coordinate with the plane vortex equation. -/
theorem sobolevCoupledEquation_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) :
    sobolevCoupledEquation f m (t ^ 2) hk (subRef (dilate ht x)) =
      fun i ↦ (![t ^ 2, t, t] i : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (sobolevEquation f m hk (subRef x) i) := by
  simpa using sobolevCoupledEquation_subRef_dilate 1 hk ht x

end SobolevFieldSpace

end TauCeti.Vortex
