/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.InnerProductSpace.TwoDim
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Surface
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fubini–Study form of the Riemann sphere

The Riemann sphere {lean}`OnePoint ℂ`, regarded as a real surface through its holomorphic charts,
carries the *Fubini–Study form*
$`\omega_{FS} = \frac{i}{2\pi} \partial \bar\partial \log(1 + |z|^2)`. In the affine coordinate
$`z = x + iy` it reads

$`\omega_{FS} = \rho(z) \, dx \land dy`, with density $`\rho(z) = 1 / (\pi (1 + |z|^2)^2)`
({forward}`OnePoint.fubiniStudyDensity`).

For $`z \ne 0` the density satisfies $`\rho(z^{-1}) = |z|^4 \rho(z)`, which is exactly the
transformation law of a two-form under the chart transition $`z \mapsto z^{-1}`, whose derivative is
multiplication by $`-z^{-2}`. So in the inverted coordinate $`w = 1 / z` the form reads
$`\rho(w) du \land dv` again, and the two coordinate expressions glue to a smooth two-form
{forward}`OnePoint.fubiniStudyForm` on the whole sphere, including the point $`\infty`. On a tangent
space, identified with $`\mathbb{C}` through the preferred chart, it is

$`\omega_{FS}(v, w) = \rho(c) \operatorname{Im}(\overline{v} w)`,

where $`c` is the coordinate of the base point ({forward}`OnePoint.eval₂_fubiniStudyForm`); in an
arbitrary chart of the atlas it has the same expression in that chart's coordinate
({forward}`OnePoint.eval₂_fubiniStudyForm_tangentCoordChange`).

Since $`\rho > 0` the form vanishes nowhere, so it is a symplectic form on the sphere
({forward}`OnePoint.isSymplectic_fubiniStudyForm`). It is compatible with the complex structure of
the sphere, multiplication by $`i` on each tangent space
({forward}`OnePoint.compatible_fubiniStudyForm`); the associated Riemannian metric
$`g_{FS}(v, w) = \omega_{FS}(v, i w)` is $`\rho(c) \operatorname{Re}(\overline{v} w)`
({forward}`OnePoint.eval₂_fubiniStudyForm_I_mul`). The form is normalized to total area one: the
density integrates to $`1` over the affine chart ({forward}`OnePoint.integral_fubiniStudyDensity`),
which is the whole sphere except the point $`\infty`. The area $`\pi` of the unit disc and the polar
integral $`\int_0^\infty 2r / (1 + r^2)^2 \, dr = 1` give this value. The integral of the form
itself over the sphere with its complex orientation is then $`1`
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere")}`OnePoint.integralTopForm_fubiniStudyForm`),
and its measure $`|\omega_{FS}|` gives the sphere total mass one
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere")}`OnePoint.measure_fubiniStudyForm_univ`),
both in {module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere`.

The plane $`w(s, t) = s + it` in the Riemann sphere, the inclusion of the affine chart read on
$`\mathbb{R} \times \mathbb{R}`, has derivative the identification
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, so its area density
$`\omega_{FS}(\partial_s w, \partial_t w)` is the Fubini–Study density and its area is $`1`
({forward}`OnePoint.integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`).

This is the area form with which symplectic and holomorphic-curve arguments on the sphere are
normalized; other areas are obtained by scaling it.

## Main declarations

* {forward}`OnePoint.fubiniStudyDensity`: the density $`1 / (\pi (1 + |z|^2)^2)` in the affine
  coordinate.
* {forward}`OnePoint.fubiniStudyDensity_inv`: its transformation law under $`z \mapsto z^{-1}`.
* {forward}`OnePoint.integrable_fubiniStudyDensity`,
  {forward}`OnePoint.integral_fubiniStudyDensity`: it is integrable over $`\mathbb{C}`, with
  integral $`1`.
* {forward}`OnePoint.integral_fubiniStudyDensity_equivRealProdCLM_symm`: read on
  $`\mathbb{R} \times \mathbb{R}`, it integrates to $`1` over the plane.
* {forward}`OnePoint.fubiniStudyForm`: the Fubini–Study form, a smooth real two-form on
  {lean}`OnePoint ℂ`.
* {forward}`OnePoint.eval₂_fubiniStudyForm` and
  {forward}`OnePoint.eval₂_fubiniStudyForm_tangentCoordChange`: its values in the preferred chart
  and in every chart of the atlas.
* {forward}`OnePoint.isSymplectic_fubiniStudyForm`: it is symplectic.
* {forward}`OnePoint.compatible_fubiniStudyForm`: it is compatible with the complex structure.
* {forward}`OnePoint.integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`: the plane
  $`w(s, t) = s + it` in the Riemann sphere has area density
  $`\omega_{FS}(\partial_s w, \partial_t w)` equal to the Fubini–Study density
  ({forward}`OnePoint.eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`), so it has Fubini–Study
  area $`1`.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0, Section 2
  (the Fubini–Study metric $`\frac{i}{2\pi} \partial \bar\partial \log \|Z\|^2` on projective
  space).
* D. Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005, Section 3.1
  (the Fubini–Study form).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 2.2 (compatible pairs).
-/

public section

open Set Filter Function MeasureTheory ComplexConjugate TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace OnePoint

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### The density -/

/-- The density $`\rho(z) = 1 / (\pi (1 + |z|^2)^2)` of the Fubini–Study form in the affine
coordinate of the Riemann sphere. -/
def fubiniStudyDensity (z : ℂ) : ℝ :=
  (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹

theorem fubiniStudyDensity_def (z : ℂ) :
    fubiniStudyDensity z = (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ :=
  (rfl)

/-- The density at the origin is $`1 / \pi`. -/
@[simp]
theorem fubiniStudyDensity_zero : fubiniStudyDensity 0 = Real.pi⁻¹ := by
  simp [fubiniStudyDensity]

/-- The Fubini–Study density is positive. -/
theorem fubiniStudyDensity_pos (z : ℂ) : 0 < fubiniStudyDensity z := by
  unfold fubiniStudyDensity
  positivity

/-- The Fubini–Study density is smooth, indeed real-analytic. -/
theorem contDiff_fubiniStudyDensity {n : WithTop ℕ∞} : ContDiff ℝ n fubiniStudyDensity :=
  (contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2)).inv fun z ↦ by positivity

/-- *The transformation law of the density under $`z \mapsto z^{-1}`.* The density at $`z^{-1}` is
$`|z|^4` times the density at {lean}`z`, the factor $`|z|^4` being the reciprocal of the Jacobian
determinant $`|z|^{-4}` of $`z \mapsto z^{-1}` at {lean}`z`. This is what makes the coordinate
expressions of the Fubini–Study form in the two charts of the sphere agree. -/
theorem fubiniStudyDensity_inv {z : ℂ} (hz : z ≠ 0) :
    fubiniStudyDensity z⁻¹ = ‖z‖ ^ 4 * fubiniStudyDensity z := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp only [fubiniStudyDensity, norm_inv]
  field_simp
  ring

/-- The radial profile of the density integrates against $`r \, dr` to $`1 / (2\pi)`, through the
primitive $`r \mapsto -1 / (2\pi (1 + r^2))`. -/
private theorem integral_Ioi_mul_fubiniStudyDensity :
    ∫ r in Ioi (0 : ℝ), r * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹ = (2 * Real.pi)⁻¹ := by
  have hderiv (r : ℝ) : HasDerivAt (fun r : ℝ ↦ -(2 * Real.pi * (1 + r ^ 2))⁻¹)
      (r * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹) r := by
    have h := (((hasDerivAt_pow 2 r).const_add 1).const_mul (2 * Real.pi)).inv
      (by positivity)
    convert h.neg using 1
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ ↦ -(2 * Real.pi * (1 + r ^ 2))⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ 2 * Real.pi * (1 + r ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
    simpa using h.inv_tendsto_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hderiv r)
    (fun r hr ↦ by have : 0 < r := hr; positivity) hlim]
  simp

/-- *The Fubini–Study density has total integral one.* Integrating in polar coordinates, the density
integrates to $`2 \cdot \pi \cdot 1 / (2\pi) = 1` over $`\mathbb{C}`, the affine chart of the
sphere, which misses only the point $`\infty`. This is the normalization of the Fubini–Study form to
total area one. -/
theorem integral_fubiniStudyDensity : ∫ z : ℂ, fubiniStudyDensity z = 1 := by
  simp only [fubiniStudyDensity_def]
  rw [integral_fun_norm_complex fun r ↦ (Real.pi * (1 + r ^ 2) ^ 2)⁻¹]
  simp only [smul_eq_mul, integral_Ioi_mul_fubiniStudyDensity]
  field_simp

/-- The Fubini–Study density is integrable over $`\mathbb{C}`: it is positive with integral $`1`. -/
theorem integrable_fubiniStudyDensity : Integrable fubiniStudyDensity :=
  Integrable.of_integral_ne_zero (by rw [integral_fubiniStudyDensity]; exact one_ne_zero)

/-- The integral of the Fubini–Study density over the plane $`\mathbb{R} \times \mathbb{R}`, read
through the identification $`(x, y) \mapsto x + iy` with $`\mathbb{C}`, is its integral $`1` over
$`\mathbb{C}`. -/
theorem integral_fubiniStudyDensity_equivRealProdCLM_symm :
    ∫ z : ℝ × ℝ, fubiniStudyDensity (Complex.equivRealProdCLM.symm z) = 1 :=
  (Complex.measurePreserving_equivRealProdCLM_symm.integral_comp
    Complex.equivRealProdCLM.symm.toHomeomorph.measurableEmbedding fubiniStudyDensity).trans
    integral_fubiniStudyDensity

/-- The Fubini–Study density, read on the plane $`\mathbb{R} \times \mathbb{R}` through the
identification $`(x, y) \mapsto x + iy` with $`\mathbb{C}`, is integrable. -/
theorem integrable_fubiniStudyDensity_equivRealProdCLM_symm :
    Integrable fun z : ℝ × ℝ ↦ fubiniStudyDensity (Complex.equivRealProdCLM.symm z) :=
  Complex.measurePreserving_equivRealProdCLM_symm.integrable_comp_of_integrable
    integrable_fubiniStudyDensity

/-! ### The Fubini–Study form -/

/-- The underlying rough form of the Fubini–Study form: at a point with coordinate $`c` in its
preferred chart, $`\rho(c) dx \land dy`. -/
private def fubiniStudyRough : RoughForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 2 :=
  fun x ↦ fubiniStudyDensity (chartAt ℂ x x) • Complex.orientation.volumeFormL

private theorem fubiniStudyRough_apply (x : OnePoint ℂ) (u : Fin 2 → ℂ) :
    fubiniStudyRough x u = fubiniStudyDensity (chartAt ℂ x x) * (conj (u 0) * u 1).im :=
  -- The value at `x` is `ρ • vol` on the tangent space at `x`, which is `ℂ`.
  congrArg (fubiniStudyDensity (chartAt ℂ x x) * ·) (Complex.orientation_volumeFormL_apply u)

/-- *Chart independence of the coordinate expression.* In every chart of the atlas, the rough
Fubini–Study form reads $`\rho dx \land dy` in that chart's coordinate. -/
private theorem fubiniStudyRough_tangentCoordChange {x y : OnePoint ℂ}
    (hy : y ∈ (chartAt ℂ x).source) (u : Fin 2 → ℂ) :
    fubiniStudyRough y (fun i ↦ tangentCoordChange 𝓘(ℝ, ℂ) x y y (u i)) =
      fubiniStudyDensity (chartAt ℂ x y) * (conj (u 0) * u 1).im := by
  refine (fubiniStudyRough_apply y _).trans ?_
  induction x using OnePoint.rec with
  | coe z₀ =>
    induction y using OnePoint.rec with
    | infty => simp at hy
    | coe z =>
      -- Both points use the affine chart, so the coordinate change is the identity.
      simp [Function.comp_def]
  | infty =>
    induction y using OnePoint.rec with
    | infty =>
      rw [tangentCoordChange_self (by simp), tangentCoordChange_self (by simp)]
    | coe z =>
      have hz : z ≠ 0 := by rintro rfl; simp at hy
      -- Multiplying both vectors by `c` scales their area `Im (conj v * w)` by `|c|²`.
      have hscale (v w c : ℂ) : (conj (c * v) * (c * w)).im = ‖c‖ ^ 2 * (conj v * w).im := by
        have hassoc : conj c * conj v * (c * w) = (conj c * c) * (conj v * w) := by ring
        rw [map_mul, hassoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
      rw [tangentCoordChange_infty_coe hz, tangentCoordChange_infty_coe hz, hscale,
        chartAt_infty, invChart_coe, fubiniStudyDensity_inv hz]
      simp only [chartAt_coe, affineChart_coe, norm_neg, norm_pow]
      ring

/-- The rough Fubini–Study form is smooth: in the tangent trivialization at any point it is the
smooth function $`\rho` of the chart coordinate times a constant. -/
private theorem isSmoothForm_fubiniStudyRough {n : WithTop ℕ∞} :
    IsSmoothForm 𝓘(ℝ, ℂ) n fubiniStudyRough := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x u
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) n
      (fun y ↦ fubiniStudyDensity (extChartAt 𝓘(ℝ, ℂ) x y) * (conj (u 0) * u 1).im) x :=
    (contDiff_fubiniStudyDensity.mul contDiff_const).comp_contMDiffAt contMDiffAt_extChartAt
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  exact (fubiniStudyRough_tangentCoordChange hy u).trans (by simp)

/-- *The Fubini–Study form* of the Riemann sphere, the smooth real two-form
$`\omega_{FS} = \frac{i}{2\pi} \partial \bar\partial \log(1 + |z|^2)`, which reads
$`\rho(z) dx \land dy` with $`\rho(z) = 1 / (\pi (1 + |z|^2)^2)` in the affine coordinate
$`z = x + iy`, and in the same way in the inverted coordinate. -/
def fubiniStudyForm : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) :=
  ⟨fubiniStudyRough, isSmoothForm_fubiniStudyRough.mem_smoothBundleForms⟩

/-- *The Fubini–Study form on a tangent space.* Identifying the tangent space at {lean}`x` with
$`\mathbb{C}` through the preferred chart, in which {lean}`x` has coordinate $`c`, the Fubini–Study
form is $`\omega_{FS}(v, w) = \rho(c) \operatorname{Im}(\overline{v} w)`. -/
theorem eval₂_fubiniStudyForm (x : OnePoint ℂ) (v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm x v w =
      fubiniStudyDensity (chartAt ℂ x x) * (conj v * w).im :=
  (SmoothBundleForm.eval₂_apply _ _ _ _).trans (fubiniStudyRough_apply x ![v, w])

/-- The Fubini–Study form at a finite point {lean}`z`, in the affine coordinate:
$`\omega_{FS}(v, w) = \operatorname{Im}(\overline{v} w) / (\pi (1 + |z|^2)^2)`. -/
@[simp]
theorem eval₂_fubiniStudyForm_coe (z v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm (z : OnePoint ℂ) v w =
      fubiniStudyDensity z * (conj v * w).im := by
  simp [eval₂_fubiniStudyForm]

/-- The Fubini–Study form at $`\infty`, in the inverted coordinate:
$`\omega_{FS}(v, w) = \operatorname{Im}(\overline{v} w) / \pi`. -/
@[simp]
theorem eval₂_fubiniStudyForm_infty (v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm (∞ : OnePoint ℂ) v w =
      Real.pi⁻¹ * (conj v * w).im := by
  simp [eval₂_fubiniStudyForm]

/-- *The Fubini–Study form in every chart.* For {lean}`y` in the source of the preferred chart at
{lean}`x`, the Fubini–Study form at {lean}`y`, evaluated on the tangent vectors with coordinates
{lean}`v` and {lean}`w` in the chart at {lean}`x`, is $`\rho(c) \operatorname{Im}(\overline{v} w)`,
where $`c` is the coordinate of {lean}`y` in that chart. -/
theorem eval₂_fubiniStudyForm_tangentCoordChange {x y : OnePoint ℂ}
    (hy : y ∈ (chartAt ℂ x).source) (v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm y (tangentCoordChange 𝓘(ℝ, ℂ) x y y v)
        (tangentCoordChange 𝓘(ℝ, ℂ) x y y w) =
      fubiniStudyDensity (chartAt ℂ x y) * (conj v * w).im :=
  (SmoothBundleForm.eval₂_apply _ _ _ _).trans <|
    (congrArg (fubiniStudyRough y) (by funext i; fin_cases i <;> rfl)).trans
      (fubiniStudyRough_tangentCoordChange hy ![v, w])

/-- *The Fubini–Study metric.* The Riemannian metric $`g_{FS}(v, w) = \omega_{FS}(v, i w)`
associated with the Fubini–Study form and the complex structure is
$`\rho(c) \operatorname{Re}(\overline{v} w)`, where $`c` is the coordinate of the base point. -/
theorem eval₂_fubiniStudyForm_I_mul (x : OnePoint ℂ) (v w : ℂ) :
    SmoothBundleForm.eval₂ fubiniStudyForm x v (Complex.I * w) =
      fubiniStudyDensity (chartAt ℂ x x) * (conj v * w).re := by
  rw [eval₂_fubiniStudyForm, mul_left_comm]
  simp

/-- The Fubini–Study form vanishes at no point. -/
theorem fubiniStudyForm_apply_ne_zero (x : OnePoint ℂ) : fubiniStudyForm.val x ≠ 0 := by
  intro h
  have h1 : fubiniStudyForm.val x (![1, Complex.I] : Fin 2 → ℂ) =
      fubiniStudyDensity (chartAt ℂ x x) :=
    (fubiniStudyRough_apply x _).trans (by simp)
  rw [h] at h1
  exact (fubiniStudyDensity_pos _).ne' h1.symm

/-- *The Fubini–Study form is symplectic*: it is a nowhere-vanishing two-form on a surface. -/
theorem isSymplectic_fubiniStudyForm : fubiniStudyForm.IsSymplectic :=
  (SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two
    Complex.finrank_real_complex).2 fubiniStudyForm_apply_ne_zero

/-- The Fubini–Study form is $`C^1`, the regularity at which forms are integrated over spheres. -/
theorem isSmoothForm_fubiniStudyForm : IsSmoothForm 𝓘(ℝ, ℂ) 1 fubiniStudyForm.val :=
  fubiniStudyForm.isSmoothForm.of_le (by simp)

/-- The Fubini–Study form is closed: its manifold exterior derivative vanishes. -/
theorem mextDeriv_fubiniStudyForm : mextDeriv fubiniStudyForm.val = 0 :=
  (SmoothForm.isClosed_def _).1 isSymplectic_fubiniStudyForm.isClosed

/-- *The Fubini–Study form is compatible with the complex structure* of the Riemann sphere: it is
invariant under multiplication by $`i`, and $`\omega_{FS}(v, i v) = \rho |v|^2 > 0` for $`v \ne 0`.
-/
theorem compatible_fubiniStudyForm :
    fubiniStudyForm.Compatible (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) := by
  -- Each tangent space is `ℂ`, on which the complex structure is multiplication by `I`.
  refine ⟨SmoothTwoForm.invariant_iff.2 fun x (v w : ℂ) ↦ ?_,
    SmoothTwoForm.tames_iff.2 fun x (v : ℂ) hv ↦ ?_⟩
  · -- The complex structure is `v ↦ I • v` on the tangent space `ℂ`, and `conj I * I = 1`.
    have h (v w : ℂ) : SmoothBundleForm.eval₂ fubiniStudyForm x (Complex.I • v) (Complex.I • w) =
        SmoothBundleForm.eval₂ fubiniStudyForm x v w := by
      simp only [eval₂_fubiniStudyForm, smul_eq_mul, map_mul, Complex.conj_I]
      ring_nf
      simp
    exact (congrArg₂ (SmoothBundleForm.eval₂ fubiniStudyForm x)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x v)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x w)).trans (h v w)
  · -- On the tangent space `ℂ`, `ω_FS(v, I v) = ρ Re (conj v * v) = ρ |v|²`.
    have h (v : ℂ) (hv : v ≠ 0) :
        0 < SmoothBundleForm.eval₂ fubiniStudyForm x v (Complex.I • v) := by
      rw [smul_eq_mul, eval₂_fubiniStudyForm_I_mul, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
      exact mul_pos (fubiniStudyDensity_pos _) (pow_pos (norm_pos_iff.2 hv) 2)
    exact (congrArg (SmoothBundleForm.eval₂ fubiniStudyForm x v)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply x v)).trans_gt (h v hv)

/-! ### The plane $`s + it` -/

/-- The area density $`\omega_{FS}(\partial_s w, \partial_t w)` of the plane $`w(s, t) = s + it` in
the Riemann sphere is the Fubini–Study density $`1 / (\pi (1 + |s + it|^2)^2)`. -/
theorem eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm (z : ℝ × ℝ) :
    SmoothBundleForm.eval₂ fubiniStudyForm ((Complex.equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
          (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
          (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z stdComplexLineImag) =
      fubiniStudyDensity (Complex.equivRealProdCLM.symm z) := by
  have h (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z v =
        Complex.equivRealProdCLM.symm v := by
    -- The tangent spaces are the model spaces, so this is the application of the derivative.
    rw [mfderiv_coe_comp_equivRealProdCLM_symm]
    rfl
  rw [h, h, equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag,
    eval₂_fubiniStudyForm_coe]
  simp

/-- *The plane $`s + it` has finite Fubini–Study area.* The area density
$`\omega_{FS}(\partial_s w, \partial_t w)` of the plane $`w(s, t) = s + it` in the Riemann sphere is
integrable over the plane. -/
theorem integrable_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm :
    Integrable fun z : ℝ × ℝ ↦ SmoothBundleForm.eval₂ fubiniStudyForm
      ((Complex.equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z stdComplexLineImag) := by
  simp_rw [eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm]
  exact integrable_fubiniStudyDensity_equivRealProdCLM_symm

/-- *The plane $`s + it` has Fubini–Study area $`1`.* The area
$`\int \omega_{FS}(\partial_s w, \partial_t w)` of the plane $`w(s, t) = s + it` in the Riemann
sphere is $`1`, the total area of the sphere. -/
theorem integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm :
    ∫ z : ℝ × ℝ, SmoothBundleForm.eval₂ fubiniStudyForm
      ((Complex.equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z stdComplexLineImag) =
      1 := by
  simp_rw [eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm]
  exact integral_fubiniStudyDensity_equivRealProdCLM_symm

end OnePoint
