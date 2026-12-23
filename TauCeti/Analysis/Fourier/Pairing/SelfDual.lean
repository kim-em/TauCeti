/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Fourier.Archimedean.SelfDual

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Transfer
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-dual measures for a nondegenerate pairing on a real or complex vector space

Let $`V` be a finite-dimensional real vector space and $`B` a nondegenerate real bilinear form on
$`V`. For a Haar measure $`dx` on $`V`, the Fourier transform for the pairing
$`\psi_{\mathbb{R}}(B(x, y))`, with $`\psi_{\mathbb{R}}(t) = \exp(2\pi i t)` ($`\mathbf{e}`), is
Mathlib's

$`\hat{f}(y) = \int \mathbf{e}(-B(x, y)) f(x)\, dx`, i.e. {name}`VectorFourier.fourierIntegral`
applied to $`\mathbf{e}`, $`dx`, $`B`, $`f` at $`y`.

This file constructs the *self-dual measure* {forward}`LinearMap.BilinForm.selfDualMeasure` of $`B`,
the unique Haar measure for which the transform for {name}`LinearMap.BilinForm.flip` of $`B` inverts
the transform for $`B` up to $`x \mapsto -x`, and its analogue
{forward}`LinearMap.BilinForm.complexSelfDualMeasure` of $`B` for a complex bilinear form and the
character $`\psi_{\mathbb{C}} = \mathbf{e} \circ \operatorname{Tr}_{\mathbb{C}/\mathbb{R}}`
({name}`TauCeti.complexTraceChar`). These are the archimedean cases of the self-dual measures of
Tate's thesis, for a general pairing in place of $`(x, y) \mapsto x y`.

## Construction

Fix the reference form $`\langle e(x), e(y) \rangle` and the reference measure $`e^{-1}_* dx` for
the Euclidean coordinates $`e` = {name}`toEuclidean`. For these, the transform is Mathlib's
$`\mathcal{F}` in coordinates and inversion is
{name}`MeasureTheory.Integrable.fourierInv_fourier_eq`. Every $`B` is
$`(x, y) \mapsto \langle e(A(x)), e(y) \rangle` for a unique linear $`A` (Mathlib's
{name}`LinearMap.BilinForm.symmCompOfNondegenerate`), invertible exactly when $`B` is nondegenerate.
Precomposing the pairing with $`A` multiplies the transform by $`|\det A|^{-1}`
({name}`VectorFourier.fourierIntegral_comp_linearEquiv`) and rescaling the measures by $`c`
multiplies the double transform by $`c^2`
({name}`VectorFourier.fourierIntegral_fourierIntegral_smul_measure`), so the self-dual measure
{forward}`LinearMap.BilinForm.selfDualMeasure` of $`B` is $`|\det A|^{1 / 2} \cdot e^{-1}_* dx`
satisfies Fourier inversion, and the $`c^2` law gives uniqueness among Haar measures. Neither
Pontryagin duality nor the identification of the dual of $`V` with $`V` is used. The Euclidean
coordinates are only an auxiliary choice: {forward}`LinearMap.BilinForm.eq_selfDualMeasure`
characterizes the self-dual measure without them.

With a single pairing the double transform is $`\hat{\hat{f}}(x) = f(-\tau x)`, where
$`B(\tau(x), y) = B(y, x)`, since the transform for $`B` at $`z` is the transform for
{name}`LinearMap.BilinForm.flip` of $`B` at $`\tau z`; for symmetric $`B` this is $`f(-x)` and for
alternating $`B` it is $`f(x)`, for $`f` integrable with integrable transform, at points where $`f`
is continuous. Such a $`\tau` exists for every nondegenerate $`B`
({name}`LinearMap.BilinForm.exists_transpose`).

## Main definitions

* {forward}`LinearMap.BilinForm.selfDualMeasure`: the self-dual measure of a real bilinear form.
* {forward}`LinearMap.BilinForm.fourierTransformCLM`: the transform for the self-dual measure, as a
  continuous linear map of the Schwartz space $`\mathcal{S}(V, E)`.
* {forward}`LinearMap.BilinForm.complexSelfDualMeasure`: the self-dual measure of a complex bilinear
  form for $`\psi_{\mathbb{C}}`, that of the real form
  $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`.

## Main results

* {forward}`LinearMap.BilinForm.fourierIntegral_fourierIntegral_selfDualMeasure`: Fourier inversion
  for $`B` and {name}`LinearMap.BilinForm.flip` of $`B`, for $`f` integrable with integrable
  transform, at points of continuity.
* {forward}`LinearMap.BilinForm.fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose`:
  $`\hat{\hat{f}}(x) = f(-\tau x)`, with the symmetric and alternating cases
  {name}`LinearMap.BilinForm`, {name}`LinearMap`.
* {forward}`LinearMap.BilinForm.selfDualMeasure_eq_zero_iff`: the self-dual measure vanishes exactly
  for degenerate forms.
* {forward}`LinearMap.BilinForm.integrable_selfDualMeasure`: Schwartz functions are integrable for
  every self-dual measure.
* {forward}`LinearMap.BilinForm.exists_fourierIntegral_selfDualMeasure_eq`: in suitable Euclidean
  coordinates the transform is a multiple of Mathlib's $`\mathcal{F}`.
* {forward}`LinearMap.BilinForm.eq_selfDualMeasure`: a Haar measure satisfying inversion for one
  function $`f` at one point $`x` with $`f (-x) \ne 0` is the self-dual measure.
* {forward}`LinearMap.BilinForm.selfDualMeasure_compLeft`: replacing $`B` by
  $`(x, y) \mapsto B(A(x), y)` multiplies the self-dual measure by $`|\det A|^{1 / 2}`;
  {forward (full := LinearMap.BilinForm.selfDualMeasure_smul)}`selfDualMeasure_smul`: replacing $`B`
  by $`a \cdot B` multiplies it by $`|a|^{\dim V / 2}`.
* {forward}`LinearMap.BilinForm.fourierTransformCLM_bijective`,
  {forward (full := LinearMap.BilinForm.fourierTransformCLM_fourierTransformCLM)}`fourierTransformCLM_fourierTransformCLM`:
  the transform is a linear bijection of $`\mathcal{S}(V, E)` with $`\hat{\hat{f}}(x) = f(-\tau x)`.
* {forward}`LinearMap.BilinForm.selfDualMeasure_innerₗ`,
  {forward (full := LinearMap.BilinForm.selfDualMeasure_mul)}`selfDualMeasure_mul`: Lebesgue measure
  is the self-dual measure of an inner product, in particular of the coordinate pairing on
  {forward_lean}`EuclideanSpace ℝ ι`, and of $`(x, y) \mapsto x y` on $`\mathbb{R}`.
* {forward}`LinearMap.BilinForm.fourierIntegral_fourierIntegral_complexSelfDualMeasure`,
  {forward (full := LinearMap.BilinForm.fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose)}`fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose`
  (with {name}`LinearMap.BilinForm`, {name}`LinearMap`) and
  {forward (full := LinearMap.BilinForm.eq_complexSelfDualMeasure)}`eq_complexSelfDualMeasure`:
  inversion and uniqueness over $`\mathbb{C}`.
* {forward}`LinearMap.BilinForm.complexSelfDualMeasure_eq_selfDualMeasure`,
  {forward (full := LinearMap.BilinForm.isAddHaarMeasure_complexSelfDualMeasure)}`isAddHaarMeasure_complexSelfDualMeasure`:
  the complex self-dual measure is the self-dual measure of
  $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`, an additive Haar measure for nondegenerate
  $`B`.
* {forward}`LinearMap.BilinForm.integrable_complexSelfDualMeasure`: Schwartz functions are
  integrable for every complex self-dual measure.
* {forward}`LinearMap.BilinForm.complexSelfDualMeasure_compLeft`,
  {forward (full := LinearMap.BilinForm.complexSelfDualMeasure_smul)}`complexSelfDualMeasure_smul`:
  over $`\mathbb{C}` the factors are $`|\det A|_{\mathbb{C}}^{1 / 2} = |\det A|` and
  $`|a|_{\mathbb{C}}^{\dim V / 2} = |a|^{\dim V}`, for the normalized absolute value
  $`|z|_{\mathbb{C}} = |z|^2`.
* {forward}`LinearMap.BilinForm.complexSelfDualMeasure_mul`: the complex self-dual measure of
  $`(z, w) \mapsto z w` is $`2\, dx\, dy`, as in
  {name}`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`.

The transform of a dilation $`x \mapsto f (a \cdot x)` is
{name (scope := "TauCeti.Analysis.Fourier.Dilation")}`VectorFourier.fourierIntegral_comp_smul`,
whose factor is $`|a|^{\dim V}` over $`\mathbb{R}` and $`|a|_{\mathbb{C}}^{\dim V}` over
$`\mathbb{C}`
({name (scope := "TauCeti.MeasureTheory.Measure.Haar.DistribChar")}`MeasureTheory.distribHaarChar_real_eq`,
{name (scope := "TauCeti.MeasureTheory.Measure.Haar.DistribChar")}`MeasureTheory.distribHaarChar_complex_eq`).

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §2.2.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section Real

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### An auxiliary Euclidean structure

The Euclidean coordinates {name}`toEuclidean` are an arbitrary choice, so the reference structure
built from them is private; {forward}`eq_selfDualMeasure` characterizes the self-dual measure
without it. -/

variable (V) in
/-- The reference Euclidean form
$`(x, y) \mapsto \langle \operatorname{toEuclidean}(x), \operatorname{toEuclidean}(y) \rangle` on
{lean}`V`. -/
private def referenceForm : BilinForm ℝ V :=
  (innerₗ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).compl₁₂
    (toEuclidean : V ≃L[ℝ] _).toLinearEquiv.toLinearMap
    (toEuclidean : V ≃L[ℝ] _).toLinearEquiv.toLinearMap

variable (V) in
/-- The reference Haar measure on {lean}`V`: Lebesgue measure transported by {name}`toEuclidean`. -/
private def referenceMeasure : Measure V :=
  Measure.map (toEuclidean : V ≃L[ℝ] _).symm volume

/-- The reference measure is the image of Lebesgue measure under
{lean}`(toEuclidean : V ≃L[ℝ] _).symm`, viewed as a measurable equivalence. -/
private theorem referenceMeasure_eq_map_measurableEquiv :
    referenceMeasure V =
      Measure.map (toEuclidean : V ≃L[ℝ] _).symm.toHomeomorph.toMeasurableEquiv volume := by
  rw [referenceMeasure, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is the inner product in Euclidean coordinates. -/
private theorem referenceForm_apply (x y : V) :
    referenceForm V x y = ⟪toEuclidean x, toEuclidean y⟫ := by
  simp [referenceForm]

/-- The reference measure is an additive Haar measure. -/
private theorem isAddHaarMeasure_referenceMeasure : (referenceMeasure V).IsAddHaarMeasure :=
  (toEuclidean : V ≃L[ℝ] _).symm.isAddHaarMeasure_map volume

attribute [local instance] isAddHaarMeasure_referenceMeasure

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is symmetric. -/
private theorem referenceForm_flip : (referenceForm V).flip = referenceForm V := by
  ext x y
  simp [referenceForm_apply, real_inner_comm]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is nondegenerate. -/
private theorem referenceForm_nondegenerate : (referenceForm V).Nondegenerate :=
  ⟨fun x hx ↦ by simpa [referenceForm_apply] using hx x,
    fun y hy ↦ by simpa [referenceForm_apply] using hy y⟩

/-- The transform for the reference form and measure is Mathlib's $`\mathcal{F}` in Euclidean
coordinates. -/
private theorem fourierIntegral_referenceForm (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f w =
      𝓕 (f ∘ (toEuclidean : V ≃L[ℝ] _).symm) (toEuclidean w) := by
  rw [VectorFourier.fourierIntegral, referenceMeasure_eq_map_measurableEquiv, integral_map_equiv,
    fourier_eq]
  simp [referenceForm_apply]

omit [NormedSpace ℂ E] in
/-- Integrability for the reference measure is integrability in Euclidean coordinates. -/
private theorem integrable_referenceMeasure_iff {f : V → E} :
    Integrable f (referenceMeasure V) ↔ Integrable (f ∘ (toEuclidean : V ≃L[ℝ] _).symm) := by
  rw [referenceMeasure_eq_map_measurableEquiv, integrable_map_equiv,
    Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]

/-- *Fourier inversion for the reference form and measure.* -/
private theorem fourierIntegral_fourierIntegral_referenceForm [CompleteSpace E] {f : V → E}
    (hf : Integrable f (referenceMeasure V))
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f)
      (referenceMeasure V))
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V).flip
      (VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f) x = f (-x) := by
  set e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean with he
  set g : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → E := f ∘ e.symm
  have hF : VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f =
      𝓕 g ∘ e := funext (fourierIntegral_referenceForm f)
  have hg : Integrable g := integrable_referenceMeasure_iff.1 hf
  have hg' : Integrable (𝓕 g) := by
    have := integrable_referenceMeasure_iff.1 (hF ▸ hf')
    simpa [Function.comp_def, e] using this
  have hgx : ContinuousAt g (-(e x)) := by
    refine ContinuousAt.comp ?_ e.symm.continuous.continuousAt
    simpa [map_neg] using hx
  -- In coordinates, the double transform is `𝓕 (𝓕 g)`.
  have hFF : VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V).flip
      (𝓕 g ∘ e) x = 𝓕 (𝓕 g) (e x) := by
    rw [referenceForm_flip, fourierIntegral_referenceForm, ← he, Function.comp_assoc,
      ContinuousLinearEquiv.self_comp_symm, Function.comp_id]
  -- Fourier inversion in coordinates.
  have hinv : 𝓕 (𝓕 g) (e x) = g (-(e x)) := by
    rw [← hg.fourierInv_fourier_eq hg' hgx, fourierInv_eq_fourier_neg, neg_neg]
  rw [hF, hFF, hinv]
  simp [g]

/-! ### The Gram operator and the self-dual measure -/

/-- The Gram operator of {lean}`B` relative to the reference form: the linear map $`A` with
$`B(x, y) = \operatorname{referenceForm}(V, A(x), y)`. It is invertible exactly when {lean}`B` is
nondegenerate. -/
private def gramOperator (B : BilinForm ℝ V) : V →ₗ[ℝ] V :=
  B.symmCompOfNondegenerate (referenceForm V) referenceForm_nondegenerate

omit [MeasurableSpace V] [BorelSpace V] in
/-- {lean}`B` is the reference form precomposed in the first variable with its Gram operator. -/
private theorem compLeft_gramOperator (B : BilinForm ℝ V) :
    (referenceForm V).compLeft B.gramOperator = B := by
  ext x y
  simp [compLeft_apply, gramOperator]

/-- The Gram operator of a nondegenerate form, as a linear automorphism: {lean}`B.toDual hB`
followed by the inverse of the reference form's {name}`toDual`. -/
private def gramEquiv {B : BilinForm ℝ V} (hB : B.Nondegenerate) : V ≃ₗ[ℝ] V :=
  B.toDual hB ≪≫ₗ ((referenceForm V).toDual referenceForm_nondegenerate).symm

omit [MeasurableSpace V] [BorelSpace V] in
/-- The underlying linear map of {lean}`gramEquiv hB` is the Gram operator. -/
private theorem coe_gramEquiv {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    (gramEquiv hB : V →ₗ[ℝ] V) = B.gramOperator := by
  ext x
  refine sub_eq_zero.1 (referenceForm_nondegenerate.1 _ fun y ↦ ?_)
  simp [gramEquiv, gramOperator, toDual_def]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gram operator of a nondegenerate form has nonzero determinant. -/
private theorem det_gramOperator_ne_zero {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    LinearMap.det B.gramOperator ≠ 0 := by
  rw [← coe_gramEquiv hB]
  exact (LinearEquiv.isUnit_det' _).ne_zero

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The scale factor $`|\det A|^{1 / 2}` of an invertible {lean}`A` is nonzero. -/
private theorem sqrt_nnnorm_det_ne_zero {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) :
    NNReal.sqrt ‖LinearMap.det A‖₊ ≠ 0 := by
  simpa using hA

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The square of the scale factor $`|\det A|^{1 / 2}` is $`|\det A|`. -/
private theorem coe_sqrt_nnnorm_det_sq (A : V →ₗ[ℝ] V) :
    (NNReal.sqrt ‖LinearMap.det A‖₊ : ℝ) ^ 2 = |LinearMap.det A| := by
  simp [Real.sq_sqrt (abs_nonneg _)]

/-- *The self-dual measure* of a bilinear form {lean}`B` on a finite-dimensional real vector space
{lean}`V`: $`|\det A|^{1 / 2}` times Lebesgue measure in auxiliary Euclidean coordinates, where $`A`
is the matrix of {lean}`B` in those coordinates. For {lean}`B` nondegenerate it is the unique Haar
measure for which the transform $`\hat{f}(y) = \int \mathbf{e}(-B(x, y)) f(x)\, dx` and the
transform for {lean}`B.flip` are inverse up to $`x \mapsto -x`
({forward}`fourierIntegral_fourierIntegral_selfDualMeasure`, {forward}`eq_selfDualMeasure`). -/
def selfDualMeasure (B : BilinForm ℝ V) : Measure V :=
  ((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V

/-- The self-dual measure of a nondegenerate form is an additive Haar measure. -/
theorem isAddHaarMeasure_selfDualMeasure {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    B.selfDualMeasure.IsAddHaarMeasure := by
  rw [selfDualMeasure]
  exact Measure.IsAddHaarMeasure.smul _
    (by simpa using sqrt_nnnorm_det_ne_zero (det_gramOperator_ne_zero hB)) ENNReal.coe_ne_top

/-- The self-dual measure is σ-finite; for a degenerate form it is zero
({forward}`selfDualMeasure_eq_zero_iff`). -/
instance sigmaFinite_selfDualMeasure (B : BilinForm ℝ V) : SigmaFinite B.selfDualMeasure := by
  rw [selfDualMeasure, ← ENNReal.smul_def]
  infer_instance

/-- *The self-dual measure vanishes exactly for degenerate forms.* -/
theorem selfDualMeasure_eq_zero_iff {B : BilinForm ℝ V} :
    B.selfDualMeasure = 0 ↔ ¬B.Nondegenerate := by
  refine ⟨fun h hB ↦ ?_, fun hB ↦ ?_⟩
  · have := isAddHaarMeasure_selfDualMeasure hB
    exact NeZero.ne B.selfDualMeasure h
  have hdet : LinearMap.det B.gramOperator = 0 := by
    by_contra hdet
    obtain ⟨hinj, hsurj⟩ :=
      (Module.End.isUnit_iff _).1 (LinearMap.isUnit_iff_isUnit_det _ |>.2 (Ne.isUnit hdet))
    have hBA (x y : V) : B x y = referenceForm V (B.gramOperator x) y := by
      conv_lhs => rw [← compLeft_gramOperator B]
      rw [compLeft_apply]
    refine hB ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).1 hinj x (referenceForm_nondegenerate.1 _ fun y ↦ ?_)
      rw [← hBA]
      exact hx y
    · refine referenceForm_nondegenerate.2 y fun z ↦ ?_
      obtain ⟨x, rfl⟩ := hsurj z
      rw [← hBA]
      exact hy x
  rw [selfDualMeasure, hdet]
  simp

/-- *Schwartz functions are integrable for every self-dual measure*; for a degenerate form the
self-dual measure is zero ({name}`selfDualMeasure_eq_zero_iff`). -/
theorem integrable_selfDualMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : BilinForm ℝ V) (g : 𝓢(V, G)) : Integrable g B.selfDualMeasure := by
  by_cases hB : B.Nondegenerate
  · have := isAddHaarMeasure_selfDualMeasure hB
    exact g.integrable
  rw [selfDualMeasure_eq_zero_iff.2 hB]
  exact integrable_zero_measure

/-- The transform for {lean}`fun x y => referenceForm V (A x) y` and $`|\det A|^{1 / 2}` times the
reference measure is $`|\det A|^{-1 / 2}` times the reference transform of $`f \circ A^{-1}`. -/
private theorem fourierIntegral_smul_referenceMeasure_comp (A : V ≃ₗ[ℝ] V) (f : V → E) :
    VectorFourier.fourierIntegral 𝐞
        (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
        (referenceForm V ∘ₗ (A : V →ₗ[ℝ] V)) f =
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
        VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) (f ∘ A.symm) := by
  have hs : (NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ) ≠ 0 := by
    exact_mod_cast sqrt_nnnorm_det_ne_zero (LinearEquiv.isUnit_det' A).ne_zero
  rw [VectorFourier.fourierIntegral_smul_measure, VectorFourier.fourierIntegral_comp_linearEquiv,
    ← Complex.coe_smul, smul_smul, ← coe_sqrt_nnnorm_det_sq]
  congr 1
  push_cast
  field_simp [hs]

/-- Fourier inversion for {lean}`fun x y => referenceForm V (A x) y` and $`|\det A|^{1 / 2}` times
the reference measure. -/
private theorem fourierIntegral_fourierIntegral_compLeft [CompleteSpace E] (A : V ≃ₗ[ℝ] V)
    {f : V → E}
    (hf : Integrable f
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V))
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
      ((referenceForm V).compLeft (A : V →ₗ[ℝ] V)) f)
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V))
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞
        (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
        ((referenceForm V).compLeft (A : V →ₗ[ℝ] V)).flip
        (VectorFourier.fourierIntegral 𝐞
          (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
          ((referenceForm V).compLeft (A : V →ₗ[ℝ] V)) f) x = f (-x) := by
  rw [compLeft_eq_comp] at hf' ⊢
  rw [fourierIntegral_smul_referenceMeasure_comp] at hf' ⊢
  set s : ℝ≥0 := NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊
  set G := VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) (f ∘ A.symm)
    with hGdef
  have hs : s ≠ 0 := sqrt_nnnorm_det_ne_zero (LinearEquiv.isUnit_det' A).ne_zero
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hg : Integrable (f ∘ A.symm) (referenceMeasure V) :=
    ((integrable_smul_measure (by simpa using hs) ENNReal.coe_ne_top).1 hf).comp_linearEquiv _
  have hG : Integrable G (referenceMeasure V) :=
    (integrable_smul_iff (by simpa using hs') G).1
      ((integrable_smul_measure (by simpa using hs) ENNReal.coe_ne_top).1 hf')
  have hgx : ContinuousAt (f ∘ A.symm) (-(A x)) := by
    refine ContinuousAt.comp ?_ (LinearMap.continuous_of_finiteDimensional _).continuousAt
    simpa using hx
  -- The outer transform for the precomposed pairing is the reference one at `A x`.
  have hflip : VectorFourier.fourierIntegral 𝐞 (referenceMeasure V)
      (BilinForm.flip (referenceForm V ∘ₗ (A : V →ₗ[ℝ] V))) G x =
      VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V).flip G (A x) := by
    rw [flip_eq_linearMap_flip, VectorFourier.fourierIntegral_flip_comp,
      ← flip_eq_linearMap_flip, LinearEquiv.coe_toLinearMap]
  have h1 : (s : ℂ) * (((s : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs', Complex.ofReal_one]
  rw [VectorFourier.fourierIntegral_smul_measure, VectorFourier.fourierIntegral_const_smul,
    Pi.smul_apply, Pi.smul_apply, smul_smul, h1, one_smul, hflip, hGdef,
    fourierIntegral_fourierIntegral_referenceForm hg hG hgx]
  simp

/-- *Fourier inversion for the self-dual measure.* For a nondegenerate bilinear form {lean}`B` on a
finite-dimensional real vector space and {lean}`f` integrable with integrable transform
$`\hat{f}(y) = \int \mathbf{e}(-B(x, y)) f(x)\, dx`, where $`dx` is {lean}`B.selfDualMeasure`, the
transform of $`\hat{f}` for {lean}`B.flip` at {lean}`x` is {lean}`f (-x)`, whenever {lean}`f` is
continuous at $`-x`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B.flip
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-x) := by
  have h := fourierIntegral_fourierIntegral_compLeft (gramEquiv hB) (f := f) (x := x)
  simp only [coe_gramEquiv, compLeft_gramOperator] at h
  exact h hf hf' hx

/-! ### Uniqueness -/

/-- *Uniqueness of the self-dual measure.* If, for an additive Haar measure {lean}`μ`, the transform
for {lean}`B.flip` inverts the transform for {lean}`B` at a single point {lean}`x` of a single
integrable {lean}`f` with integrable transform, continuous at $`-x` and with {lean}`f (-x) ≠ 0`,
then {lean}`μ` is the self-dual measure. -/
theorem eq_selfDualMeasure [CompleteSpace E] {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → E} (hf : Integrable f μ)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 μ B f) μ) {x : V}
    (hx : ContinuousAt f (-x)) (hfx : f (-x) ≠ 0)
    (h : VectorFourier.fourierIntegral 𝐞 μ B.flip (VectorFourier.fourierIntegral 𝐞 μ B f) x =
      f (-x)) :
    μ = B.selfDualMeasure := by
  have := isAddHaarMeasure_selfDualMeasure hB
  set c : ℝ≥0 := Measure.addHaarScalarFactor μ B.selfDualMeasure
  have hμ : μ = (c : ℝ≥0∞) • B.selfDualMeasure := by
    rw [← ENNReal.smul_def]
    exact Measure.isAddLeftInvariant_eq_smul μ B.selfDualMeasure
  have hc : c ≠ 0 := by
    rintro hc0
    rw [hc0, ENNReal.coe_zero, zero_smul] at hμ
    exact (NeZero.ne μ) hμ
  rw [hμ] at hf hf' h
  rw [VectorFourier.fourierIntegral_fourierIntegral_smul_measure, Pi.smul_apply,
    fourierIntegral_fourierIntegral_selfDualMeasure hB
      ((integrable_smul_measure (by simpa using hc) ENNReal.coe_ne_top).1 hf)
      ((VectorFourier.integrable_fourierIntegral_smul_measure_iff _ _ _ _ hc f).1 hf') hx] at h
  have hc2 : ((c : ℝ) : ℂ) ^ 2 = 1 :=
    smul_left_injective ℂ hfx (h.trans (one_smul ℂ _).symm)
  have hc1 : (c : ℝ) = 1 := by
    have : (c : ℝ) ^ 2 = 1 := by exact_mod_cast hc2
    exact (pow_eq_one_iff_of_nonneg c.coe_nonneg two_ne_zero).1 this
  rw [hμ, show c = 1 from NNReal.coe_eq_one.1 hc1, ENNReal.coe_one, one_smul]

/-! ### A single pairing -/

/-- *Fourier inversion with a single pairing*: $`\hat{\hat{f}}(x) = f(-\tau x)` for the self-dual
measure, where $`B(\tau(x), y) = B(y, x)`, for {lean}`f` integrable with integrable transform and
continuous at $`-\tau x`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-τ x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-τ x) := by
  rw [VectorFourier.fourierIntegral_eq_fourierIntegral_flip _ _ hτ, ← flip_eq_linearMap_flip]
  exact fourierIntegral_fourierIntegral_selfDualMeasure hB hf hf' hx

/-- For a symmetric nondegenerate {lean}`B`, $`\hat{\hat{f}}(x) = f(-x)` for {lean}`f` integrable
with integrable transform, at points {lean}`x` where {lean}`f` is continuous at $`-x`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_isSymm [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-x) :=
  fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB (τ := fun x : V ↦ x)
    hsymm.eq hf hf' hx

/-- For an alternating nondegenerate {lean}`B`, $`\hat{\hat{f}}(x) = f(x)` for {lean}`f` integrable
with integrable transform, at points where {lean}`f` is continuous. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_isAlt [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) (halt : B.IsAlt)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f x) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f x := by
  have h := fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB (τ := fun x : V ↦ -x)
    (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]) hf hf' (x := x) (by simpa using hx)
  simpa using h

/-! ### Changing the pairing -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gram operator of $`(x, y) \mapsto B(A(x), y)` is that of {lean}`B` composed with {lean}`A`.
-/
private theorem gramOperator_compLeft (B : BilinForm ℝ V) (A : V →ₗ[ℝ] V) :
    (B.compLeft A).gramOperator = B.gramOperator ∘ₗ A := by
  ext x
  refine sub_eq_zero.1 (referenceForm_nondegenerate.1 _ fun y ↦ ?_)
  simp [gramOperator, compLeft_apply]

omit [BorelSpace V] in
/-- *Changing the pairing by {lean}`A`*: the self-dual measure of $`(x, y) \mapsto B(A(x), y)` is
$`|\det A|^{1 / 2}` times that of {lean}`B`. -/
theorem selfDualMeasure_compLeft (B : BilinForm ℝ V) (A : V →ₗ[ℝ] V) :
    (B.compLeft A).selfDualMeasure =
      ((NNReal.sqrt ‖LinearMap.det A‖₊ : ℝ≥0) : ℝ≥0∞) • B.selfDualMeasure := by
  rw [selfDualMeasure, selfDualMeasure, gramOperator_compLeft, LinearMap.det_comp, nnNorm_mul,
    NNReal.sqrt_mul, smul_smul, ENNReal.coe_mul, mul_comm]

omit [BorelSpace V] in
/-- *Rescaling the pairing by {lean}`a`* rescales the self-dual measure by $`|a|^{\dim V / 2}`. -/
theorem selfDualMeasure_smul (B : BilinForm ℝ V) (a : ℝ) :
    (a • B).selfDualMeasure =
      ((NNReal.sqrt (‖a‖₊ ^ Module.finrank ℝ V) : ℝ≥0) : ℝ≥0∞) • B.selfDualMeasure := by
  have h : a • B = B.compLeft (a • LinearMap.id) := by
    ext x y
    simp [compLeft_apply]
  rw [h, selfDualMeasure_compLeft, LinearMap.det_smul, LinearMap.det_id, mul_one, nnNorm_pow]

/-! ### Schwartz functions -/

/-- The transform for the self-dual measure in Euclidean coordinates: with $`A` the Gram operator,
$`\hat{f}(w) = |\det A|^{-1 / 2} \mathcal{F}(f \circ A^{-1} \circ \operatorname{toEuclidean}^{-1})(\operatorname{toEuclidean}(w))`.
-/
private theorem fourierIntegral_selfDualMeasure_eq {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w =
      (((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
        𝓕 (f ∘ (gramEquiv hB).symm ∘ (toEuclidean : V ≃L[ℝ] _).symm) (toEuclidean w) := by
  have hB' : referenceForm V ∘ₗ (gramEquiv hB : V →ₗ[ℝ] V) = B := by
    rw [← compLeft_eq_comp, coe_gramEquiv, compLeft_gramOperator]
  calc VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w
      = VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure
          (referenceForm V ∘ₗ (gramEquiv hB : V →ₗ[ℝ] V)) f w := by rw [hB']
    _ = _ := by
      rw [selfDualMeasure, ← coe_gramEquiv hB, fourierIntegral_smul_referenceMeasure_comp,
        Pi.smul_apply, fourierIntegral_referenceForm]
      rfl

/-- *The transform for the self-dual measure in Euclidean coordinates*: there are a constant $`c`
and continuous linear equivalences $`L`, $`M` of {lean}`V` with Euclidean space such that
$`\hat{f} (w) = c \cdot \mathcal{F} (f \circ L^{-1}) (M w)` for every $`f : V \to E`. For degenerate
{lean}`B` the self-dual measure is zero and $`c = 0`. -/
theorem exists_fourierIntegral_selfDualMeasure_eq (B : BilinForm ℝ V) :
    ∃ (c : ℂ) (L M : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
      ∀ (f : V → E) (w : V),
        VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w = c • 𝓕 (f ∘ L.symm) (M w) := by
  by_cases hB : B.Nondegenerate
  · refine ⟨(((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ),
      (gramEquiv hB).toContinuousLinearEquiv.trans toEuclidean, toEuclidean, fun f w ↦ ?_⟩
    rw [fourierIntegral_selfDualMeasure_eq hB]
    simp only [Function.comp_def, ContinuousLinearEquiv.symm_trans_apply,
      LinearEquiv.coe_toContinuousLinearEquiv_symm']
  refine ⟨0, toEuclidean, toEuclidean, fun f w ↦ ?_⟩
  rw [selfDualMeasure_eq_zero_iff.2 hB, zero_smul]
  simp [VectorFourier.fourierIntegral]

/-- *The transform for the self-dual measure on Schwartz space*, for a nondegenerate {lean}`B`:
$`f \mapsto (y \mapsto \int \mathbf{e}(-B(x, y)) f(x)\, dx)`, as a continuous linear map of
$`\mathcal{S}(V, E)` ({forward}`coe_fourierTransformCLM`). -/
def fourierTransformCLM {B : BilinForm ℝ V} (hB : B.Nondegenerate) : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  (((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidean : V ≃L[ℝ] _)) ∘L
      (SchwartzMap.fourierTransformCLM ℂ) ∘L
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((toEuclidean : V ≃L[ℝ] _).symm.trans (gramEquiv hB).toContinuousLinearEquiv.symm)))

/-- {lean}`fourierTransformCLM hB f` is the transform of {lean}`f` for {lean}`B` and the self-dual
measure. -/
@[simp]
theorem coe_fourierTransformCLM {B : BilinForm ℝ V} (hB : B.Nondegenerate) (f : 𝓢(V, E)) :
    ⇑(fourierTransformCLM hB f) = VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f := by
  funext w
  rw [fourierIntegral_selfDualMeasure_eq hB]
  simp [fourierTransformCLM, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    Function.comp_def]

/-- *Fourier inversion on Schwartz space*: $`\hat{\hat{f}}(x) = f(-\tau x)` for
$`B(\tau(x), y) = B(y, x)`. -/
theorem fourierTransformCLM_fourierTransformCLM [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) (f : 𝓢(V, E)) (x : V) :
    fourierTransformCLM hB (fourierTransformCLM hB f) x = f (-τ x) := by
  have := isAddHaarMeasure_selfDualMeasure hB
  rw [coe_fourierTransformCLM, coe_fourierTransformCLM]
  refine fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB hτ f.integrable ?_
    f.continuous.continuousAt
  rw [← coe_fourierTransformCLM hB]
  exact SchwartzMap.integrable _

/-- *The transform for the self-dual measure is a linear bijection of Schwartz space.* -/
theorem fourierTransformCLM_bijective [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) : Function.Bijective (fourierTransformCLM (E := E) hB) := by
  obtain ⟨τ, hτ⟩ := exists_transpose hB
  refine SchwartzMap.bijective_of_apply_apply (τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv
    fun f ↦ ?_
  ext x
  rw [fourierTransformCLM_fourierTransformCLM hB hτ]
  simp

/-! ### Examples -/

/-- *Lebesgue measure is the self-dual measure of the inner product* on a finite-dimensional real
inner product space; for {forward_lean}`EuclideanSpace ℝ ι` this is the product measure of the
coordinate pairing $`\sum_i x_i y_i`. -/
theorem selfDualMeasure_innerₗ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    selfDualMeasure (innerₗ F) = volume := by
  have hB : (innerₗ F).Nondegenerate :=
    ⟨fun x hx ↦ by simpa using hx x, fun y hy ↦ by simpa using hy y⟩
  have hflip : LinearMap.BilinForm.flip (innerₗ F) = innerₗ F := by
    ext x y
    simp [real_inner_comm]
  set g : 𝓢(F, ℂ) := SchwartzMap.gaussian (b := π) (by simpa using Real.pi_pos)
  have hF : VectorFourier.fourierIntegral 𝐞 volume (innerₗ F) g = g := by
    ext w
    simp_rw [VectorFourier.fourierIntegral, innerₗ_apply_apply]
    rw [← fourier_eq, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi]
  refine (eq_selfDualMeasure hB volume g.integrable (by rw [hF]; exact g.integrable) (x := 0)
    g.continuous.continuousAt (by simp [g]) ?_).symm
  rw [hflip, hF, hF, neg_zero]

/-- *Lebesgue measure on $`\mathbb{R}` is the self-dual measure of $`(x, y) \mapsto x y`.* -/
theorem selfDualMeasure_mul : selfDualMeasure (LinearMap.mul ℝ ℝ) = volume := by
  have h : LinearMap.mul ℝ ℝ = innerₗ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [mul_comm]
  rw [h, selfDualMeasure_innerₗ]

end Real

/-! ### The complex case -/

section Complex

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- *The self-dual measure of a complex bilinear form* {lean}`B` for the character
$`\psi_{\mathbb{C}} = \mathbf{e} \circ \operatorname{Tr}_{\mathbb{C}/\mathbb{R}}`: the self-dual
measure of the real form $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`
({name}`LinearMap.compBilinForm`), since
$`\psi_{\mathbb{C}}(B(x, y)) = \mathbf{e}(\operatorname{Tr}_{\mathbb{C}/\mathbb{R}}(B(x, y)))`. -/
def complexSelfDualMeasure (B : BilinForm ℂ V) : Measure V :=
  ((Algebra.trace ℝ ℂ).compBilinForm B).selfDualMeasure

omit [BorelSpace V] in
/-- The complex self-dual measure of {lean}`B` is the self-dual measure of the real form
$`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`. -/
theorem complexSelfDualMeasure_eq_selfDualMeasure (B : BilinForm ℂ V) :
    B.complexSelfDualMeasure = ((Algebra.trace ℝ ℂ).compBilinForm B).selfDualMeasure := by
  rw [complexSelfDualMeasure]

/-- *Schwartz functions are integrable for every complex self-dual measure*; for a degenerate
form the complex self-dual measure is zero. -/
theorem integrable_complexSelfDualMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : BilinForm ℂ V) (g : 𝓢(V, G)) : Integrable g B.complexSelfDualMeasure := by
  rw [complexSelfDualMeasure_eq_selfDualMeasure]
  exact integrable_selfDualMeasure _ g

/-- The complex self-dual measure of a nondegenerate form is an additive Haar measure. -/
theorem isAddHaarMeasure_complexSelfDualMeasure {B : BilinForm ℂ V} (hB : B.Nondegenerate) :
    B.complexSelfDualMeasure.IsAddHaarMeasure :=
  isAddHaarMeasure_selfDualMeasure hB.trace_compBilinForm

omit [FiniteDimensional ℂ V] [BorelSpace V] in
/-- The transform for $`\psi_{\mathbb{C}}` and a complex bilinear form {lean}`B` is the transform
for $`\mathbf{e}` and the real form $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`. -/
theorem fourierIntegral_complexTraceChar_eq (B : BilinForm ℂ V) (μ : Measure V) (f : V → E) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B f =
      VectorFourier.fourierIntegral 𝐞 μ ((Algebra.trace ℝ ℂ).compBilinForm B) f := by
  ext w
  simp only [VectorFourier.fourierIntegral, TauCeti.complexTraceChar_apply,
    LinearMap.compBilinForm_apply_apply, Algebra.trace_complex_apply, Complex.neg_re, mul_neg]

omit [FiniteDimensional ℂ V] [BorelSpace V] in
/-- The transform for $`\psi_{\mathbb{C}}` and {lean}`B.flip` is the transform for $`\mathbf{e}` and
the transpose of the real form $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`. -/
private theorem fourierIntegral_complexTraceChar_flip_eq (B : BilinForm ℂ V) (μ : Measure V)
    (f : V → E) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B.flip f =
      VectorFourier.fourierIntegral 𝐞 μ ((Algebra.trace ℝ ℂ).compBilinForm B).flip f := by
  simp only [fourierIntegral_complexTraceChar_eq, flip_eq_linearMap_flip,
    LinearMap.flip_compBilinForm]

/-- *Fourier inversion for the complex self-dual measure*: for a nondegenerate complex bilinear form
{lean}`B`, {lean}`f` integrable with integrable transform
$`\hat{f}(y) = \int \psi_{\mathbb{C}}(-B(x, y)) f(x)\, dx`, the transform of $`\hat{f}` for
{lean}`B.flip` at {lean}`x` is {lean}`f (-x)` whenever {lean}`f` is continuous at $`-x`. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) {f : V → E}
    (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B.flip
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f (-x) := by
  rw [fourierIntegral_complexTraceChar_eq] at hf'
  rw [fourierIntegral_complexTraceChar_flip_eq, fourierIntegral_complexTraceChar_eq]
  exact fourierIntegral_fourierIntegral_selfDualMeasure hB.trace_compBilinForm hf hf' hx

/-- *Fourier inversion with a single complex pairing*: $`\hat{\hat{f}}(x) = f(-\tau x)` for the
complex self-dual measure and $`\psi_{\mathbb{C}}`, where $`B(\tau(x), y) = B(y, x)`, for {lean}`f`
integrable with integrable transform and continuous at $`-\tau x`. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x)
    {f : V → E} (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f (-τ x)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f (-τ x) := by
  rw [VectorFourier.fourierIntegral_eq_fourierIntegral_flip _ _ hτ, ← flip_eq_linearMap_flip]
  exact fourierIntegral_fourierIntegral_complexSelfDualMeasure hB hf hf' hx

/-- For a symmetric nondegenerate complex {lean}`B`, $`\hat{\hat{f}}(x) = f(-x)` for the complex
self-dual measure and $`\psi_{\mathbb{C}}`, for {lean}`f` integrable with integrable transform, at
points {lean}`x` where {lean}`f` is continuous at $`-x`. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_isSymm [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    {f : V → E} (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f (-x) :=
  fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose hB (τ := fun x : V ↦ x)
    hsymm.eq hf hf' hx

/-- For an alternating nondegenerate complex {lean}`B`, $`\hat{\hat{f}}(x) = f(x)` for the complex
self-dual measure and $`\psi_{\mathbb{C}}`, for {lean}`f` integrable with integrable transform, at
points where {lean}`f` is continuous. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_isAlt [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) (halt : B.IsAlt)
    {f : V → E} (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f x) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f x := by
  have h := fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose hB
    (τ := fun x : V ↦ -x) (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]) hf hf' (x := x)
    (by simpa using hx)
  simpa using h

/-- *Uniqueness of the complex self-dual measure*, as in {name}`eq_selfDualMeasure`. -/
theorem eq_complexSelfDualMeasure [CompleteSpace E] {B : BilinForm ℂ V}
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → E} (hf : Integrable f μ)
    (hf' : Integrable (VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B f) μ) {x : V}
    (hx : ContinuousAt f (-x)) (hfx : f (-x) ≠ 0)
    (h : VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B.flip
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B f) x = f (-x)) :
    μ = B.complexSelfDualMeasure := by
  rw [fourierIntegral_complexTraceChar_flip_eq, fourierIntegral_complexTraceChar_eq] at h
  rw [fourierIntegral_complexTraceChar_eq] at hf'
  exact eq_selfDualMeasure hB.trace_compBilinForm μ hf hf' hx hfx h

omit [BorelSpace V] in
/-- *Changing a complex pairing by {lean}`A`*: the complex self-dual measure of
$`(x, y) \mapsto B(A(x), y)` is $`|\det A|_{\mathbb{C}}^{1 / 2} = |\det A|` times that of {lean}`B`,
where $`|z|_{\mathbb{C}} = |z|^2` is the normalized absolute value of $`\mathbb{C}`. -/
theorem complexSelfDualMeasure_compLeft (B : BilinForm ℂ V) (A : V →ₗ[ℂ] V) :
    (B.compLeft A).complexSelfDualMeasure =
      ((‖LinearMap.det A‖₊ : ℝ≥0) : ℝ≥0∞) • B.complexSelfDualMeasure := by
  have h : (Algebra.trace ℝ ℂ).compBilinForm (B.compLeft A) =
      ((Algebra.trace ℝ ℂ).compBilinForm B).compLeft (A.restrictScalars ℝ) := by
    ext
    simp [compLeft_apply]
  have hsqrt : NNReal.sqrt ‖Complex.normSq (LinearMap.det A)‖₊ = ‖LinearMap.det A‖₊ := by
    ext
    simp [Complex.normSq_eq_norm_sq]
  rw [complexSelfDualMeasure, h, selfDualMeasure_compLeft, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply, hsqrt, complexSelfDualMeasure]

omit [BorelSpace V] in
/-- *Rescaling a complex pairing by {lean}`a`* rescales the complex self-dual measure by
$`|a|_{\mathbb{C}}^{\dim V / 2} = |a|^{\dim V}`. -/
theorem complexSelfDualMeasure_smul (B : BilinForm ℂ V) (a : ℂ) :
    (a • B).complexSelfDualMeasure =
      ((‖a‖₊ ^ Module.finrank ℂ V : ℝ≥0) : ℝ≥0∞) • B.complexSelfDualMeasure := by
  have h : a • B = B.compLeft (a • LinearMap.id) := by
    ext
    simp [compLeft_apply]
  rw [h, complexSelfDualMeasure_compLeft, LinearMap.det_smul, LinearMap.det_id, mul_one,
    nnNorm_pow]

/-- *Twice Lebesgue measure on $`\mathbb{C}` is the self-dual measure of $`(z, w) \mapsto z w`* for
$`\psi_{\mathbb{C}}`. -/
theorem complexSelfDualMeasure_mul :
    complexSelfDualMeasure (LinearMap.mul ℂ ℂ) = (2 : ℝ≥0∞) • volume := by
  have hB : (LinearMap.mul ℂ ℂ).Nondegenerate :=
    ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩
  have := Measure.IsAddHaarMeasure.smul (volume : Measure ℂ) (c := 2) (by simp) (by simp)
  set g : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (b := ((2 * π : ℝ) : ℂ)) (by simp [Real.pi_pos])
  have hg : ⇑g = fun z : ℂ ↦ Complex.exp (-(2 * π) * ‖z‖ ^ 2) := by
    rw [SchwartzMap.coe_gaussian]
    push_cast
    ring_nf
  have hF : VectorFourier.fourierIntegral TauCeti.complexTraceChar ((2 : ℝ≥0∞) • volume)
      (LinearMap.mul ℂ ℂ) g = g := by
    rw [hg]
    exact funext fun w ↦ TauCeti.fourierIntegral_complexTraceChar_gaussian w
  have hgi : Integrable g ((2 : ℝ≥0∞) • volume) := g.integrable.smul_measure (by simp)
  have hflip : LinearMap.BilinForm.flip (LinearMap.mul ℂ ℂ) = LinearMap.mul ℂ ℂ := by
    ext
    simp
  refine (eq_complexSelfDualMeasure hB _ hgi (by rw [hF]; exact hgi) (x := 0)
    g.continuous.continuousAt (by simp [g]) ?_).symm
  rw [hflip, hF, hF, neg_zero]

end Complex

end LinearMap.BilinForm
