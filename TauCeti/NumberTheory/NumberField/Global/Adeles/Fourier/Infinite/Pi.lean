/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pairing.SelfDual
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MeasurePi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform on the infinite adeles of $`K^{\iota}`

Let $`K` be a number field with infinite adeles $`K_{\infty}`, standard character $`\psi_{\infty}`
and normalized Haar measure $`\mu_{\infty}`
({forward_lean (ns := TauCeti.GlobalNumberFields)}`infiniteAdeleHaar`), and let $`\iota` be a finite
type. Write $`e` =
{name (full := NumberField.InfiniteAdeleRing.continuousAddEquivMixedSpace)}`InfiniteAdeleRing.continuousAddEquivMixedSpace`
applied to $`K` for the identification of $`K_{\infty}` with the mixed space
$`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, applied in each coordinate of $`K_{\infty}^{\iota}`.

This file extends the one-coordinate transform
{forward_lean (ns := TauCeti.GlobalNumberFields)}`mixedSchwartzFourier` of
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Basic` to the product
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`. The pairing is the orthogonal sum
$`B(u, v) = -\sum_i \langle u_i, T v_i \rangle`
({forward (full := TauCeti.GlobalNumberFields.mixedPiTraceForm)}`mixedPiTraceForm`, built with
{name}`LinearMap.BilinForm.pi`), where $`T = \operatorname{traceToEuclidean}(K)`, so that
$`\psi_{\infty}(-\sum_i x_i y_i) = \mathbf{e}(-B(e(x), e(y)))` for $`x y : K_{\infty}^{\iota}`. Its
self-dual transform {forward (full := TauCeti.GlobalNumberFields.mixedPiFourier)}`mixedPiFourier` is
{name}`LinearMap.BilinForm.fourierTransformCLM` for $`B`. The product of the images of
$`\mu_{\infty}` on the mixed space is the self-dual measure of $`B`
({forward (full := TauCeti.GlobalNumberFields.pi_map_infiniteAdeleHaar_eq_selfDualMeasure)}`pi_map_infiniteAdeleHaar_eq_selfDualMeasure`),
by uniqueness of the self-dual measure ({name}`LinearMap.BilinForm.eq_selfDualMeasure`) and
inversion
{name (full := TauCeti.GlobalNumberFields.mixedSchwartzFourier_mixedSchwartzFourier)}`mixedSchwartzFourier_mixedSchwartzFourier`
for products in the coordinates. So
{forward (full := TauCeti.GlobalNumberFields.mixedPiFourier)}`mixedPiFourier` is an integral on
$`K_{\infty}^{\iota}` against the product of the measures $`\mu_{\infty}`
({forward (full := TauCeti.GlobalNumberFields.integral_pi_infiniteAdeleHaar_eq_mixedPiFourier)}`integral_pi_infiniteAdeleHaar_eq_mixedPiFourier`).

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.mixedPiTraceForm`: the trace pairing on
  $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`.
* {forward}`TauCeti.GlobalNumberFields.mixedPiFourier`: its self-dual transform on Schwartz space.

## Main results

* {forward}`TauCeti.GlobalNumberFields.mixedPiFourier_mixedPiFourier`:
  $`\mathcal{F}(\mathcal{F}(\varphi))(u) = \varphi(-u)`.
* {forward}`TauCeti.GlobalNumberFields.pi_map_infiniteAdeleHaar_eq_selfDualMeasure`,
  {forward}`TauCeti.GlobalNumberFields.mixedPiFourier_apply`: the product of the measures
  $`\mu_{\infty}` on $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}` is self-dual for the
  trace pairing, and {forward (full := TauCeti.GlobalNumberFields.mixedPiFourier)}`mixedPiFourier`
  is the integral against it.
* {forward}`TauCeti.GlobalNumberFields.integral_pi_infiniteAdeleHaar_eq_mixedPiFourier`: the same
  integral read on $`K_{\infty}^{\iota}`.
* {forward}`TauCeti.GlobalNumberFields.integrable_comp_pi_continuousAddEquivMixedSpace`: Schwartz
  functions on $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`, read on $`K_{\infty}^{\iota}`,
  are integrable for the product of the measures $`\mu_{\infty}`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §§2.2, 4.1.
-/

public section
noncomputable section

open MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap
  TauCeti.NumberField.mixedEmbedding

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

open scoped Classical in
variable (K ι) in
/-- *The trace pairing on $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`*, with the sign of
the standard character: the orthogonal sum $`B(u, v) = -\sum_i \langle u_i, T v_i \rangle` of the
forms $`-\langle \cdot, T \cdot \rangle` of the coordinates, where
$`T = \operatorname{traceToEuclidean}(K)`, so that $`\langle u, T v \rangle` is the trace of the
product $`u v` ({name}`infiniteAdeleTrace_mul`). With it,
$`\psi_{\infty}(-\sum_i x_i y_i) = \mathbf{e}(-B(e(x), e(y)))` for $`x y : K_{\infty}^{\iota}` and
$`e` the map {lean}`InfiniteAdeleRing.continuousAddEquivMixedSpace K` applied in each
coordinate. -/
def mixedPiTraceForm : LinearMap.BilinForm ℝ (ι → mixedSpace K) :=
  LinearMap.BilinForm.pi fun _ ↦
    -(mixedInnerBilin K).compl₂ (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K)

open scoped Classical in
@[simp]
theorem mixedPiTraceForm_apply (u v : ι → mixedSpace K) :
    mixedPiTraceForm K ι u v = -∑ i, mixedInner K (u i) (traceToEuclidean K (v i)) := by
  simp [mixedPiTraceForm, mixedInnerBilin_apply]

open scoped Classical in
/-- The trace pairing is symmetric. -/
theorem mixedPiTraceForm_isSymm : (mixedPiTraceForm K ι).IsSymm :=
  LinearMap.BilinForm.isSymm_pi_iff.2 fun _ ↦ ⟨fun u v ↦ by
    simp [mixedInnerBilin_apply, mixedInner_traceToEuclidean_comm u]⟩

open scoped Classical in
/-- The trace pairing is nondegenerate: in each coordinate,
$`-\langle u, T(T^{-1} u) \rangle = -\langle u, u \rangle`. -/
theorem mixedPiTraceForm_nondegenerate : (mixedPiTraceForm K ι).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_pi_iff.2 fun i ↦ ?_
  refine ((LinearMap.BilinForm.isSymm_pi_iff.1 (mixedPiTraceForm_isSymm (K := K) (ι := ι))
    i).isRefl.nondegenerate_iff_separatingLeft).2 fun u hu ↦ ?_
  have h : mixedInner K u u = 0 := by
    simpa [mixedInnerBilin_apply] using hu ((traceToEuclidean K).symm u)
  by_contra hu0
  exact (mixedInner_self_pos K hu0).ne' h

open scoped Classical in
variable (K ι) in
/-- *The archimedean transform in the coordinates*: the transform
$`\varphi \mapsto (v \mapsto \int \mathbf{e}(-B(u, v)) \varphi(u) \, du)` of Schwartz functions on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}` for the trace pairing
$`B = \operatorname{mixedPiTraceForm}(K, \iota)` and its self-dual measure. That measure is the
product of the images of the measures $`\mu_{\infty}` on the mixed space
({forward}`pi_map_infiniteAdeleHaar_eq_selfDualMeasure`), so the transform is an integral on the
mixed space ({forward}`mixedPiFourier_apply`) and on $`K_{\infty}^{\iota}`
({forward}`integral_pi_infiniteAdeleHaar_eq_mixedPiFourier`). -/
def mixedPiFourier : 𝓢(ι → mixedSpace K, ℂ) →L[ℂ] 𝓢(ι → mixedSpace K, ℂ) :=
  LinearMap.BilinForm.fourierTransformCLM (mixedPiTraceForm_nondegenerate (K := K) (ι := ι))

open scoped Classical in
/-- *Fourier inversion for {name}`mixedPiFourier`*:
$`\mathcal{F}(\mathcal{F}(\varphi))(u) = \varphi(-u)`, since the trace pairing is symmetric. -/
theorem mixedPiFourier_mixedPiFourier (φ : 𝓢(ι → mixedSpace K, ℂ)) (u : ι → mixedSpace K) :
    mixedPiFourier K ι (mixedPiFourier K ι φ) u = φ (-u) :=
  LinearMap.BilinForm.fourierTransformCLM_fourierTransformCLM mixedPiTraceForm_nondegenerate
    (τ := id)
    (mixedPiTraceForm_isSymm (K := K) (ι := ι)).eq φ u

open scoped Classical in
private instance : ((infiniteAdeleHaar K).map eMixed).IsAddHaarMeasure :=
  ContinuousAddEquiv.isAddHaarMeasure_map _ _

open scoped Classical in
private theorem measurePreserving_mixedHaar :
    MeasurePreserving eMixed (infiniteAdeleHaar K) ((infiniteAdeleHaar K).map eMixed) :=
  ⟨(eMixed).continuous.measurable, rfl⟩

open scoped Classical in
private instance : (Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed).IsAddHaarMeasure :=
  have : MeasurableAdd (mixedSpace K) := inferInstance
  Measure.pi.isAddHaarMeasure _

open scoped Classical in
/-- Reading $`K_{\infty}^{\iota}` in the mixed space carries the product of the measures
$`\mu_{\infty}` to the product of their images on the mixed space. -/
private theorem measurePreserving_pi_mixedHaar :
    MeasurePreserving (fun (x : ι → InfiniteAdeleRing K) i ↦ eMixed (x i))
      (Measure.pi fun _ : ι ↦ infiniteAdeleHaar K)
      (Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed) :=
  measurePreserving_pi _ _ fun _ ↦ measurePreserving_mixedHaar

omit [Fintype ι] in
private theorem measurableEmbedding_pi_eMixed [Finite ι] :
    MeasurableEmbedding fun (x : ι → InfiniteAdeleRing K) i ↦ eMixed (x i) :=
  (Homeomorph.piCongrRight fun _ : ι ↦ (eMixed).toHomeomorph).measurableEmbedding

open scoped Classical in
/-- The transform for the trace pairing and the product measure of a product of Schwartz functions
in the coordinates is the product of the transforms {name}`mixedSchwartzFourier`. -/
private theorem fourierIntegral_pi_mixedHaar_prod (φ : ι → 𝓢(mixedSpace K, ℂ))
    (v : ι → mixedSpace K) :
    VectorFourier.fourierIntegral Real.fourierChar
        (Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed)
        (mixedPiTraceForm K ι) (fun u ↦ ∏ i, φ i (u i)) v =
      ∏ i, mixedSchwartzFourier K (φ i) (v i) := by
  simp only [VectorFourier.fourierIntegral, mixedPiTraceForm_apply, neg_neg,
    AddChar.map_sum_eq_prod, mixedSchwartzFourier_eq_integral]
  rw [← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Circle.coe_prod]

open scoped Classical in
/-- *The product of the measures $`\mu_{\infty}` is self-dual for the trace pairing*: the product
over {lean}`ι` of the images of $`\mu_{\infty}` on the mixed space is the self-dual measure of
{lean}`mixedPiTraceForm K ι`, by uniqueness of the self-dual measure and inversion for a product in
the coordinates. -/
theorem pi_map_infiniteAdeleHaar_eq_selfDualMeasure :
    Measure.pi (fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed) =
      (mixedPiTraceForm K ι).selfDualMeasure := by
  obtain ⟨φ, hφ⟩ := exists_apply_zero_ne_zero (mixedSpace K)
  have hflip : (mixedPiTraceForm K ι).flip = mixedPiTraceForm K ι :=
    LinearMap.BilinForm.isSymm_iff_flip.1 mixedPiTraceForm_isSymm
  have hF := funext (fourierIntegral_pi_mixedHaar_prod (K := K) (ι := ι) fun _ ↦ φ)
  refine LinearMap.BilinForm.eq_selfDualMeasure (mixedPiTraceForm_nondegenerate (K := K) (ι := ι))
    _ (f := fun u ↦ ∏ i, φ (u i)) (x := 0) (Integrable.fintype_prod fun _ ↦ φ.integrable) ?_
    (continuous_finsetProd _ fun i _ ↦ φ.continuous.comp (continuous_apply i)).continuousAt ?_ ?_
  · rw [hF]
    exact Integrable.fintype_prod fun _ ↦ (mixedSchwartzFourier K φ).integrable
  · simp only [neg_zero, Pi.zero_apply]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ hφ
  · rw [hF, hflip, fourierIntegral_pi_mixedHaar_prod]
    simp [mixedSchwartzFourier_mixedSchwartzFourier]

open scoped Classical in
/-- *{name}`mixedPiFourier` as an integral on the mixed space*:
$`\operatorname{mixedPiFourier}(K, \iota, \varphi, v) = \int \mathbf{e}(\sum_i \langle u_i, T v_i \rangle) \varphi(u) \, du`
for $`T = \operatorname{traceToEuclidean}(K)` and $`du` the product of the images of $`\mu_{\infty}`
on the mixed space. -/
theorem mixedPiFourier_apply (φ : 𝓢(ι → mixedSpace K, ℂ)) (v : ι → mixedSpace K) :
    mixedPiFourier K ι φ v =
      ∫ u, Real.fourierChar (∑ i, mixedInner K (u i) (traceToEuclidean K (v i))) • φ u
        ∂Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed := by
  rw [mixedPiFourier,
    LinearMap.BilinForm.coe_fourierTransformCLM (mixedPiTraceForm_nondegenerate (K := K) (ι := ι)),
    ← pi_map_infiniteAdeleHaar_eq_selfDualMeasure, VectorFourier.fourierIntegral]
  simp only [mixedPiTraceForm_apply, neg_neg]

open scoped Classical in
/-- *The transform on $`K_{\infty}^{\iota}`*: for {lean}`φ` Schwartz on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}` and $`y : K_{\infty}^{\iota}`, the integral
over $`x : K_{\infty}^{\iota}` of $`\psi_{\infty}(-\sum_i x_i y_i) \varphi(e(x))` for the product of
the measures $`\mu_{\infty}` is {lean}`mixedPiFourier K ι φ` evaluated at $`e(y)`, where $`e` =
{name (full := NumberField.InfiniteAdeleRing.continuousAddEquivMixedSpace)}`InfiniteAdeleRing.continuousAddEquivMixedSpace`
applied to $`K` is applied in each coordinate. -/
theorem integral_pi_infiniteAdeleHaar_eq_mixedPiFourier (φ : 𝓢(ι → mixedSpace K, ℂ))
    (y : ι → InfiniteAdeleRing K) :
    ∫ x, (∏ i, infiniteAdeleAddChar K (-(x i * y i))) • φ (fun i ↦ eMixed (x i))
        ∂Measure.pi (fun _ : ι ↦ infiniteAdeleHaar K) =
      mixedPiFourier K ι φ (fun i ↦ eMixed (y i)) := by
  rw [mixedPiFourier_apply,
    ← measurePreserving_pi_mixedHaar.integral_comp measurableEmbedding_pi_eMixed]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [infiniteAdeleAddChar_neg_mul, AddChar.map_sum_eq_prod]

open scoped Classical in
/-- A Schwartz function {lean}`φ` on $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`, read on
$`K_{\infty}^{\iota}` as $`\varphi \circ e` with $`e` =
{name (full := NumberField.InfiniteAdeleRing.continuousAddEquivMixedSpace)}`InfiniteAdeleRing.continuousAddEquivMixedSpace`
applied to $`K` in each coordinate, is integrable for the product of the measures $`\mu_{\infty}`.
-/
theorem integrable_comp_pi_continuousAddEquivMixedSpace (φ : 𝓢(ι → mixedSpace K, ℂ)) :
    Integrable (fun a : ι → InfiniteAdeleRing K ↦ φ fun i ↦ eMixed (a i))
      (Measure.pi fun _ : ι ↦ infiniteAdeleHaar K) :=
  (measurePreserving_pi_mixedHaar.integrable_comp_emb measurableEmbedding_pi_eMixed).2
    φ.integrable

end TauCeti.GlobalNumberFields
