/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pairing.PartialFourier
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Pi

import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import scripts.DocRoles

set_option doc.verso true

/-!
# The partial Fourier transform on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota \oplus \kappa}`

Let $`K` be a number field and $`\iota`, $`\kappa` finite types. Read
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota \oplus \kappa}` as
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota} \times (\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\kappa}`
through {name}`ContinuousLinearEquiv.sumPiEquivProdPi`, writing {forward_lean}`Sum.elim u v` for the
point with coordinates $`u` on $`\iota` and $`v` on $`\kappa`. This file defines the partial
transform in the $`\kappa` coordinates for the trace pairing
({forward (full := TauCeti.GlobalNumberFields.mixedPiPartialFourier)}`mixedPiPartialFourier`):
{name}`LinearMap.BilinForm.schwartzPartialFourierSnd` for
$`\operatorname{mixedPiTraceForm}(K, \kappa)`, whose self-dual measure is the product of the images
of the measures $`\mu_{\infty}`
({name (full := TauCeti.GlobalNumberFields.pi_map_infiniteAdeleHaar_eq_selfDualMeasure)}`pi_map_infiniteAdeleHaar_eq_selfDualMeasure`).
At $`(u, v)` it is the transform {forward_lean (ns := TauCeti.GlobalNumberFields)}`mixedPiFourier`
of the fibre $`w \mapsto \varphi (u, w)`
({forward (full := TauCeti.GlobalNumberFields.mixedPiSliceRight)}`mixedPiSliceRight`) at $`v`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.mixedPiSliceRight`: the fibre $`w \mapsto \varphi (u, w)` of
  a Schwartz function on $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota \oplus \kappa}`, as a
  Schwartz function on $`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\kappa}`.
* {forward}`TauCeti.GlobalNumberFields.mixedPiPartialFourier`: the partial transform in the
  $`\kappa` coordinates.

## Main results

* {forward}`TauCeti.GlobalNumberFields.mixedPiPartialFourier_sumElim`: the partial transform as an
  integral.
* {forward}`TauCeti.GlobalNumberFields.mixedPiPartialFourier_sumElim_eq_mixedPiFourier`: the fibres
  of the partial transform are the transforms of the fibres.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
-/

public section
noncomputable section

open MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap
  TauCeti.NumberField.mixedEmbedding

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

local notation "eSum" => ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ fun _ ↦ mixedSpace K

omit [NumberField K] [Fintype ι] [Fintype κ] in
/-- The inverse of {name}`ContinuousLinearEquiv.sumPiEquivProdPi` is {name}`Sum.elim`. Mathlib's
inverse is {name}`Sum.rec`, which is {name}`Sum.elim` by definition. -/
private theorem sumPiEquivProdPi_symm_apply (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    (eSum).symm (u, v) = Sum.elim u v :=
  (rfl)

omit [NumberField K] [Fintype ι] [Fintype κ] in
private theorem sumPiEquivProdPi_sumElim (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    eSum (Sum.elim u v) = (u, v) := by
  rw [← sumPiEquivProdPi_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

open scoped Classical in
variable (K ι κ) in
/-- *The fibre through {lean}`u`* of a Schwartz function $`\varphi` on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota \oplus \kappa}`: the Schwartz function
$`w \mapsto \varphi(\operatorname{Sum.elim}(u, w))` on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\kappa}`. -/
def mixedPiSliceRight (u : ι → mixedSpace K) :
    𝓢(ι ⊕ κ → mixedSpace K, ℂ) →L[ℂ] 𝓢(κ → mixedSpace K, ℂ) :=
  sliceRightCLM ℂ u ∘L compCLMOfContinuousLinearEquiv ℂ (eSum).symm

open scoped Classical in
@[simp]
theorem mixedPiSliceRight_apply (u : ι → mixedSpace K) (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (w : κ → mixedSpace K) :
    mixedPiSliceRight K ι κ u φ w = φ (Sum.elim u w) := by
  rw [mixedPiSliceRight, ContinuousLinearMap.comp_apply, sliceRightCLM_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sumPiEquivProdPi_symm_apply]

open scoped Classical in
variable (K ι κ) in
/-- *The archimedean partial transform in the {lean}`κ` coordinates*:
{name}`LinearMap.BilinForm.schwartzPartialFourierSnd` for the trace pairing
{lean}`mixedPiTraceForm K κ`, read on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota \oplus \kappa}` through
{name}`ContinuousLinearEquiv.sumPiEquivProdPi`. At $`(u, v)` it is the transform
{lean}`mixedPiFourier K κ` of the fibre $`w \mapsto \varphi (u, w)` at $`v`
({forward}`mixedPiPartialFourier_sumElim_eq_mixedPiFourier`). -/
def mixedPiPartialFourier : 𝓢(ι ⊕ κ → mixedSpace K, ℂ) →L[ℂ] 𝓢(ι ⊕ κ → mixedSpace K, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ eSum ∘L (mixedPiTraceForm K κ).schwartzPartialFourierSnd ∘L
    compCLMOfContinuousLinearEquiv ℂ (eSum).symm

open scoped Classical in
/-- *{name}`mixedPiPartialFourier` as an integral*: at $`(u, v)` it is
$`\int \mathbf{e}\left(\sum_k \langle w_k, T v_k \rangle\right) \varphi(u, w) \, dw` for
$`T = \operatorname{traceToEuclidean}(K)` and $`dw` the product of the images of the measures
$`\mu_{\infty}` on the mixed space, as {name}`mixedPiFourier_apply` is for {name}`mixedPiFourier`.
-/
theorem mixedPiPartialFourier_sumElim (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    mixedPiPartialFourier K ι κ φ (Sum.elim u v) =
      ∫ w, Real.fourierChar (∑ k, mixedInner K (w k) (traceToEuclidean K (v k))) •
        φ (Sum.elim u w) ∂Measure.pi fun _ : κ ↦ (infiniteAdeleHaar K).map eMixed := by
  rw [mixedPiPartialFourier, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sumPiEquivProdPi_sumElim,
    LinearMap.BilinForm.coe_schwartzPartialFourierSnd, LinearMap.BilinForm.partialFourierSnd_apply,
    ← pi_map_infiniteAdeleHaar_eq_selfDualMeasure]
  simp only [VectorFourier.fourierIntegral, mixedPiTraceForm_apply, neg_neg,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sumPiEquivProdPi_symm_apply]

open scoped Classical in
/-- *The fibres of the partial transform are the transforms of the fibres*: at $`(u, v)` the
partial transform is {lean}`mixedPiFourier K κ` of the fibre through {lean}`u`, at {lean}`v`. -/
theorem mixedPiPartialFourier_sumElim_eq_mixedPiFourier (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    mixedPiPartialFourier K ι κ φ (Sum.elim u v) =
      mixedPiFourier K κ (mixedPiSliceRight K ι κ u φ) v := by
  simp only [mixedPiFourier_apply, mixedPiPartialFourier_sumElim, mixedPiSliceRight_apply]

end TauCeti.GlobalNumberFields
