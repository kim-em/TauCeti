/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Convolution
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints for the Petersson product on adelic unitary groups

Let $`V` be a hermitian space with an adelic frame of signs $`s` over a CM field $`E`, with adelic
unitary group $`G(s) = G_{\infty}(s) \times G_f`. This file computes adjoints for the Petersson
product $`\langle F, F'\rangle = \int \operatorname{conj}(F) \cdot F' \, d\nu`
({name}`TauCeti.adelicUnitaryGroup.petersson`) over $`\Gamma_V \backslash G(s)`: right convolution
over the real points with an integrable kernel $`k` satisfying
$`k(y^{-1}) = \operatorname{conj}(k(y))`, such as an idempotent kernel, is self-adjoint on bounded
automorphic functions. It uses the adjointness of right translations,
{name}`TauCeti.FramedHermitianSpace.petersson_comp_mul_right`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.BoundedAutomorphicFunction.petersson_comp_mul_right`: for
  bounded automorphic $`F`, $`F'`,
  $`\langle F(\cdot x), F'\rangle = \langle F, F'(\cdot x^{-1})\rangle` over
  $`\Gamma_V \backslash G(s)`.
* {forward}`TauCeti.adelicUnitaryGroup.petersson_infiniteConv_right`: for a finite measure $`\nu`,
  integrable $`k` and bounded continuous $`F`, $`F'`,
  $`\langle F', R(k)F\rangle = \int k(z) \langle F', F(\cdot (z, 1))\rangle \, dz` (Fubini).
* {forward}`TauCeti.FramedHermitianSpace.petersson_infiniteConv_comm`,
  {forward}`TauCeti.FramedHermitianSpace.peterssonForm_boundedAutomorphicInfiniteConv`: for an
  integrable $`k` on $`G_{\infty}(s)` with $`k(y^{-1}) = \operatorname{conj}(k(y))` and an inversion
  invariant measure, $`\langle F, R(k)F'\rangle = \langle R(k)F, F'\rangle` for bounded automorphic
  $`F`, $`F'`. This applies to an idempotent kernel $`e` through the integrability of idempotent
  kernels and the identity $`e(y^{-1}) = \operatorname{conj}(e(y))` for idempotent kernels.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean][RealConvolution], declarations
the source's lemma on integrals against a real convolution, the source's lemma taking a real
convolution out of the right argument of the Petersson product and the source's self-adjointness
lemma for real convolution. Here the measures are parameters, and self-adjointness is stated for
every integrable $`k` with $`k(y^{-1}) = \operatorname{conj}(k(y))`, not only for idempotent
kernels. {forward}`TauCeti.FramedHermitianSpace.BoundedAutomorphicFunction.petersson_comp_mul_right`
corresponds to [`New.Space.IsAutomorphic.petersson_comp_mul_right`][RealConvolution-424] of the
same file; it specializes the general identity of
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson`, which
carries the credit.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[RealConvolution]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean
[RealConvolution-424]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean#L424
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} [MeasurableSpace (adelicUnitaryGroup E s)]

namespace adelicUnitaryGroup

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- *Fubini for the Petersson product*: for a finite measure {lean}`ν` on $`G(s)`, an integrable
{lean}`k` on $`G_{\infty}(s)` and bounded continuous {lean}`F`, {lean}`F'`, the convolution $`R(k)F`
in the right argument may be taken out of the Petersson product:
$`\langle F', R(k)F\rangle = \int k(z) \langle F', F(\cdot (z, 1))\rangle \, d\mu(z)`. -/
theorem petersson_infiniteConv_right [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    {ν : Measure (adelicUnitaryGroup E s)} [IsFiniteMeasure ν]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite μ]
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : Integrable k μ)
    (F F' : adelicUnitaryGroup E s →ᵇ ℂ) :
    petersson ν F' (infiniteConv μ k F) =
      ∫ z, k z * petersson ν F' (fun g ↦ F (g * ofInfinite E s z)) ∂μ := by
  have hint : Integrable (Function.uncurry fun g z ↦
      conj (F' g) * k z * F (g * ofInfinite E s z)) (ν.prod μ) :=
    ((((star F').integrable ν).congr (.of_forall fun g ↦ by simp) :
      Integrable (fun g ↦ conj (F' g)) ν).mul_prod hk).mul_bdd
      (F.continuous.measurable.comp (measurable_fst.mul
        ((continuous_ofInfinite s).measurable.comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun _ ↦ F.norm_coe_le_norm _)
  calc petersson ν F' (infiniteConv μ k F)
      = ∫ g, ∫ z, conj (F' g) * k z * F (g * ofInfinite E s z) ∂μ ∂ν := by
        simp only [petersson_def, infiniteConv_apply, ← integral_const_mul, mul_assoc]
    _ = ∫ z, k z * petersson ν F' (fun g ↦ F (g * ofInfinite E s z)) ∂μ := by
        rw [integral_integral_swap hint]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [petersson_def, ← integral_const_mul, mul_left_comm (k z), mul_assoc]

end adelicUnitaryGroup

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable {V : FramedHermitianSpace E s} [MeasurableMul₂ (adelicUnitaryGroup E s)]
  [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
  [μ.IsMulRightInvariant]
  [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]

/-- Right translation by {lean}`x` is adjoint to right translation by $`x^{-1}` for the Petersson
product over $`\Gamma_V \backslash G(s)` on bounded automorphic functions:
$`\langle F(\cdot x), F'\rangle = \langle F, F'(\cdot x^{-1})\rangle`. This is
{name}`TauCeti.FramedHermitianSpace.petersson_comp_mul_right` for continuous $`\Gamma_V`-invariant
functions. -/
theorem BoundedAutomorphicFunction.petersson_comp_mul_right
    [OpensMeasurableSpace (adelicUnitaryGroup E s)] (F F' : V.BoundedAutomorphicFunction)
    (x : adelicUnitaryGroup E s) :
    petersson (V.rationalPoints.cutoffMeasure μ) (fun g ↦ F (g * x)) F' =
      petersson (V.rationalPoints.cutoffMeasure μ) F (fun g ↦ F' (g * x⁻¹)) :=
  FramedHermitianSpace.petersson_comp_mul_right F.continuous.measurable F'.continuous.measurable
    (fun _ hγ ↦ F.rationalPoint_mul hγ) (fun _ hγ ↦ F'.rationalPoint_mul hγ) x

variable [BorelSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableInv (infiniteAdelicUnitaryGroup E s)] {μ' : Measure (infiniteAdelicUnitaryGroup E s)}
  [SFinite μ'] [μ'.IsInvInvariant] {k : infiniteAdelicUnitaryGroup E s → ℂ}

/-- *Right convolution with a hermitian kernel is self-adjoint* for the Petersson product over
$`\Gamma_V \backslash G(s)`: $`\langle F, R(k)F'\rangle = \langle R(k)F, F'\rangle` for bounded
automorphic {lean}`F`, {lean}`F'` and an integrable {lean}`k` with
$`k(y^{-1}) = \operatorname{conj}(k(y))` for an inversion invariant measure {lean}`μ'` on
$`G_{\infty}(s)`. An idempotent kernel $`e` is such a {lean}`k` (the integrability of idempotent
kernels, the identity $`e(y^{-1}) = \operatorname{conj}(e(y))` for idempotent kernels). -/
theorem petersson_infiniteConv_comm (hk : Integrable k μ') (hk_inv : ∀ y, k y⁻¹ = conj (k y))
    (F F' : V.BoundedAutomorphicFunction) :
    petersson (V.rationalPoints.cutoffMeasure μ) F (infiniteConv μ' k F') =
      petersson (V.rationalPoints.cutoffMeasure μ) (infiniteConv μ' k F) F' := by
  set ν := V.rationalPoints.cutoffMeasure μ with hν
  calc petersson ν F (infiniteConv μ' k F')
      = ∫ y, k y * petersson ν F (fun g ↦ F' (g * ofInfinite E s y)) ∂μ' :=
        petersson_infiniteConv_right hk F'.val F.val
    _ = ∫ y, k y * petersson ν (fun g ↦ F (g * ofInfinite E s y⁻¹)) F' ∂μ' := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [hν, BoundedAutomorphicFunction.petersson_comp_mul_right, map_inv, inv_inv]
    _ = conj (∫ y, k y⁻¹ * petersson ν F' (fun g ↦ F (g * ofInfinite E s y⁻¹)) ∂μ') := by
        rw [← integral_conj]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [map_mul, conj_petersson, hk_inv, Complex.conj_conj]
    _ = conj (∫ y, k y * petersson ν F' (fun g ↦ F (g * ofInfinite E s y)) ∂μ') :=
        congrArg conj (integral_inv_eq_self
          (fun y ↦ k y * petersson ν F' fun g ↦ F (g * ofInfinite E s y)) μ')
    _ = petersson ν (infiniteConv μ' k F) F' := by
        rw [← conj_petersson]
        exact congrArg conj (petersson_infiniteConv_right hk F.val F'.val).symm

/-- $`R(k)` is self-adjoint for {name}`peterssonForm` on bounded automorphic functions, for an
integrable {lean}`k` with $`k(y^{-1}) = \operatorname{conj}(k(y))`, such as an idempotent kernel:
$`\langle F, R(k)F'\rangle = \langle R(k)F, F'\rangle`. -/
theorem peterssonForm_boundedAutomorphicInfiniteConv (hk : Integrable k μ')
    (hk_inv : ∀ y, k y⁻¹ = conj (k y)) (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F
        (V.boundedAutomorphicInfiniteConv hk F') =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ)
        (V.boundedAutomorphicInfiniteConv hk F) F' := by
  have h (G : V.BoundedAutomorphicFunction) :
      ⇑(V.boundedAutomorphicInfiniteConv hk G) = infiniteConv μ' k G :=
    funext (boundedAutomorphicInfiniteConv_apply hk G)
  rw [peterssonForm_apply, peterssonForm_apply, h, h]
  exact petersson_infiniteConv_comm hk hk_inv F F'

end FramedHermitianSpace

end TauCeti
