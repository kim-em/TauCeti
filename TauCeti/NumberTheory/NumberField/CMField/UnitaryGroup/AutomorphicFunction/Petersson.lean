/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Petersson product on adelic unitary groups

Let $`V` be a hermitian space with an adelic frame of signs $`s` over a CM field $`E`, with adelic
unitary group $`G(s) = G_{\infty}(s) \times G_f`. This file defines the Petersson product of
functions on $`G(s)` and the sesquilinear form it defines on bounded automorphic functions.

$`G(s)` carries no distinguished measure here, so the measure is a parameter: a measure $`\nu` on
$`G(s)`, meant to be the quotient measure of $`\Gamma_V \backslash G(s)` (the cutoff measure
{name}`MeasureTheory.Measure.cutoffMeasure` of the counting measure on the rational points and a
Haar measure on $`G(s)`).

## Main definitions

* {forward}`TauCeti.adelicUnitaryGroup.petersson` applied to ν, F and F': the Petersson product
  $`\int \overline{F} \cdot F' \, d\nu`, and {forward}`TauCeti.FramedHermitianSpace.peterssonForm`
  applied to V and ν, the sesquilinear form it defines on bounded automorphic functions when $`\nu`
  is finite.

## Main results

* {forward}`TauCeti.adelicUnitaryGroup.conj_petersson`,
  {forward}`TauCeti.adelicUnitaryGroup.petersson_self`: the Petersson product is conjugate symmetric
  and $`\langle F, F\rangle = \int \|F\|^2`.
* {forward}`TauCeti.FramedHermitianSpace.peterssonForm_self_eq_zero_iff`: for finite $`\nu`,
  $`\langle F, F\rangle = 0` exactly when $`F` vanishes $`\nu`-almost everywhere.
* {forward}`TauCeti.FramedHermitianSpace.peterssonForm_boundedAutomorphicRepresentation`: right
  translation by $`G_f` preserves the Petersson product over $`\Gamma_V \backslash G(s)`, for the
  cutoff measure $`\operatorname{cutoffMeasure}_{\Gamma_V}(\mu)` of a right invariant, left
  $`\Gamma_V`-invariant $`\mu` with an orbit cutoff, when the cutoff measure is finite.
* {forward}`TauCeti.FramedHermitianSpace.petersson_comp_mul_right`: for measurable $`F`, $`F'`
  invariant under left multiplication by $`\Gamma_V` and $`x \in G(s)`,
  $`\langle F(\cdot x), F'\rangle = \langle F, F'(\cdot x^{-1})\rangle` for the same cutoff measure:
  right translation by $`x` is adjoint to right translation by $`x^{-1}`.

## Attribution

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
[src/Lib/Adelic/AutomorphicForms/Basic.lean][Basic] (the source's Petersson product definition),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0). Here the measure is
a parameter.

{forward}`TauCeti.FramedHermitianSpace.petersson_comp_mul_right` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean][RealConvolution], declarations
the source's lemma on integrals of right translates and the source's lemma on Petersson products of
right translates of automorphic functions. Here translation invariance over
$`\Gamma_V \backslash G(s)` is {name}`MeasureTheory.identDistrib_cutoffMeasure_mul_right`.

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/Basic.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[RealConvolution]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

namespace adelicUnitaryGroup

variable [MeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))

/-- The *Petersson product* $`\langle F, F'\rangle = \int \overline{F(g)} \cdot F'(g) \, d\nu(g)` of
two functions on $`G(s)` for a measure {lean}`ν` on $`G(s)`. For left $`\Gamma_V`-invariant
{lean}`F` and {lean}`F'` and the quotient measure {lean}`ν` of $`\Gamma_V \backslash G(s)`, it is
the Petersson product of automorphic functions. -/
def petersson (F F' : adelicUnitaryGroup E s → ℂ) : ℂ :=
  ∫ g, conj (F g) * F' g ∂ν

theorem petersson_def (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson ν F F' = ∫ g, conj (F g) * F' g ∂ν :=
  (rfl)

/-- The Petersson product is conjugate symmetric:
{lean}`conj (petersson ν F F') = petersson ν F' F`. -/
theorem conj_petersson (F F' : adelicUnitaryGroup E s → ℂ) :
    conj (petersson ν F F') = petersson ν F' F := by
  simp only [petersson_def, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]

/-- The Petersson product is additive in the first argument when both integrands are
integrable. -/
theorem petersson_add_left {F₁ F₂ F' : adelicUnitaryGroup E s → ℂ}
    (h₁ : Integrable (fun g ↦ conj (F₁ g) * F' g) ν)
    (h₂ : Integrable (fun g ↦ conj (F₂ g) * F' g) ν) :
    petersson ν (F₁ + F₂) F' = petersson ν F₁ F' + petersson ν F₂ F' := by
  simp only [petersson_def, Pi.add_apply, map_add, add_mul]
  exact integral_add h₁ h₂

/-- The Petersson product is additive in the second argument when both integrands are
integrable. -/
theorem petersson_add_right {F F₁ F₂ : adelicUnitaryGroup E s → ℂ}
    (h₁ : Integrable (fun g ↦ conj (F g) * F₁ g) ν)
    (h₂ : Integrable (fun g ↦ conj (F g) * F₂ g) ν) :
    petersson ν F (F₁ + F₂) = petersson ν F F₁ + petersson ν F F₂ := by
  simp only [petersson_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- The Petersson product is conjugate homogeneous in the first argument:
{lean}`petersson ν (c • F) F' = conj c * petersson ν F F'`. -/
theorem petersson_smul_left (c : ℂ) (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson ν (c • F) F' = conj c * petersson ν F F' := by
  simp only [petersson_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, integral_const_mul]

/-- The Petersson product is homogeneous in the second argument:
$`\langle F, c F'\rangle = c \langle F, F'\rangle`. -/
theorem petersson_smul_right (c : ℂ) (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson ν F (c • F') = c * petersson ν F F' := by
  simp only [petersson_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- The Petersson product of a function with itself is $`\int \|F\|^2`. -/
theorem petersson_self (F : adelicUnitaryGroup E s → ℂ) :
    petersson ν F F = ((∫ g, ‖F g‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  simp only [petersson_def, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- The Petersson product of a function with itself has nonnegative real part. -/
theorem re_petersson_self_nonneg (F : adelicUnitaryGroup E s → ℂ) :
    0 ≤ (petersson ν F F).re := by
  rw [petersson_self, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ by positivity

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
  [OpensMeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
  [IsFiniteMeasure ν]

/-- For bounded automorphic {lean}`F` and {lean}`F'` and a finite measure {lean}`ν`, the integrand
$`\operatorname{conj}(F) \cdot F'` of the Petersson product is integrable. -/
theorem integrable_conj_mul (F F' : V.BoundedAutomorphicFunction) :
    Integrable (fun g ↦ conj (F g) * F' g) ν :=
  ((star F.val * F'.val).integrable ν).congr (.of_forall fun g ↦ by simp)

/-- The *Petersson product* on bounded automorphic functions for a finite measure {lean}`ν` on
$`G(s)`, as a sesquilinear form: conjugate linear in the first and linear in the second
argument. -/
def peterssonForm : V.BoundedAutomorphicFunction →ₗ⋆[ℂ] V.BoundedAutomorphicFunction →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun F F' ↦ adelicUnitaryGroup.petersson ν F F')
    (fun F₁ F₂ F' ↦ by
      rw [Submodule.coe_add, FunLike.coe_add]
      exact adelicUnitaryGroup.petersson_add_left ν (V.integrable_conj_mul ν F₁ F')
        (V.integrable_conj_mul ν F₂ F'))
    (fun c F F' ↦ by
      rw [Submodule.coe_smul, FunLike.coe_smul]
      exact adelicUnitaryGroup.petersson_smul_left ν c _ _)
    (fun F F₁ F₂ ↦ by
      rw [Submodule.coe_add, FunLike.coe_add]
      exact adelicUnitaryGroup.petersson_add_right ν (V.integrable_conj_mul ν F F₁)
        (V.integrable_conj_mul ν F F₂))
    (fun c F F' ↦ by
      rw [Submodule.coe_smul, FunLike.coe_smul]
      exact adelicUnitaryGroup.petersson_smul_right ν c _ _)

variable {V ν}

@[simp]
theorem peterssonForm_apply (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm ν F F' = adelicUnitaryGroup.petersson ν F F' :=
  (rfl)

/-- For a finite measure {lean}`ν`, the Petersson product of a bounded automorphic function
{lean}`F` with itself vanishes exactly when {lean}`F` vanishes {lean}`ν`-almost everywhere. -/
theorem peterssonForm_self_eq_zero_iff (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm ν F F = 0 ↔ (F : adelicUnitaryGroup E s → ℂ) =ᵐ[ν] 0 := by
  have hint : Integrable (fun g ↦ ‖F g‖ ^ 2) ν :=
    (V.integrable_conj_mul ν F F).norm.congr
      (Filter.Eventually.of_forall fun g ↦ by simp only [norm_mul, Complex.norm_conj, sq])
  rw [peterssonForm_apply, adelicUnitaryGroup.petersson_self, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint]
  simp [Filter.EventuallyEq]

-- `Γ_V` is countable with measurable singletons, so inversion on it is measurable. These are
-- stated directly, since instance search reaches them only slowly.
attribute [local instance] OpensMeasurableSpace.toMeasurableSingletonClass

omit [IsFiniteMeasure ν] in
private theorem measurableInv_rationalPoints [Countable V.rationalPoints] :
    MeasurableInv V.rationalPoints :=
  ⟨measurable_of_countable _⟩

attribute [local instance] measurableInv_rationalPoints

/-- Right translation by $`G_f` preserves the Petersson product over $`\Gamma_V \backslash G(s)`:
the product taken against $`\nu = \operatorname{cutoffMeasure}_{\Gamma_V}(\mu)`
({name}`Subgroup.cutoffMeasure`), the measure computing integrals over $`\Gamma_V \backslash G(s)`,
for a right invariant {lean}`μ` on $`G(s)` such that $`\nu` is finite. -/
theorem peterssonForm_boundedAutomorphicRepresentation [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] (a : finiteAdelicUnitaryGroup E ι)
    (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) (V.boundedAutomorphicRepresentation a F)
      (V.boundedAutomorphicRepresentation a F') =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F' := by
  simp only [peterssonForm_apply, adelicUnitaryGroup.petersson_def,
    coe_boundedAutomorphicRepresentation_apply, rightRegular_apply]
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  refine (identDistrib_cutoffMeasure_mul_right (adelicUnitaryGroup.ofFinite E s a)
    (by fun_prop : Measurable fun g ↦ conj (F g) * F' g) fun γ g ↦ ?_).integral_eq
  simp only [Subgroup.smul_def, smul_eq_mul, F.rationalPoint_mul γ.property,
    F'.rationalPoint_mul γ.property]

/-- Right translation by {lean}`x` is adjoint to right translation by $`x^{-1}` for the Petersson
product over $`\Gamma_V \backslash G(s)`:
$`\langle F(\cdot x), F'\rangle = \langle F, F'(\cdot x^{-1})\rangle` for measurable {lean}`F`,
{lean}`F'` invariant under left multiplication by $`\Gamma_V`, the product taken against
$`\operatorname{cutoffMeasure}_{\Gamma_V}(\mu)` for a right invariant {lean}`μ` on $`G(s)`. No
integrability is assumed: the Petersson product is a Bochner integral, and the two integrands have
the same law. -/
theorem petersson_comp_mul_right [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    {F F' : adelicUnitaryGroup E s → ℂ} (hF : Measurable F) (hF' : Measurable F')
    (hF_inv : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (hF'_inv : ∀ γ ∈ V.rationalPoints, ∀ g, F' (γ * g) = F' g) (x : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.petersson (V.rationalPoints.cutoffMeasure μ) (fun g ↦ F (g * x)) F' =
      adelicUnitaryGroup.petersson (V.rationalPoints.cutoffMeasure μ) F
        (fun g ↦ F' (g * x⁻¹)) := by
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have hinv (γ : V.rationalPoints) (g : adelicUnitaryGroup E s) :
      conj (F (γ • g)) * F' (γ • g * x⁻¹) = conj (F g) * F' (g * x⁻¹) := by
    simp only [Subgroup.smul_def, smul_eq_mul, mul_assoc, hF_inv _ γ.property,
      hF'_inv _ γ.property]
  simpa only [adelicUnitaryGroup.petersson_def, mul_inv_cancel_right] using
    (identDistrib_cutoffMeasure_mul_right x
      (by fun_prop : Measurable fun g ↦ conj (F g) * F' (g * x⁻¹)) hinv).integral_eq

end FramedHermitianSpace

end TauCeti
