/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tempered distributions under linear changes of variables

Let $`e` be a continuous linear automorphism of a finite-dimensional real normed space $`E`. A
tempered distribution $`T` pulls back along $`e` to the tempered distribution

$`(e^* T)(f) = |\det e|^{-1} T(f \circ e^{-1})`

({forward}`TemperedDistribution.compCLMOfContinuousLinearEquiv`), the case of a linear map of the
pullback {name}`TemperedDistribution.compCLM` along a change of variables. On the distribution of a
Schwartz function $`u` it is the distribution of $`u \circ e`, and on the distribution of an $`L^p`
function $`u` it is the distribution of the $`L^p` function $`u \circ e`, of norm
$`|\det e|^{-1/p} \|u\|_p`, for every additive Haar measure.

When $`E` is an inner product space, the Fourier transform turns $`e` into the adjoint
$`(e^{-1})^\dagger` of its inverse acting on the frequencies,
$`\mathcal{F}(e^* T) = |\det e|^{-1} ((e^{-1})^\dagger)^* (\mathcal{F} T)`, as it does for functions
({name}`ContinuousLinearEquiv.fourier_comp`). Hence $`e^*` carries the Fourier multiplier with
symbol $`g \circ e^\dagger` to the one with symbol $`g`:
$`T_g(e^* T) = e^*(T_{g \circ e^\dagger} T)`. For the dilation $`e = c \cdot id`, $`e^\dagger = e`,
so dilating a distribution dilates the symbols of the Fourier multipliers applied to it; this is how
dyadic dilations shift Littlewood–Paley blocks.

When $`A` is a linear isometry, $`|\det A| = 1` and the pullback is
$`(A^* T)(f) = T(f \circ A^{-1})`. It then commutes with the Fourier transform, since the Fourier
transform of $`u \circ A` is $`\mathcal{F} u \circ A`. Hence it carries the Fourier multiplier with
symbol $`g` to the one with symbol $`g \circ A`, so commutes with every Fourier multiplier whose
symbol is invariant under $`A`, in particular with the Bessel potentials $`J^s`, whose symbol
$`(1 + \|\xi\|^2)^{s / 2}` only depends on $`\|\xi\|`. Since $`A` preserves Lebesgue measure, the
pullback of an $`L^p` function is the $`L^p` function $`u \circ A`, of the same norm. Together these
say that $`A^*` preserves every Bessel-potential space $`H^{s,p}`; the resulting isometries of
$`H^{s,p}` are built in {module -checked}`TauCeti.Analysis.Sobolev.BesselPotential.LinearIsometry`.
The main example is the reflection $`x \mapsto -x`, which relates the bilinear pairings of Schwartz
functions on the Fourier side and on the space side.

## Main declarations

* {forward}`TemperedDistribution.compCLMOfContinuousLinearEquiv` applied to $`e`: the pullback
  $`T \mapsto e^* T`, the case {forward}`TemperedDistribution.compCLM_toEquiv` of
  {name}`TemperedDistribution.compCLM`, with
  {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_apply_apply)}`compCLMOfContinuousLinearEquiv_apply_apply`,
  its value on Schwartz functions
  {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM)}`compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM`,
  and functoriality
  {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_trans)}`compCLMOfContinuousLinearEquiv_trans`,
  {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_refl)}`compCLMOfContinuousLinearEquiv_refl`
  and
  {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_symm_apply_apply)}`compCLMOfContinuousLinearEquiv_symm_apply_apply`,
  {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_apply_symm_apply)}`compCLMOfContinuousLinearEquiv_apply_symm_apply`,
  its interaction
  {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_smulLeftCLM)}`compCLMOfContinuousLinearEquiv_smulLeftCLM`
  with multiplication by a function, and the chain rule
  {forward (full := TemperedDistribution.lineDerivOp_compCLMOfContinuousLinearEquiv)}`lineDerivOp_compCLMOfContinuousLinearEquiv`:
  $`\partial_v (e^* T) = e^*(\partial_{e v} T)`.
* {forward}`TemperedDistribution.isVanishingOn_compCLMOfContinuousLinearEquiv`: if $`T` vanishes on
  $`s`, then $`e^* T` vanishes on $`e^{-1} s`.
* {forward (full := TemperedDistribution.exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq)}`exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq`:
  on $`L^p`, the pullback is the precomposition $`u \mapsto u \circ e`, of norm
  $`|\det e|^{-1/p} \|u\|_p`, which is $`|c|^{-n/p} \|u\|_p` for a dilation $`e = c \cdot id` in
  dimension $`n`
  ({forward (full := TemperedDistribution.exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul)}`exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul`);
  for a dyadic dilation $`e = 2^m \cdot id` the weighted norms satisfy
  $`2^{js} \|u \circ e\|_p = 2^{m(s - n/p)} (2^{ks} \|u\|_p)` when $`j = k + m`
  ({forward (full := TemperedDistribution.exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_two_rpow_mul_norm_eq)}`exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_two_rpow_mul_norm_eq`).
* {forward}`TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv_eq_smul` and
  {forward}`TemperedDistribution.fourierInv_compCLMOfContinuousLinearEquiv_eq_smul`: the Fourier
  transform and its inverse of $`e^* T` are $`|\det e|^{-1} ((e^{-1})^\dagger)^*` applied to those
  of $`T`.
* {forward}`TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq`:
  $`T_g(e^* T) = e^*(T_{g \circ e^\dagger} T)`, and for a dilation $`e = c \cdot id`,
  {forward}`TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul`:
  $`T_g(e^* T) = e^*(T_{g(c\,\cdot)} T)`.
* {forward}`TemperedDistribution.isVanishingOn_fourier_compCLMOfContinuousLinearEquiv_of_eq_smul`:
  for a dilation $`e = c \cdot id`, $`c > 0`, a spectrum in the closed ball of radius $`\rho`
  becomes one in the closed ball of radius $`c \rho`.
* {forward}`TemperedDistribution.compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply`:
  for a linear isometry, $`(A^* T)(f) = T(f \circ A^{-1})`.
* {forward}`TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv` and
  {forward}`TemperedDistribution.fourierInv_compCLMOfContinuousLinearEquiv`: the Fourier transform
  and its inverse commute with $`A^*`.
* {forward}`TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv`: $`A^*`
  carries the Fourier multiplier with symbol $`g` to the one with symbol $`g \circ A`, so it
  commutes with every Fourier multiplier with an $`A`-invariant symbol, and in particular
  {forward}`TemperedDistribution.besselPotential_compCLMOfContinuousLinearEquiv`: every Bessel
  potential.
* {forward (full := TemperedDistribution.compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_compMeasurePreserving)}`compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_compMeasurePreserving`:
  on $`L^p`, the pullback is precomposition
  {name (full := MeasureTheory.Lp.compMeasurePreserving)}`Lp.compMeasurePreserving`.
* {forward}`TemperedDistribution.MemSobolev.compCLMOfContinuousLinearEquiv`: $`A^*` preserves
  $`H^{s,p}`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, §7.1 (the Fourier
  transform under linear changes of variables).
-/

public noncomputable section

open MeasureTheory FourierTransform SchwartzMap
open scoped ENNReal LineDeriv

namespace TemperedDistribution

variable {E F : Type*}

section Pullback

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (F) in
/-- The *pullback of a tempered distribution along a linear change of variables*: for a continuous
linear automorphism {lean}`e` of {lean}`E`, $`(e^* T)(f) = |\det e|^{-1} T(f \circ e^{-1})`
({forward}`TemperedDistribution.compCLMOfContinuousLinearEquiv_apply_apply`). On the distribution of
a Schwartz function $`u` it gives that of $`u \circ e`
({forward}`TemperedDistribution.compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM`). -/
def compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  compCLM F e.toEquiv
    (by rw [ContinuousLinearEquiv.coe_toEquiv]; exact e.hasTemperateGrowth)
    (by rw [ContinuousLinearEquiv.coe_toEquiv_symm]; exact e.symm.hasTemperateGrowth)

omit [FiniteDimensional ℝ E] in
/-- The pullback {name}`TemperedDistribution.compCLM` along the equivalence underlying {lean}`e` is
{forward}`TemperedDistribution.compCLMOfContinuousLinearEquiv` applied to $`e`. -/
theorem compCLM_toEquiv (e : E ≃L[ℝ] E) (hΦ : (e.toEquiv : E → E).HasTemperateGrowth)
    (hΨ : (e.toEquiv.symm : E → E).HasTemperateGrowth) :
    compCLM F e.toEquiv hΦ hΨ = compCLMOfContinuousLinearEquiv F e := by
  rw [compCLMOfContinuousLinearEquiv]

/-- The pullback $`e^* T` pairs a Schwartz function {lean}`f` with {lean}`T` through
$`|\det e|^{-1} T(f \circ e^{-1})`. -/
theorem compCLMOfContinuousLinearEquiv_apply_apply (e : E ≃L[ℝ] E) (T : 𝓢'(E, F))
    (f : 𝓢(E, ℂ)) :
    compCLMOfContinuousLinearEquiv F e T f =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f) := by
  rw [compCLMOfContinuousLinearEquiv, compCLM_apply_apply, ← map_smul]
  congr 1
  ext y
  have hd : fderiv ℝ (e.toEquiv.symm : E → E) y = (e.symm : E →L[ℝ] E) := by
    rw [ContinuousLinearEquiv.coe_toEquiv_symm]
    exact e.symm.fderiv
  have hdet : LinearMap.det ((e.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (LinearMap.det (e : E →ₗ[ℝ] E))⁻¹ :=
    LinearEquiv.det_coe_symm (e : E ≃ₗ[ℝ] E)
  rw [SchwartzMap.pushforwardCLM_apply, hd, ContinuousLinearMap.det, hdet, abs_inv]
  simp

/-- Pulling back along a composite of linear changes of variables is the composite of the
pullbacks. -/
theorem compCLMOfContinuousLinearEquiv_trans (e₁ e₂ : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F (e₁.trans e₂) T =
      compCLMOfContinuousLinearEquiv F e₁ (compCLMOfContinuousLinearEquiv F e₂ T) := by
  have h : (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by
    ext x
    simp only [Equiv.trans_apply, ContinuousLinearEquiv.coe_toEquiv,
      ContinuousLinearEquiv.trans_apply]
  simp only [compCLMOfContinuousLinearEquiv, h]
  rw [← ContinuousLinearMap.comp_apply, ← compCLM_trans]

/-- The pullback along the identity is the identity. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_refl (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F (ContinuousLinearEquiv.refl ℝ E) T = T := by
  have h : (ContinuousLinearEquiv.refl ℝ E).toEquiv = Equiv.refl E := by
    ext x
    simp only [ContinuousLinearEquiv.coe_toEquiv, ContinuousLinearEquiv.coe_refl', id_eq,
      Equiv.refl_apply]
  simp only [compCLMOfContinuousLinearEquiv, h, compCLM_refl, ContinuousLinearMap.id_apply]

/-- Pulling back along {lean}`e` and then along $`e^{-1}` gives back the original distribution. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_symm_apply_apply (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F e.symm (compCLMOfContinuousLinearEquiv F e T) = T := by
  simp only [compCLMOfContinuousLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.toEquiv_symm]
  exact compCLM_symm_compCLM _ _ _ T

/-- Pulling back along $`e^{-1}` and then along {lean}`e` gives back the original distribution. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_apply_symm_apply (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F e (compCLMOfContinuousLinearEquiv F e.symm T) = T := by
  simp only [compCLMOfContinuousLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.toEquiv_symm]
  exact compCLM_compCLM_symm _ _ _ T

/-- The pullback of $`g T` along {lean}`e` is $`(g \circ e)\, e^* T`. If {lean}`g` does not have
temperate growth, then neither does $`g \circ e`, and both sides are the junk value $`0`. -/
theorem compCLMOfContinuousLinearEquiv_smulLeftCLM (e : E ≃L[ℝ] E) {g : E → ℂ}
    (T : 𝓢'(E, F)) :
    compCLMOfContinuousLinearEquiv F e (smulLeftCLM F g T) =
      smulLeftCLM F (g ∘ e) (compCLMOfContinuousLinearEquiv F e T) := by
  rw [compCLMOfContinuousLinearEquiv, compCLM_smulLeftCLM, ContinuousLinearEquiv.coe_toEquiv]

/-- *The chain rule for a linear change of variables.* The derivative of $`e^* T` in the
direction {lean}`v` is the pullback of the derivative of {lean}`T` in the direction {lean}`e v`:
$`\partial_v (T \circ e) = (\partial_{e v} T) \circ e`. -/
theorem lineDerivOp_compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) (v : E) :
    ∂_{v} (compCLMOfContinuousLinearEquiv F e T) =
      compCLMOfContinuousLinearEquiv F e (∂_{e v} T) := by
  ext f
  rw [lineDerivOp_apply_apply, compCLMOfContinuousLinearEquiv_apply_apply,
    compCLMOfContinuousLinearEquiv_apply_apply, lineDerivOp_apply_apply, map_neg,
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, e.symm_apply_apply]

open Distribution in
/-- *Vanishing sets under a linear change of variables.* If {lean}`T` vanishes on {lean}`s`, then
its pullback $`e^* T` vanishes on the preimage $`e^{-1} s`. -/
theorem isVanishingOn_compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) {T : 𝓢'(E, F)}
    {s : Set E} (hT : IsVanishingOn T s) :
    IsVanishingOn (compCLMOfContinuousLinearEquiv F e T) (e ⁻¹' s) := fun f hf ↦ by
  rw [compCLMOfContinuousLinearEquiv_apply_apply, hT, smul_zero]
  -- `f ∘ e⁻¹` is supported in `e (tsupport f) ⊆ s`.
  have h : tsupport (f ∘ e.symm) = e.symm ⁻¹' tsupport f :=
    tsupport_comp_eq_preimage f e.symm.toHomeomorph
  intro x hx
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, h] at hx
  simpa using hf hx

end Pullback

section Embedding

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The pullback of the distribution of a Schwartz function {lean}`u` is the distribution of
$`u \circ e`, for every additive Haar measure. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM (μ : Measure E)
    [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] E) (u : 𝓢(E, F)) :
    compCLMOfContinuousLinearEquiv F e (toTemperedDistributionCLM E F μ u) =
      toTemperedDistributionCLM E F μ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e u) := by
  rw [compCLMOfContinuousLinearEquiv, compCLM_toTemperedDistributionCLM]
  refine congrArg _ (SchwartzMap.ext fun x ↦ ?_)
  rw [SchwartzMap.compCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.coe_toEquiv]

open scoped ENNReal in
/-- *The pullback on $`L^p`.* For every additive Haar measure {lean}`μ`, the pullback along a
continuous linear automorphism {lean}`e` of the distribution of $`u \in L^p(\mu)` is the
distribution of $`u \circ e \in L^p(\mu)`, of norm $`\|u \circ e\|_p = |\det e|^{-1/p} \|u\|_p`. -/
theorem exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) (u : Lp F p μ) :
    ∃ v : Lp F p μ, compCLMOfContinuousLinearEquiv F e (u : 𝓢'(E, F)) = v ∧ v =ᵐ[μ] u ∘ e ∧
      ‖v‖ = |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ ^ p.toReal⁻¹ * ‖u‖ := by
  have hdet : 0 < |LinearMap.det (e : E →ₗ[ℝ] E)| :=
    abs_pos.2 (e : E ≃ₗ[ℝ] E).isUnit_det'.ne_zero
  obtain ⟨v, hv, hae, -⟩ := exists_compCLM_toTemperedDistribution_eq_and_norm_le μ (φ := e.toEquiv)
    (by rw [ContinuousLinearEquiv.coe_toEquiv]; exact e.hasTemperateGrowth)
    (by rw [ContinuousLinearEquiv.coe_toEquiv_symm]; exact e.symm.hasTemperateGrowth) hdet
    (fun x ↦ by rw [ContinuousLinearEquiv.coe_toEquiv, e.fderiv]; exact le_rfl) u
  rw [ContinuousLinearEquiv.coe_toEquiv] at hae
  refine ⟨v, hv, hae, ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae hae, Measure.eLpNorm_comp_continuousLinearEquiv,
    ENNReal.toReal_mul, ← Lp.norm_def]
  simp [← ENNReal.toReal_rpow]

open scoped ENNReal in
/-- *The pullback on $`L^p` along a dilation.* If {lean}`e` is the dilation $`x \mapsto c x`, the
pullback of the distribution of $`u \in L^p(\mu)` is the distribution of $`u \circ e \in L^p(\mu)`,
of norm $`\|u \circ e\|_p = |c|^{-n/p} \|u\|_p`, where $`n` is the dimension of {lean}`E`. -/
theorem exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]
    {e : E ≃L[ℝ] E} {c : ℝ} (he : ∀ x, e x = c • x) (u : Lp F p μ) :
    ∃ v : Lp F p μ, compCLMOfContinuousLinearEquiv F e (u : 𝓢'(E, F)) = v ∧ v =ᵐ[μ] u ∘ e ∧
      ‖v‖ = |c| ^ (-(Module.finrank ℝ E / p.toReal)) * ‖u‖ := by
  obtain ⟨v, hv, hae, hnorm⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq μ e u
  refine ⟨v, hv, hae, ?_⟩
  have he' : (e : E →ₗ[ℝ] E) = c • LinearMap.id := LinearMap.ext fun x ↦ by simp [he]
  have hdet : |LinearMap.det (e : E →ₗ[ℝ] E)| = |c| ^ (Module.finrank ℝ E : ℝ) := by
    simp [he', LinearMap.det_smul]
  -- `(|c|^n)⁻¹ ^ p⁻¹ = |c| ^ (n * (-1) * p⁻¹)`; the exponents agree.
  rw [hnorm, hdet, ← Real.rpow_neg_one, ← Real.rpow_mul (abs_nonneg c),
    ← Real.rpow_mul (abs_nonneg c)]
  congr 2
  ring

open scoped ENNReal in
/-- *Weighted $`L^p` norms under a dyadic dilation.* If {lean}`e` is the dilation
$`x \mapsto 2^m x`, the pullback of the distribution of $`u \in L^p(\mu)` is the distribution of
some $`v \in L^p(\mu)` with $`2^{js} \|v\|_p = 2^{m(s - n/p)} (2^{ks} \|u\|_p)` whenever
$`j = k + m`, where $`n` is the dimension of {lean}`E`: the factor $`2^{-mn/p}` of the change of
variables combines with the shift of the weight. -/
theorem exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_two_rpow_mul_norm_eq
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]
    {e : E ≃L[ℝ] E} {m : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ m • x) {s j k : ℝ} (hjk : j = k + m)
    (u : Lp F p μ) :
    ∃ v : Lp F p μ, compCLMOfContinuousLinearEquiv F e (u : 𝓢'(E, F)) = v ∧
      2 ^ (s * j) * ‖v‖ =
        2 ^ (m * (s - Module.finrank ℝ E / p.toReal)) * (2 ^ (s * k) * ‖u‖) := by
  obtain ⟨v, hv, -, hnorm⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul μ he u
  refine ⟨v, hv, ?_⟩
  -- The `Lᵖ` norm is multiplied by `(2^m)^{-n/p} = 2^{-mn/p}`; both sides are one power of `2`.
  rw [hnorm, abs_of_pos (zpow_pos two_pos m), ← Real.rpow_intCast_mul zero_le_two, ← mul_assoc,
    ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 2
  rw [hjk]
  ring

end Embedding

/-! ### The Fourier transform under linear changes of variables -/

section Fourier

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The common step of {forward}`fourier_compCLMOfContinuousLinearEquiv_eq_smul` and
{forward}`fourierInv_compCLMOfContinuousLinearEquiv_eq_smul`: if {lean}`Φ` is the transpose of a map
{lean}`φ` of test functions with the change of variables law
$`\varphi(f \circ A) = |\det A|^{-1} \cdot \varphi(f) \circ (A^{-1})^\dagger`, then
$`\Phi(e^* T) = |\det e|^{-1} \cdot ((e^{-1})^\dagger)^* (\Phi(T))`. -/
private theorem compCLMOfContinuousLinearEquiv_eq_smul_of_comp {Φ : 𝓢'(E, F) → 𝓢'(E, F)}
    {φ : 𝓢(E, ℂ) → 𝓢(E, ℂ)} (hΦ : ∀ T f, Φ T f = T (φ f))
    (hφ : ∀ (A : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) (y : E),
      φ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f) y =
        |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ •
          φ f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y))
    (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    Φ (compCLMOfContinuousLinearEquiv F e T) =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv F e.symm.adjointEquiv (Φ T) := by
  set e' := e.symm.adjointEquiv
  have hne : LinearMap.det (e' : E →ₗ[ℝ] E) ≠ 0 := (e' : E ≃ₗ[ℝ] E).isUnit_det'.ne_zero
  -- On test functions: `φ (f ∘ e'⁻¹) = |det e'| • φ f ∘ e⁻¹`, since `(e'⁻¹)⁻¹† = e'† = e⁻¹`.
  have hf (f : 𝓢(E, ℂ)) : φ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e'.symm f) =
      ((|LinearMap.det (e' : E →ₗ[ℝ] E)| : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm (φ f) := by
    ext ξ
    have hadj : ContinuousLinearMap.adjoint (e' : E →L[ℝ] E) ξ = e.symm ξ := by
      simp [e', ContinuousLinearEquiv.coe_adjointEquiv]
    simp [hφ, hadj, LinearEquiv.det_coe_symm, Complex.coe_smul]
  ext f
  rw [hΦ, compCLMOfContinuousLinearEquiv_apply_apply, smul_apply,
    compCLMOfContinuousLinearEquiv_apply_apply, hΦ, hf, map_smul, smul_smul, smul_smul]
  congr 1
  simp [hne]

/-- *The Fourier transform under a linear change of variables.* The pullback along a continuous
linear automorphism {lean}`e` acts on the frequencies by the adjoint of $`e^{-1}`:
$`\mathcal{F}(e^* T) = |\det e|^{-1} \cdot ((e^{-1})^\dagger)^* (\mathcal{F} T)`. On a Schwartz
function this is {name}`ContinuousLinearEquiv.fourier_comp`. For a linear isometry
$`(e^{-1})^\dagger = e` and $`|\det e| = 1`, which is
{forward}`TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv`. -/
theorem fourier_compCLMOfContinuousLinearEquiv_eq_smul (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕 (compCLMOfContinuousLinearEquiv F e T) =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv F e.symm.adjointEquiv (𝓕 T) :=
  compCLMOfContinuousLinearEquiv_eq_smul_of_comp fourier_apply
    (fun A f y ↦ by simp [SchwartzMap.fourier_coe, ContinuousLinearEquiv.fourier_comp]) e T

/-- *The inverse Fourier transform under a linear change of variables*:
$`\mathcal{F}^{-1}(e^* T) = |\det e|^{-1} \cdot ((e^{-1})^\dagger)^* (\mathcal{F}^{-1} T)`. On a
Schwartz function this is {name}`ContinuousLinearEquiv.fourierInv_comp`. -/
theorem fourierInv_compCLMOfContinuousLinearEquiv_eq_smul (e : E ≃L[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕⁻ (compCLMOfContinuousLinearEquiv F e T) =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv F e.symm.adjointEquiv (𝓕⁻ T) :=
  compCLMOfContinuousLinearEquiv_eq_smul_of_comp fourierInv_apply
    (fun A f y ↦ by simp [SchwartzMap.fourierInv_coe, ContinuousLinearEquiv.fourierInv_comp]) e T

end TVS

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *Fourier multipliers under a linear change of variables.* The pullback along a continuous linear
automorphism {lean}`e` carries the Fourier multiplier with symbol $`g \circ e^\dagger` to the one
with symbol {lean}`g`: $`T_g(e^* T) = e^*(T_{g \circ e^\dagger} T)`. For a dilation
$`e = c \cdot id` this says that dilating the variable by $`c` dilates the symbol by $`c`. For a
linear isometry $`e^\dagger = e^{-1}`, which is
{forward}`TemperedDistribution.fourierMultiplierCLM_compCLMOfContinuousLinearEquiv`. -/
theorem fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq (e : E ≃L[ℝ] E) (g : E → ℂ)
    (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (compCLMOfContinuousLinearEquiv F e T) =
      compCLMOfContinuousLinearEquiv F e (fourierMultiplierCLM F (g ∘ e.adjointEquiv) T) := by
  set e' := e.symm.adjointEquiv
  -- `e†` and `e'` are inverse to each other, and `(e'⁻¹)† = e†† = e`.
  have hcomp : (g ∘ e.adjointEquiv) ∘ e' = g := funext fun x ↦ by
    simpa [e'] using congrArg g (e.symm.adjoint_symm_adjoint_apply x)
  have hsymm : e'.symm.adjointEquiv = e := by
    ext x
    simp [e', ContinuousLinearEquiv.adjointEquiv_symm, ContinuousLinearEquiv.coe_adjointEquiv]
  have hdet : |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ * |LinearMap.det (e' : E →ₗ[ℝ] E)|⁻¹ = 1 := by
    have he : LinearMap.det (e.symm : E →ₗ[ℝ] E) = (LinearMap.det (e : E →ₗ[ℝ] E))⁻¹ :=
      LinearEquiv.det_coe_symm (e : E ≃ₗ[ℝ] E)
    have hne : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := (e : E ≃ₗ[ℝ] E).isUnit_det'.ne_zero
    rw [ContinuousLinearEquiv.det_adjointEquiv, star_trivial, he]
    simp [hne]
  have hsmul (S : 𝓢'(E, F)) : smulLeftCLM F g (compCLMOfContinuousLinearEquiv F e' S) =
      compCLMOfContinuousLinearEquiv F e' (smulLeftCLM F (g ∘ e.adjointEquiv) S) := by
    rw [compCLMOfContinuousLinearEquiv_smulLeftCLM, hcomp]
  rw [fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    fourier_compCLMOfContinuousLinearEquiv_eq_smul, map_smul, hsmul, fourierInv_smul,
    fourierInv_compCLMOfContinuousLinearEquiv_eq_smul, hsymm, smul_smul, ← Complex.ofReal_mul,
    hdet]
  simp

/-- *Fourier multipliers under a dilation.* If {lean}`e` is the dilation $`x \mapsto c x`, then
$`T_g(e^* T) = e^*(T_{g(c\,\cdot)} T)`: dilating the variable by {lean}`c` dilates the symbol by
{lean}`c`, since $`e^\dagger = e`. -/
theorem fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul {e : E ≃L[ℝ] E}
    {c : ℝ} (he : ∀ x, e x = c • x) (g : E → ℂ) (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (compCLMOfContinuousLinearEquiv F e T) =
      compCLMOfContinuousLinearEquiv F e (fourierMultiplierCLM F (fun ξ ↦ g (c • ξ)) T) := by
  have hadj : g ∘ e.adjointEquiv = fun ξ ↦ g (c • ξ) := funext fun ξ ↦ by
    simp [ContinuousLinearEquiv.adjointEquiv_apply_of_eq_smul he]
  rw [fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq, hadj]

open Distribution in
/-- *The spectrum of a dilate.* If {lean}`e` is the dilation $`x \mapsto c x` with $`c > 0` and the
Fourier transform of {lean}`T` vanishes outside the closed ball of radius {lean}`ρ`, then the
Fourier transform of the dilate $`e^* T` vanishes outside the closed ball of radius $`c \rho`. -/
theorem isVanishingOn_fourier_compCLMOfContinuousLinearEquiv_of_eq_smul {e : E ≃L[ℝ] E} {c : ℝ}
    (he : ∀ x, e x = c • x) (hc : 0 < c) {T : 𝓢'(E, F)} {ρ : ℝ}
    (hT : IsVanishingOn (𝓕 T : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) :
    IsVanishingOn (𝓕 (compCLMOfContinuousLinearEquiv F e T) : 𝓢'(E, F))
      (Metric.closedBall 0 (c * ρ))ᶜ := by
  -- `𝓕 (e^* T)` is a multiple of the pullback of `𝓕 T` along `(e⁻¹)† = c⁻¹ • id`.
  have hadj (ξ : E) : e.symm.adjointEquiv ξ = c⁻¹ • ξ := by
    simpa using e.symm.adjointEquiv_apply_of_eq_smul (c := c⁻¹) (fun x ↦ by
      rw [ContinuousLinearEquiv.symm_apply_eq, he, smul_inv_smul₀ hc.ne']) ξ
  have hsub : (Metric.closedBall (0 : E) (c * ρ))ᶜ ⊆
      e.symm.adjointEquiv ⁻¹' (Metric.closedBall 0 ρ)ᶜ := fun ξ hξ ↦ by
    simp only [Set.mem_compl_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      not_le, hadj, norm_smul, norm_inv, Real.norm_of_nonneg hc.le] at hξ ⊢
    rwa [lt_inv_mul_iff₀ hc]
  intro f hf
  rw [fourier_compCLMOfContinuousLinearEquiv_eq_smul, smul_apply,
    isVanishingOn_compCLMOfContinuousLinearEquiv _ hT f (hf.trans hsub), smul_zero]

end Fourier

/-! ### Linear isometries -/

section LinearIsometry

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- The pullback along a linear isometry {lean}`A` is $`(A^* T)(f) = T(f \circ A^{-1})`: the
Jacobian factor is $`|\det A|^{-1} = 1`. -/
@[simp]
theorem compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply (A : E ≃ₗᵢ[ℝ] E)
    (T : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T f =
      T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm.toContinuousLinearEquiv f) := by
  have hdet : |LinearMap.det (A.toContinuousLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact A.toLinearIsometry.normDet_eq_one
  rw [compCLMOfContinuousLinearEquiv_apply_apply, hdet, inv_one, Complex.ofReal_one, one_smul,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm]

variable [MeasurableSpace E] [BorelSpace E]

/-- The Fourier transform commutes with the pullback along a linear isometry:
$`\mathcal{F}(A^* T) = A^*(\mathcal{F} T)`. -/
theorem fourier_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕 (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (𝓕 T) := by
  ext f
  simp only [fourier_apply, compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply,
    SchwartzMap.fourier_compCLMOfContinuousLinearEquiv]

/-- The inverse Fourier transform commutes with the pullback along a linear isometry:
$`\mathcal{F}^{-1}(A^* T) = A^*(\mathcal{F}^{-1} T)`. -/
theorem fourierInv_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (T : 𝓢'(E, F)) :
    𝓕⁻ (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (𝓕⁻ T) := by
  ext f
  simp only [fourierInv_apply, compCLMOfContinuousLinearEquiv_linearIsometryEquiv_apply_apply,
    SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv]

end TVS

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The pullback along a linear isometry {lean}`A` intertwines Fourier multipliers, carrying the
symbol {lean}`g` to $`g \circ A`: $`T_{g \circ A}(A^* T) = A^*(T_g T)`. In particular a Fourier
multiplier whose symbol is invariant under {lean}`A` commutes with $`A^*`. -/
theorem fourierMultiplierCLM_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (g : E → ℂ)
    (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F (g ∘ A) (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (fourierMultiplierCLM F g T) := by
  rw [fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    fourier_compCLMOfContinuousLinearEquiv, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← compCLMOfContinuousLinearEquiv_smulLeftCLM, fourierInv_compCLMOfContinuousLinearEquiv]

/-- The Bessel potential $`J^s` commutes with the pullback along a linear isometry. -/
theorem besselPotential_compCLMOfContinuousLinearEquiv (A : E ≃ₗᵢ[ℝ] E) (s : ℝ) (T : 𝓢'(E, F)) :
    besselPotential E F s (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) =
      compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (besselPotential E F s T) := by
  have h := fourierMultiplierCLM_compCLMOfContinuousLinearEquiv A
    (fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) T
  rw [besselPotential]
  rwa [show (fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ∘ A =
    fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) from funext fun x ↦ by simp] at h

variable [CompleteSpace F]

/-- On the distribution of an $`L^p` function {lean}`u`, the pullback along a linear isometry
{lean}`A` is the distribution of the $`L^p` function $`u \circ A`. -/
theorem compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_compMeasurePreserving
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : E ≃ₗᵢ[ℝ] E) (u : Lp F p (volume : Measure E)) :
    compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv (u : 𝓢'(E, F)) =
      (Lp.compMeasurePreserving A A.measurePreserving u : 𝓢'(E, F)) := by
  rw [compCLMOfContinuousLinearEquiv]
  exact compCLM_toTemperedDistribution_eq_compMeasurePreserving volume _ _ A.measurePreserving u

/-- The pullback along a linear isometry preserves the Bessel-potential space $`H^{s,p}`. -/
theorem MemSobolev.compCLMOfContinuousLinearEquiv {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : 𝓢'(E, F)} (hT : MemSobolev s p T) (A : E ≃ₗᵢ[ℝ] E) :
    MemSobolev s p (compCLMOfContinuousLinearEquiv F A.toContinuousLinearEquiv T) := by
  obtain ⟨u, hu⟩ := hT
  exact ⟨Lp.compMeasurePreserving A A.measurePreserving u, by
    rw [besselPotential_compCLMOfContinuousLinearEquiv, hu,
      compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_compMeasurePreserving]⟩

end LinearIsometry

end TemperedDistribution
