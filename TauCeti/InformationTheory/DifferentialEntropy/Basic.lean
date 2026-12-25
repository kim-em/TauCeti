/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Differential entropy

{forward}`TauCeti.differentialEntropy` is the negative of {name}`TauCeti.boltzmannEntropy` relative
to {name (full := MeasureTheory.MeasureSpace.volume)}`volume`, which is Lebesgue measure on
finite-dimensional real Euclidean spaces. The codomain {name}`EReal` retains both infinite values; a
measure without a density has entropy {lean}`(⊥ : EReal)`
({forward}`TauCeti.differentialEntropy_of_not_absolutelyContinuous`).
{forward}`TauCeti.differentialEntropy_map_of_measurePreserving` gives invariance under
volume-preserving measurable equivalences via internal energy.
{forward}`TauCeti.differentialEntropy_map_add_right` specializes this to right translation.

On a finite-dimensional real normed space $`E` whose
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` is an additive Haar measure, an
invertible affine map $`x \mapsto c + A x` shifts the differential entropy of a finite measure
$`\mu` by $`\mu(E) \log |\det A|`, again including the infinite values
({forward}`TauCeti.differentialEntropy_map_affine`); for a probability measure the shift is
$`\log |\det A|`. Scaling by $`a \ne 0` shifts it by $`\mu(E) d \log |a|` with $`d` the dimension
({forward}`TauCeti.differentialEntropy_map_smul`). The proof transports the entropy to the
pushed-forward reference $`|\det A|^{-1} \cdot \operatorname{volume}` and rescales it with
{name}`TauCeti.boltzmannEntropy_smul_left`.

More generally, a differentiable measurable equivalence $`e` of $`E` whose Jacobian determinant
$`J = \det De` is nonzero almost everywhere shifts the differential entropy of a σ-finite measure
$`\mu` by $`\int \log |J| \, d\mu`, provided this integral converges
({forward}`TauCeti.differentialEntropy_map_of_differentiable`). The change of variables formula says
that $`e` pushes $`|J| \operatorname{volume}` forward to
{name (full := MeasureTheory.MeasureSpace.volume)}`volume`, so the entropy of $`e_+\mu` against
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` is the entropy of $`\mu` against the
reference $`|J| \operatorname{volume}`, which is
{name}`TauCeti.boltzmannEntropy_withDensity_ofReal_left`.

## References

* Y. Polyanskiy and Y. Wu, _Information Theory: From Coding to Learning_, Cambridge University
  Press, 2024, Definition 2.6 and Theorem 2.7 (b).
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The differential entropy of {lean}`μ` relative to the canonical measure {name}`volume`, with
values in {name}`EReal`. For probability densities $`p` on Euclidean space with $`p \log p`
integrable this agrees with Polyanskiy–Wu, Definition 2.6. -/
noncomputable def differentialEntropy {X : Type*} [MeasureSpace X] (μ : Measure X) : EReal :=
  -boltzmannEntropy volume μ

/-- Differential entropy is the negative of Boltzmann entropy relative to {name}`volume`. -/
theorem differentialEntropy_eq_neg_boltzmannEntropy {X : Type*} [MeasureSpace X]
    {μ : Measure X} : differentialEntropy μ = -boltzmannEntropy volume μ := (rfl)

/-- A measure that is not absolutely continuous with respect to {name}`volume`, for instance a point
mass on Euclidean space of positive dimension, has differential entropy {lean}`(⊥ : EReal)`. -/
theorem differentialEntropy_of_not_absolutelyContinuous {X : Type*} [MeasureSpace X]
    {μ : Measure X} [μ.HaveLebesgueDecomposition volume] (h : ¬ μ ≪ volume) :
    differentialEntropy μ = ⊥ := by
  rw [differentialEntropy_eq_neg_boltzmannEntropy,
    boltzmannEntropy_of_not_absolutelyContinuous h, EReal.neg_top]

/-- A measurable equivalence preserving σ-finite {name}`volume` preserves differential entropy,
including infinite values. -/
theorem differentialEntropy_map_of_measurePreserving {X : Type*} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] (e : X ≃ᵐ X)
    (he : MeasurePreserving e volume volume) (μ : Measure X) :
    differentialEntropy (μ.map e) = differentialEntropy μ := by
  have h : internalEnergy (fun r ↦ r * Real.log r) (volume.map e) (μ.map e) =
      internalEnergy (fun r ↦ r * Real.log r) volume μ := e.internalEnergy_map
  rw [he.map_eq] at h
  simp only [differentialEntropy_eq_neg_boltzmannEntropy, boltzmannEntropy_def, h]

/-- Right translation preserves differential entropy for a σ-finite right-invariant {name}`volume`,
in particular Lebesgue measure on finite-dimensional Euclidean space, without any finiteness
assumption on the entropy (Polyanskiy–Wu, Theorem 2.7 (b)). -/
theorem differentialEntropy_map_add_right {G : Type*} [AddGroup G] [MeasureSpace G]
    [MeasurableAdd G] [SigmaFinite (volume : Measure G)]
    [Measure.IsAddRightInvariant (volume : Measure G)]
    (a : G) (μ : Measure G) :
    differentialEntropy (μ.map (· + a)) = differentialEntropy μ :=
  differentialEntropy_map_of_measurePreserving (MeasurableEquiv.addRight a)
    (measurePreserving_add_right volume a) μ

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- *Affine change of variables for the differential entropy.* The image of a finite measure
{lean}`μ` under an invertible affine map $`x \mapsto c + A x` has differential entropy
$`h(\mu) + \mu(E) \log |\det A|`, including the infinite values $`\pm\infty`. For a probability
measure the shift is $`\log |\det A|` (Polyanskiy–Wu, Theorem 2.7 (b)). -/
theorem differentialEntropy_map_affine (μ : Measure E) [IsFiniteMeasure μ] (A : E ≃L[ℝ] E)
    (c : E) :
    differentialEntropy (μ.map fun x ↦ c + A x) = differentialEntropy μ +
      ((μ.real univ * Real.log |LinearMap.det (A : E →ₗ[ℝ] E)| : ℝ) : EReal) := by
  let e : E ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft c)
  have he : (e : E → E) = fun x ↦ c + A x := by
    funext x
    simp [e]
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := ((A : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  -- The entropy against `volume` equals that of the image against the image of `volume`, which
  -- is `volume` rescaled by `|det A|⁻¹`.
  have h := e.internalEnergy_map (U := fun r ↦ r * Real.log r) (m := volume) (μ := μ)
  rw [← boltzmannEntropy_def, ← boltzmannEntropy_def, he,
    Measure.map_affine_addHaar_eq_smul volume A c,
    boltzmannEntropy_smul_left (by simpa using hdet) ENNReal.ofReal_ne_top] at h
  -- The image has the same mass, and the logarithm of the rescaling factor is `-log |det A|`.
  have hscalar : -(((μ.map fun x ↦ c + A x).real univ *
      Real.log (ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹|).toReal : ℝ) : EReal) =
      ((μ.real univ * Real.log |LinearMap.det (A : E →ₗ[ℝ] E)| : ℝ) : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_eq_coe_iff]
    simp [map_measureReal_apply (by fun_prop : Measurable fun x ↦ c + A x) MeasurableSet.univ]
  rw [sub_eq_add_neg, hscalar] at h
  rw [differentialEntropy_eq_neg_boltzmannEntropy, differentialEntropy_eq_neg_boltzmannEntropy]
  exact EReal.add_coe_eq_iff_neg_eq_neg_add_coe.mp h

/-- *Scaling the differential entropy.* For $`a \ne 0`, the image of a finite measure {lean}`μ`
under $`x \mapsto a \cdot x` has differential entropy $`h(\mu) + \mu(E) d \log |a|`, with $`d` the
dimension of {lean}`E`, including the infinite values (Polyanskiy–Wu, Theorem 2.7 (b)). -/
theorem differentialEntropy_map_smul (μ : Measure E) [IsFiniteMeasure μ] {a : ℝ} (ha : a ≠ 0) :
    differentialEntropy (μ.map fun x ↦ a • x) = differentialEntropy μ +
      ((μ.real univ * (Module.finrank ℝ E * Real.log |a|) : ℝ) : EReal) := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have hf : (fun x ↦ 0 + A x) = fun x ↦ a • x := by
    ext x
    simp [A]
  have hA : (A : E →ₗ[ℝ] E) = a • LinearMap.id := by
    ext x
    simp [A]
  have h := differentialEntropy_map_affine μ A 0
  rwa [hf, hA, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.log_pow] at h

/-- *Change of variables for the differential entropy.* Let {lean}`e` be a differentiable measurable
equivalence of {lean}`E` whose Jacobian determinant is nonzero almost everywhere. If
$`\log |\det De|` is integrable against a σ-finite measure {lean}`μ`, the image of {lean}`μ` under
{lean}`e` has differential entropy $`h(\mu) + \int \log |\det De(x)| \, d\mu(x)`, including the
infinite values $`\pm\infty`. -/
theorem differentialEntropy_map_of_differentiable (μ : Measure E) [SigmaFinite μ] (e : E ≃ᵐ E)
    (he : Differentiable ℝ e) (hdet : ∀ᵐ x, (fderiv ℝ e x).det ≠ 0)
    (hμ : Integrable (fun x ↦ Real.log |(fderiv ℝ e x).det|) μ) :
    differentialEntropy (μ.map e) =
      differentialEntropy μ + ((∫ x, Real.log |(fderiv ℝ e x).det| ∂μ : ℝ) : EReal) := by
  -- `e` pushes `|det De| volume` forward to `volume`.
  have hmap : (volume.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ e x).det|).map e = volume := by
    simpa using he.map_withDensity_eq_withDensity volume e.bijective (q := 1) fun x ↦ by simp
  have h := e.internalEnergy_map (U := fun r ↦ r * Real.log r)
    (m := volume.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ e x).det|) (μ := μ)
  rw [← boltzmannEntropy_def, ← boltzmannEntropy_def, hmap,
    boltzmannEntropy_withDensity_ofReal_left
      (by fun_prop : Measurable fun x ↦ |(fderiv ℝ e x).det|).aemeasurable
      (hdet.mono fun x hx ↦ abs_pos.2 hx) hμ] at h
  rw [differentialEntropy_eq_neg_boltzmannEntropy, differentialEntropy_eq_neg_boltzmannEntropy, h,
    EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))]

end Affine

end TauCeti
