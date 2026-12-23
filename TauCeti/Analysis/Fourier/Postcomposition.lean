/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform on $`L^2` and maps applied to the values

Let $`E` be a finite-dimensional real inner product space and $`F`, $`G` complex Hilbert spaces. A
continuous complex-linear map $`L : F \to G` commutes with the Fourier transform on $`L^2`,
$`\mathcal{F} (L \circ f) = L \circ \mathcal{F} f`, and with Fourier multipliers, so the Fourier
transform of a vector field can be computed one component at a time. A conjugate-linear map $`L`
exchanges the Fourier transform and its inverse,
$`\mathcal{F} (L \circ f) = L \circ \mathcal{F}^- f`. Since
$`\mathcal{F}^- f \xi = \mathcal{F} f (-\xi)` ({name}`MeasureTheory.Lp.coeFn_fourierInv`), it
conjugates and reflects the symbol of a Fourier multiplier: $`T_m (L \circ f) = L \circ T_{m'} f`
with $`m'(\xi) = \operatorname{conj}(m(-\xi))`.

For $`L` a conjugate-linear isometric involution {name}`star` of $`F`, such as complex conjugation
on $`\mathbb{C}`, a multiplier with $`m(-\xi) = \operatorname{conj}(m(\xi))` commutes with
{name}`star`. For $`F = \mathbb{C}` it therefore maps real functions to real functions. This is how
operators defined on complex-valued functions, such as the Riesz transforms, act on real functions
and fields. Unlike the corresponding results for Schwartz functions and tempered distributions,
these statements allow symbols that are not smooth.

## Main declarations

* {forward}`MeasureTheory.Lp.fourier_compLp`: $`\mathcal{F} (L \circ f) = L \circ \mathcal{F} f` for
  a linear map $`L`, and {forward}`MeasureTheory.Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp`:
  the Fourier transform of a component $`\langle v, u \rangle` of a real field $`u` is the component
  along $`v` of the Fourier transform of the complexification of $`u`.
* {forward}`MeasureTheory.Lp.fourierMultiplierCLM_compLp`: $`T_m (L \circ f) = L \circ T_m f` for a
  linear map $`L`.
* {forward}`MeasureTheory.Lp.fourier_conj_compLp`:
  $`\mathcal{F} (L \circ f) = L \circ \mathcal{F}^- f` for a conjugate-linear map $`L`.
* {forward}`MeasureTheory.Lp.fourierMultiplierCLM_conj_compLp`: a conjugate-linear map conjugates
  and reflects the symbol of a multiplier, and
  {forward}`MeasureTheory.Lp.star_fourierMultiplierCLM_apply` is the case of a conjugate-linear
  isometric involution {name}`star`; {forward}`MeasureTheory.Lp.ae_eq_conj_neg_of_ae_eq` gives the
  symmetry $`m(\xi) = \operatorname{conj}(m(-\xi))` of an $`L^{\infty}` symbol from that of a
  function representing it.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

namespace MeasureTheory.Lp

/-- The Fourier transform on $`L^2` commutes with a continuous linear map applied to the values. -/
@[simp]
theorem fourier_compLp (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (L.compLp f) = L.compLp (𝓕 f) := by
  refine toTemperedDistribution_injective ?_
  simp only [← fourier_toTemperedDistribution_eq]
  ext φ
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_compLp_apply,
    toTemperedDistribution_compLp_apply, ← fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply]

/-- The inverse Fourier transform on $`L^2` commutes with a continuous linear map applied to the
values. -/
@[simp]
theorem fourierInv_compLp (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕⁻ (L.compLp f) = L.compLp (𝓕⁻ f) := by
  have h := fourier_compLp L (𝓕⁻ f)
  rw [fourier_fourierInv_eq] at h
  rw [← h, fourierInv_fourier_eq]

/-- A Fourier multiplier on $`L^2` commutes with a continuous linear map applied to the values. -/
@[simp]
theorem fourierMultiplierCLM_compLp (m : Lp ℂ ∞ (volume : Measure E)) (L : F →L[ℂ] G)
    (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierCLM G m (L.compLp f) = L.compLp (fourierMultiplierCLM F m f) := by
  rw [fourierMultiplierCLM_apply, fourierMultiplierCLM_apply, fourier_compLp, ← fourierInv_compLp]
  have h := L.compLpL_multiplicationOperator m (𝓕 f)
  rw [multiplicationOperator_apply, multiplicationOperator_apply] at h
  exact congrArg 𝓕⁻ h.symm

/-- *Components of the Fourier transform of a real field.* Let {lean}`u` be a square integrable
field with values in a real Hilbert space {lean}`X`. The Fourier transform of its component
$`\langle v, u \rangle` along $`v : X`, regarded as a complex function, is the component along
{lean}`v` of the Fourier transform of {lean}`u`, regarded as a field with values in the
Hilbert-space complexification of {lean}`X`. -/
theorem coeFn_fourier_ofRealCLM_comp_innerSL_compLp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (v : X) (u : Lp X 2 (volume : Measure E)) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u) : Lp ℂ 2 (volume : Measure E))
      =ᵐ[volume] fun ξ ↦ inner ℂ (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))
        (𝓕 ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume u) ξ) := by
  set L := innerSL ℂ (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))
  have h : (Complex.ofRealCLM ∘L innerSL ℝ v).compLp u =
      L.compLp ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume u) := by
    apply Lp.ext
    filter_upwards [(Complex.ofRealCLM ∘L innerSL ℝ v).coeFn_compLp u,
      L.coeFn_compLp ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume u),
      (WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ u] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp [L]
  rw [h, fourier_compLp]
  exact L.coeFn_compLp _

/-- A conjugate-linear map applied to the values exchanges the Fourier transform on $`L^2` and its
inverse: $`\mathcal{F} (L \circ f) = L \circ \mathcal{F}^- f`. -/
@[simp]
theorem fourier_conj_compLp (L : F →L⋆[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (L.compLp f : Lp G 2 (volume : Measure E)) = L.compLp (𝓕⁻ f) := by
  refine toTemperedDistribution_injective ?_
  simp only [← fourier_toTemperedDistribution_eq, ← fourierInv_toTemperedDistribution_eq,
    ← TemperedDistribution.conjPostcompCLM_toTemperedDistribution_eq,
    TemperedDistribution.fourier_conjPostcompCLM]

/-- A conjugate-linear map applied to the values exchanges the inverse Fourier transform on $`L^2`
and the Fourier transform: $`\mathcal{F}^- (L \circ f) = L \circ \mathcal{F} f`. -/
@[simp]
theorem fourierInv_conj_compLp (L : F →L⋆[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕⁻ (L.compLp f : Lp G 2 (volume : Measure E)) = L.compLp (𝓕 f) := by
  have h := fourier_conj_compLp L (𝓕 f)
  rw [fourierInv_fourier_eq] at h
  rw [← h, fourierInv_fourier_eq]

/-- *Conjugation of Fourier multipliers on $`L^2`.* A conjugate-linear map {lean}`L` applied to the
values conjugates and reflects the symbol of a Fourier multiplier:
$`T_m (L \circ f) = L \circ T_{m'} f` for $`m'(\xi) = \operatorname{conj}(m(-\xi))`. -/
theorem fourierMultiplierCLM_conj_compLp {m m' : Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ᵐ ξ, m' ξ = conj (m (-ξ))) (L : F →L⋆[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierCLM G m (L.compLp f) = L.compLp (fourierMultiplierCLM F m' f) := by
  have hneg {P : E → Prop} (h : ∀ᵐ ξ, P ξ) : ∀ᵐ ξ : E, P (-ξ) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h
  have h : L.compLp (fourierMultiplierCLM F m' f) =
      𝓕⁻ (L.compLp (𝓕⁻ (fourierMultiplierCLM F m' f)) : Lp G 2 (volume : Measure E)) := by
    rw [fourierInv_conj_compLp, fourier_fourierInv_eq]
  rw [h, fourierMultiplierCLM_apply, fourier_conj_compLp]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_lpSMul (r := 2) m (L.compLp (𝓕⁻ f) : Lp G 2 (volume : Measure E)),
    L.coeFn_compLp (𝓕⁻ f), L.coeFn_compLp (𝓕⁻ (fourierMultiplierCLM F m' f)),
    coeFn_fourierInv f, coeFn_fourierInv (fourierMultiplierCLM F m' f),
    hneg (coeFn_lpSMul (r := 2) m' (𝓕 f)), hneg hm] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, Pi.smul_apply', h₂, h₃, h₄, h₅, fourier_fourierMultiplierCLM, h₆, Pi.smul_apply', h₇,
    map_smulₛₗ, Complex.conj_conj, neg_neg]

/-- A symbol that is almost everywhere a function {lean}`g` with
$`g(\xi) = \operatorname{conj}(g(-\xi))` satisfies the same relation almost everywhere. -/
theorem ae_eq_conj_neg_of_ae_eq {m : Lp ℂ ∞ (volume : Measure E)} {g : E → ℂ}
    (hm : m =ᵐ[volume] g) (hg : ∀ ξ, g ξ = conj (g (-ξ))) : ∀ᵐ ξ, m ξ = conj (m (-ξ)) := by
  have hneg : ∀ᵐ ξ : E, m (-ξ) = g (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae hm
  filter_upwards [hm, hneg] with ξ h₁ h₂
  rw [h₁, h₂, hg]

/-- A conjugate-linear isometric involution {name}`star` of the values, such as complex conjugation
on $`\mathbb{C}`, conjugates and reflects the symbol of a Fourier multiplier on $`L^2`:
$`\operatorname{star}(T_m(f)) = T_{m'}(\operatorname{star}(f))` for
$`m'(\xi) = \operatorname{conj}(m(-\xi))`. In particular, if
$`m(-\xi) = \operatorname{conj}(m(\xi))`, then $`T_m` commutes with {name}`star`, and for
$`F = \mathbb{C}` it maps real functions to real functions. -/
theorem star_fourierMultiplierCLM_apply [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F]
    {m m' : Lp ℂ ∞ (volume : Measure E)} (hm : ∀ᵐ ξ, m' ξ = conj (m (-ξ)))
    (f : Lp F 2 (volume : Measure E)) :
    star (fourierMultiplierCLM F m f) = fourierMultiplierCLM F m' (star f) := by
  have h := fourierMultiplierCLM_conj_compLp hm
    (starL ℂ : F ≃L⋆[ℂ] F).toContinuousLinearMap (star f)
  rw [starL_compLp, starL_compLp, star_star] at h
  rw [h, star_star]

end MeasureTheory.Lp
