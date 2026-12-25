/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The surface measure of the unit circle of $`\mathbb{C}` is arc length

Mathlib's surface measure {name}`MeasureTheory.Measure.toSphere` of μ on the unit sphere of a
finite-dimensional real normed space is defined through cones:
$`\operatorname{toSphere}(\mu)(s) = d \cdot \mu((0, 1) \cdot s)`. For the plane $`\mathbb{C}` with
its Lebesgue measure it is the arc-length measure of the unit circle, parametrized by
$`\theta \mapsto \operatorname{circleMap}(0, 1, \theta) = \exp(\theta i)` on one period
$`(0, 2\pi]`. So the sphere integrals in which the mean-value properties of (sub)harmonic functions
are stated become the angular integrals in which Mathlib's circle averages
{name}`Real.circleAverage` are computed.

The surface measure has total mass $`2\pi` ({name}`TauCeti.toSphere_volume_apply_univ`), so it is
$`2\pi` times the uniform law on the circle, which is the image of Haar probability on the angles
$`\operatorname{AddCircle}(2\pi)` under $`\theta \mapsto \exp(\theta i)`
({name}`TauCeti.Probability.map_homeomorphCircle'_haarAddCircle`). Hence the surface measure is the
image of Lebesgue measure on $`\operatorname{AddCircle}(2\pi)`, whose integrals are those over the
period $`(0, 2\pi]`.

## Main declarations

* {forward}`TauCeti.toSphere_volume_eq_circleArcLength`:
  {lean}`(MeasureTheory.volume : MeasureTheory.Measure ℂ).toSphere` on the unit circle of
  $`\mathbb{C}` is the arc-length measure {name}`TauCeti.circleArcLength`, the image of Lebesgue
  measure on $`\operatorname{AddCircle}(2\pi)` under $`\theta \mapsto \exp(\theta i)`.
* {forward}`TauCeti.lintegral_toSphere_eq_lintegral_circleMap`: for every
  $`f : \mathbb{C} \to \mathbb{R}\ge0\infty`, $`\int^{-}_{u \in S^1} f(u)` against
  {lean}`(MeasureTheory.volume : MeasureTheory.Measure ℂ).toSphere` equals
  $`\int^{-}_{\theta \in (0, 2\pi]} f(\exp(\theta i))`.
* {forward}`TauCeti.erealIntegral_toSphere_eq_erealIntegral_circleMap`: the same for the
  extended-real integral {name}`MeasureTheory.erealIntegral` of every $`f : \mathbb{C} \to`
  {name}`EReal`.
* {forward}`TauCeti.toSphere_univ_eq_ofReal_two_mul_pi`,
  {forward}`TauCeti.toSphere_real_univ_eq_two_mul_pi`: the unit circle has length $`2\pi`, in
  $`\mathbb{R}\ge0\infty` and in $`\mathbb{R}`.
-/

public section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace TauCeti

local instance instFactTwoPiPosHaarToSphere : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The unit circle of $`\mathbb{C}` has mass $`2\pi` for the surface measure
{lean}`(MeasureTheory.volume : MeasureTheory.Measure ℂ).toSphere`. -/
theorem toSphere_univ_eq_ofReal_two_mul_pi :
    (volume : Measure ℂ).toSphere univ = ENNReal.ofReal (2 * π) := by
  rw [toSphere_volume_apply_univ, Complex.finrank_real_complex]
  norm_num

/-- *The surface measure of the unit circle of $`\mathbb{C}` is arc length*:
{lean}`(MeasureTheory.volume : MeasureTheory.Measure ℂ).toSphere` is the arc-length measure
{name}`TauCeti.circleArcLength`, the image of Lebesgue measure on the angles
$`\operatorname{AddCircle}(2\pi)` under $`\theta \mapsto \exp(\theta i)`
({name}`AddCircle.homeomorphCircle'`). -/
theorem toSphere_volume_eq_circleArcLength : (volume : Measure ℂ).toSphere = circleArcLength := by
  let h : AddCircle (2 * π) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hh : AddCircle.haarAddCircle.map h = Probability.uniformSphereMeasure ℂ :=
    Probability.map_homeomorphCircle'_haarAddCircle
  -- `Circle` is by definition the subtype `sphere (0 : ℂ) 1`, so `h` is `homeomorphCircle'` itself.
  rw [circleArcLength_def]
  change _ = (volume : Measure (AddCircle (2 * π))).map h
  -- The surface measure is `2π` times the uniform law, the image of Haar probability on angles.
  rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.map_smul _ h.measurable.aemeasurable, hh,
    Probability.uniformSphereMeasure_def, smul_smul, toSphere_univ_eq_ofReal_two_mul_pi,
    ENNReal.mul_inv_cancel (by simp [pi_pos]) ENNReal.ofReal_ne_top, one_smul]

/-- *The surface measure of the unit circle of $`\mathbb{C}` is arc length*, for nonnegative
functions: the integral of a function $`f : \mathbb{C} \to \mathbb{R}\ge0\infty` over the unit
circle against {lean}`(MeasureTheory.volume : MeasureTheory.Measure ℂ).toSphere` is its integral
along the parametrization {lean}`fun θ : ℝ => circleMap 0 1 θ` over one period $`(0, 2\pi]`. -/
theorem lintegral_toSphere_eq_lintegral_circleMap (f : ℂ → ℝ≥0∞) :
    ∫⁻ u : sphere (0 : ℂ) 1, f u ∂(volume : Measure ℂ).toSphere =
      ∫⁻ θ in Ioc 0 (2 * π), f (circleMap 0 1 θ) := by
  let h : AddCircle (2 * π) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  -- `Circle` is by definition the subtype `sphere (0 : ℂ) 1`, so `h` is `homeomorphCircle'` itself
  -- and its values coerce to `ℂ` as the values of `Circle.exp` do (`homeomorphCircle'_apply_mk`).
  have hcoe (t : ℝ) : ((h t : sphere (0 : ℂ) 1) : ℂ) = Circle.exp t := rfl
  have hmeas : (volume : Measure ℂ).toSphere = (volume : Measure (AddCircle (2 * π))).map h :=
    toSphere_volume_eq_circleArcLength.trans circleArcLength_def
  rw [hmeas, h.measurableEmbedding.lintegral_map,
    ← AddCircle.lintegral_preimage (2 * π) 0, zero_add]
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [hcoe, Circle.coe_exp, circleMap_zero, Complex.ofReal_one, one_mul]

/-- *The surface measure of the unit circle of $`\mathbb{C}` is arc length*, for extended-real
functions: the extended-real integral of a function {lean}`f : ℂ → EReal` over the unit circle
against {lean}`(MeasureTheory.volume : MeasureTheory.Measure ℂ).toSphere` is its extended-real
integral along {lean}`fun θ : ℝ => circleMap 0 1 θ` over $`(0, 2\pi]`. -/
theorem erealIntegral_toSphere_eq_erealIntegral_circleMap (f : ℂ → EReal) :
    erealIntegral (volume : Measure ℂ).toSphere (fun u ↦ f u) =
      erealIntegral (volume.restrict (Ioc 0 (2 * π))) fun θ ↦ f (circleMap 0 1 θ) := by
  rw [erealIntegral_def, erealIntegral_def,
    lintegral_toSphere_eq_lintegral_circleMap fun z ↦ (f z).toENNReal,
    lintegral_toSphere_eq_lintegral_circleMap fun z ↦ (-f z).toENNReal]

/-- The unit circle of $`\mathbb{C}` has length $`2\pi` for the surface measure
{lean}`(MeasureTheory.volume : MeasureTheory.Measure ℂ).toSphere`.
-/
theorem toSphere_real_univ_eq_two_mul_pi : (volume : Measure ℂ).toSphere.real univ = 2 * π := by
  rw [measureReal_def, toSphere_univ_eq_ofReal_two_mul_pi, ENNReal.toReal_ofReal two_pi_pos.le]

end TauCeti
