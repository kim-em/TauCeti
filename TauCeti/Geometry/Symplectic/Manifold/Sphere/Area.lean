/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic area of the two-sphere

Let $`E` be an oriented real inner product space of dimension three. The volume form
$`\operatorname{vol}(u, \cdot, \cdot)` of its unit sphere $`S^2`
({name}`Orientation.sphereVolumeForm`) is a symplectic form. On a surface the Liouville measure of a
symplectic form is its measure $`|\sigma|` ({name}`TauCeti.SmoothTwoForm.liouvilleMeasure_one`), so
the area $`4\pi` of the sphere ({name}`Orientation.measure_sphereVolumeForm_univ`, computed on the
Riemann sphere) is its total Liouville measure
({forward}`Orientation.liouvilleMeasure_sphereVolumeForm_univ`). Rescaling the form by $`r` gives
Liouville measure $`4\pi |r|` ({forward}`Orientation.liouvilleMeasure_smul_sphereVolumeForm_univ`).

For the unit sphere of $`\mathbb{R}^3` the volume form is the area form
$`\sigma_x(v, w) = x \cdot (v \times w)` ({name}`TauCeti.sphereAreaForm_eq_sphereVolumeForm`), so
these results give its areas $`4\pi` and $`4\pi |r|`: after rewriting with that identity,
{tactic}`simp` evaluates the area $`4\pi`. The Duistermaat–Heckman measure of its height function
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Sphere")}`TauCeti.duistermaatHeckmanMeasure_sphereAreaForm_height`)
gives the same area $`4\pi` independently.

## Main results

* {forward}`Orientation.liouvilleMeasure_sphereVolumeForm_univ`: the Liouville measure of $`S^2` is
  $`4\pi`.
* {forward}`Orientation.liouvilleMeasure_smul_sphereVolumeForm_univ`: the volume form of $`S^2`
  scaled by $`r` has Liouville measure $`4\pi |r|`.
-/

public section

noncomputable section

open Metric Module Set MeasureTheory
open scoped Manifold

namespace TauCeti

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2 + 1)]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- *The Liouville measure of the two-sphere is $`4\pi`.* The volume form of the unit sphere of an
oriented three-dimensional inner product space, regarded as a symplectic form, has total Liouville
measure $`4\pi`. -/
@[simp]
theorem _root_.Orientation.liouvilleMeasure_sphereVolumeForm_univ
    (o : Orientation ℝ E (Fin (2 + 1))) :
    SmoothTwoForm.liouvilleMeasure 1 o.sphereVolumeForm (univ : Set (sphere (0 : E) 1)) =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [SmoothTwoForm.liouvilleMeasure_one]
  exact o.measure_sphereVolumeForm_univ

/-- *The rescaled Liouville measure of the two-sphere.* The volume form of the unit sphere of an
oriented three-dimensional inner product space, scaled by {lean}`r`, has total Liouville measure
$`4\pi |r|`. -/
theorem _root_.Orientation.liouvilleMeasure_smul_sphereVolumeForm_univ
    (o : Orientation ℝ E (Fin (2 + 1))) (r : ℝ) :
    SmoothTwoForm.liouvilleMeasure 1 (r • o.sphereVolumeForm) (univ : Set (sphere (0 : E) 1)) =
      ENNReal.ofReal (4 * Real.pi * |r|) := by
  have h : SmoothTwoForm.liouvilleMeasure 1 (r • o.sphereVolumeForm)
      (univ : Set (sphere (0 : E) 1)) = ENNReal.ofReal |r| * ENNReal.ofReal (4 * Real.pi) := by
    simp
  rw [h, ← ENNReal.ofReal_mul (abs_nonneg r), mul_comm]

end Orientation

end TauCeti
