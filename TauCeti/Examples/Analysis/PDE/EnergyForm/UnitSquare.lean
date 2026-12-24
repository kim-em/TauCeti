/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Antisymmetric
public import TauCeti.Analysis.PDE.Spectrum.Box
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import scripts.DocRoles

set_option doc.verso true

/-!
# A constant antisymmetric coefficient on the unit square

The principal coefficient $`a = [[1, -1], [1, 1]] = 1 + J`, with $`J = [[0, -1], [1, 0]]` the
rotation by a right angle, has the quadratic form $`\xi \cdot a \xi = \|\xi\|^2` of the Laplacian,
and on $`H^1(\Omega) \times H^1_0(\Omega)` its energy form is the Dirichlet form, which is symmetric
({name}`TauCeti.PDE.energyFormH1_one_add_const_smul_skew`). On $`H^1(\Omega) \times H^1(\Omega)` it
is not: on the open unit square $`(0, 1)^2`, the coordinate functions $`x_0` and $`x_1` have
$`B(x_0, x_1) = \int \nabla x_1 \cdot a \nabla x_0 = a_{10} = 1` and $`B(x_1, x_0) = a_{01} = -1`,
where $`B(u, v) = \int_{\Omega} \nabla v \cdot a \nabla u`
({forward}`TauCeti.Examples.SkewUnitSquare.energyFormH1_eq_one_and_eq_neg_one`). The constant
antisymmetric part $`J` contributes the boundary term $`\int_{\Omega} \nabla v \cdot J \nabla u`,
which vanishes when $`v` vanishes on the boundary, but not for the coordinate functions; in any
dimension a nonzero constant matrix added to the principal coefficient is seen this way
({name}`TauCeti.PDE.exists_energyFormH1_add_const_ne`).

## Main declarations

* {forward}`TauCeti.Examples.SkewUnitSquare.energyFormH1_eq_one_and_eq_neg_one`: the coordinate
  functions $`x_0`, $`x_1` on $`(0, 1)^2` have $`B(x_0, x_1) = 1` and $`B(x_1, x_0) = -1` for
  $`a = [[1, -1], [1, 1]]`.
-/

public section

namespace TauCeti.Examples.SkewUnitSquare

open MeasureTheory PDE
open scoped Gradient

/-- The open unit square $`(0, 1)^2` has volume $`1`. -/
private theorem volume_real_boxDomain_zero_one :
    volume.real (boxDomain (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  simp [Measure.real, volume_boxDomain]

/-- *On $`H^1(\Omega) \times H^1(\Omega)` a constant antisymmetric part leaves a boundary term.* On
the open unit square $`(0, 1)^2` with $`a = [[1, -1], [1, 1]]` and $`b = c = 0`, the elements
$`u, v \in H^1((0, 1)^2)` represented by the coordinate functions $`x_0` and $`x_1` satisfy
$`B(u, v) = 1` and $`B(v, u) = -1`. So the energy form is not symmetric on $`H^1((0, 1)^2)`,
although on $`H^1 \times H^1_0` it is the Dirichlet form
({name}`TauCeti.PDE.energyFormH1_one_add_const_smul_skew`). -/
theorem energyFormH1_eq_one_and_eq_neg_one {u v : W1p volume (boxDomain (0 : Fin 2 → ℝ) 1) 2}
    (hu : W1p.value u =ᵐ[volume.restrict
      (boxDomain (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ x 0)
    (hv : W1p.value v =ᵐ[volume.restrict
      (boxDomain (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ x 1) :
    energyFormH1 (fun _ ↦ !![1, -1; 1, 1]) 0 0 u v = 1 ∧
      energyFormH1 (fun _ ↦ !![1, -1; 1, 1]) 0 0 v u = -1 := by
  have hcoord : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (boxDomain (0 : Fin 2 → ℝ) 1) := fun i ↦
    (by fun_prop : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦ x i).contDiffOn
  have hgrad : ∀ i : Fin 2, ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) =
      fun _ ↦ EuclideanSpace.single i 1 := fun i ↦
    funext (gradient_euclideanSpace_apply i)
  have hu' := W1p.gradient_ae_eq_of_contDiffOn u (hcoord 0) hu
  have hv' := W1p.gradient_ae_eq_of_contDiffOn v (hcoord 1) hv
  rw [hgrad] at hu' hv'
  rw [energyFormH1_const_zero_zero_of_gradient_ae_eq _ hu' hv',
    energyFormH1_const_zero_zero_of_gradient_ae_eq _ hv' hu', volume_real_boxDomain_zero_one]
  simp

end TauCeti.Examples.SkewUnitSquare
