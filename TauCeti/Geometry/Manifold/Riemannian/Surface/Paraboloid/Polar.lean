/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Paraboloid.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Surface.Revolution.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The paraboloid in polar coordinates

Away from its vertex the paraboloid $`z = x^2 + y^2` is the surface of revolution of the profile
$`v \mapsto (v, v^2)`. In polar coordinates $`(\theta, r)` its Cartesian graph
{name}`TauCeti.Manifold.paraboloidGraph` is the revolution parametrization
$`(\theta, r) \mapsto (r \cos \theta, r \sin \theta, r^2)`
({forward}`TauCeti.Manifold.paraboloidGraph_polar`). The profile has squared speed $`1 + 4r^2`
({forward}`TauCeti.SurfaceOfRevolution.profileSpeedSq_id_sq`), so the metric induced by the graph is
$`r^2\, d\theta^2 + (1 + 4r^2)\, dr^2` in polar coordinates
({forward}`TauCeti.Manifold.inner_fderiv_paraboloidGraph_polar`): $`dz = 2r\, dr`, and
$`dx^2 + dy^2 = dr^2 + r^2\, d\theta^2`.

## References

* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_,
  [electronic edition](https://academicweb.nd.edu/~lnicolae/Lectures.pdf),
  Example 5.1.16, p. 211 (the metric of a surface of revolution).
-/

public section

namespace TauCeti

/-- The profile $`v \mapsto (v, v^2)` of the paraboloid has squared speed $`1 + 4v^2`. -/
@[simp]
theorem SurfaceOfRevolution.profileSpeedSq_id_sq (v : ℝ) :
    SurfaceOfRevolution.profileSpeedSq id (· ^ 2) v = 1 + 4 * v ^ 2 := by
  simp only [SurfaceOfRevolution.profileSpeedSq_def, deriv_id', one_pow, differentiableAt_fun_id,
    deriv_fun_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
  ring

namespace Manifold

/-- In polar coordinates $`(\theta, r)`, the Cartesian graph of the paraboloid $`z = x^2 + y^2` is
the surface of revolution of the profile $`v \mapsto (v, v^2)`. -/
theorem paraboloidGraph_polar (θ r : ℝ) :
    paraboloidGraph !₂[r * Real.cos θ, r * Real.sin θ] =
      SurfaceOfRevolution.parametrization id (· ^ 2) (θ, r) := by
  ext i
  fin_cases i
  · simp
  · simp
  · simp only [paraboloidGraph_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.reduceFinMk, Matrix.cons_val,
      SurfaceOfRevolution.parametrization_apply_two]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- *The paraboloid metric in polar coordinates.* The metric induced by the Cartesian graph of the
paraboloid $`z = x^2 + y^2` is $`r^2\, d\theta^2 + (1 + 4r^2)\, dr^2` in polar coordinates
$`(\theta, r)`. -/
theorem inner_fderiv_paraboloidGraph_polar (p w z : ℝ × ℝ) :
    inner ℝ
        (fderiv ℝ (fun q : ℝ × ℝ ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          p w)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          p z) =
      p.2 ^ 2 * w.1 * z.1 + (1 + 4 * p.2 ^ 2) * w.2 * z.2 := by
  have h : (fun q : ℝ × ℝ ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1]) =
      SurfaceOfRevolution.parametrization id (· ^ 2) :=
    funext fun q ↦ paraboloidGraph_polar q.1 q.2
  rw [h, SurfaceOfRevolution.inner_fderiv_parametrization differentiableAt_id (by fun_prop),
    SurfaceOfRevolution.profileSpeedSq_id_sq, id_eq]

end Manifold

end TauCeti
