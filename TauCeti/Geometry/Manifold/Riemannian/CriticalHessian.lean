/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# Riemannian and intrinsic Hessians

On a finite-dimensional Riemannian manifold, for a metric-compatible connection $`\nabla` and a
function $`f` which is $`C^2` at an interior point $`x`, the covariant derivative of the gradient of
$`f`, paired with the metric, is the critical Hessian of $`f` at $`x`, the second derivative of $`f`
in the preferred chart at $`x`, corrected by a first-order term:

$`\langle \nabla_v \operatorname{grad} f, w \rangle = \operatorname{criticalHessian}(f, x, v, w) - df_x(\nabla_v W)`,

where $`W` given by {name}`FiberBundle.extend` applied to $`E` and $`w` is the vector field with
constant coordinates $`w` in the preferred chart at $`x`. The correction $`\nabla_v W` is the
Christoffel map of $`\nabla` in that chart
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame")}`TauCeti.Manifold.covariantDerivative_extend_eq_christoffelMap`),
so away from critical points the connection, and for the Levi–Civita connection the metric, enters
the Hessian through the term $`df_x(\Gamma(w, v))`. Away from critical points both terms on the
right depend on the preferred chart; only their difference is coordinate-free. No torsion assumption
is needed.

At an interior critical point $`df_x = 0` and the correction vanishes: the pairing is the
critical Hessian for every metric-compatible connection. In particular the Riemannian Hessian
defined using the Levi–Civita connection is the critical Hessian there, so its value at a
critical point is independent of the chosen metric and connection, and the intrinsic Morse index
can be read from it.

In this finite-dimensional setting, the comparison requires only $`C^2` regularity of the function
at the point and a $`C^1` metric.

## Main results

* {forward}`TauCeti.inner_covariantDerivative_mgradient_eq_criticalHessian_sub`: the Hessian of $`f`
  for a metric-compatible connection is the critical Hessian minus $`df_x(\nabla_v W)`.
* {forward}`TauCeti.Manifold.hessian_eq_criticalHessian_sub`: the same for the Riemannian Hessian.
* {forward}`TauCeti.criticalHessian_apply_eq_inner_covariantDerivative` and
  {forward}`TauCeti.Manifold.hessian_eq_criticalHessian`: at an interior critical point, these
  Hessians are the critical Hessian.

## References

* J. Milnor, _Morse Theory_, Princeton University Press, 1963, §2.
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer, 2014, Chapter 1.
* J. M. Lee, _Introduction to Riemannian Manifolds_, GTM 176, 2nd ed., 2018, Chapter 4, for the
  Hessian and the Christoffel symbols of a connection in a chart.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x : M}

/-- *The Hessian of a metric-compatible connection in the preferred chart.* For any
metric-compatible connection $`\nabla` on a finite-dimensional Riemannian manifold and any interior
point {lean}`x` at which {lean}`f` is $`C^2`, pairing $`\nabla_v \operatorname{grad} f` with
{lean}`w` gives the critical Hessian of {lean}`f` at {lean}`x`, minus $`df_x(\nabla_v W)` for the
vector field $`W` with constant coordinates {lean}`w` in the preferred chart at {lean}`x`. That
correction is $`df_x` of the Christoffel map of $`\nabla` in this chart, and vanishes at critical
points. No torsion condition is needed. -/
theorem inner_covariantDerivative_mgradient_eq_criticalHessian_sub
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hx : I.IsInteriorPoint x)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : CovariantDerivative.IsMetricCompatible
      (I := I) (V := fun y : M ↦ TangentSpace I y) cov)
    (v w : TangentSpace I x) :
    inner ℝ (cov (Manifold.mgradient I f) x v) w =
      criticalHessian I f x v w - mvfderiv I f x (cov (FiberBundle.extend E w) x v) := by
  let : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgrad : MDifferentiableAt I I.tangent
      (fun y ↦ (Manifold.mgradient I f y : TangentBundle I M)) x :=
    (Manifold.contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero
  -- Metric compatibility differentiates `⟪grad f, W⟫ = df(W)`, whose derivative along `v` is the
  -- critical Hessian.
  have hmetric := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) hgrad
    (FiberBundle.mdifferentiableAt_extend I E w)
  simp only [Manifold.inner_mgradient, FiberBundle.extend_apply_self] at hmetric
  rw [← mvfderiv_mvfderiv_extend_eq_criticalHessian hf hx, hmetric, add_sub_cancel_right]

/-- For any metric-compatible connection, the derivative of the gradient at an interior critical
point on a finite-dimensional Riemannian manifold, paired with the metric, equals the intrinsic
critical Hessian. No torsion condition is needed. -/
theorem criticalHessian_apply_eq_inner_covariantDerivative
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hx : I.IsInteriorPoint x) (hcrit : mvfderiv I f x = 0)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : CovariantDerivative.IsMetricCompatible
      (I := I) (V := fun y : M ↦ TangentSpace I y) cov)
    (v w : TangentSpace I x) :
    criticalHessian I f x v w = inner ℝ (cov (Manifold.mgradient I f) x v) w := by
  rw [inner_covariantDerivative_mgradient_eq_criticalHessian_sub hf hx hcov, hcrit,
    zero_apply, sub_zero]

namespace Manifold

/-- *The Riemannian Hessian in the preferred chart.* At any interior point {lean}`x` at which
{lean}`f` is $`C^2` on a finite-dimensional Riemannian manifold, the Riemannian Hessian for a $`C^1`
metric is the critical Hessian, the second derivative of {lean}`f` in the preferred chart at
{lean}`x`, minus $`df_x(\nabla_v W)` for the Levi–Civita connection $`\nabla` and the vector field
$`W` with constant coordinates {lean}`w` in that chart. -/
theorem hessian_eq_criticalHessian_sub (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (v w : TangentSpace I x) :
    hessian I f x v w = criticalHessian I f x v w -
      mvfderiv I f x
        (CovariantDerivative.leviCivitaConnection I M (FiberBundle.extend E w) x v) := by
  rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
  exact inner_covariantDerivative_mgradient_eq_criticalHessian_sub hf hx
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) v w

/-- At an interior critical point of a finite-dimensional Riemannian manifold, the Riemannian
Hessian for any $`C^1` metric is the intrinsic Hessian. Only $`C^2` regularity of the function at
this point is required. -/
theorem hessian_eq_criticalHessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hx : I.IsInteriorPoint x) (hcrit : mvfderiv I f x = 0) (v w : TangentSpace I x) :
    hessian I f x v w = criticalHessian I f x v w := by
  rw [hessian_eq_criticalHessian_sub hf hx, hcrit, zero_apply, sub_zero]

end Manifold

end TauCeti
