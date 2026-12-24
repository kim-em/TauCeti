/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of the curvature of a family of nondegenerate metrics

Let $`g` be a smooth family of nondegenerate metrics on $`M`, of any signature, parametrized by a
manifold $`P`, let $`c` be a parameter curve which is $`C^2` at $`t`, and let $`\nabla^s` be a
Levi-Civita connection of $`g_{c s}` for $`s` near $`t`. Write $`\Gamma'` for the derivative at
$`s = t` of the difference tensor $`\nabla^s - \nabla^t` (Mathlib's
{name}`CovariantDerivative.difference`), so that $`\Gamma'(Y, v) = \partial_s \nabla^s_v Y`; it is
the tensor of the first variation formula of the Levi-Civita connection
({name (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.two_mul_apply_deriv_difference_eq_derivBilinearTensor)}`ContMDiffNondegenerateMetricFamily.two_mul_apply_deriv_difference_eq_derivBilinearTensor`).
This file proves that the curvature $`R^s(X, Y) Z` varies by

$`\partial_s R^s(X, Y) Z = (\nabla^t_X \Gamma')(Z, Y) - (\nabla^t_Y \Gamma')(Z, X)` at $`s = t`,

where
$`(\nabla_X \Gamma')(Z, Y) = \nabla_X (\Gamma'(Z, Y)) - \Gamma'(\nabla_X Z, Y) - \Gamma'(Z, \nabla_X Y)`.

Since $`\Gamma'` is a smooth section of $`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))`
({name (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.contMDiff_deriv_difference_of_isLeviCivitaConnection)}`contMDiff_deriv_difference_of_isLeviCivitaConnection`),
$`\nabla^t\Gamma'` is the covariant derivative of $`\Gamma'` for the connection $`\nabla^t` induced
on this iterated Hom bundle ({name}`CovariantDerivative.hom`), and the formula becomes the pointwise
identity

$`\partial_s R^s(u, v) w = (\nabla^t_u \Gamma')(w, v) - (\nabla^t_v \Gamma')(w, u)`

for the curvature tensors $`R^s` at a point, which is what the Ricci variation contracts. This is
the general pointwise formula
{name}`TauCeti.Manifold.hasDerivAt_curvatureTensor_of_hasDerivAt_difference` for families of
connections.

The curvature formula is the general variation formula for torsion-free families of connections,
{name}`TauCeti.Manifold.hasDerivAt_curvatureOperator_of_hasDerivAt_difference`. Its hypotheses hold
for Levi-Civita connections: the difference tensors are differentiable in $`s` by the first
variation of the Levi-Civita connection, and $`(s, y) \mapsto \nabla^s_X Z(y)` is jointly $`C^2` by
the joint regularity of the Levi-Civita connections of a smooth metric family
({name (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.contMDiffOn_covariantDerivative_of_isLeviCivitaConnection)}`ContMDiffNondegenerateMetricFamily.contMDiffOn_covariantDerivative_of_isLeviCivitaConnection`),
transferred to $`\nabla^s` by uniqueness of the Levi-Civita connection.

## Main results

In the namespace {name}`TauCeti.Manifold.ContMDiffNondegenerateMetricFamily`:

* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.hasDerivAt_curvatureOperator_of_isLeviCivitaConnection)}`hasDerivAt_curvatureOperator_of_isLeviCivitaConnection`:
  the first variation of the curvature.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.hasDerivAt_curvatureTensor_of_isLeviCivitaConnection)}`hasDerivAt_curvatureTensor_of_isLeviCivitaConnection`:
  the first variation of the curvature tensor at a point, in terms of the covariant derivative of
  $`\Gamma'`.

## References

* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.K, Theorem 1.174.
* B. Chow and D. Knopf, _The Ricci Flow: An Introduction_, AMS (2004), Chapter 3, Lemma 3.2.
* P. Topping, _Lectures on the Ricci Flow_, LMS Lecture Note Series 325, CUP (2006), Section 2.3.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (g : ContMDiffNondegenerateMetricFamily I M IP P) {c : ℝ → P}
  {cov : ℝ → CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {t : ℝ}

variable [IsManifold IP 1 P] {x : M}

/-- *The first variation of the curvature of a family of nondegenerate metrics.* Let {lean}`g` be a
smooth family of nondegenerate metrics parametrized by {lean}`P`, let {lean}`c` be a parameter curve
which is $`C^2` at {lean}`t`, and let $`\nabla^s` be a Levi-Civita connection of $`g_{c s}` for $`s`
near {lean}`t`. Write $`\Gamma'` for the derivative at {lean}`t` of $`\nabla^s - \nabla^t`, the
variation of the Levi-Civita connection characterized by
{name}`two_mul_apply_deriv_difference_eq_derivBilinearTensor`, so that
$`\Gamma'(Z, Y) = \partial_s \nabla^s_Y Z`. Then for vector fields {lean}`X`, {lean}`Y` which are
$`C^2` at {lean}`x` and {lean}`Z` which is $`C^3` at {lean}`x`, the curvature $`R^s(X, Y) Z` at
{lean}`x` has parameter derivative

$`(\nabla^t_X \Gamma')(Z, Y) - (\nabla^t_Y \Gamma')(Z, X)`

at {lean}`t`, where
$`(\nabla_X \Gamma')(Z, Y) = \nabla_X (\Gamma'(Z, Y)) - \Gamma'(\nabla_X Z, Y) - \Gamma'(Z, \nabla_X Y)`.
-/
theorem hasDerivAt_curvatureOperator_of_isLeviCivitaConnection
    (hc : ContMDiffAt 𝓘(ℝ) IP 2 c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s))
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x)
    (hZ : CMDiffAt 3 (T% Z) x) :
    HasDerivAt (fun s ↦ (cov s).curvatureOperator X Y Z x)
      ((cov t (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t (Z y) (Y y)) x (X x) -
          deriv (fun s ↦ (cov s).difference (cov t) x) t (cov t Z x (X x)) (Y x) -
          deriv (fun s ↦ (cov s).difference (cov t) x) t (Z x) (cov t Y x (X x))) -
        (cov t (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t (Z y) (X y)) x (Y x) -
          deriv (fun s ↦ (cov s).difference (cov t) x) t (cov t Z x (Y x)) (X x) -
          deriv (fun s ↦ (cov s).difference (cov t) x) t (Z x) (cov t X x (Y x)))) t := by
  have hZ' : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hZ).mono fun y hy ↦
      hy.mdifferentiableAt (by simp)
  exact hasDerivAt_curvatureOperator_of_hasDerivAt_difference
    (Eventually.of_forall (g.hasDerivAt_difference_of_isLeviCivitaConnection
      (hc.mdifferentiableAt (by norm_num)) hcov))
    (congrFun hcov.self_of_nhds.torsion x) (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp)) hZ'
    (g.contMDiffAt_covariantDerivative_apply_of_isLeviCivitaConnection hc hcov hX hZ)
    (g.contMDiffAt_covariantDerivative_apply_of_isLeviCivitaConnection hc hcov hY hZ)

variable [T2Space M]

/-- *The first variation of the curvature tensor of a family of nondegenerate metrics.* Let
{lean}`g` be a smooth family of nondegenerate metrics parametrized by {lean}`P`, let {lean}`c` be a
parameter curve which is $`C^2` at {lean}`t`, and let $`\nabla^s` be a Levi-Civita connection of
$`g_{c s}` for $`s` near {lean}`t`. Write $`\Gamma'` for the derivative at {lean}`t` of
$`\nabla^s - \nabla^t`, and $`\nabla^t\Gamma'` for its covariant derivative along the connection
induced by $`\nabla^t` on $`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))`, so that
$`\nabla^t\Gamma'(x, u, w, v)` is $`(\nabla^t_u \Gamma')(w, v)`. Then for $`u, v, w \in T_x M` the
curvature tensors satisfy

$`\partial_s R^s(u, v) w = (\nabla^t_u \Gamma')(w, v) - (\nabla^t_v \Gamma')(w, u)` at $`s = t`.

The smoothness instances of the connections $`\nabla^s` are needed to state the curvature tensor;
they hold for Levi-Civita connections of smooth metrics by
{name}`ContMDiffNondegenerateMetric.IsLeviCivitaConnection.contMDiffCovariantDerivative`. -/
theorem hasDerivAt_curvatureTensor_of_isLeviCivitaConnection
    [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]
    (hc : ContMDiffAt 𝓘(ℝ) IP 2 c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s)) (x : M)
    (u v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).curvatureTensor x u v w)
      ((cov t).hom ((cov t).hom (cov t))
          (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) x u w v -
        (cov t).hom ((cov t).hom (cov t))
          (fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) x v w u) t :=
  hasDerivAt_curvatureTensor_of_hasDerivAt_difference
    (Eventually.of_forall (g.hasDerivAt_difference_of_isLeviCivitaConnection
      (hc.mdifferentiableAt (by norm_num)) hcov))
    (congrFun hcov.self_of_nhds.torsion x)
    (fun _ _ hX hZ ↦ g.contMDiffAt_covariantDerivative_apply_of_isLeviCivitaConnection
      hc hcov
      ((hX x).of_le (by simp)) ((hZ x).of_le (by simp)))
    u v w

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
