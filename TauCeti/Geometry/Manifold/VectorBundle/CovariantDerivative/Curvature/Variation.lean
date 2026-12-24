/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Parametric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of the curvature of a family of connections

Let $`\nabla^s` be a one-parameter family of covariant derivatives on the tangent bundle of $`M`.
The difference $`\nabla^s - \nabla^t` is a tensor, Mathlib's {name}`CovariantDerivative.difference`,
vanishing at $`s = t`; write $`\Gamma'` for its derivative at $`s = t`, so that
$`\Gamma'(Z, Y) = \partial_s \nabla^s_Y Z` at $`s = t`. With the convention of
{name}`CovariantDerivative.addOneForm`, $`\Gamma'(Z, Y)` is the one-form $`\Gamma'` evaluated on the
direction $`Y` and applied to $`Z`. This file proves that if $`\nabla^t` is torsion free at $`x`,
then the curvature $`R^s(X, Y) Z` varies by

$`\partial_s R^s(X, Y) Z = (\nabla^t_X \Gamma')(Z, Y) - (\nabla^t_Y \Gamma')(Z, X)` at $`s = t`,

where
$`(\nabla_X \Gamma')(Z, Y) = \nabla_X (\Gamma'(Z, Y)) - \Gamma'(\nabla_X Z, Y) - \Gamma'(Z, \nabla_X Y)`
is the covariant derivative of $`\Gamma'` as a tensor. This is the linearization at $`A = 0` of the
curvature of $`\nabla + A`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm")}`CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero`).

The family is only required to be differentiable in $`s` through its difference tensor, and the
vector fields $`\nabla^s_X Z` and $`\nabla^s_Y Z` to be jointly $`C^2` in $`(s, y)`; the step which
commutes the parameter derivative with the outer covariant derivative $`\nabla^t_X` is
{name}`CovariantDerivative.hasDerivAt_apply_of_contMDiffAt`, and the parameter derivatives of
$`\nabla^s_v \sigma` and $`\nabla^s_v (\nabla^s_Y Z)` are
{name}`TauCeti.Manifold.hasDerivAt_covariantDerivative_apply_of_hasDerivAt_difference` and
{name}`TauCeti.Manifold.hasDerivAt_covariantDerivative_covariantDerivative_of_hasDerivAt_difference`.
No metric is involved.

When the vector fields $`\nabla^s_X Z` are jointly $`C^2` for all smooth $`X` and $`Z`, $`\Gamma'`
is a differentiable section of $`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))`, since on a
local frame it is the parameter derivative of $`\nabla^s_X Z`
({name}`TauCeti.Manifold.mdifferentiableAt_deriv_difference_of_hasDerivAt_difference`). Then
$`\nabla^t\Gamma'` is the covariant derivative of $`\Gamma'` for the connection induced by
$`\nabla^t` on this iterated Hom bundle ({name}`CovariantDerivative.hom`), and the formula becomes
the pointwise identity

$`\partial_s R^s(u, v) w = (\nabla^t_u \Gamma')(w, v) - (\nabla^t_v \Gamma')(w, u)`

for the curvature tensors $`R^s` at a point. Since
$`\operatorname{Ric}(u, v) = \operatorname{tr}(w \mapsto R(w, u) v)`, the parameter derivative of
the Ricci tensor is the trace of that of the curvature tensor; this needs neither a metric nor
vanishing torsion. Contracting the curvature formula gives the Palatini identity

$`\partial_s \operatorname{Ric}^s(u, v) = \operatorname{tr}(w \mapsto (\nabla^t_w \Gamma')(v, u)) - \operatorname{tr}(w \mapsto (\nabla^t_u \Gamma')(v, w))`
at $`s = t`.

## Main results

* {forward}`TauCeti.Manifold.hasDerivAt_curvatureOperator_of_hasDerivAt_difference`: the first
  variation of the curvature of a family of connections.
* {forward}`TauCeti.Manifold.hasDerivAt_curvatureTensor_of_hasDerivAt_difference`: the first
  variation of the curvature tensor at a point, in terms of the covariant derivative of $`\Gamma'`.
* {forward}`TauCeti.Manifold.hasDerivAt_ricciTensor_of_hasDerivAt_curvatureTensor`: the first
  variation of the Ricci tensor is the trace of that of the curvature tensor.
* {forward}`TauCeti.Manifold.hasDerivAt_ricciTensor_of_hasDerivAt_difference`: the Palatini identity
  for the first variation of the Ricci tensor of a family of connections, and
  {forward}`TauCeti.Manifold.hasDerivAt_ricciTensor_sum_of_hasDerivAt_difference` its form in a
  basis.

## References

* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.K, Theorem 1.174(b).
* B. Chow and D. Knopf, _The Ricci Flow: An Introduction_, AMS (2004), Chapter 3, Lemma 3.2.
-/

public section

noncomputable section

open Bundle FiberBundle Filter VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
  {t : ℝ} {x : M}

/-- *The first variation of the curvature of a family of connections.* Let $`\nabla^s` be a family
of covariant derivatives on $`TM` whose difference tensors $`\nabla^s - \nabla^t` have derivative
$`\Gamma'` at $`s = t` near {lean}`x`, with $`\nabla^t` torsion free at {lean}`x`. Let {lean}`X`,
{lean}`Y` be differentiable at {lean}`x`, let {lean}`Z` be differentiable near {lean}`x`, and let
$`\nabla^s_X Z` and $`\nabla^s_Y Z` be jointly $`C^2` in $`(s, y)` at $`(t, x)`. Then the curvature
$`R^s(X, Y) Z` at {lean}`x` has parameter derivative

$`(\nabla^t_X \Gamma')(Z, Y) - (\nabla^t_Y \Gamma')(Z, X)`

at {lean}`t`, where
$`(\nabla_X \Gamma')(Z, Y) = \nabla_X (\Gamma'(Z, Y)) - \Gamma'(\nabla_X Z, Y) - \Gamma'(Z, \nabla_X Y)`
and $`\Gamma'(Z, Y)` is the one-form $`\Gamma'` evaluated on {lean}`Y` and applied to {lean}`Z`, so
that $`\Gamma'(Z, Y) = \partial_s \nabla^s_Y Z`. -/
theorem hasDerivAt_curvatureOperator_of_hasDerivAt_difference [IsManifold I 2 M]
    {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hC : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ (cov s).difference (cov t) y) (C y) t)
    (htors : (cov t).torsion x = 0) {X Y Z : Π y : M, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y)
    (hXZ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (cov q.1 Z q.2 (X q.2))) (t, x))
    (hYZ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (cov q.1 Z q.2 (Y q.2))) (t, x)) :
    HasDerivAt (fun s ↦ (cov s).curvatureOperator X Y Z x)
      ((cov t (fun y ↦ C y (Z y) (Y y)) x (X x) - C x (cov t Z x (X x)) (Y x) -
          C x (Z x) (cov t Y x (X x))) -
        (cov t (fun y ↦ C y (Z y) (X y)) x (Y x) - C x (cov t Z x (Y x)) (X x) -
          C x (Z x) (cov t X x (Y x)))) t := by
  have hY' :=
    hasDerivAt_covariantDerivative_covariantDerivative_of_hasDerivAt_difference hC hZ hYZ (X x)
  have hX' :=
    hasDerivAt_covariantDerivative_covariantDerivative_of_hasDerivAt_difference hC hZ hXZ (Y x)
  have hbr := hasDerivAt_covariantDerivative_apply_of_hasDerivAt_difference hC.self_of_nhds
    hZ.self_of_nhds (mlieBracket I X Y x)
  -- The Lie bracket is `∇ᵗ_X Y - ∇ᵗ_Y X`, since `∇ᵗ` is torsion free at `x`.
  have hb : mlieBracket I X Y x = cov t Y x (X x) - cov t X x (Y x) := by
    have h := (cov t).torsion_apply hX hY
    simp only [htors, zero_apply] at h
    exact (sub_eq_zero.mp h.symm).symm
  refine (((hY'.sub hX').sub hbr).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ CovariantDerivative.curvatureOperator_apply _ _ _ _ _)
  rw [hb, map_sub]
  -- Rearrange the six terms, read in the model space `E`.
  have key (a b c d p q : E) : a - d - p - (c - b - q) = a + b - (c + d) - (p - q) := by abel
  exact (key _ _ _ _ _ _).symm

section Tensor

variable [T2Space M] [IsManifold I ∞ M]
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]

/-- *The first variation of the curvature tensor of a family of connections.* Let $`\nabla^s` be a
family of smooth covariant derivatives on $`TM` whose difference tensors $`\nabla^s - \nabla^t` have
derivative $`\Gamma'` at $`s = t` near {lean}`x`, with $`\nabla^t` torsion free at {lean}`x`.
Suppose that for smooth vector fields $`X` and $`Z` the vector fields $`\nabla^s_X Z` are jointly
$`C^2` in $`(s, y)` at $`(t, x)`; then $`\Gamma'` is a section of
$`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))` differentiable at {lean}`x`. Write
$`\nabla^t\Gamma'` for the covariant derivative of $`\Gamma'` along the connection induced by
$`\nabla^t` on $`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))`, so that
$`(\nabla^t\Gamma')(x)(u)(w)(v)` is $`(\nabla^t_u \Gamma')(w, v)`. Then for $`u, v, w \in T_x M` the
curvature tensors satisfy

$`\partial_s R^s(u, v) w = (\nabla^t_u \Gamma')(w, v) - (\nabla^t_v \Gamma')(w, u)` at $`s = t`. -/
theorem hasDerivAt_curvatureTensor_of_hasDerivAt_difference
    (hC : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ (cov s).difference (cov t) y) (C y) t)
    (htors : (cov t).torsion x = 0)
    (hreg : ∀ X Z : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Z) →
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) 2
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (cov q.1 Z q.2 (X q.2))) (t, x))
    (u v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).curvatureTensor x u v w)
      ((cov t).hom ((cov t).hom (cov t)) C x u w v -
        (cov t).hom ((cov t).hom (cov t)) C x v w u) t := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hXd := (hX x).mdifferentiableAt (by simp)
  have hYd := (hY x).mdifferentiableAt (by simp)
  have hZd := (hZ x).mdifferentiableAt (by simp)
  have hCd := mdifferentiableAt_deriv_difference_of_hasDerivAt_difference hC hreg
  rw [CovariantDerivative.hom_hom_apply _ _ _ hCd hZd hYd,
    CovariantDerivative.hom_hom_apply _ _ _ hCd hZd hXd]
  simp_rw [CovariantDerivative.curvatureTensor_apply _ x hX hY hZ]
  exact hasDerivAt_curvatureOperator_of_hasDerivAt_difference hC htors hXd hYd
    (Eventually.of_forall fun y ↦ (hZ y).mdifferentiableAt (by simp)) (hreg X Z hX hZ)
    (hreg Y Z hY hZ)

/-- *The first variation of the Ricci tensor is the trace of that of the curvature tensor.* Let
$`\nabla^s` be a family of smooth covariant derivatives on $`TM`, and let $`u, v \in T_x M`. If for
every $`w \in T_x M` the curve $`s \mapsto R^s(w, u) v` has derivative $`D(w)` at {lean}`t`, for a
linear map {lean}`D` of $`T_x M`, then $`s \mapsto \operatorname{Ric}^s(u, v)` has derivative
$`\operatorname{tr} D` at {lean}`t`. Neither a metric nor vanishing torsion is needed. -/
theorem hasDerivAt_ricciTensor_of_hasDerivAt_curvatureTensor {u v : TangentSpace I x}
    {D : TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hD : ∀ w, HasDerivAt (fun s ↦ (cov s).curvatureTensor x w u v) (D w) t) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v) (LinearMap.trace ℝ (TangentSpace I x) D) t := by
  -- The tangent space at `x` is the model space `E`, whose normed structure differentiates
  -- endomorphisms and their trace.
  let R : ℝ → E →L[ℝ] E := fun s ↦ LinearMap.toContinuousLinearMap
    ((((cov s).curvatureTensor x).flip u).flip v : E →ₗ[ℝ] E)
  have hR : HasDerivAt R (LinearMap.toContinuousLinearMap (D : E →ₗ[ℝ] E)) t :=
    hasDerivAt_clm_apply.mpr hD
  have h := (traceCLM ℝ E).hasFDerivAt.comp_hasDerivAt t hR
  simp only [R, Function.comp_def, traceCLM_apply] at h
  simp only [CovariantDerivative.ricciTensor_apply]
  exact h

/-- *The Palatini identity for a family of connections.* In the setting of
{name}`hasDerivAt_curvatureTensor_of_hasDerivAt_difference`, write $`\nabla^t\Gamma'` for the
covariant derivative of $`\Gamma'` along the connection induced by $`\nabla^t` on
$`\operatorname{Hom}(TM, \operatorname{Hom}(TM, TM))`, so that $`(\nabla^t\Gamma')(x)(u)(w)(v)` is
$`(\nabla^t_u \Gamma')(w, v)`. Then for $`u, v \in T_x M`,

$`\partial_s \operatorname{Ric}^s(u, v) = \operatorname{tr}(w \mapsto (\nabla^t_w \Gamma')(v, u)) - \operatorname{tr}(w \mapsto (\nabla^t_u \Gamma')(v, w))`
at $`s = t`.

The first trace is that of the endomorphism $`w \mapsto (\nabla^t\Gamma')(x)(w)(v)(u)`, obtained
from $`(\nabla^t\Gamma')(x)` by flipping its arguments, and the second that of
$`(\nabla^t\Gamma')(x)(u)(v)`. No metric is involved. -/
theorem hasDerivAt_ricciTensor_of_hasDerivAt_difference
    (hC : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ (cov s).difference (cov t) y) (C y) t)
    (htors : (cov t).torsion x = 0)
    (hreg : ∀ X Z : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Z) →
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) 2
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (cov q.1 Z q.2 (X q.2))) (t, x))
    (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (LinearMap.trace ℝ (TangentSpace I x)
          (((((cov t).hom ((cov t).hom (cov t)) C x).toLinearMap₁₂.compr₂
              (ContinuousLinearMap.coeLM ℝ)).flip v).flip u) -
        LinearMap.trace ℝ (TangentSpace I x) ((cov t).hom ((cov t).hom (cov t)) C x u v)) t := by
  rw [← map_sub]
  refine hasDerivAt_ricciTensor_of_hasDerivAt_curvatureTensor fun w ↦ ?_
  simpa using hasDerivAt_curvatureTensor_of_hasDerivAt_difference hC htors hreg w u v

/-- *The Palatini identity for a family of connections, in a basis.* In the setting of
{name}`hasDerivAt_ricciTensor_of_hasDerivAt_difference`, for every basis {lean}`b` of $`T_x M`,

$`\partial_s \operatorname{Ric}^s(u, v) = \sum_i b_i^* ((\nabla^t_{b_i} \Gamma')(v, u) - (\nabla^t_u \Gamma')(v, b_i))`
at $`s = t`,

where $`b_i^*` is the $`i`-th coordinate in {lean}`b`. -/
theorem hasDerivAt_ricciTensor_sum_of_hasDerivAt_difference
    (hC : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ (cov s).difference (cov t) y) (C y) t)
    (htors : (cov t).torsion x = 0)
    (hreg : ∀ X Z : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Z) →
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) 2
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (cov q.1 Z q.2 (X q.2))) (t, x))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (∑ i, b.repr ((cov t).hom ((cov t).hom (cov t)) C x (b i) v u -
        (cov t).hom ((cov t).hom (cov t)) C x u v (b i)) i) t := by
  classical
  refine (hasDerivAt_ricciTensor_of_hasDerivAt_difference hC htors hreg u v).congr_deriv ?_
  rw [← map_sub, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

end Tensor

end TauCeti.Manifold
