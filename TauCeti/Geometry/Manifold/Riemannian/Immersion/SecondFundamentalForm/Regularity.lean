/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of the second fundamental form, the normal connection and the shape operator

Along an immersion that is $`C^{k+2}`, the second fundamental form of a $`C^k` field and a
$`C^{k+1}` field is a $`C^k` field along the map
({forward}`TauCeti.contMDiffAt_immersionSecondFundamentalForm`). At a point where the map has
injective differential, the normal connection and the shape operator of a $`C^{k+1}` field along the
map in the direction of a $`C^k` field are $`C^k`
({forward}`TauCeti.contMDiffAt_immersionNormalConnection`,
{forward}`TauCeti.contMDiffAt_immersionShapeOperator`), and they are differentiable for a $`C^2`
field and a differentiable direction
({forward}`TauCeti.mdifferentiableAt_immersionNormalConnection`,
{forward}`TauCeti.mdifferentiableAt_immersionShapeOperator`). These statements include boundary and
corner points of the source.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Chapter 8.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative Manifold
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section Regularity

variable [IsManifold J ∞ N] [T2Space N] {k : ℕ∞ω} [ENat.LEInfty k]
  [IsContMDiffRiemannianBundle J k F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (TangentSpace J : N → Type _)} [ContMDiffCovariantDerivative cov k]
  {f : M → N} {x : M}

/-- *The normal connection is $`C^k`*: at a point where {lean}`f` has injective differential,
$`\nabla^{\perp}_X \nu` is a $`C^k` field along {lean}`f` for a $`C^{k+1}` field {lean}`ν` along
{lean}`f` and a $`C^k` field {lean}`X`, a $`C^k` covariant derivative and a $`C^k` metric on
{lean}`N`. This includes boundary and corner points of the source. -/
theorem contMDiffAt_immersionNormalConnection
    (hinj : Function.Injective (mfderiv I J f x)) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent (k + 1) (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt k (T% X) x) :
    ContMDiffAt I J.tangent k
      (fun y ↦ TotalSpace.mk' F (f y) (immersionNormalConnection cov f ν X y)) x := by
  have hf : ContMDiffAt I J (k + 1) f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  simpa only [immersionNormalConnection_def, orthogonalNormalSpace_def] using
    hf.starProjection_orthogonal_range_mfderiv_apply le_rfl hinj
      (cov.contMDiffAt_alongMap_apply hν hX)

/-- *The second fundamental form is $`C^k`*: at a point where {lean}`f` is $`C^{k+2}` with injective
differential, $`B(X, Y)` is a $`C^k` field along {lean}`f` for a $`C^k` field {lean}`X` and a
$`C^{k+1}` field {lean}`Y`, a $`C^k` covariant derivative and a $`C^k` metric on {lean}`N`. This
includes boundary and corner points of the source. -/
theorem contMDiffAt_immersionSecondFundamentalForm (hf : ContMDiffAt I J (k + 1 + 1) f x)
    (hinj : Function.Injective (mfderiv I J f x)) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiffAt k (T% X) x) (hY : CMDiffAt (k + 1) (T% Y) x) :
    ContMDiffAt I J.tangent k
      (fun y ↦ TotalSpace.mk' F (f y) (immersionSecondFundamentalForm cov f X Y y)) x := by
  have hdf : ContMDiffAt I J.tangent (k + 1)
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Y y))) x := by
    simpa only [id_eq] using hf.mfderiv_apply_sectionAlong (b := id) hY le_rfl
  simpa only [immersionSecondFundamentalForm_def, immersionNormalConnection_def] using
    contMDiffAt_immersionNormalConnection (cov := cov) hinj hdf hX

/-- *The shape operator is $`C^k`*: at a point where {lean}`f` has injective differential,
$`A_{\nu} X` is a $`C^k` field along {lean}`f` for a $`C^{k+1}` field {lean}`ν` along {lean}`f` and
a $`C^k` field {lean}`X`, a $`C^k` covariant derivative and a $`C^k` metric on {lean}`N`. This
includes boundary and corner points of the source. -/
theorem contMDiffAt_immersionShapeOperator
    (hinj : Function.Injective (mfderiv I J f x)) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent (k + 1) (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt k (T% X) x) :
    ContMDiffAt I J.tangent k
      (fun y ↦ TotalSpace.mk' F (f y) (immersionShapeOperator cov f ν X y)) x := by
  simpa only [immersionShapeOperator_eq_immersionNormalConnection_sub] using
    ContMDiffAt.sub_sectionAlong (contMDiffAt_immersionNormalConnection (cov := cov) hinj hν hX)
      (cov.contMDiffAt_alongMap_apply hν hX)

end Regularity

section Differentiability

variable [IsManifold J ∞ N] [T2Space N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (TangentSpace J : N → Type _)} {n : ℕ∞ω} [ENat.LEInfty n]
  [ContMDiffCovariantDerivative cov n] {f : M → N} {x : M}

/-- At a point where {lean}`f` has injective differential, the normal connection
$`\nabla^{\perp}_X \nu` is differentiable along {lean}`f` for a field {lean}`ν` along {lean}`f`
which is $`C^2` there, a vector field {lean}`X` differentiable there, a $`C^1` metric and a
covariant derivative which is $`C^n` for some $`n \ge 1`. -/
theorem mdifferentiableAt_immersionNormalConnection (hn : 1 ≤ n)
    (hinj : Function.Injective (mfderiv I J f x)) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x) :
    MDifferentiableAt I J.tangent
      (fun y ↦ TotalSpace.mk' F (f y) (immersionNormalConnection cov f ν X y)) x := by
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  simpa only [immersionNormalConnection_def, orthogonalNormalSpace_def] using
    ((hf.starProjection_orthogonal_range_mfderiv (n := 1) (by norm_num) hinj).mdifferentiableAt
      one_ne_zero).clm_bundle_apply (cov.mdifferentiableAt_alongMap_apply hn hν hX)

/-- At a point where {lean}`f` has injective differential, the shape operator $`A_{\nu} X` is
differentiable along {lean}`f` for a field {lean}`ν` along {lean}`f` which is $`C^2` there, a vector
field {lean}`X` differentiable there, a $`C^1` metric and a covariant derivative which is $`C^n` for
some $`n \ge 1`. -/
theorem mdifferentiableAt_immersionShapeOperator (hn : 1 ≤ n)
    (hinj : Function.Injective (mfderiv I J f x)) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x) :
    MDifferentiableAt I J.tangent
      (fun y ↦ TotalSpace.mk' F (f y) (immersionShapeOperator cov f ν X y)) x := by
  simpa only [immersionShapeOperator_eq_immersionNormalConnection_sub] using
    MDifferentiableAt.sub_sectionAlong
      (mdifferentiableAt_immersionNormalConnection (cov := cov) hn hinj hν hX)
      (cov.mdifferentiableAt_alongMap_apply hn hν hX)

end Differentiability

end TauCeti
