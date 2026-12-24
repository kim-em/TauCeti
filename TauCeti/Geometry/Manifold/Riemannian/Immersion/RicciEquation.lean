/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# The Ricci equation of an immersion

Let $`f : M \to N` be a map with injective differential at $`x` into a Riemannian manifold with a
smooth metric-compatible connection $`\nabla` on $`TN`. For a field $`\nu` along $`f` and a vector
field $`X` on $`M`, write $`\nabla^{\perp}_X \nu = (\nabla_X \nu)^{\perp}` for the normal connection
({name}`TauCeti.immersionNormalConnection`) and $`A_{\nu} X = -(\nabla_X \nu)^{\top}` for the shape
operator ({name}`TauCeti.immersionShapeOperator`), whose values lie in
$`\operatorname{range} df \subseteq TN`. The *Ricci equation*
({forward}`TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add`) computes
the curvature of the normal connection: for fields $`\eta`, $`\xi` along $`f`, $`\xi` normal near
$`x`, and vector fields $`X`, $`Y`,

$`\langle \nabla^{\perp}_X \nabla^{\perp}_Y \eta - \nabla^{\perp}_Y \nabla^{\perp}_X \eta - \nabla^{\perp}_{[X, Y]} \eta, \xi \rangle = \langle R^N(df(X), df(Y)) \eta, \xi \rangle`
$`+ \langle A_{\eta} Y, A_{\xi} X \rangle - \langle A_{\eta} X, A_{\xi} Y \rangle`

at $`x`, with Lee's sign convention
$`R(X, Y) Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z`. Neither a metric on
$`M` nor a torsion hypothesis on $`\nabla` is used, and $`\eta` need not be normal.

The proof applies the commutator identity for covariant differentiation along $`f`
({name}`CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`) to $`\eta`, and splits
$`\nabla_Y \eta = \nabla^{\perp}_Y \eta - A_{\eta} Y` by the Weingarten decomposition
({name}`TauCeti.neg_immersionShapeOperator_add_immersionNormalConnection`). Both pieces are
differentiable at $`x` ({name}`TauCeti.mdifferentiableAt_immersionNormalConnection` and
{name}`TauCeti.mdifferentiableAt_immersionShapeOperator`). Paired with $`\xi`, the derivative of
$`\nabla^{\perp}_Y \eta` gives the normal connection term, and the derivative of the tangent field
$`A_{\eta} Y` gives
$`-\langle A_{\eta} Y, \nabla_X \xi \rangle = \langle A_{\eta} Y, A_{\xi} X \rangle` by the metric
product rule along $`f`, since $`\langle A_{\eta} Y, \xi \rangle` vanishes near $`x`.

When $`M` carries a metric for which $`df_x` is isometric and $`\nabla` is torsion-free, the
shape-operator terms combine into the commutator
$`[S_{\eta}, S_{\xi}] = S_{\eta} S_{\xi} - S_{\xi} S_{\eta}` of the pointwise shape operators
$`S_{\nu} : T_x M \to T_x M` ({name}`TauCeti.immersionShapeOperatorAt`,
{name}`TauCeti.inner_immersionShapeOperator_sub_inner_immersionShapeOperator`). For $`\eta` also
normal near $`x` the Ricci equation then reads

$`\langle R^{\perp}(X, Y) \eta, \xi \rangle = \langle R^N(df(X), df(Y)) \eta, \xi \rangle + \langle [S_{\eta}, S_{\xi}] X, Y \rangle`,

with
$`R^{\perp}(X, Y) \eta = \nabla^{\perp}_X \nabla^{\perp}_Y \eta - \nabla^{\perp}_Y \nabla^{\perp}_X \eta - \nabla^{\perp}_{[X, Y]} \eta`.

## Main results

* {forward}`TauCeti.inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub`: the normal part
  of $`\nabla_X \nabla_Y \eta` is $`\nabla^{\perp}_X \nabla^{\perp}_Y \eta` plus a shape operator
  term.
* {forward}`TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add`: the Ricci
  equation.
* {forward}`TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add_lie`: the
  Ricci equation with the commutator of shape operators.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 8 (the fundamental equations of a submanifold), whose sign conventions are followed
  here.
-/

public section

open Bundle Filter Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {f : M → N} {x : M}

/-- *The normal part of a second covariant derivative along an immersion.* Let $`\nabla` be a smooth
metric-compatible connection on $`TN`, {lean}`f` a map with injective differential at {lean}`x`,
{lean}`η` a field along {lean}`f` which is $`C^2` at {lean}`x` (so {lean}`f` is $`C^2` there too),
{lean}`ξ` a field along {lean}`f` with a differentiable reading at {lean}`x` which is normal near
{lean}`x`, and {lean}`Y` a vector field differentiable at {lean}`x`. Then for every vector field
{lean}`X`,
$`\langle \nabla_X \nabla_Y \eta, \xi \rangle = \langle \nabla^{\perp}_X \nabla^{\perp}_Y \eta, \xi \rangle - \langle A_{\eta} Y, A_{\xi} X \rangle`
at {lean}`x`. -/
theorem inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hinj : Function.Injective (mfderiv I J f x))
    {η ξ : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    (hξ : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ξ (f x)) x)
    (hξn : ∀ᶠ y in 𝓝 x, ξ y ∈ orthogonalNormalSpace I J f y)
    (X : Π y : M, TangentSpace I y) {Y : Π y : M, TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    inner ℝ (cov.alongMap I f (fun y ↦ cov.alongMap I f η y (Y y)) x (X x)) (ξ x) =
      inner ℝ (immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η Y y) X x)
          (ξ x) -
        inner ℝ (immersionShapeOperator cov f η Y x) (immersionShapeOperator cov f ξ X x) := by
  have hξx : ξ x ∈ orthogonalNormalSpace I J f x := hξn.self_of_nhds
  have hf1 : MDifferentiableAt I J f x :=
    ((contMDiffAt_proj (TangentSpace J)).comp x hη).mdifferentiableAt (by simp)
  have hbase := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hNd := mdifferentiableAt_sectionCoord f _ (mdifferentiableAt_immersionNormalConnection
    (cov := cov) (n := ∞) (by simp) hinj hη hY) hbase
  have hAd := mdifferentiableAt_sectionCoord f _ (mdifferentiableAt_immersionShapeOperator
    (cov := cov) (n := ∞) (by simp) hinj hη hY) hbase
  -- The Weingarten decomposition `∇_Y η = ∇^⊥_Y η - A_η Y`.
  have hsplit : (fun y ↦ cov.alongMap I f η y (Y y)) =
      (fun y ↦ immersionNormalConnection cov f η Y y) -
        fun y ↦ immersionShapeOperator cov f η Y y := by
    funext y
    rw [Pi.sub_apply, ← neg_immersionShapeOperator_add_immersionNormalConnection η Y y]
    abel
  rw [hsplit, cov.alongMap_sub f _ _ hNd hAd, sub_apply, inner_sub_left,
    ← inner_immersionNormalConnection_of_mem _ X hξx]
  -- The tangent field `A_η Y` is orthogonal to `ξ` near `x`.
  have h0 : (fun y ↦ inner ℝ (immersionShapeOperator cov f η Y y) (ξ y)) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hξn] with y hy
    exact inner_immersionShapeOperator_eq_zero_of_mem η Y hy
  have hd := hcov.mvfderiv_inner_alongMap hf1 hAd hξ (X x)
  rw [h0.mvfderiv_eq, mvfderiv_const, zero_apply] at hd
  -- The tangent vector `A_η Y` pairs with `∇_X ξ` only through its tangential part `-A_ξ X`.
  rw [← neg_immersionShapeOperator_add_immersionNormalConnection ξ X x, inner_add_right,
    inner_neg_right,
    inner_immersionShapeOperator_eq_zero_of_mem η Y (immersionNormalConnection_mem ξ X x)] at hd
  linarith

/-- *The Ricci equation.* Let $`\nabla` be a smooth metric-compatible connection on $`TN`, {lean}`f`
a map with injective differential at {lean}`x`, {lean}`η` a field along {lean}`f` which is $`C^2` at
{lean}`x` (so {lean}`f` is $`C^2` there too), {lean}`ξ` a field along {lean}`f` with a
differentiable reading at {lean}`x` which is normal near {lean}`x`, and {lean}`X`, {lean}`Y` vector
fields differentiable at {lean}`x`. Then at {lean}`x`, the curvature of the normal connection
$`\nabla^{\perp}` satisfies
$`\langle \nabla^{\perp}_X \nabla^{\perp}_Y \eta - \nabla^{\perp}_Y \nabla^{\perp}_X \eta - \nabla^{\perp}_{[X, Y]} \eta, \xi \rangle = \langle R^N(df(X), df(Y)) \eta, \xi \rangle + \langle A_{\eta} Y, A_{\xi} X \rangle - \langle A_{\eta} X, A_{\xi} Y \rangle`,
where $`A` is the shape operator {name}`TauCeti.immersionShapeOperator`. -/
theorem inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hinj : Function.Injective (mfderiv I J f x))
    {η ξ : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    (hξ : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ξ (f x)) x)
    (hξn : ∀ᶠ y in 𝓝 x, ξ y ∈ orthogonalNormalSpace I J f y)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    inner ℝ (immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η Y y) X x -
          immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η X y) Y x -
          immersionNormalConnection cov f η (mlieBracket I X Y) x) (ξ x) =
      inner ℝ (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (η x))
          (ξ x) +
        inner ℝ (immersionShapeOperator cov f η Y x) (immersionShapeOperator cov f ξ X x) -
        inner ℝ (immersionShapeOperator cov f η X x) (immersionShapeOperator cov f ξ Y x) := by
  have hξx : ξ x ∈ orthogonalNormalSpace I J f x := hξn.self_of_nhds
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hη hX hY,
    inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
    inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub hcov hinj hη hξ hξn X hY,
    inner_alongMap_alongMap_eq_inner_immersionNormalConnection_sub hcov hinj hη hξ hξn Y hX,
    inner_immersionNormalConnection_of_mem η (mlieBracket I X Y) hξx]
  ring

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- *The Ricci equation with the commutator of shape operators.* Let $`\nabla` be a smooth
metric-compatible torsion-free connection on $`TN` (the Levi-Civita connection), {lean}`M` carry a
metric for which $`df_x` is isometric, {lean}`η` a field along {lean}`f` which is $`C^2` at
{lean}`x` and normal near {lean}`x`, {lean}`ξ` a field along {lean}`f` with a differentiable reading
at {lean}`x` which is normal near {lean}`x`, and {lean}`X`, {lean}`Y` vector fields differentiable
at {lean}`x`. Then at {lean}`x`,
$`\langle R^{\perp}(X, Y) \eta, \xi \rangle = \langle R^N(df(X), df(Y)) \eta, \xi \rangle + \langle [S_{\eta}, S_{\xi}] X, Y \rangle`,
where
$`R^{\perp}(X, Y) \eta = \nabla^{\perp}_X \nabla^{\perp}_Y \eta - \nabla^{\perp}_Y \nabla^{\perp}_X \eta - \nabla^{\perp}_{[X, Y]} \eta`.
-/
theorem inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add_lie
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree)
    (hg : ∀ v w : TangentSpace I x, ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {η ξ : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    (hηn : ∀ᶠ y in 𝓝 x, η y ∈ orthogonalNormalSpace I J f y)
    (hξ : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f ξ (f x)) x)
    (hξn : ∀ᶠ y in 𝓝 x, ξ y ∈ orthogonalNormalSpace I J f y)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    ⟪immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η Y y) X x -
          immersionNormalConnection cov f (fun y ↦ immersionNormalConnection cov f η X y) Y x -
          immersionNormalConnection cov f η (mlieBracket I X Y) x, ξ x⟫_ℝ =
      ⟪cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (η x), ξ x⟫_ℝ +
        ⟪⁅immersionShapeOperatorAt (I := I) cov f x (η x),
            immersionShapeOperatorAt (I := I) cov f x (ξ x)⁆ (X x), Y x⟫_ℝ := by
  have hinj : Function.Injective (mfderiv I J f x) :=
    ((mfderiv I J f x).toLinearMap.isometryOfInner hg).injective
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hη
  have hηd := mdifferentiableAt_sectionCoord f η (hη.mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  rw [inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add hcov hinj hη hξ hξn hX
    hY, add_sub_assoc,
    inner_immersionShapeOperator_sub_inner_immersionShapeOperator hcov ht hf hg hηd hηn hξ hξn]

end TauCeti
