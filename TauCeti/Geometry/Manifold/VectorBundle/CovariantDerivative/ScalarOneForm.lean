/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a connection by a scalar one-form

Let $`V` be a real vector bundle with a connection $`\nabla`, let $`J` be a field of endomorphisms
of $`V` and let $`\theta` be a smooth real one-form. The endomorphism-valued one-form
$`\theta \otimes J : (\sigma, v) \mapsto \theta(v) J \sigma`
({forward}`CovariantDerivative.smulRightOneForm`) gives the connection $`\nabla + \theta \otimes J`,
that is $`(\nabla + \theta \otimes J)_v \sigma = \nabla_v \sigma + \theta(v) J \sigma`, through
Mathlib's {name}`CovariantDerivative.addOneForm`.

This is how a connection on a line bundle twists a connection on $`V`. If $`V` is a complex vector
bundle, regarded as a real one with $`J` the multiplication by $`i`, then
$`\nabla + \theta \otimes J` is $`\nabla + i \theta`: changing a unitary connection on a line $`L`
by the imaginary one-form $`i \theta` changes the tensor product connection on $`V \otimes L` in
this way. For the spinor bundles of a $`\operatorname{Spin}^c` structure, changing the connection on
the determinant line by $`i b` changes the spin connection by $`i b / 2`, the twist by
$`\theta = b / 2`.

The main result computes the curvature of the twisted connection. If $`J` is parallel for $`\nabla`,
then

$`R^{\nabla + \theta \otimes J}(X, Y) \sigma = R^\nabla(X, Y) \sigma + d\theta(X, Y) J \sigma`

({forward}`CovariantDerivative.curvatureOperator_addOneForm_smulRightOneForm`): the terms quadratic
in $`\theta` cancel because $`J` commutes with itself, and the covariant exterior derivative of
$`\theta \otimes J` is $`d\theta \otimes J` because $`J` is parallel. For a complex line this is the
additivity of curvature under tensor products,
$`F_{\nabla \otimes (d + i\theta)} = F_\nabla + i\, d\theta`. The identity holds at a point, under
differentiability hypotheses there only. For a smooth $`J`, the same identity holds for the
pointwise curvature tensors,
$`R^{\nabla + \theta \otimes J}(u, v) \sigma = R^\nabla(u, v) \sigma + d\theta(u, v) J \sigma`, at a
point where $`J` is parallel along $`\sigma`
({forward}`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm`), and so for every fibre
vector at a point where $`J` is parallel
({forward}`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero`).

The twisted connection keeps the regularity of $`\nabla` when $`J` is smooth
({forward}`CovariantDerivative.contMDiffCovariantDerivative_addOneForm_smulRightOneForm`), and it is
metric for a metric $`\nabla` when every $`J(x)` is skew-adjoint
({forward}`CovariantDerivative.IsMetricCompatible.addOneForm_smulRightOneForm`), as multiplication
by $`i` is for a Hermitian metric.

## Main results

* {forward}`CovariantDerivative.smulRightOneForm`: the endomorphism-valued one-form
  $`\theta \otimes J`.
* {forward}`CovariantDerivative.curvatureOperator_addOneForm_smulRightOneForm`: the curvature of
  $`\nabla + \theta \otimes J` for a parallel $`J`.
* {forward}`CovariantDerivative.contMDiffCovariantDerivative_addOneForm_smulRightOneForm`:
  smoothness of $`\nabla + \theta \otimes J`.
* {forward}`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm`: the pointwise
  curvature tensor of $`\nabla + \theta \otimes J`.
* {forward}`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero`: the
  same on every fibre vector, at a point where $`J` is parallel.
* {forward}`CovariantDerivative.IsMetricCompatible.addOneForm_smulRightOneForm`: metric
  compatibility of $`\nabla + \theta \otimes J`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience,
  1963, Chapter II, §5 (the structure equation of a connection).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle VectorField TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Bundle

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]

/-- The *endomorphism-valued one-form $`\theta \otimes J`* of a real one-form {lean}`θ` and a field
{lean}`J` of endomorphisms: $`(\theta \otimes J)(\sigma, v) = \theta(v) J \sigma`
({forward}`CovariantDerivative.smulRightOneForm_apply`). Adding it to a connection $`\nabla` gives
the twisted connection
$`(\nabla + \theta \otimes J)_v \sigma = \nabla_v \sigma + \theta(v) J \sigma`. As in
{name}`CovariantDerivative.addOneForm`, the section value comes before the tangent vector. -/
def smulRightOneForm (θ : SmoothForm I M ℝ 1) (J : Π x : M, V x →L[ℝ] V x) :
    Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x :=
  fun x ↦ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (TangentSpace I x) (V x)
    (SmoothForm.degreeOneEquiv θ x)).comp (J x)

@[simp]
theorem smulRightOneForm_apply (θ : SmoothForm I M ℝ 1) (J : Π x : M, V x →L[ℝ] V x) (x : M)
    (u : V x) (v : TangentSpace I x) :
    smulRightOneForm θ J x u v = θ.val x ![v] • J x u := by
  simp [smulRightOneForm]

/-- The twisted connection $`\nabla + \theta \otimes J` evaluates as
$`\nabla_v \sigma + \theta(v) J \sigma`. -/
theorem addOneForm_smulRightOneForm_apply [FiberBundle F V] (cov : _root_.CovariantDerivative I F V)
    (θ : SmoothForm I M ℝ 1) (J : Π x : M, V x →L[ℝ] V x) (σ : Π x : M, V x) (x : M)
    (v : TangentSpace I x) :
    cov.addOneForm (smulRightOneForm θ J) σ x v = cov σ x v + θ.val x ![v] • J x (σ x) := by
  simp [addOneForm_apply]

/-- *The twisted connection commutes with {lean}`J` wherever $`\nabla` does.* If
$`\nabla_v (J \sigma) = J \nabla_v \sigma` at {lean}`x`, then
$`(\nabla + \theta \otimes J)_v (J \sigma) = J (\nabla + \theta \otimes J)_v \sigma` there. -/
theorem addOneForm_smulRightOneForm_apply_comm [FiberBundle F V]
    (cov : _root_.CovariantDerivative I F V) (θ : SmoothForm I M ℝ 1)
    (J : Π x : M, V x →L[ℝ] V x) {σ : Π x : M, V x} {x : M} {v : TangentSpace I x}
    (h : cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v)) :
    cov.addOneForm (smulRightOneForm θ J) (fun y ↦ J y (σ y)) x v =
      J x (cov.addOneForm (smulRightOneForm θ J) σ x v) := by
  rw [addOneForm_smulRightOneForm_apply, addOneForm_smulRightOneForm_apply, h, map_add, map_smul]

/-- *Curvature of a connection twisted by a scalar one-form.* Let {lean}`J` be a field of
endomorphisms of {lean}`V` and {lean}`θ` a smooth real one-form. If $`J \sigma` is differentiable at
{lean}`x` with $`\nabla_v (J \sigma) = J \nabla_v \sigma` there, then the curvature of
$`\nabla + \theta \otimes J` is

$`R^{\nabla + \theta \otimes J}(X, Y) \sigma = R^\nabla(X, Y) \sigma + d\theta(X, Y) J \sigma`

at {lean}`x`. The other hypotheses are the differentiability at {lean}`x` of the vector fields and
of the sections $`\nabla_X \sigma`, $`\nabla_Y \sigma`, which the outer covariant derivatives
differentiate. -/
theorem curvatureOperator_addOneForm_smulRightOneForm [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : _root_.CovariantDerivative I F V) (θ : SmoothForm I M ℝ 1)
    (J : Π x : M, V x →L[ℝ] V x) {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hXσ : MDiffAt (T% (fun y ↦ cov σ y (X y))) x)
    (hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x)
    (hJσ : MDiffAt (T% (fun y ↦ J y (σ y))) x)
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v)) :
    curvatureOperator (cov.addOneForm (smulRightOneForm θ J)) X Y σ x =
      curvatureOperator cov X Y σ x + mextDeriv θ.val x ![X x, Y x] • J x (σ x) := by
  -- The coefficients `θ(Z)` of the twist are differentiable functions.
  have hθ {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ θ.val y ![Z y]) x := by
    simpa only [Matrix.vec_single_eq_const] using
      θ.mdifferentiableAt_apply_vectorField (V := fun _ ↦ Z) (fun _ ↦ hZ)
  -- The twist of `σ` along `Z` is the section `θ(Z) • J σ`.
  have htw (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ smulRightOneForm θ J y (σ y) (Z y)) = fun y ↦ θ.val y ![Z y] • J y (σ y) :=
    funext fun y ↦ smulRightOneForm_apply θ J y (σ y) (Z y)
  have hdiff {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) :
      MDiffAt (T% (fun y ↦ smulRightOneForm θ J y (σ y) (Z y))) x := by
    simpa only [smulRightOneForm_apply, Pi.smul_apply'] using (hθ hZ).smul_section hJσ
  -- The Leibniz rule and the parallelism of `J` differentiate the twist.
  have hcov {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
      cov (fun y ↦ θ.val y ![Z y] • J y (σ y)) x v =
        θ.val x ![Z x] • J x (cov σ x v) + mvfderiv I (fun y ↦ θ.val y ![Z y]) x v • J x (σ x) := by
    have h := cov.isCovariantDerivativeOnUniv.leibniz hJσ (hθ hZ)
    rw [Pi.smul_def'] at h
    rw [h]
    simp [hJ]
  rw [curvatureOperator_addOneForm cov _ hXσ hYσ (hdiff hX) (hdiff hY), htw, htw, hcov hY,
    hcov hX, SmoothForm.mextDeriv_apply_one hX hY]
  simp only [smulRightOneForm_apply, map_smul, smul_apply]
  module

end Bundle

section Smooth

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- *The twisted connection is as regular as the twist.* If $`\nabla` is a $`C^n` connection and
{lean}`J` is a $`C^n` field of endomorphisms, $`n \le \infty`, then $`\nabla + \theta \otimes J` is
a $`C^n` connection. -/
theorem contMDiffCovariantDerivative_addOneForm_smulRightOneForm {n : WithTop ℕ∞} [ENat.LEInfty n]
    {cov : _root_.CovariantDerivative I F V} (hcov : ContMDiffCovariantDerivative cov n)
    (θ : SmoothForm I M ℝ 1) {J : Π x : M, V x →L[ℝ] V x}
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x))) :
    ContMDiffCovariantDerivative (cov.addOneForm (smulRightOneForm θ J)) n := by
  refine hcov.addOneForm ?_
  have hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv θ x)) :=
    (SmoothForm.degreeOneEquiv θ).contMDiff.of_le ENat.LEInfty.out
  let _ : ∀ x : M, IsNormableSpace ℝ (TangentSpace I x) :=
    fun x ↦ instIsNormableSpaceTangentSpace I x
  have hA : smulRightOneForm θ J = fun x ↦ ((SmoothForm.degreeOneEquiv θ x).smulRight (J x)).flip :=
    funext fun x ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by simp
  rw [hA]
  exact ContMDiff.clm_bundle_flip (V₁ := fun x : M ↦ TangentSpace I x) (V₂ := V) (V₃ := V)
    fun x ↦ (hθ x).clm_bundle_smulRight (hJ x)

/-- *The curvature tensor of a connection twisted by a scalar one-form.* Let $`\nabla` be a smooth
connection, {lean}`J` a smooth field of endomorphisms and {lean}`θ` a smooth real one-form. If
{lean}`J` is parallel along a smooth section {lean}`σ` at {lean}`x`,
$`\nabla_v (J \sigma) = J \nabla_v \sigma`, then the pointwise curvature tensor of the smooth
connection $`\nabla + \theta \otimes J` is

$`R^{\nabla + \theta \otimes J}(u, v) \sigma = R^\nabla(u, v) \sigma + d\theta(u, v) J \sigma`

at {lean}`x`, for all tangent vectors {lean}`u` and {lean}`v` at {lean}`x`. -/
theorem curvatureTensor_addOneForm_smulRightOneForm [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (θ : SmoothForm I M ℝ 1) {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) {x : M}
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v)) (u v : TangentSpace I x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).curvatureTensor x u v (σ x) =
      cov.curvatureTensor x u v (σ x) + mextDeriv θ.val x ![u, v] • J x (σ x) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hσ' : CMDiff (∞ + 1) (T% σ) := by simpa using hσ
  rw [curvatureTensor_apply _ x hX hY hσ, curvatureTensor_apply _ x hX hY hσ,
    curvatureOperator_addOneForm_smulRightOneForm cov θ J (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) ((cov.contMDiff_apply hX hσ').mdifferentiableAt (by simp))
      ((cov.contMDiff_apply hY hσ').mdifferentiableAt (by simp))
      ((hJs.clm_bundle_apply hσ).mdifferentiableAt (by simp)) hJ]

/-- *The curvature tensor of a connection twisted along a parallel field.* Let $`\nabla` be a smooth
connection, {lean}`θ` a smooth real one-form and {lean}`J` a smooth field of endomorphisms which is
parallel at {lean}`x`, $`(\nabla J)(x) = 0`. Then the pointwise curvature tensor of
$`\nabla + \theta \otimes J` at {lean}`x` is

$`R^{\nabla + \theta \otimes J}(u, v) s = R^\nabla(u, v) s + d\theta(u, v) J s`

for all tangent vectors {lean}`u`, {lean}`v` and every fibre vector {lean}`s` at {lean}`x`. -/
theorem curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (θ : SmoothForm I M ℝ 1) {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (x : M) (hJp : cov.hom cov J x = 0) (u v : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).curvatureTensor x u v s =
      cov.curvatureTensor x u v s + mextDeriv θ.val x ![u, v] • J x s := by
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ s
  exact curvatureTensor_addOneForm_smulRightOneForm cov θ hJs hσ
    (covariantDerivative_clm_apply_of_hom_eq_zero cov cov ((hJs x).mdifferentiableAt (by simp))
      ((hσ x).mdifferentiableAt (by simp)) hJp) u v

end Smooth

section Metric

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- *The twisted connection of a metric connection by skew-adjoint endomorphisms is metric.* If
$`\nabla` is metric and every $`J(x)` is skew-adjoint, as multiplication by $`i` is for a Hermitian
metric, then $`\nabla + \theta \otimes J` is metric for every real one-form {lean}`θ`. -/
theorem IsMetricCompatible.addOneForm_smulRightOneForm {cov : _root_.CovariantDerivative I F V}
    (hcov : cov.IsMetricCompatible) (θ : SmoothForm I M ℝ 1) {J : Π x : M, V x →L[ℝ] V x}
    (hJ : ∀ x (u w : V x), inner ℝ (J x u) w = -inner ℝ u (J x w)) :
    (cov.addOneForm (smulRightOneForm θ J)).IsMetricCompatible :=
  (hcov.addOneForm_iff _).2 fun x v u w ↦ by
    simp [inner_smul_left, inner_smul_right, hJ]

end Metric

end CovariantDerivative
