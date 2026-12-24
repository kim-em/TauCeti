/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ThirdCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The commutator of the rough Laplacian with the covariant derivative

Let $`\nabla` be a smooth connection on a vector bundle $`V` over a Riemannian manifold $`M`, and
$`\nabla^T` a smooth torsion-free metric connection on the tangent bundle, such as the Levi-Civita
connection. The covariant derivative $`\nabla\sigma` of a smooth section $`\sigma` of $`V` is a
section of $`\operatorname{Hom}(TM, V)`, which carries the connection induced by $`\nabla^T` and
$`\nabla`, and so has its own rough Laplacian $`\nabla\cdot\nabla(\nabla\sigma)`. This file computes
its difference with the covariant derivative of the rough Laplacian of $`\sigma`: for every
orthonormal basis $`e_i` of the tangent space at $`x` and every tangent vector $`v`,

$`\nabla^*\nabla(\nabla\sigma)(v) - \nabla_v(\nabla^*\nabla\sigma) = \sum_i \left(2 R(v, e_i) \nabla_{e_i}\sigma + (\nabla_{e_i}R)(v, e_i) \sigma - \nabla_{R^T(v, e_i) e_i} \sigma\right)`

({forward (full := CovariantDerivative.roughLaplacian_covariantDerivative_apply_sub_covariantDerivative_roughLaplacian)}`roughLaplacian_covariantDerivative_apply_sub_covariantDerivative_roughLaplacian`),
where $`R` is the curvature of $`\nabla`, $`\nabla R` its covariant derivative
({name}`CovariantDerivative.derivCurvatureTensor`), and $`R^T` the curvature of $`\nabla^T`. For the
Levi-Civita connection, $`\sum_i R^T(v, e_i) e_i` is the vector metric-dual to the Ricci curvature
$`\operatorname{Ric}(v, \cdot)`. On the trivial line bundle, where $`R = 0`, this is the identity
$`\nabla^*\nabla\, df = d(\nabla^*\nabla f) - \operatorname{Ric}(df)` behind the Bochner formula for
functions
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic")}`TauCeti.Manifold.laplaceBeltrami_norm_sq_mgradient`).

This is the rule for differentiating an equation of Laplace type once. If $`\sigma` solves
$`\nabla\cdot\nabla\sigma = \Phi(\sigma)`, then $`\nabla\sigma` solves
$`\nabla^*\nabla(\nabla\sigma) = \nabla\Phi(\sigma) + (\text{curvature terms})`, whose curvature
terms are of order zero in $`\nabla\sigma` and $`\sigma`. Pairing with $`\nabla\sigma` gives
differential inequalities for $`|\nabla\sigma|^2`, the input of maximum-principle bounds on the
gradient such as Taubes's gradient bound for large-parameter Seiberg–Witten solutions
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.GradientBound")}`TauCeti.SeibergWitten.norm_sq_add_mul_norm_sq_le`).

Both sides are computed through the third covariant derivative
$`\nabla^3\sigma(u, w, z) = (\nabla_u \nabla^2\sigma)(w, z)`, the covariant derivative of the
section $`\nabla^2\sigma` of $`\operatorname{Hom}(TM, \operatorname{Hom}(TM, V))`:

* $`\nabla^*\nabla(\nabla\sigma)(v) = -\sum_i \nabla^3\sigma(e_i, e_i, v)`, since the second
  covariant derivative of $`\nabla\sigma` is $`\nabla^3\sigma`
  ({name}`CovariantDerivative.secondCovariantDerivative_covariantDerivative`,
  {forward}`CovariantDerivative.roughLaplacian_covariantDerivative_apply_eq_sum`);
* $`\nabla_v(\nabla^*\nabla\sigma) = -\sum_i \nabla^3\sigma(v, e_i, e_i)`, since a metric connection
  commutes with the metric trace
  ({forward}`CovariantDerivative.covariantDerivative_roughLaplacian_eq_sum`, an instance of
  {name}`CovariantDerivative.IsMetricCompatible.covariantDerivative_metricTrace`);
* the Ricci identities for $`\nabla^3\sigma` swap its first two and its last two slots
  ({module}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ThirdCovariantDerivative`).

## References

* P. Petersen, _Riemannian Geometry_, 3rd ed., Springer GTM 171 (2016), Chapter 9 (the Bochner
  technique and the commutation of covariant derivatives).
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the Ricci identities).
-/

public section

open Bundle FiberBundle Filter Riemannian.Tensor
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]
  {σ : Π y : M, V y}

/-! ### The two traces -/

section Trace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- *The rough Laplacian of $`\nabla\sigma`.* For every orthonormal basis $`e_i` of the tangent
space at {lean}`x`, the rough Laplacian of the section $`\nabla\sigma` of
$`\operatorname{Hom}(TM, V)` is
$`\nabla^*\nabla(\nabla\sigma)(v) = -\sum_i \nabla^3\sigma(e_i, e_i, v)`. -/
theorem roughLaplacian_covariantDerivative_apply_eq_sum (hσ : CMDiff ∞ (T% σ)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    (covT.hom cov).roughLaplacian covT (cov σ) x v =
      -∑ i, covT.hom (covT.hom cov) (covT.hom cov (cov σ)) x (b i) (b i) v := by
  rw [roughLaplacian_eq_sum _ covT _ x b]
  simp only [secondCovariantDerivative_covariantDerivative cov hσ,
    neg_apply, sum_apply]

omit [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative covT ∞] in
/-- *The rough Laplacian in a chart frame.* On the chart domain at {lean}`α`, the rough Laplacian is
$`\nabla^*\nabla\sigma = -\sum_i \nabla^2\sigma(F_i, D_i)`, where $`F_i` is the chart-local frame
and $`D_i` its metric-dual frame. Unlike a pointwise choice of orthonormal basis, these frames
depend smoothly on the point. -/
theorem roughLaplacian_eq_neg_sum_chartDualFrame (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) :
    cov.roughLaplacian covT σ y = -∑ i, cov.secondCovariantDerivative covT σ y
      (chartLocalFrame (I := I) α i y) (chartDualFrame (I := I) α i y) := by
  rw [roughLaplacian_def, metricTrace_eq_sum_chartDualFrame α hy]

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- *The covariant derivative of the rough Laplacian.* For a metric connection $`\nabla^T` and every
orthonormal basis $`e_i` of the tangent space at {lean}`x`,
$`\nabla_v(\nabla^*\nabla\sigma) = -\sum_i \nabla^3\sigma(v, e_i, e_i)`: covariant differentiation
commutes with the metric trace that defines $`\nabla^*\nabla`. -/
theorem covariantDerivative_roughLaplacian_eq_sum
    (hcov : IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    (hσ : CMDiff ∞ (T% σ)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    cov (cov.roughLaplacian covT σ) x v =
      -∑ i, covT.hom (covT.hom cov) (covT.hom cov (cov σ)) x v (b i) (b i) := by
  have hD2x :=
    (contMDiff_hom_covariantDerivative cov (covT := covT) hσ).mdifferentiableAt (x := x) (by simp)
  -- The rough Laplacian is minus the metric trace of the section `∇²σ` of `Hom(TM, Hom(TM, V))`.
  have hlap : cov.roughLaplacian covT σ = -fun y ↦ LinearMap.BilinMap.metricTrace
      (ContinuousLinearMap.toLinearMap₁₂ (covT.hom cov (cov σ) y)) := by
    funext y
    rw [roughLaplacian_def, Pi.neg_apply,
      secondCovariantDerivative_eq_toLinearMap₁₂_hom cov covT hσ y]
  rw [hlap, cov.isCovariantDerivativeOnUniv.neg hD2x.metricTrace, neg_apply,
    hcov.covariantDerivative_metricTrace cov hD2x v, LinearMap.BilinMap.metricTrace_eq_sum _ b]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-! ### The commutation formula -/

variable [FiniteDimensional ℝ F]

/-- *The commutator of the rough Laplacian with the covariant derivative.* Let $`\nabla^T` be a
torsion-free metric connection on the tangent bundle, such as the Levi-Civita connection, and let
{lean}`σ` be a smooth section of {lean}`V`. For every orthonormal basis $`e_i` of the tangent space
at {lean}`x` and every tangent vector {lean}`v`,

$`\nabla^*\nabla(\nabla\sigma)(v) - \nabla_v(\nabla^*\nabla\sigma) = \sum_i \left(2 R(v, e_i) \nabla_{e_i}\sigma + (\nabla_{e_i}R)(v, e_i) \sigma - \nabla_{R^T(v, e_i) e_i} \sigma\right)`,

where $`\nabla\cdot\nabla(\nabla\sigma)` is the rough Laplacian of the section $`\nabla\sigma` of
$`\operatorname{Hom}(TM, V)`, $`R` is the curvature of $`\nabla`, $`\nabla R` its covariant
derivative and $`R^T` the curvature of $`\nabla^T`. -/
theorem roughLaplacian_covariantDerivative_apply_sub_covariantDerivative_roughLaplacian
    (ht : covT.IsTorsionFree)
    (hcov : IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    (hσ : CMDiff ∞ (T% σ)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    (covT.hom cov).roughLaplacian covT (cov σ) x v - cov (cov.roughLaplacian covT σ) x v =
      ∑ i, ((2 : ℝ) • cov.curvatureTensor x v (b i) (cov σ x (b i)) +
        cov.derivCurvatureTensor covT x (b i) v (b i) (σ x) -
        cov σ x (covT.curvatureTensor x v (b i) (b i))) := by
  rw [roughLaplacian_covariantDerivative_apply_eq_sum cov covT hσ x b,
    covariantDerivative_roughLaplacian_eq_sum cov covT hcov hσ x b, neg_sub_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Move `v` from the first slot to the last one, one transposition at a time.
  have h₁ := covariantDerivative_secondCovariantDerivative_sub_swap_left_of_isTorsionFree cov ht
    hσ x v (b i) (b i)
  have h₂ := covariantDerivative_secondCovariantDerivative_sub_swap_right_of_isTorsionFree cov ht
    hσ x (b i) v (b i)
  rw [two_smul]
  calc _ = (covT.hom (covT.hom cov) (covT.hom cov (cov σ)) x v (b i) (b i) -
          covT.hom (covT.hom cov) (covT.hom cov (cov σ)) x (b i) v (b i)) +
        (covT.hom (covT.hom cov) (covT.hom cov (cov σ)) x (b i) v (b i) -
          covT.hom (covT.hom cov) (covT.hom cov (cov σ)) x (b i) (b i) v) := by abel
    _ = _ := by rw [h₁, h₂]; abel

end Trace

end CovariantDerivative
