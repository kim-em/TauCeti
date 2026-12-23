/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.SpectralSplitting
public import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Inertia
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Local stable and unstable manifolds of the gradient of a variable metric

On a finite-dimensional real inner product space $`E`, a field $`G` from $`E` to the continuous
$`\mathbb{R}`-linear operators on $`E` of operators defines the bilinear forms
$`g_y(u, v) = \langle G(y)(u), v\rangle`. In a chart of a Riemannian manifold every metric has this
shape, with $`G(y)` symmetric and positive definite. The gradient of $`f` for $`g` is the vector
$`(G y)^{-1} (\nabla f y)` ({forward}`TauCeti.metricGradient`), characterized by
$`g_y(\operatorname{metricGradient}(G, f, y), v) = df_y(v)`
({forward}`TauCeti.eq_metricGradient_iff`); for the constant field $`G = \operatorname{id}` it is
the gradient $`\nabla f`. Its zeros are the critical points of $`f`.

This file transfers the local invariant-manifold theory of a hyperbolic zero of a vector field
({name}`ContinuousLinearMap.exists_localStableGraph_of_contDiffAt`) to the negative gradient flow of
$`g` at a nondegenerate critical point $`x` of $`f`, without assuming that $`g` is Euclidean, or
even constant, near $`x`.

* If $`f` is $`C^{n+1}` and $`G` is $`C^n` at $`x`, with $`G(x)` invertible, the field
  $`\operatorname{metricGradient}(G, f)` is $`C^n` at $`x` ({forward}`ContDiffAt.metricGradient`).
  Differentiating $`G(y, \operatorname{metricGradient}(G, f, y)) = \nabla f(y)` gives its derivative
  $`v \mapsto (G(y))^{-1}(\operatorname{Hess} f(y)(v) - DG(y)(v)(\operatorname{metricGradient}(G, f, y)))`
  ({forward}`TauCeti.hasFDerivAt_metricGradient`). At a critical point it is
  $`(G(x))^{-1} \circ \operatorname{Hess} f(x)`
  ({forward}`TauCeti.hasFDerivAt_metricGradient_of_fderiv_eq_zero`): the derivative of the metric
  drops out because $`\nabla f x = 0`.
* If the quadratic form of $`G(x)` is coercive, $`c \|v\|^2 \le \langle G(x)(v), v\rangle` with
  $`c > 0`, then the linearization $`A = -(G(x))^{-1} \circ \operatorname{Hess} f(x)` has the
  Lyapunov form $`-\operatorname{Hess} f(x)`, since
  $`\langle \operatorname{Hess} f(x)(G(x))^{-1} \operatorname{Hess} f(x)(v), v\rangle = \langle (G(x))^{-1} w, w\rangle`
  with $`w = \operatorname{Hess} f(x)(v)`, and the inverse of a coercive operator is coercive. So
  $`A` is hyperbolic. By the inertia theorem the unstable subspace of $`A` has dimension the Morse
  index of $`f` at $`x`, and the stable subspace the complementary dimension, for every such metric.
  Symmetry of $`G(x)` is not used.
* Consequently, confined forward, respectively backward, trajectories of
  $`-\operatorname{metricGradient}(G, f)` near $`x` form a Lipschitz $`C^n` graph over a
  neighbourhood of $`0` in the stable, respectively unstable, subspace of $`A`, tangent to that
  subspace at $`x`, and every confined trajectory tends to $`x`. These are the local stable and
  unstable manifolds, of dimensions $`\dim E - \operatorname{ind}_x f` and
  $`\operatorname{ind}_x f`.
* The derivative of $`\operatorname{metricGradient}(G, f)` is a continuous function of the point, of
  $`G` and of $`DG` there. So if metric fields $`\operatorname{Gs}(i)` converge to $`G` in $`C^1` on
  a compact set $`K`, the derivatives of their metric gradients converge uniformly on $`K`
  ({forward}`TauCeti.tendstoUniformlyOn_fderiv_metricGradient`); $`f` stays fixed. At a
  nondegenerate critical point $`x` this is $`C^1` convergence of the fields
  $`-\operatorname{metricGradient}(\operatorname{Gs}(i), f)`, which all vanish at $`x`, so the local
  stable and unstable graphs of $`\operatorname{Gs}(i)` converge in $`C^1` to those of $`G`, with
  one confinement radius and one parameter radius for all of them. This is the $`C^1`-continuous
  dependence of the local stable and unstable manifolds on a $`C^1` metric.

These are local graph theorems at one critical point; the global stable and unstable manifolds are
treated in {module -checked}`TauCeti.Analysis.Calculus.Morse.MetricGradient.GlobalChart`.

## Main declarations

* {forward}`TauCeti.metricGradient`: the gradient $`(G y)^{-1} (\nabla f y)` of $`f` for the metric
  $`g_y(u, v) = \langle G(y)(u), v\rangle`.
* {forward}`TauCeti.eq_metricGradient_iff` and {forward}`TauCeti.inner_apply_metricGradient`: its
  characterization $`\langle G(y)(\operatorname{metricGradient}(G, f, y)), v\rangle = df_y(v)`.
* {forward}`TauCeti.fderiv_apply_metricGradient_nonneg`: for a nonnegative quadratic form, $`df` is
  nonnegative on the metric gradient, so $`f` decreases along the negative gradient flow.
* {forward}`TauCeti.metricGradient_eq_zero_iff`: its zeros are the critical points of $`f`.
* {forward}`ContDiffAt.metricGradient`, {forward}`ContDiff.metricGradient`,
  {forward}`ContDiff.contDiff_one_metricGradient` and {forward}`TauCeti.hasFDerivAt_metricGradient`:
  its regularity and its derivative;
  {forward}`TauCeti.hasFDerivAt_metricGradient_of_fderiv_eq_zero`: its derivative at a critical
  point.
* {forward}`TauCeti.tendstoUniformlyOn_fderiv_metricGradient`: its derivative depends continuously
  on the metric in $`C^1`, uniformly on compact sets.
* {forward}`TauCeti.IsNondegenerateCriticalPoint.hasLyapunovForm_neg_inverse_comp_hessianOperator`:
  the linearization of $`-\operatorname{metricGradient}(G, f)` at a nondegenerate critical point is
  hyperbolic.
* {forward}`TauCeti.IsNondegenerateCriticalPoint.finrank_unstableSubspace_neg_inverse_comp_hessianOperator`:
  its unstable dimension is the Morse index;
  {forward}`TauCeti.IsNondegenerateCriticalPoint.finrank_stableSubspace_neg_inverse_comp_hessianOperator`:
  its stable dimension is the complementary one;
  {forward}`TauCeti.IsNondegenerateCriticalPoint.finrank_stableSubspace_inverse_comp_hessianOperator`:
  the stable dimension of the linearization $`(G(x))^{-1} \circ \operatorname{Hess} f(x)` of
  $`\operatorname{metricGradient}(G, f)` itself is the Morse index.
* {forward}`TauCeti.IsNondegenerateCriticalPoint.exists_localStableGraph_neg_metricGradient` and
  {forward}`TauCeti.IsNondegenerateCriticalPoint.exists_localUnstableGraph_neg_metricGradient`: the
  local stable and unstable manifolds of the negative gradient flow of $`g` are $`C^n` graphs over
  the stable and unstable subspaces of the linearization.
* {forward (full := TauCeti.IsNondegenerateCriticalPoint.exists_localStableGraph_neg_metricGradient_tendstoUniformlyOn_fderiv)}`exists_localStableGraph_neg_metricGradient_tendstoUniformlyOn_fderiv`
  and
  {forward (full := TauCeti.IsNondegenerateCriticalPoint.exists_localUnstableGraph_neg_metricGradient_tendstoUniformlyOn_fderiv)}`exists_localUnstableGraph_neg_metricGradient_tendstoUniformlyOn_fderiv`,
  in the namespace {name}`TauCeti.IsNondegenerateCriticalPoint`: these graphs depend continuously in
  $`C^1` on the metric.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 2 (stable and unstable manifolds of a pseudo-gradient field).
* C. Chicone, _Ordinary Differential Equations with Applications_, 2nd ed., Springer, 2006,
  §4.3 (the stable-manifold theorem and the dependence of invariant manifolds on the vector
  field).
* A. Ostrowski and H. Schneider, _Some theorems on the inertia of general matrices_, J. Math. Anal.
  Appl. *4* (1962), 72–84.
-/

public section

open Filter Metric Module Set Topology
open scoped Gradient InnerProductSpace NNReal

noncomputable section

namespace TauCeti

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {G : E → E →L[ℝ] E} {f : E → ℝ} {x y : E}

/-- The *gradient of {lean}`f` for the metric $`g_y(u, v) = \langle G(y)(u), v\rangle`*: the vector
$`(G y)^{-1} (\nabla f y)`. When {lean}`G y` is invertible it is the unique vector $`w` with
$`\langle G(y)(w), v\rangle = df_y(v)` for every $`v` ({forward}`TauCeti.eq_metricGradient_iff`); in
a chart of a Riemannian manifold this is the Riemannian gradient $`g^{-1} df`. Where {lean}`G y` is
not invertible the totalized inverse makes it $`0`. -/
def metricGradient (G : E → E →L[ℝ] E) (f : E → ℝ) (y : E) : E :=
  (G y).inverse (∇ f y)

/-- Unfolding {name}`TauCeti.metricGradient`. -/
theorem metricGradient_apply (G : E → E →L[ℝ] E) (f : E → ℝ) (y : E) :
    metricGradient G f y = (G y).inverse (∇ f y) :=
  (rfl)

/-- For the Euclidean metric $`G(y) = \operatorname{id}` the metric gradient is the gradient. -/
@[simp]
theorem metricGradient_id (f : E → ℝ) :
    metricGradient (fun _ ↦ ContinuousLinearMap.id ℝ E) f = ∇ f := by
  ext y
  rw [metricGradient_apply, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]

/-- For the Euclidean metric $`G(y) = \operatorname{id}` the derivative of the metric gradient is
the Hessian operator. -/
theorem fderiv_metricGradient_id (f : E → ℝ) :
    fderiv ℝ (metricGradient (fun _ ↦ ContinuousLinearMap.id ℝ E) f) = hessianOperator f := by
  rw [metricGradient_id]
  exact funext (fderiv_gradient f)

/-- Applying the metric to the metric gradient recovers the gradient. -/
theorem apply_metricGradient (hG : (G y).IsInvertible) : G y (metricGradient G f y) = ∇ f y :=
  hG.self_apply_inverse _

/-- For the metric $`\langle (G(y))^{-1} u, v\rangle` given by the inverses of invertible operators
{lean}`G y`, the metric gradient of {lean}`f` at {lean}`y` is {lean}`G y (∇ f y)`. -/
theorem metricGradient_inverse (hG : (G y).IsInvertible) :
    metricGradient (fun y ↦ (G y).inverse) f y = G y (∇ f y) := by
  rw [metricGradient_apply, hG.inverse_inverse]

/-- *Characterization of the metric gradient.* When {lean}`G y` is invertible, a vector {lean}`w` is
the metric gradient of {lean}`f` at {lean}`y` exactly when $`\langle G(y)(w), v\rangle = df_y(v)`
for every $`v`. -/
theorem eq_metricGradient_iff (hG : (G y).IsInvertible) {w : E} :
    w = metricGradient G f y ↔ ∀ v, ⟪G y w, v⟫_ℝ = fderiv ℝ f y v := by
  have hgrad (v : E) : ⟪∇ f y, v⟫_ℝ = fderiv ℝ f y v := InnerProductSpace.toDual_symm_apply
  refine ⟨fun hw v ↦ by rw [hw, apply_metricGradient hG, hgrad], fun hw ↦ ?_⟩
  refine hG.injective (ext_inner_right ℝ fun v ↦ ?_)
  rw [hw, apply_metricGradient hG, hgrad]

/-- The defining property of the metric gradient:
$`g_y(\operatorname{metricGradient}(G, f, y), v) = df_y(v)`. -/
theorem inner_apply_metricGradient (hG : (G y).IsInvertible) (v : E) :
    ⟪G y (metricGradient G f y), v⟫_ℝ = fderiv ℝ f y v :=
  (eq_metricGradient_iff hG).1 rfl v

/-- *{lean}`f` increases along its metric gradient.* If the quadratic form of {lean}`G y` is
nonnegative, then $`df_y` is nonnegative on the metric gradient of {lean}`f` at {lean}`y`: when
{lean}`G y` is invertible, its value there is $`g_y(w, w)` for $`w` the metric gradient. So
{lean}`f` is antitone along the negative gradient flow of a metric. -/
theorem fderiv_apply_metricGradient_nonneg (hG : ∀ v, 0 ≤ ⟪G y v, v⟫_ℝ) :
    0 ≤ fderiv ℝ f y (metricGradient G f y) := by
  by_cases hGy : (G y).IsInvertible
  · rw [← inner_apply_metricGradient hGy]
    exact hG _
  · simp [metricGradient_apply, hGy]

/-- The zeros of the metric gradient are the critical points of {lean}`f`. -/
theorem metricGradient_eq_zero_iff (hG : (G y).IsInvertible) :
    metricGradient G f y = 0 ↔ fderiv ℝ f y = 0 := by
  rw [metricGradient_apply, ← gradient_eq_zero_iff]
  exact hG.inverse.injective.eq_iff' (map_zero _)

/-- *Regularity of the metric gradient.* If {lean}`f` is $`C^{n+1}` and the metric field {lean}`G`
is $`C^n` at {lean}`y`, with {lean}`G y` invertible, then the metric gradient of {lean}`f` is $`C^n`
at {lean}`y`. -/
theorem _root_.ContDiffAt.metricGradient {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n + 1) f y)
    (hG : ContDiffAt ℝ n G y) (hGy : (G y).IsInvertible) :
    ContDiffAt ℝ n (metricGradient G f) y := by
  rw [funext (metricGradient_apply G f)]
  exact (hGy.contDiffAt_map_inverse.comp y hG).clm_apply (hf.gradient_right le_rfl)

/-- *Regularity of the metric gradient of a metric field.* If {lean}`f` is $`C^{n+1}` and the metric
field {lean}`G` is $`C^n`, with $`G(y)` invertible at every point, then the metric gradient of
{lean}`f` is $`C^n`. -/
theorem _root_.ContDiff.metricGradient {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f)
    (hG : ContDiff ℝ n G) (hGinv : ∀ y, (G y).IsInvertible) :
    ContDiff ℝ n (metricGradient G f) :=
  contDiff_iff_contDiffAt.2 fun y ↦ hf.contDiffAt.metricGradient hG.contDiffAt (hGinv y)

/-- The metric gradient of a $`C^2` function for a $`C^1` metric field, invertible at every point,
is $`C^1`: the case $`n = 1` of {name}`ContDiff.metricGradient`. -/
theorem _root_.ContDiff.contDiff_one_metricGradient (hf : ContDiff ℝ 2 f) (hG : ContDiff ℝ 1 G)
    (hGinv : ∀ y, (G y).IsInvertible) : ContDiff ℝ 1 (metricGradient G f) :=
  (hf.of_le one_add_one_eq_two.le).metricGradient hG hGinv

/-- The negative metric gradient of a $`C^2` function for a $`C^1` metric field, invertible at every
point, is $`C^1`, hence locally Lipschitz. -/
theorem _root_.ContDiff.locallyLipschitz_neg_metricGradient (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible) :
    LocallyLipschitz (-metricGradient G f) :=
  (hf.contDiff_one_metricGradient hG hGinv).neg.locallyLipschitz

/-- *The derivative of the metric gradient.* If {lean}`f` is $`C^2` at {lean}`y` and the metric
field {lean}`G` is differentiable at {lean}`y`, with {lean}`G y` invertible, then the derivative of
the metric gradient at {lean}`y` is
$`v \mapsto (G(y))^{-1}(\operatorname{Hess} f(y)(v) - DG(y)(v)(\operatorname{metricGradient}(G, f, y)))`:
differentiate {lean}`G y (metricGradient G f y) = ∇ f y`. -/
theorem hasFDerivAt_metricGradient (hf : ContDiffAt ℝ 2 f y) (hG : DifferentiableAt ℝ G y)
    (hGy : (G y).IsInvertible) :
    HasFDerivAt (metricGradient G f)
      ((G y).inverse ∘L (hessianOperator f y - (fderiv ℝ G y).flip (metricGradient G f y))) y := by
  have h := (hG.hasFDerivAt.clm_inverse_of_completeSpace hGy).clm_apply hf.hasFDerivAt_gradient
  rw [funext (metricGradient_apply G f)]
  convert h using 1
  ext v
  simp [sub_eq_add_neg]

/-- *The derivative of the metric gradient at a critical point* is
$`(G(x))^{-1} \circ \operatorname{Hess} f(x)`: the derivative of the metric does not contribute,
because the gradient vanishes at {lean}`x`. -/
theorem hasFDerivAt_metricGradient_of_fderiv_eq_zero (hf : ContDiffAt ℝ 2 f x)
    (hx : fderiv ℝ f x = 0) (hG : DifferentiableAt ℝ G x) (hGx : (G x).IsInvertible) :
    HasFDerivAt (metricGradient G f) ((G x).inverse ∘L hessianOperator f x) x := by
  have h := hasFDerivAt_metricGradient hf hG hGx
  rwa [(metricGradient_eq_zero_iff hGx).2 hx, map_zero, sub_zero] at h

/-- *The metric gradient depends continuously in $`C^1` on the metric.* Let {lean}`K` be a compact
set at whose points {lean}`f` is $`C^2` and the metric field {lean}`G` is $`C^1` and invertible. If
the fields $`\operatorname{Gs}(i)` are eventually differentiable at the points of {lean}`K` and
converge to {lean}`G` in $`C^1` on {lean}`K`, that is $`\operatorname{Gs}(i) \to G` and
$`D\operatorname{Gs}(i) \to DG` uniformly on {lean}`K`, then the derivatives of the metric gradients
of {lean}`f` for $`\operatorname{Gs}(i)` converge to that for {lean}`G` uniformly on {lean}`K`. -/
theorem tendstoUniformlyOn_fderiv_metricGradient {ι : Type*} {l : Filter ι}
    {Gs : ι → E → E →L[ℝ] E} {K : Set E} (hK : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y)
    (hG : ∀ y ∈ K, ContDiffAt ℝ 1 G y) (hGK : ∀ y ∈ K, (G y).IsInvertible)
    (hGs : ∀ᶠ i in l, ∀ y ∈ K, DifferentiableAt ℝ (Gs i) y)
    (hGG : TendstoUniformlyOn Gs G l K)
    (hGG' : TendstoUniformlyOn (fun i ↦ fderiv ℝ (Gs i)) (fderiv ℝ G) l K) :
    TendstoUniformlyOn (fun i ↦ fderiv ℝ (metricGradient (Gs i) f))
      (fderiv ℝ (metricGradient G f)) l K := by
  -- The derivative at `y` is a continuous function `D` of `y`, of the metric and of its
  -- derivative at `y`, by `hasFDerivAt_metricGradient`.
  let D : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) → E →L[ℝ] E := fun p ↦
    p.2.1.inverse ∘L (hessianOperator f p.1 - p.2.2.flip (p.2.1.inverse (∇ f p.1)))
  have hD {H : E → E →L[ℝ] E} {y : E} (hH : DifferentiableAt ℝ H y) (hHy : (H y).IsInvertible)
      (hfy : ContDiffAt ℝ 2 f y) :
      fderiv ℝ (metricGradient H f) y = D (y, H y, fderiv ℝ H y) := by
    rw [(hasFDerivAt_metricGradient hfy hH hHy).fderiv, metricGradient_apply]
  have hGc (y : E) (hy : y ∈ K) : ContinuousAt G y := (hG y hy).continuousAt
  have hinv : ∀ᶠ i in l, ∀ y ∈ K, (Gs i y).IsInvertible :=
    hGG.eventually_mapsTo_of_isOpen hK (fun y hy ↦ (hGc y hy).continuousWithinAt)
      ContinuousLinearMap.isOpen_setOfPred_isInvertible hGK
  -- The triples `(y, Gs i y, DGs i y)` converge uniformly on `K` to `(y, G y, DG y)`, whose values
  -- form a compact set at which `D` is continuous.
  have hcpt : IsCompact ((fun y ↦ (y, G y, fderiv ℝ G y)) '' K) :=
    hK.image_of_continuousOn fun y hy ↦ (continuousAt_id.prodMk ((hGc y hy).prodMk
      ((hG y hy).continuousAt_fderiv one_ne_zero))).continuousWithinAt
  have hDc : ∀ p ∈ (fun y ↦ (y, G y, fderiv ℝ G y)) '' K, ContinuousAt D p := by
    rintro _ ⟨y, hy, rfl⟩
    have hi : ContinuousAt (fun p : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ p.2.1.inverse)
        (y, G y, fderiv ℝ G y) :=
      ContinuousAt.comp_of_eq (g := ContinuousLinearMap.inverse)
        (f := fun p : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ p.2.1)
        ((hGK y hy).contDiffAt_map_inverse (n := 0)).continuousAt continuousAt_snd.fst rfl
    have hfl : ContinuousAt
        (fun p : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ p.2.2.flip) (y, G y, fderiv ℝ G y) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.continuousAt.comp continuousAt_snd.snd
    have hH : ContinuousAt (fun p : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦
        hessianOperator f p.1) (y, G y, fderiv ℝ G y) :=
      ((hf y hy).contDiffAt_hessianOperator (m := 0) (by norm_num)).continuousAt.comp
        continuousAt_fst
    have hgrad : ContinuousAt (fun p : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ ∇ f p.1)
        (y, G y, fderiv ℝ G y) :=
      ContinuousAt.comp_of_eq (g := ∇ f)
        (f := fun p : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ p.1)
        ((hf y hy).gradient_right (m := 0) (by norm_num)).continuousAt continuousAt_fst rfl
    exact hi.clm_comp (hH.sub (hfl.clm_apply (hi.clm_apply hgrad)))
  refine ((hcpt.comp_tendstoUniformlyOn hDc (hGG.prodMk_same hGG').graph).congr ?_).congr_right
    fun y hy ↦ (hD ((hG y hy).differentiableAt one_ne_zero) (hGK y hy) (hf y hy)).symm
  filter_upwards [hGs, hinv] with i hd hi y hy
  exact (hD (hd y hy) (hi y hy) (hf y hy)).symm

/-- *The Lyapunov inequality for the negative metric gradient.* At a nondegenerate critical point
{lean}`x`, if the quadratic form of {lean}`g` is coercive, $`c \|v\|^2 \le \langle g(v), v\rangle`
with $`c > 0`, then
$`\kappa \|v\|^2 \le \langle -\operatorname{Hess} f(x)(-(g^{-1} \circ \operatorname{Hess} f(x))(v)), v\rangle`
for some $`\kappa > 0`: the symmetric operator $`-\operatorname{Hess} f(x)` is a Lyapunov form of
$`-(g^{-1} \circ \operatorname{Hess} f(x))`, the linearization of
$`-\operatorname{metricGradient}(G, f)` at {lean}`x` when $`G(x) = g`. -/
private theorem IsNondegenerateCriticalPoint.exists_pos_mul_norm_sq_le_inner_neg_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) {g : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hg : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪g v, v⟫_ℝ) :
    ∃ κ > 0, ∀ v, κ * ‖v‖ ^ 2 ≤
      ⟪(-hessianOperator f x) ((-(g.inverse ∘L hessianOperator f x)) v), v⟫_ℝ := by
  have hK (w : E) : c / (‖g‖ + 1) ^ 2 * ‖w‖ ^ 2 ≤ ⟪g.inverse w, w⟫_ℝ := by
    simpa using g.mul_norm_sq_le_re_inner_inverse_apply hc (fun z ↦ by simpa using hg z) w
  obtain ⟨α, hα, hgap⟩ := h.exists_pos_mul_norm_le_hessianOperator
  refine ⟨c / (‖g‖ + 1) ^ 2 * α ^ 2, by positivity, fun v ↦ ?_⟩
  simpa using ContinuousLinearMap.mul_sq_mul_norm_sq_le_inner_apply_comp_apply
    h.contDiffAt.isSelfAdjoint_hessianOperator.isSymmetric (by positivity) hK hα.le hgap v

/-- *The linearization of the negative metric gradient has a Lyapunov form.* At a nondegenerate
critical point {lean}`x`, for a coercive {lean}`g`, the operator
$`-(g^{-1} \circ \operatorname{Hess} f(x))` is hyperbolic; it is the derivative of
$`-\operatorname{metricGradient}(G, f)` at {lean}`x` when $`G(x) = g`. -/
theorem IsNondegenerateCriticalPoint.hasLyapunovForm_neg_inverse_comp_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) {g : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hg : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪g v, v⟫_ℝ) :
    (-(g.inverse ∘L hessianOperator f x)).HasLyapunovForm := by
  obtain ⟨κ, hκ, hS⟩ := h.exists_pos_mul_norm_sq_le_inner_neg_hessianOperator hc hg
  exact ContinuousLinearMap.hasLyapunovForm_iff.2 ⟨-hessianOperator f x,
    h.contDiffAt.isSelfAdjoint_hessianOperator.neg.isSymmetric, κ, hκ, hS⟩

end Field

section Hyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x : E}

/-- *The unstable dimension of the negative metric gradient is the Morse index.* At a nondegenerate
critical point {lean}`x`, for every coercive {lean}`g`, the unstable subspace of
$`-(g^{-1} \circ \operatorname{Hess} f(x))` has dimension the Morse index of {lean}`f` at {lean}`x`.
-/
theorem IsNondegenerateCriticalPoint.finrank_unstableSubspace_neg_inverse_comp_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) {g : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hg : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪g v, v⟫_ℝ) :
    finrank ℝ (-(g.inverse ∘L hessianOperator f x)).unstableSubspace = morseIndex f x := by
  obtain ⟨κ, hκ, hS⟩ := h.exists_pos_mul_norm_sq_le_inner_neg_hessianOperator hc hg
  rw [ContinuousLinearMap.finrank_unstableSubspace_eq_finrank_pointSpectralSubspace_Ioi
    h.contDiffAt.isSelfAdjoint_hessianOperator.neg.isSymmetric hκ hS,
    ContinuousLinearMap.toLinearMap_neg, Module.End.pointSpectralSubspace_neg, neg_Ioi, neg_zero,
    h.contDiffAt.morseIndex_eq_finrank_pointSpectralSubspace]

/-- *The stable dimension of the negative metric gradient is complementary to the Morse index.* At a
nondegenerate critical point {lean}`x`, for every coercive {lean}`g`, the stable subspace of
$`-(g^{-1} \circ \operatorname{Hess} f(x))` has dimension $`\dim E` minus the Morse index of
{lean}`f` at {lean}`x`. -/
theorem IsNondegenerateCriticalPoint.finrank_stableSubspace_neg_inverse_comp_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) {g : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hg : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪g v, v⟫_ℝ) :
    finrank ℝ (-(g.inverse ∘L hessianOperator f x)).stableSubspace =
      finrank ℝ E - morseIndex f x := by
  obtain ⟨κ, hκ, hS⟩ := h.exists_pos_mul_norm_sq_le_inner_neg_hessianOperator hc hg
  rw [ContinuousLinearMap.finrank_stableSubspace_eq_finrank_pointSpectralSubspace_Iio
    h.contDiffAt.isSelfAdjoint_hessianOperator.neg.isSymmetric hκ hS,
    ContinuousLinearMap.toLinearMap_neg, Module.End.pointSpectralSubspace_neg, neg_Iio, neg_zero,
    ← h.contDiffAt.stableLinearSubspace_eq_pointSpectralSubspace,
    ← h.finrank_stableLinearSubspace_add_morseIndex, Nat.add_sub_cancel]

/-- *The stable dimension of the metric gradient is the Morse index.* At a nondegenerate critical
point {lean}`x`, for every coercive {lean}`g`, the stable subspace of
$`g^{-1} \circ \operatorname{Hess} f(x)`, the derivative of $`\operatorname{metricGradient}(G, f)`
at {lean}`x` when $`G(x) = g`, has dimension the Morse index of {lean}`f` at {lean}`x`. -/
theorem IsNondegenerateCriticalPoint.finrank_stableSubspace_inverse_comp_hessianOperator
    (h : IsNondegenerateCriticalPoint f x) {g : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hg : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪g v, v⟫_ℝ) :
    finrank ℝ (g.inverse ∘L hessianOperator f x).stableSubspace = morseIndex f x := by
  rw [← neg_neg (g.inverse ∘L hessianOperator f x), ContinuousLinearMap.stableSubspace_neg]
  exact h.finrank_unstableSubspace_neg_inverse_comp_hessianOperator hc hg

variable {G : E → E →L[ℝ] E} {n : ℕ}

/-- The hypotheses shared by the local stable and unstable graph theorems for
{lean}`-metricGradient G f`: the field is $`C^n` at {lean}`x`, vanishes there, and has derivative
$`A = -((G(x))^{-1} \circ \operatorname{Hess} f(x))`, and the flow of $`A` has an exponential
dichotomy. -/
private theorem IsNondegenerateCriticalPoint.exists_projection_hasFDerivAt_neg_metricGradient
    (h : IsNondegenerateCriticalPoint f x) (hn : 1 ≤ n) (hf : ContDiffAt ℝ (n + 1) f x)
    (hG : ContDiffAt ℝ n G x) {c : ℝ} (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) :
    ContDiffAt ℝ n (-metricGradient G f) x ∧ (-metricGradient G f) x = 0 ∧
      HasFDerivAt (-metricGradient G f) (-((G x).inverse ∘L hessianOperator f x)) x ∧
      ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧
        Commute (-((G x).inverse ∘L hessianOperator f x)) P ∧ ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖NormedSpace.exp (t • -((G x).inverse ∘L
          hessianOperator f x)) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖NormedSpace.exp (t • -((G x).inverse ∘L
          hessianOperator f x)) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  have hGi : (G x).IsInvertible :=
    (G x).isInvertible_of_coercive hc fun v ↦ by simpa using hGx v
  refine ⟨(hf.metricGradient hG hGi).neg, ?_, (hasFDerivAt_metricGradient_of_fderiv_eq_zero
    h.contDiffAt h.fderiv_eq_zero
    (hG.differentiableAt (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn)) hGi).neg,
    (h.hasLyapunovForm_neg_inverse_comp_hessianOperator hc
    hGx).exists_projection_exponential_bounds⟩
  rw [Pi.neg_apply, (metricGradient_eq_zero_iff hGi).2 h.fderiv_eq_zero, neg_zero]

/-- *Local stable manifold of the negative gradient flow of a variable metric.* Let {lean}`x` be a
nondegenerate critical point of a function {lean}`f` that is $`C^{n+1}` at {lean}`x`, with
$`n \ge 1`, and let {lean}`G` be a $`C^n` field of operators whose quadratic form at {lean}`x` is
coercive. Then there is a projection $`P` onto the stable subspace of the linearization
$`-(G(x))^{-1} \circ \operatorname{Hess} f(x)`, of dimension $`\dim E - \operatorname{ind}_x f`
({name}`TauCeti.IsNondegenerateCriticalPoint.finrank_stableSubspace_neg_inverse_comp_hessianOperator`),
such that the displacements $`z` from {lean}`x` of all forward trajectories of
{lean}`-metricGradient G f` confined to a small ball, truncated by $`\|P z\| \le \rho`, form the
graph of a Lipschitz map $`g`, $`C^n` on the closed ball of radius $`\rho`, with values in $`\ker P`
and tangent to {forward_lean}`range P` at the origin. Every forward trajectory confined to that ball
tends to {lean}`x`. -/
theorem IsNondegenerateCriticalPoint.exists_localStableGraph_neg_metricGradient
    (h : IsNondegenerateCriticalPoint f x) (hn : 1 ≤ n) (hf : ContDiffAt ℝ (n + 1) f x)
    (hG : ContDiffAt ℝ n G x) {c : ℝ} (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧
      P.range = (-((G x).inverse ∘L hessianOperator f x)).stableSubspace ∧
      ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : E →L[ℝ] E) 0 ∧
        (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : E | (∃ y : ℝ → E,
          IsIntegralCurveOn y (fun _ w ↦ -metricGradient G f (x + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) ∧
        (∀ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ -metricGradient G f (x + w)) (Ici 0) →
          MapsTo y (Ici 0) (closedBall 0 r) → Tendsto y atTop (𝓝 0)) := by
  obtain ⟨hV, hx, hA, P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    h.exists_projection_hasFDerivAt_neg_metricGradient hn hf hG hc hGx
  obtain ⟨r, hr, -, ρ, hρ, g, C, hg⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt _ P hs hu hα hP hAP hn hV hx hA
      one_pos
  exact ⟨P, hP, ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds
    (by exact_mod_cast hα) hP hAP hs hu, r, hr, ρ, hρ, g, C, by simpa only [Pi.neg_apply] using hg⟩

/-- *Local unstable manifold of the negative gradient flow of a variable metric.* Under the
hypotheses of
{name}`TauCeti.IsNondegenerateCriticalPoint.exists_localStableGraph_neg_metricGradient`, there is a
projection $`P` such that $`1 - P` projects onto the unstable subspace of the linearization
$`-(G(x))^{-1} \circ \operatorname{Hess} f(x)`, of dimension the Morse index of {lean}`f` at
{lean}`x`
({name}`TauCeti.IsNondegenerateCriticalPoint.finrank_unstableSubspace_neg_inverse_comp_hessianOperator`),
and the displacements $`z` from {lean}`x` of all backward trajectories of
{lean}`-metricGradient G f` confined to a small ball, truncated by $`\|z - P z\| \le \rho`, form the
graph of a Lipschitz map $`g`, $`C^n` on the closed ball of radius $`\rho`, with values in
{forward_lean}`range P` and tangent to $`\operatorname{range}(1 - P)` at the origin. Every backward
trajectory confined to that ball tends to {lean}`x` as time tends to $`-\infty`. -/
theorem IsNondegenerateCriticalPoint.exists_localUnstableGraph_neg_metricGradient
    (h : IsNondegenerateCriticalPoint f x) (hn : 1 ≤ n) (hf : ContDiffAt ℝ (n + 1) f x)
    (hG : ContDiffAt ℝ n G x) {c : ℝ} (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧
      (ContinuousLinearMap.id ℝ E - P).range =
        (-((G x).inverse ∘L hessianOperator f x)).unstableSubspace ∧
      ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : E →L[ℝ] E) 0 ∧
        (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ E - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ E - P) z) = g z) ∧
        {z : E | (∃ y : ℝ → E,
          IsIntegralCurveOn y (fun _ w ↦ -metricGradient G f (x + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
        (∀ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ -metricGradient G f (x + w)) (Iic 0) →
          MapsTo y (Iic 0) (closedBall 0 r) → Tendsto y atBot (𝓝 0)) := by
  obtain ⟨hV, hx, hA, P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    h.exists_projection_hasFDerivAt_neg_metricGradient hn hf hG hc hGx
  obtain ⟨r, hr, -, ρ, hρ, g, C, hg⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt _ P hs hu hα hP hAP hn hV hx hA
      one_pos
  exact ⟨P, hP, ContinuousLinearMap.range_id_sub_eq_unstableSubspace_of_exponential_bounds
    (by exact_mod_cast hα) hP hAP hs hu, r, hr, ρ, hρ, g, C, by simpa only [Pi.neg_apply] using hg⟩

section MetricDependence

/-! ### Dependence of the local stable and unstable manifolds on the metric -/

variable {ι : Type*} {l : Filter ι} {Gs : ι → E → E →L[ℝ] E} {U : Set E}

namespace IsNondegenerateCriticalPoint

/-- The hypotheses of {name}`ContinuousLinearMap.exists_localStableGraph_tendstoUniformlyOn_fderiv`
for the negative metric gradients of {lean}`f` along metric fields $`\operatorname{Gs}(i)`
converging in $`C^1` to {lean}`G` near a nondegenerate critical point {lean}`x`: on a neighbourhood
$`K` of {lean}`x`, the fields {lean}`-metricGradient G f` and, eventually,
$`-\operatorname{metricGradient}(\operatorname{Gs}(i), f)` are $`C^1`, they all vanish at {lean}`x`,
and their derivatives converge uniformly on $`K`. -/
private theorem exists_mem_nhds_tendstoUniformlyOn_fderiv_neg
    (h : IsNondegenerateCriticalPoint f x) (hG : ContDiffAt ℝ 1 G x) (hGx : (G x).IsInvertible)
    (hU : U ∈ 𝓝 x) (hGsU : ∀ᶠ i in l, ContDiffOn ℝ 1 (Gs i) U) (hGG : TendstoUniformlyOn Gs G l U)
    (hGG' : TendstoUniformlyOn (fun i ↦ fderiv ℝ (Gs i)) (fderiv ℝ G) l U) :
    ∃ K ∈ 𝓝 x, ContDiffOn ℝ 1 (-metricGradient G f) K ∧
      (∀ᶠ i in l, ContDiffOn ℝ 1 (-metricGradient (Gs i) f) K) ∧
      (∀ i, (-metricGradient (Gs i) f) x = 0) ∧
      TendstoUniformlyOn (fun i ↦ fderiv ℝ (-metricGradient (Gs i) f))
        (fderiv ℝ (-metricGradient G f)) l K := by
  -- Work on a closed ball `K` inside the interior of `U` on which `f` is `C²` and `G` is `C¹` and
  -- invertible.
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y ∧ ContDiffAt ℝ 1 G y ∧ (G y).IsInvertible ∧
      y ∈ interior U :=
    (h.contDiffAt.eventually (by simp)).and ((hG.eventually (by simp)).and
      ((hG.continuousAt.eventually hGx.eventually_nhds).and (interior_mem_nhds.2 hU)))
  obtain ⟨ε, hε, hεK⟩ := nhds_basis_closedBall.mem_iff.1 hev
  have hKU : closedBall x ε ⊆ U := fun y hy ↦ interior_subset (hεK hy).2.2.2
  have hK := isCompact_closedBall x ε
  have hGsK : ∀ᶠ i in l, ∀ y ∈ closedBall x ε, ContDiffAt ℝ 1 (Gs i) y :=
    hGsU.mono fun i hi y hy ↦ hi.contDiffAt (mem_interior_iff_mem_nhds.1 (hεK hy).2.2.2)
  have hinv : ∀ᶠ i in l, ∀ y ∈ closedBall x ε, (Gs i y).IsInvertible :=
    (hGG.mono hKU).eventually_mapsTo_of_isOpen hK
      (fun y hy ↦ (hεK hy).2.1.continuousAt.continuousWithinAt)
      ContinuousLinearMap.isOpen_setOfPred_isInvertible fun y hy ↦ (hεK hy).2.2.1
  have hfg {H : E → E →L[ℝ] E} {y : E} (hy : y ∈ closedBall x ε) (hH : ContDiffAt ℝ 1 H y)
      (hHy : (H y).IsInvertible) : ContDiffWithinAt ℝ 1 (-metricGradient H f) (closedBall x ε) y :=
    ((hεK hy).1.of_le (by norm_num) |>.metricGradient hH hHy).neg.contDiffWithinAt
  refine ⟨closedBall x ε, closedBall_mem_nhds x hε,
    fun y hy ↦ hfg hy (hεK hy).2.1 (hεK hy).2.2.1, ?_, fun i ↦ ?_, ?_⟩
  · filter_upwards [hGsK, hinv] with i hi hii y hy
    exact hfg hy (hi y hy) (hii y hy)
  · rw [Pi.neg_apply, metricGradient_apply, gradient_eq_zero_iff.2 h.fderiv_eq_zero, map_zero,
      neg_zero]
  · have hneg (H : E → E →L[ℝ] E) :
        fderiv ℝ (-metricGradient H f) = -fderiv ℝ (metricGradient H f) :=
      funext fun _ ↦ fderiv_neg
    simp only [hneg]
    exact uniformContinuous_neg.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_fderiv_metricGradient hK (fun y hy ↦ (hεK hy).1)
        (fun y hy ↦ (hεK hy).2.1) (fun y hy ↦ (hεK hy).2.2.1)
        (hGsK.mono fun i hi y hy ↦ (hi y hy).differentiableAt one_ne_zero) (hGG.mono hKU)
        (hGG'.mono hKU))

/-- *Local stable manifolds depend continuously in $`C^1` on the metric.* Let {lean}`x` be a
nondegenerate critical point of {lean}`f`, and let {lean}`G` be a $`C^1` field of operators whose
quadratic form at {lean}`x` is coercive. Let metric fields $`\operatorname{Gs}(i)` converge to
{lean}`G` in $`C^1` on a neighbourhood {lean}`U` of {lean}`x`: they are eventually $`C^1` on
{lean}`U`, and $`\operatorname{Gs}(i) \to G` and $`D\operatorname{Gs}(i) \to DG` uniformly on
{lean}`U`. Then for a projection $`P` onto the stable subspace of the linearization
$`-(G(x))^{-1} \circ \operatorname{Hess} f(x)`, and for one confinement radius $`r` and one
parameter radius $`\rho`, the local stable sets at {lean}`x` of {lean}`-metricGradient G f` and,
eventually, of $`-\operatorname{metricGradient}(\operatorname{Gs}(i), f)`, read in displacement
coordinates and truncated by $`\|P z\| \le \rho`, are the graphs over
{forward_lean}`range P ∩ closedBall 0 ρ` of maps $`g` and $`\operatorname{gs}(i)` that are $`C^1` on
the closed ball of radius $`\rho`. The maps $`\operatorname{gs}(i)` converge to $`g` uniformly, and
their derivatives converge uniformly on the closed ball of radius $`\rho`. -/
theorem exists_localStableGraph_neg_metricGradient_tendstoUniformlyOn_fderiv
    (h : IsNondegenerateCriticalPoint f x) (hG : ContDiffAt ℝ 1 G x) {c : ℝ} (hc : 0 < c)
    (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) (hU : U ∈ 𝓝 x)
    (hGsU : ∀ᶠ i in l, ContDiffOn ℝ 1 (Gs i) U) (hGG : TendstoUniformlyOn Gs G l U)
    (hGG' : TendstoUniformlyOn (fun i ↦ fderiv ℝ (Gs i)) (fderiv ℝ G) l U) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧
      P.range = (-((G x).inverse ∘L hessianOperator f x)).stableSubspace ∧
      ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ gs : ι → E → E,
        {z : E | (∃ y : ℝ → E,
          IsIntegralCurveOn y (fun _ w ↦ -metricGradient G f (x + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) ∧
        (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 g z) ∧
        (∀ᶠ i in l, {z : E | (∃ y : ℝ → E,
            IsIntegralCurveOn y (fun _ w ↦ -metricGradient (Gs i) f (x + w)) (Ici 0) ∧
            y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
            (fun z ↦ z + gs i z) '' (Set.range P ∩ closedBall 0 ρ) ∧
          ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 (gs i) z) ∧
        TendstoUniformly gs g l ∧
        TendstoUniformlyOn (fun i ↦ fderiv ℝ (gs i)) (fderiv ℝ g) l (closedBall 0 ρ) := by
  obtain ⟨-, hx, hA, P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    h.exists_projection_hasFDerivAt_neg_metricGradient (n := 1) le_rfl
      (h.contDiffAt.of_le (by norm_num)) (by exact_mod_cast hG) hc hGx
  obtain ⟨V, hV, hVV, hVs, hVsx, hV'⟩ :=
    h.exists_mem_nhds_tendstoUniformlyOn_fderiv_neg hG
      ((G x).isInvertible_of_coercive hc fun v ↦ by simpa using hGx v) hU hGsU hGG hGG'
  obtain ⟨r, hr, -, ρ, hρ, g, gs, hg⟩ :=
    ContinuousLinearMap.exists_localStableGraph_tendstoUniformlyOn_fderiv _ P hs hu hα hP hAP hV
      hVV hx hA hVs tendsto_const_nhds (.of_forall hVsx) hV' one_pos
  exact ⟨P, hP, ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds
    (by exact_mod_cast hα) hP hAP hs hu, r, hr, ρ, hρ, g, gs,
    by simpa only [Pi.neg_apply] using hg⟩

/-- *Local unstable manifolds depend continuously in $`C^1` on the metric.* Under the hypotheses of
{name}`exists_localStableGraph_neg_metricGradient_tendstoUniformlyOn_fderiv`, for a projection $`P`
such that $`1 - P` projects onto the unstable subspace of the linearization
$`-(G(x))^{-1} \circ \operatorname{Hess} f(x)`, and for one confinement radius $`r` and one
parameter radius $`\rho`, the local unstable sets at {lean}`x` of {lean}`-metricGradient G f` and,
eventually, of $`-\operatorname{metricGradient}(\operatorname{Gs}(i), f)`, read in displacement
coordinates and truncated by $`\|z - P z\| \le \rho`, are the graphs over
$`\operatorname{range}(1 - P) \cap \operatorname{closedBall}(0, \rho)` of maps $`g` and
$`\operatorname{gs}(i)` that are $`C^1` on the closed ball of radius $`\rho`. The maps
$`\operatorname{gs}(i)` converge to $`g` uniformly, and their derivatives converge uniformly on the
closed ball of radius $`\rho`. -/
theorem exists_localUnstableGraph_neg_metricGradient_tendstoUniformlyOn_fderiv
    (h : IsNondegenerateCriticalPoint f x) (hG : ContDiffAt ℝ 1 G x) {c : ℝ} (hc : 0 < c)
    (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) (hU : U ∈ 𝓝 x)
    (hGsU : ∀ᶠ i in l, ContDiffOn ℝ 1 (Gs i) U) (hGG : TendstoUniformlyOn Gs G l U)
    (hGG' : TendstoUniformlyOn (fun i ↦ fderiv ℝ (Gs i)) (fderiv ℝ G) l U) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧
      (ContinuousLinearMap.id ℝ E - P).range =
        (-((G x).inverse ∘L hessianOperator f x)).unstableSubspace ∧
      ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ gs : ι → E → E,
        {z : E | (∃ y : ℝ → E,
          IsIntegralCurveOn y (fun _ w ↦ -metricGradient G f (x + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
        (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 g z) ∧
        (∀ᶠ i in l, {z : E | (∃ y : ℝ → E,
            IsIntegralCurveOn y (fun _ w ↦ -metricGradient (Gs i) f (x + w)) (Iic 0) ∧
            y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
            (fun z ↦ z + gs i z) ''
              (Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
          ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 (gs i) z) ∧
        TendstoUniformly gs g l ∧
        TendstoUniformlyOn (fun i ↦ fderiv ℝ (gs i)) (fderiv ℝ g) l (closedBall 0 ρ) := by
  obtain ⟨-, hx, hA, P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    h.exists_projection_hasFDerivAt_neg_metricGradient (n := 1) le_rfl
      (h.contDiffAt.of_le (by norm_num)) (by exact_mod_cast hG) hc hGx
  obtain ⟨V, hV, hVV, hVs, hVsx, hV'⟩ :=
    h.exists_mem_nhds_tendstoUniformlyOn_fderiv_neg hG
      ((G x).isInvertible_of_coercive hc fun v ↦ by simpa using hGx v) hU hGsU hGG hGG'
  obtain ⟨r, hr, -, ρ, hρ, g, gs, hg⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_tendstoUniformlyOn_fderiv _ P hs hu hα hP hAP hV
      hVV hx hA hVs tendsto_const_nhds (.of_forall hVsx) hV' one_pos
  exact ⟨P, hP, ContinuousLinearMap.range_id_sub_eq_unstableSubspace_of_exponential_bounds
    (by exact_mod_cast hα) hP hAP hs hu, r, hr, ρ, hρ, g, gs,
    by simpa only [Pi.neg_apply] using hg⟩

end IsNondegenerateCriticalPoint

end MetricDependence

end Hyperbolic

end TauCeti
