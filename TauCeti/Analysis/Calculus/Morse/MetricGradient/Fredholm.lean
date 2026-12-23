/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MetricGradient.Basic
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
public import TauCeti.Analysis.ODE.EnergyEstimate.Index
public import TauCeti.Analysis.ODE.TrajectoryOperator.Section
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Fredholm.LevelSet.Smooth
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Energy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized operator along a trajectory of the gradient of a variable metric

On a finite-dimensional real inner product space $`E`, a field
$`G \colon E \to (E \to_{L[\mathbb{R}]} E)` of invertible operators defines the metrics
$`g_y(u, v) = \langle G(y)(u), v \rangle` and the metric gradient
$`V = \operatorname{metricGradient}(G, f) = G^{-1} \nabla f` of a function $`f`, the chart
expression of the Riemannian gradient $`g^{-1} df`. Let $`\gamma` be a trajectory of $`-V`, running
from a nondegenerate critical point $`p` at $`-\infty` to a nondegenerate critical point $`q` at
$`+\infty`. This file carries the Fredholm theory of Schwarz's construction of Morse homology to a
metric that varies from point to point; $`G(y)` need not even be symmetric. The Euclidean results of
{module -checked}`TauCeti.Analysis.Calculus.Morse.Fredholm` are the case $`G = \operatorname{id}`.

* *The section.* The trajectory section $`\xi \mapsto \xi' + V(\gamma + \xi) - V(\gamma)` of $`-V`
  around $`\gamma` ({name}`TauCeti.WeakDerivStep.boundedTrajectorySection`), from
  $`W^{1,r}(\mathbb{R}, E)` to $`L^r(\mathbb{R}, E)`, is $`C^k` when $`f` is $`C^{k+1}` and $`G` is
  $`C^k`, $`k \ge 1` ({forward}`ContDiff.contDiff_boundedTrajectorySection_neg_metricGradient`), and
  its derivative at $`\xi_0` is the trajectory operator
  $`\xi \mapsto \xi' + DV(\gamma + \xi_0)(\xi)`
  ({forward}`ContDiff.hasStrictFDerivAt_boundedTrajectorySection_neg_metricGradient`). Since
  inversion of operators is smooth, $`V` is $`C^k` ({name}`ContDiff.metricGradient`); no Christoffel
  symbols or exponential charts of the metric enter.
* *Fredholm property and index.* At a critical point $`x` the derivative of $`V` is
  $`G(x)^{-1} \circ \operatorname{Hess} f(x)`
  ({name}`TauCeti.hasFDerivAt_metricGradient_of_fderiv_eq_zero`). When $`G(p)` and $`G(q)` are
  coercive, $`c \|v\|^2 \le \langle G(x)(v), v \rangle`, the Hessian is a Lyapunov form of this
  operator, which is therefore hyperbolic with stable dimension the Morse index of $`f` at $`x`. So
  the linearized operator
  $`D_{\gamma} \xi = \xi' + DV(\gamma)(\xi) : W^{1,2}(\mathbb{R}, E) \to L^2(\mathbb{R}, E)` is
  Fredholm ({forward}`IsIntegralCurve.isFredholm_trajectoryOperator_fderiv_metricGradient`) of index
  $`\operatorname{ind}(p) - \operatorname{ind}(q)`
  ({forward}`IsIntegralCurve.index_trajectoryOperator_fderiv_metricGradient`), by the index theorem
  for coefficients with hyperbolic limits,
  {name}`TauCeti.WeakDerivStep.index_trajectoryOperator_eq_finrank_stableSubspace_sub_finrank`. The
  coefficient $`DV(\gamma)` need not be symmetric, and the index does not depend on the metric.
* *The velocity.* Differentiating $`\gamma' = -V(\gamma)` shows that $`s \mapsto V(\gamma s)` solves
  the linearized equation. It is square integrable when the metric is coercive along $`\gamma` with
  a uniform constant: the energy $`\int g(\gamma', \gamma') = f(p) - f(q)` is finite
  ({name}`TauCeti.IsMIntegralCurve.integrable_mvfderiv_apply_of_tendsto`). So the velocity lies in
  the kernel of $`D_{\gamma}`
  ({forward}`IsIntegralCurve.exists_trajectoryOperator_fderiv_metricGradient_eq_zero`), which is
  nonzero when $`p \ne q`. A trajectory along which $`D_{\gamma}` is onto therefore lowers the Morse
  index
  ({forward (full := IsIntegralCurve.morseIndex_lt_morseIndex_of_surjective_trajectoryOperator_fderiv_metricGradient)}`morseIndex_lt_morseIndex_of_surjective_trajectoryOperator_fderiv_metricGradient`
  in the namespace {name}`IsIntegralCurve`).
* *Transverse trajectories.* If $`D_{\gamma}` is onto, the implicit function theorem for the section
  parametrizes the trajectories of $`-V` near $`\gamma` by an open subset of
  $`\mathbb{R}^{\operatorname{ind}(p) - \operatorname{ind}(q)}`
  ({forward}`IsIntegralCurve.exists_openPartialHomeomorph_setOf_isIntegralCurve_neg_metricGradient`).
  For $`f` of class $`C^{n+2}` and $`G` of class $`C^{n+1}` the parametrization is $`C^{n+1}` into
  $`W^{1,2}(\mathbb{R}, E)`, with derivative at $`\gamma` an isomorphism onto the kernel of
  $`D_{\gamma}`.

In a chart of a Riemannian manifold the metric is positive definite at every point, so it is
coercive on every compact set, in particular on the closure of the range of $`\gamma`. The chart
neighbourhoods of a trajectory on a manifold, with their auxiliary metric and connection, are not
treated here.

## References

* M. Schwarz, _Morse Homology_, Progress in Mathematics *111*, Birkhäuser, 1993, Chapter 2
  (the trajectory section, its linearization and its Fredholm index).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 10 (the linearized operator along a trajectory of a pseudo-gradient field).
-/

public section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E} {f : E → ℝ} {γ : ℝ → E} {p q : E}

section TrajectorySection

open TauCeti TauCeti.WeakDerivStep

/-- *The derivative of the trajectory section of the negative metric gradient.* Let {lean}`f` be a
$`C^2` function and {lean}`G` a $`C^1` field of invertible operators on a finite-dimensional real
inner product space, and let {lean}`γ` be a path with bounded range. Then at every {lean}`ξ₀` the
trajectory section $`\xi \mapsto \xi' + V(\gamma + \xi) - V(\gamma)` of $`-V`,
$`V = \operatorname{metricGradient}(G, f)`, from $`W^{1,r}(\mathbb{R}, E)` to $`L^r(\mathbb{R}, E)`,
is strictly differentiable, with derivative the trajectory operator
$`\xi \mapsto \xi' + DV(\gamma + \xi_0)(\xi)`. The metric gradient need not be globally Lipschitz.
-/
theorem ContDiff.hasStrictFDerivAt_boundedTrajectorySection_neg_metricGradient
    (hf : ContDiff ℝ 2 f) (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible)
    (hγ : AEStronglyMeasurable γ volume) (hb : Bornology.IsBounded (range γ)) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : r ≠ ∞)
    {ξ₀ : WeakDerivStep volume ⊤ r
      (ContinuousLinearMap.id ℝ (Lp E r (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (TauCeti.metricGradient G f) (γ s + toZeroAtInfty (F := E) hr ξ₀ s)) :
    HasStrictFDerivAt (boundedTrajectorySection (-TauCeti.metricGradient G f) γ
      (hf.locallyLipschitz_neg_metricGradient hG hGinv) hγ hb hr)
      (trajectoryOperator AL) ξ₀ := by
  have hV := hf.contDiff_one_metricGradient hG hGinv
  refine hasStrictFDerivAt_boundedTrajectorySection _ hγ hb hr
    (V' := fun x ↦ -fderiv ℝ (TauCeti.metricGradient G f) x)
    (fun x ↦ ((hV.differentiable one_ne_zero) x).hasFDerivAt.neg)
    (hV.continuous_fderiv one_ne_zero).neg ?_
  filter_upwards [hAL] with s hs
  rw [hs, neg_neg]

/-- *The trajectory section of the negative metric gradient is $`C^{n+1}`.* Let {lean}`f` be a
$`C^{n+2}` function and {lean}`G` a $`C^{n+1}` field of invertible operators, $`n \le \infty`, on a
finite-dimensional real inner product space, and let {lean}`γ` be a continuous path with bounded
range. Then the trajectory section $`\xi \mapsto \xi' + V(\gamma + \xi) - V(\gamma)` of $`-V`,
$`V = \operatorname{metricGradient}(G, f)`, from $`W^{1,r}(\mathbb{R}, E)` to $`L^r(\mathbb{R}, E)`,
is $`C^{n+1}`: a $`C^{k+1}` function and a $`C^k` metric, $`k \ge 1`, give a $`C^k` section. -/
theorem ContDiff.contDiff_boundedTrajectorySection_neg_metricGradient {n : ℕ∞}
    (hf : ContDiff ℝ (n + 2) f) (hG : ContDiff ℝ (n + 1) G) (hGinv : ∀ y, (G y).IsInvertible)
    (hγ : Continuous γ) (hb : Bornology.IsBounded (range γ)) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r ≠ ∞) :
    ContDiff ℝ (n + 1) (boundedTrajectorySection (-TauCeti.metricGradient G f) γ
      ((hf.of_le le_add_self).locallyLipschitz_neg_metricGradient (hG.of_le le_add_self) hGinv)
      hγ.aestronglyMeasurable hb hr) := by
  have h := contDiff_boundedTrajectorySection (n := n + 1)
    ((hf.of_le le_add_self).locallyLipschitz_neg_metricGradient (hG.of_le le_add_self) hGinv)
    hγ hb hr
    ((hf.of_le (by push_cast; exact le_of_eq (by ring))).metricGradient
      (n := ((n + 1 : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast hG) hGinv).neg
  exact_mod_cast h

end TrajectorySection

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

/-- The coefficient family $`s \mapsto DV(\gamma(s))` of the linearized operator,
$`V = \operatorname{metricGradient}(G, f)`, is continuous, with limits
$`G(p)^{-1} \circ \operatorname{Hess} f(p)` and $`G(q)^{-1} \circ \operatorname{Hess} f(q)`, which
are hyperbolic. -/
private theorem trajectory_hypotheses_metricGradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    {c : ℝ} (hc : 0 < c) (hGp : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G p v, v⟫_ℝ)
    (hGq : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G q v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q)) :
    Continuous (fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) ∧
      ((G p).inverse ∘L hessianOperator f p).HasLyapunovForm ∧
      ((G q).inverse ∘L hessianOperator f q).HasLyapunovForm ∧
      Tendsto (fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) atBot
        (𝓝 ((G p).inverse ∘L hessianOperator f p)) ∧
      Tendsto (fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) atTop
        (𝓝 ((G q).inverse ∘L hessianOperator f q)) := by
  have hD : Continuous (fderiv ℝ (metricGradient G f)) :=
    (hf.contDiff_one_metricGradient hG hGinv).continuous_fderiv one_ne_zero
  -- At a critical point the derivative of the metric does not contribute.
  have hlim {x : E} (hx : IsNondegenerateCriticalPoint f x) :
      fderiv ℝ (metricGradient G f) x = (G x).inverse ∘L hessianOperator f x :=
    (hasFDerivAt_metricGradient_of_fderiv_eq_zero hx.contDiffAt hx.fderiv_eq_zero
      (hG.differentiable one_ne_zero x) (hGinv x)).fderiv
  refine ⟨hD.comp hγ.continuous, ?_, ?_, ?_, ?_⟩
  · simpa using (hp.hasLyapunovForm_neg_inverse_comp_hessianOperator hc hGp).neg
  · simpa using (hq.hasLyapunovForm_neg_inverse_comp_hessianOperator hc hGq).neg
  · exact hlim hp ▸ (hD.tendsto p).comp hbot
  · exact hlim hq ▸ (hD.tendsto q).comp htop

/-- *The linearized operator along a metric gradient trajectory is Fredholm.* Let {lean}`f` be a
$`C^2` function and {lean}`G` a $`C^1` field of invertible operators on a finite-dimensional real
inner product space, and let {lean}`γ` be a trajectory of $`-V`,
$`V = \operatorname{metricGradient}(G, f)`, from a nondegenerate critical point {lean}`p` at
$`-\infty` to a nondegenerate critical point {lean}`q` at $`+\infty`, at which {lean}`G` is
coercive. Then the linearized operator $`\xi \mapsto \xi' + DV(\gamma)(\xi)` from
$`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is Fredholm. -/
theorem isFredholm_trajectoryOperator_fderiv_metricGradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    {c : ℝ} (hc : 0 < c) (hGp : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G p v, v⟫_ℝ)
    (hGq : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G q v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) :
    (trajectoryOperator (p := 2) AL).IsFredholm := by
  obtain ⟨hA, hminus, hplus, hAbot, hAtop⟩ :=
    trajectory_hypotheses_metricGradient hγ hf hG hGinv hp hq hc hGp hGq hbot htop
  exact isFredholm_trajectoryOperator_of_hasLyapunovForm hA hminus hplus hAbot hAtop AL hAL

/-- *The index of the linearized operator along a metric gradient trajectory is the difference of
the Morse indices.* Under the hypotheses of
{name}`IsIntegralCurve.isFredholm_trajectoryOperator_fderiv_metricGradient`, the Fredholm index of
the linearized operator $`\xi \mapsto \xi' + DV(\gamma)(\xi)`,
$`V = \operatorname{metricGradient}(G, f)`, from $`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)`
is {lean}`morseIndex f p - morseIndex f q`, whatever the metric. -/
theorem index_trajectoryOperator_fderiv_metricGradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    {c : ℝ} (hc : 0 < c) (hGp : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G p v, v⟫_ℝ)
    (hGq : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G q v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) :
    (trajectoryOperator (p := 2) AL).index = (morseIndex f p : ℤ) - morseIndex f q := by
  obtain ⟨hA, hminus, hplus, hAbot, hAtop⟩ :=
    trajectory_hypotheses_metricGradient hγ hf hG hGinv hp hq hc hGp hGq hbot htop
  rw [index_trajectoryOperator_eq_finrank_stableSubspace_sub_finrank hA hminus hplus hAbot hAtop AL
      hAL, hp.finrank_stableSubspace_inverse_comp_hessianOperator hc hGp,
    hq.finrank_stableSubspace_inverse_comp_hessianOperator hc hGq]

/-- *The metric gradient along a trajectory lies in the kernel of the linearized operator.* Let
{lean}`f` be a $`C^2` function and {lean}`G` a $`C^1` field of invertible operators, coercive along
{lean}`γ` with a uniform constant, and let {lean}`γ` be a trajectory of $`-V`,
$`V = \operatorname{metricGradient}(G, f)`, with limits at both ends. Then $`s \mapsto V(\gamma s)`,
which is minus the velocity of {lean}`γ`, is the value of an element of the kernel of
$`\xi \mapsto \xi' + DV(\gamma)(\xi)` on $`W^{1,2}(\mathbb{R}, E)`. It is square integrable because
the energy $`\int g(\gamma', \gamma')` of {lean}`γ` is finite. -/
theorem exists_trajectoryOperator_fderiv_metricGradient_eq_zero
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible) {c : ℝ} (hc : 0 < c)
    (hGγ : ∀ s v, c * ‖v‖ ^ 2 ≤ ⟪G (γ s) v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) :
    ∃ u : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      trajectoryOperator AL u = 0 ∧
        ⇑(prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) u)
          =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ metricGradient G f (γ s) := by
  have hV := hf.contDiff_one_metricGradient hG hGinv
  have hcont : Continuous fun s ↦ metricGradient G f (γ s) := hV.continuous.comp hγ.continuous
  -- The energy density `g(V, V) = df(V)` along `γ` is integrable, since `f ∘ γ` decreases between
  -- finite limits.
  have hE : Integrable fun t ↦ fderiv ℝ f (γ t) (metricGradient G f (γ t)) := by
    have hγM : IsMIntegralCurve γ
        (fun x ↦ (-metricGradient G f x : TangentSpace 𝓘(ℝ, E) x)) :=
      isMIntegralCurve_iff_isMIntegralCurveOn.2
        (isMIntegralCurveOn_iff_isIntegralCurveOn.2 (hγ.isIntegralCurveOn _))
    -- Along `γ` the manifold derivative of `f` in the direction of the field is `-df(V)`.
    have hX (t : ℝ) : mvfderiv 𝓘(ℝ, E) f (γ t) (-metricGradient G f (γ t)) =
        -fderiv ℝ f (γ t) (metricGradient G f (γ t)) :=
      (mvfderiv_eq_fderiv_apply f (γ t) _).trans (map_neg _ _)
    have h := hγM.integrable_mvfderiv_apply_of_tendsto
      (fun t ↦ (hf.differentiable two_ne_zero (γ t)).mdifferentiableAt)
      (fun t ↦ (hX t).trans_le (neg_nonpos.2 (by
        rw [← inner_apply_metricGradient (hGinv _)]
        exact (mul_nonneg hc.le (sq_nonneg _)).trans (hGγ t _))))
      ((hf.continuous.tendsto p).comp hbot) ((hf.continuous.tendsto q).comp htop)
    exact h.neg.congr (.of_forall fun t ↦ (congrArg Neg.neg (hX t)).trans (neg_neg _))
  have hmem : MemLp (fun s ↦ metricGradient G f (γ s)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    refine (hE.div_const c).mono' (hcont.norm.pow 2).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ hc, mul_comm,
      ← inner_apply_metricGradient (hGinv _)]
    exact hGγ t _
  exact exists_trajectoryOperator_eq_zero_of_hasDerivAt hAL
    (fun s ↦ by
      simpa only [map_neg, Function.comp_def] using
        ((hV.differentiable one_ne_zero) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
    hmem

/-- *Along a nonconstant metric gradient trajectory the metric gradient is a nonzero kernel
element.* Under the hypotheses of
{name}`IsIntegralCurve.exists_trajectoryOperator_fderiv_metricGradient_eq_zero`, if $`p \ne q`, the
kernel element of $`\xi \mapsto \xi' + DV(\gamma)(\xi)` with value $`s \mapsto V(\gamma s)`,
$`V = \operatorname{metricGradient}(G, f)`, is nonzero, because the velocity of {lean}`γ` is not
identically zero. -/
theorem exists_ne_zero_trajectoryOperator_fderiv_metricGradient_eq_zero
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible) {c : ℝ} (hc : 0 < c)
    (hGγ : ∀ s v, c * ‖v‖ ^ 2 ≤ ⟪G (γ s) v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q)) (hpq : p ≠ q)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) :
    ∃ u : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      u ≠ 0 ∧ trajectoryOperator AL u = 0 ∧
        ⇑(prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) u)
          =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ metricGradient G f (γ s) := by
  obtain ⟨u, hu, hux⟩ :=
    exists_trajectoryOperator_fderiv_metricGradient_eq_zero hγ hf hG hGinv hc hGγ hbot htop hAL
  have hcont : Continuous fun s ↦ metricGradient G f (γ s) :=
    (hf.contDiff_one_metricGradient hG hGinv).continuous.comp hγ.continuous
  obtain ⟨t, ht⟩ := hγ.exists_ne_zero hbot htop hpq
  replace ht := neg_ne_zero.1 ht
  refine ⟨u, fun hu0 ↦ ht ?_, hu, hux⟩
  -- The continuous representative `s ↦ V(γ s)` of `u = 0` vanishes everywhere.
  rw [hu0, prev_zero] at hux
  have hae : (fun s ↦ metricGradient G f (γ s)) =ᵐ[volume] (0 : ℝ → E) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      hux.symm.trans (Lp.coeFn_zero _ _ _)
  exact congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae) t

/-- *The linearized operator along a nonconstant metric gradient trajectory has a nonzero kernel.*
Under the hypotheses of
{name}`IsIntegralCurve.exists_ne_zero_trajectoryOperator_fderiv_metricGradient_eq_zero`, the kernel
of $`\xi \mapsto \xi' + DV(\gamma)(\xi)` on $`W^{1,2}(\mathbb{R}, E)`,
$`V = \operatorname{metricGradient}(G, f)`, has positive dimension: it contains the velocity of
{lean}`γ`, which is not identically zero. -/
theorem finrank_ker_trajectoryOperator_fderiv_metricGradient_pos
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible) {c : ℝ} (hc : 0 < c)
    (hGγ : ∀ s v, c * ‖v‖ ^ 2 ≤ ⟪G (γ s) v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q)) (hpq : p ≠ q)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (metricGradient G f) (γ s)) :
    0 < Module.finrank ℝ (trajectoryOperator (p := 2) AL).ker := by
  have hA : Continuous fun s ↦ fderiv ℝ (metricGradient G f) (γ s) :=
    ((hf.contDiff_one_metricGradient hG hGinv).continuous_fderiv one_ne_zero).comp hγ.continuous
  have := (kerTrajectoryOperatorEquiv hA AL hAL).symm.finiteDimensional
  obtain ⟨u, hu0, hu, -⟩ := exists_ne_zero_trajectoryOperator_fderiv_metricGradient_eq_zero hγ hf
    hG hGinv hc hGγ hbot htop hpq hAL
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨u, hu⟩, fun h0 ↦ hu0 (congrArg Subtype.val h0)⟩

/-- *A surjective linearized operator along a metric gradient trajectory lowers the Morse index.*
Let {lean}`f` be a $`C^2` function and {lean}`G` a $`C^1` field of invertible operators, coercive
along {lean}`γ` with a uniform constant, and let {lean}`γ` be a trajectory of
{lean}`-metricGradient G f` from a nondegenerate critical point {lean}`p` at $`-\infty` to a
different nondegenerate critical point {lean}`q` at $`+\infty`. If the linearized operator
$`\xi \mapsto \xi' + DV(\gamma)(\xi)` from $`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is
surjective, then {lean}`morseIndex f q < morseIndex f p`: its index
{lean}`morseIndex f p - morseIndex f q` is then the dimension of its kernel, which contains the
nonzero velocity of {lean}`γ`. -/
theorem morseIndex_lt_morseIndex_of_surjective_trajectoryOperator_fderiv_metricGradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 1 G) (hGinv : ∀ y, (G y).IsInvertible)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    {c : ℝ} (hc : 0 < c) (hGγ : ∀ s v, c * ‖v‖ ^ 2 ≤ ⟪G (γ s) v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q)) (hpq : p ≠ q)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (metricGradient G f) (γ s))
    (hsurj : Function.Surjective (trajectoryOperator (p := 2) AL)) :
    morseIndex f q < morseIndex f p := by
  -- The coercivity of `G` along `γ` passes to its limits `p` and `q`.
  have hlim {l : Filter ℝ} [l.NeBot] {x : E} (hx : Tendsto γ l (𝓝 x)) (v : E) :
      c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ :=
    ge_of_tendsto
      ((((hG.continuous.clm_apply continuous_const).inner continuous_const).tendsto x).comp hx)
      (.of_forall fun s ↦ hGγ s v)
  have hindex := index_trajectoryOperator_fderiv_metricGradient hγ hf hG hGinv hp hq hc
    (hlim hbot) (hlim htop) hbot htop hAL
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at hindex
  have hpos := finrank_ker_trajectoryOperator_fderiv_metricGradient_pos hγ hf hG hGinv hc hGγ hbot
    htop hpq hAL
  omega

/-- *Near a transverse metric gradient trajectory, the trajectories are parametrized by
$`\mathbb{R}^{\operatorname{ind}(p) - \operatorname{ind}(q)}`.* Let {lean}`f` be a $`C^{n+2}`
function and {lean}`G` a $`C^{n+1}` field of invertible operators, $`n \le \infty`, on a
finite-dimensional real inner product space, and let {lean}`γ` be a trajectory of $`-V`,
$`V = \operatorname{metricGradient}(G, f)`, from a nondegenerate critical point {lean}`p` at
$`-\infty` to a nondegenerate critical point {lean}`q` at $`+\infty`, at which {lean}`G` is
coercive, along which the linearized operator $`D_{\gamma} \xi = \xi' + DV(\gamma)(\xi)` from
$`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is surjective. Then a neighbourhood of $`0` in
the set of paths $`\xi \in W^{1,2}(\mathbb{R}, E)` for which $`\gamma + \xi` is again a trajectory
of $`-V` is homeomorphic to an open subset of
$`\mathbb{R}^{\operatorname{ind}(p) - \operatorname{ind}(q)}`, by a chart sending $`0` to $`0`. Its
inverse, followed by the inclusion into $`W^{1,2}(\mathbb{R}, E)`, is $`C^{n+1}` at $`0`, with
derivative there an isomorphism of $`\mathbb{R}^{\operatorname{ind}(p) - \operatorname{ind}(q)}`
onto the kernel of $`D_{\gamma}`. These paths are the zeros of the trajectory section
{name}`TauCeti.WeakDerivStep.boundedTrajectorySection` of $`-V` around {lean}`γ`
({name}`TauCeti.WeakDerivStep.boundedTrajectorySection_eq_zero_iff`), to which the implicit function
theorem applies. -/
theorem exists_openPartialHomeomorph_setOf_isIntegralCurve_neg_metricGradient {n : ℕ∞}
    (hγ : IsIntegralCurve γ (fun _ x ↦ -metricGradient G f x)) (hf : ContDiff ℝ (n + 2) f)
    (hG : ContDiff ℝ (n + 1) G) (hGinv : ∀ y, (G y).IsInvertible)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    {c : ℝ} (hc : 0 < c) (hGp : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G p v, v⟫_ℝ)
    (hGq : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G q v, v⟫_ℝ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ fderiv ℝ (metricGradient G f) (γ s))
    (hsurj : Function.Surjective (trajectoryOperator (p := 2) AL)) :
    ∃ e : OpenPartialHomeomorph
        {ξ : WeakDerivStep volume ⊤ 2
            (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
          IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
            fun _ x ↦ -metricGradient G f x}
        (Fin (morseIndex f p - morseIndex f q) → ℝ),
      ⟨0, by simpa using hγ⟩ ∈ e.source ∧ e ⟨0, by simpa using hγ⟩ = 0 ∧
      ContDiffAt ℝ (n + 1) (fun v ↦ (e.symm v).val) 0 ∧
      ∃ L : (Fin (morseIndex f p - morseIndex f q) → ℝ) ≃L[ℝ]
          (trajectoryOperator (p := 2) AL).ker,
        HasStrictFDerivAt (fun v ↦ (e.symm v).val)
          ((trajectoryOperator (p := 2) AL).ker.subtypeL ∘L
            (L : (Fin (morseIndex f p - morseIndex f q) → ℝ) →L[ℝ]
              (trajectoryOperator (p := 2) AL).ker)) 0 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  -- The range of `γ` is bounded, and at `ξ₀ = 0` the coefficient is `DV` along `γ`.
  have hb : Bornology.IsBounded (range γ) :=
    hγ.continuous.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩
  have hV := hf2.locallyLipschitz_neg_metricGradient hG1 hGinv
  have hS := hf2.hasStrictFDerivAt_boundedTrajectorySection_neg_metricGradient hG1 hGinv
    hγ.continuous.aestronglyMeasurable hb (r := 2) ENNReal.ofNat_ne_top (ξ₀ := 0) (by
      filter_upwards [hAL] with s hs
      rw [hs, map_zero, zero_apply, add_zero])
  have hFred := isFredholm_trajectoryOperator_fderiv_metricGradient hγ hf2 hG1 hGinv hp hq hc hGp
    hGq hbot htop hAL
  have hindex := index_trajectoryOperator_fderiv_metricGradient hγ hf2 hG1 hGinv hp hq hc hGp hGq
    hbot htop hAL
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at hindex
  have hn : Module.finrank ℝ (trajectoryOperator (p := 2) AL).ker =
      morseIndex f p - morseIndex f q := by
    omega
  -- The zeros of the section are the trajectories near `γ`.
  have hset : {ξ | boundedTrajectorySection (-metricGradient G f) γ hV
      hγ.continuous.aestronglyMeasurable hb (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ξ = 0} =
      {ξ | IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ))
        fun _ x ↦ -metricGradient G f x} :=
    Set.ext fun ξ ↦ boundedTrajectorySection_eq_zero_iff hV _ hb _ hγ ξ
  set e := levelSetChartModel hS (LinearMap.range_eq_top.2 hsurj) hFred.closedComplemented_ker
    hFred.finite_ker hn (boundedTrajectorySection_zero _ _ _ _)
  have h0 : (Homeomorph.setCongr hset).symm ⟨0, by simpa using hγ⟩ =
      ⟨0, boundedTrajectorySection_zero _ _ _ _⟩ :=
    Subtype.ext rfl
  refine ⟨(Homeomorph.setCongr hset).symm.toOpenPartialHomeomorph.trans e, ?_, ?_, ?_,
    ((trajectoryOperator (p := 2) AL).kerModelEquiv hFred.finite_ker hn).symm, ?_⟩
  · simpa [h0] using mem_levelSetChartModel_source _ _ _ _ _ _
  · simpa [h0] using levelSetChartModel_apply_self _ _ _ _ _ _
  -- The inverse chart is the inverse of the model chart of the zero set of the section.
  · exact contDiffAt_coe_levelSetChartModel_symm hS
      (hf.contDiff_boundedTrajectorySection_neg_metricGradient hG hGinv hγ.continuous hb
        (r := 2) ENNReal.ofNat_ne_top).contDiffAt _ _ _ _ _
  · exact hasStrictFDerivAt_coe_levelSetChartModel_symm hS _ _ _ _ _

end IsIntegralCurve
