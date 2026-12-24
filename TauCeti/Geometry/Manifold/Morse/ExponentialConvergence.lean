/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.Morse.GradientFlow
-- Private: the scalar and normed-space Łojasiewicz inequalities and the comparison lemma,
-- Grönwall's inequality, the continuity of a `C¹` metric and the length of a curve as the integral
-- of its speed are used only inside proofs; no declaration below exposes their APIs.
import TauCeti.Analysis.Calculus.Lojasiewicz
import TauCeti.Analysis.Calculus.Lojasiewicz.Comparison
import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Topology.Order.Interval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential convergence of a negative gradient trajectory on a manifold

Let $`f` be a function on a manifold $`M` carrying a continuous Riemannian metric, and let $`p` be a
nondegenerate critical point of $`f`. Near $`p` the *Morse form of Łojasiewicz's gradient
inequality* holds with the optimal exponent $`1/2`:

$`\mathit{lam} \cdot |f(y) - f(p)| \le \|\operatorname{grad} f(y)\|^2`

({forward}`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`).
It is transported from the normed-space inequality
{name}`TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_fderiv_sq` for the coordinate
expression of $`f` in the preferred chart at $`p`: near $`p` the differential of that expression is
bounded by a multiple of the Riemannian length of the gradient
({name}`TauCeti.Manifold.eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient`), so any
Łojasiewicz inequality in that chart gives one for the gradient
({forward}`TauCeti.exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm`). The
metric need not be adapted to the chart, nor smooth.

At a critical point $`q` near $`p`, a Łojasiewicz inequality
$`c |f(y) - f(p)|^{\theta} \le \|\operatorname{grad} f(y)\|` reads $`c |f q - f p|^{\theta} \le 0`,
so $`f(q) = f(p)`. Hence $`f` is constant on every preconnected set of critical points near each of
which such an inequality holds ({forward}`IsPreconnected.constant_of_subset_criticalPoints`).

Now let $`\gamma` be the maximal integral curve of $`-\operatorname{grad}(f)` through $`x`, defined
for all positive time and converging to a critical point $`p` near which such a Łojasiewicz
inequality holds. Besides nondegenerate critical points, this covers the points of Morse–Bott
critical submanifolds
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.ExponentialConvergence")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_mul_abs_sub_le_norm_mgradient_sq`),
where the critical points need not be isolated. The energy $`f(\gamma(t)) - f(p)` is nonnegative
({name}`TauCeti.le_comp_maximalIntegralCurve_neg_mgradient`), since $`f` decreases along $`\gamma`
and tends to $`f(p)`. Its derivative is $`-\|\operatorname{grad} f(\gamma(t))\|^2`, which the
inequality above bounds by $`-\mathit{lam}` times the energy once $`\gamma` stays near $`p`, so by
Grönwall's inequality the energy decays like $`\exp(-\mathit{lam} \cdot t)`
({forward}`TauCeti.exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient`). This is the manifold
counterpart, for an arbitrary $`C^1` metric, of the vector-space theorem
{name (scope := "TauCeti.Analysis.Calculus.Morse.ExponentialConvergence")}`TauCeti.IsIntegralCurveOn.exists_sub_le_mul_exp_atTop`.

Energy decay alone does not bound the distance from $`\gamma t` to $`p`, since the Hessian at a
saddle has null directions. The distance is recovered from the Riemannian length of $`\gamma`. Along
any stretch of time during which $`\gamma` stays where a Łojasiewicz inequality
$`c \cdot e^{\theta} \le \|\operatorname{grad} f\|` holds for the excess $`e = f(\gamma(t)) - f(p)`,
with $`c > 0` and $`\theta < 1`, we have $`e' = -\|\operatorname{grad} f\|^2`, so the length of
$`\gamma` over that stretch is at most $`1 / (c \cdot (1 - \theta))` times the drop of
$`e^{1 - \theta}`
({forward}`TauCeti.pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz`, from the
scalar bound {name}`TauCeti.integral_le_rpow_sub_rpow_of_lojasiewicz`). With $`\theta = 1 / 2` and
$`c = \sqrt{l}am`, as above, this bounds the tail length of $`\gamma` after time $`t`, and with it
the Riemannian distance from $`\gamma t` to $`p`, by a multiple of
$`\operatorname{sqrt}(f(\gamma(t)) - f(p))`. Hence that distance decays exponentially
({forward}`TauCeti.exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`), as in
{name (scope := "TauCeti.Analysis.Calculus.Morse.ExponentialConvergence")}`TauCeti.IsIntegralCurveOn.exists_norm_sub_le_mul_exp_atTop`.
The distance is {name}`Manifold.riemannianEDist`, the infimum of lengths of $`C^1` paths; on a
Riemannian manifold in the sense of {name}`IsRiemannianManifold` it is the ambient extended
distance.

Convergence itself need not be assumed. *Łojasiewicz's convergence theorem*
({forward}`TauCeti.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt`) says that a forward
trajectory converges to each of its cluster points near which a Łojasiewicz inequality
$`c \cdot |f(y) - f(p)|^{\theta} \le \|\operatorname{grad} f(y)\|` holds, for any exponent
$`\theta < 1`. Here $`p` is only a cluster point, but $`f` still stays above $`f(p)` along
$`\gamma`, so the same length bound applies. Once $`\gamma` comes close enough to $`p`, at a time
when $`e^{1 - \theta}` is small, it therefore cannot travel far enough to leave the neighbourhood,
and its remaining length is small. Unlike the convergence theorem
{name}`TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient`, nothing is assumed about the
other critical points: they need not be isolated, as on a Morse–Bott critical submanifold.

A forward trajectory trapped in a compact set $`K` has a cluster point in $`K`, which is critical.
So if a Łojasiewicz inequality with some exponent $`\theta < 1` holds near every critical point in
$`K`, the trajectory converges to a critical point in $`K`
({forward}`TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`), and with
exponent $`1 / 2` it does so exponentially fast, in the namespace TauCeti
({forward (full := TauCeti.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz)}`exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`).
This applies when the critical points in $`K` are all nondegenerate
({forward}`TauCeti.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`).
In particular every forward negative gradient trajectory of a proper Morse function bounded below
converges exponentially fast to a critical point
({forward (full := TauCeti.IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient)}`IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`).

## Main results

* {forward}`TauCeti.exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm`: a
  Łojasiewicz inequality with exponent $`1/2` in the preferred chart at $`p` gives one for the
  Riemannian gradient.
* {forward}`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`:
  the Łojasiewicz inequality with exponent $`1/2` near a nondegenerate critical point, for the
  Riemannian gradient.
* {forward}`TauCeti.exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm`: the
  same passage from the preferred chart to the Riemannian gradient for any exponent $`\theta`.
* {forward}`IsPreconnected.constant_of_subset_criticalPoints`: a function is constant on a
  preconnected set of critical points near each of which a Łojasiewicz inequality holds, such as a
  connected component of its critical set.
* {forward}`TauCeti.exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient`: along a forward
  negative gradient trajectory converging to a critical point with a Łojasiewicz inequality, such as
  a nondegenerate critical point, the energy decays exponentially.
* {forward}`TauCeti.exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient` and
  {forward}`TauCeti.exists_riemannianEDist_le_mul_sqrt_maximalIntegralCurve_neg_mgradient`: the tail
  length of such a trajectory, and its Riemannian distance to the limit, are bounded by a multiple
  of the square root of the energy.
* {forward}`TauCeti.exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`: such a
  trajectory converges to its limit exponentially fast in the Riemannian distance.
* {forward}`TauCeti.pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz`: Łojasiewicz's
  bound on the length of a trajectory along which a Łojasiewicz inequality with any exponent
  $`\theta < 1` holds.
* {forward}`TauCeti.eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow` and
  {forward}`TauCeti.eventually_riemannianEDist_maximalIntegralCurve_neg_mgradient_le_rpow`: for a
  trajectory converging to a critical point near which
  $`c \cdot |f(y) - f(p)|^{\theta} \le \|\operatorname{grad} f(y)\|`, the tail length after time
  $`t`, and the distance from $`\gamma t` to the limit, are at most
  $`(f(\gamma(t)) - f(p))^{1 - \theta} / (c \cdot (1 - \theta))`, with the constants of the
  inequality.
* {forward}`TauCeti.tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt`: Łojasiewicz's
  convergence theorem, a forward trajectory converges to a cluster point near which a Łojasiewicz
  inequality with any exponent $`\theta < 1` holds.
* {forward}`TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`: a forward
  trajectory trapped in a compact set near whose critical points a Łojasiewicz inequality with some
  exponent $`\theta < 1` holds converges to one of them.
* {forward (full := TauCeti.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz)}`exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`
  and
  {forward}`TauCeti.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`:
  a forward trajectory trapped in a compact set near whose critical points the inequality holds,
  such as nondegenerate ones, converges exponentially fast to one of them.
* {forward (full := TauCeti.IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient)}`IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient`:
  every forward negative gradient trajectory of a proper Morse function bounded below converges
  exponentially fast to a critical point.

## References

* S. Łojasiewicz, _Une propriété topologique des sous-ensembles analytiques réels_, Les Équations
  aux Dérivées Partielles, Éditions du CNRS, Paris, 1963, 87--89.
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 2.
-/

public section

open Bundle Filter MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

section Lojasiewicz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {p : M}

/-- *Łojasiewicz's gradient inequality passes from the preferred chart to the Riemannian gradient.*
If near {lean}`p` the absolute energy difference $`|f(y) - f(p)|` is bounded by a multiple of the
squared norm of the differential of {lean}`f` read in the preferred extended chart at {lean}`p`,
then it is bounded by a multiple of the squared Riemannian length of the gradient of {lean}`f` at
$`y`, for any continuous Riemannian metric. -/
theorem exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm
    (h : ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)‖ ^ 2) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2 := by
  obtain ⟨C, -, hbd⟩ :=
    eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) p
  exact exists_mul_le_sq_of_eventually_le_mul h (.of_forall fun _ ↦ norm_nonneg _)
    (hbd.mono fun y hy ↦ hy f)

/-- *Łojasiewicz's gradient inequality with any exponent passes from the preferred chart to the
Riemannian gradient.* If near {lean}`p` the power $`|f y - f p|^{\theta}` is bounded by a multiple
of the norm of the differential of {lean}`f` read in the preferred extended chart at {lean}`p`, then
it is bounded by a multiple of the Riemannian length of the gradient of {lean}`f` at $`y`, for any
continuous Riemannian metric. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm {θ : ℝ}
    (h : ∃ c > 0, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y)‖) :
    ∃ c > 0, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖ := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨C, hC, hbd⟩ :=
    eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) p
  refine ⟨c / C, div_pos hc hC, ?_⟩
  filter_upwards [h, hbd] with y hy hyC
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact hy.trans (hyC f)

/-- *The Morse form of Łojasiewicz's gradient inequality on a Riemannian manifold.* Near a
nondegenerate critical point {lean}`p` of {lean}`f`, the absolute energy difference $`|f(y) - f(p)|`
is bounded by a multiple of the squared Riemannian length of the gradient of {lean}`f` at $`y`, for
any continuous Riemannian metric. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq
    (hp : IsManifoldNondegenerateCriticalPoint I f p) :
    ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2 := by
  obtain ⟨lam, hlam, hloj⟩ :=
    ((isManifoldNondegenerateCriticalPoint_iff I).1 hp).exists_mul_abs_sub_le_norm_fderiv_sq
  refine exists_mul_abs_sub_le_norm_mgradient_sq_of_fderiv_comp_extChartAt_symm ⟨lam, hlam, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := I) p).eventually hloj,
    extChartAt_source_mem_nhds (I := I) p] with y hy hys
  simpa only [Function.comp_apply, (extChartAt I p).left_inv hys,
    (extChartAt I p).left_inv (mem_extChartAt_source p)] using hy

end Lojasiewicz

/-! ### Constancy on critical sets -/

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ}

/-- *A function is constant on a preconnected set of critical points at which it satisfies
Łojasiewicz inequalities.* If near each point $`p` of a preconnected set {lean}`K` of critical
points of {lean}`f` there are $`c > 0` and $`\theta` with
$`c |f(y) - f(p)|^{\theta} \le \|\operatorname{grad} f(y)\|`, then {lean}`f` takes the same value at
all points of {lean}`K`. In particular this applies to every connected component of the critical set
of a function satisfying a Łojasiewicz inequality near each of its critical points. -/
theorem _root_.IsPreconnected.constant_of_subset_criticalPoints {K : Set M} (hK : IsPreconnected K)
    (hKc : K ⊆ criticalPoints I f)
    (hL : ∀ p ∈ K, ∃ c > 0, ∃ θ : ℝ, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖)
    {x y : M} (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  -- `f` is locally constant on `K`: near a point `p` of `K`, the inequality at another critical
  -- point `q` reads `c |f q - f p| ^ θ ≤ 0`.
  have hloc : IsLocallyConstant fun q : K ↦ f q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
    obtain ⟨c, hc, θ, hp⟩ := hL p p.property
    filter_upwards [(continuous_subtypeVal.tendsto p).eventually hp] with q hq
    have h0 : mgradient I f q = 0 := by simpa [mgradient_eq_zero_iff] using hKc q.property
    rw [h0, norm_zero] at hq
    have hpow : |f q - f p| ^ θ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hq hc) (Real.rpow_nonneg (abs_nonneg _) _)
    exact sub_eq_zero.1 (abs_eq_zero.1 ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)).1 hpow).1)
  have := isPreconnected_iff_preconnectedSpace.1 hK
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end Constant

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x p : M}

/-- *The energy along a trajectory converging to a critical point with a Łojasiewicz inequality
decays exponentially.* If the maximal integral curve $`\gamma` of $`-\operatorname{grad}(f)` through
{lean}`x` converges to a critical point {lean}`p` near which
$`\mathit{lam} \cdot |f(y) - f(p)| \le \|\operatorname{grad} f(y)\|^2` for some $`\mathit{lam} > 0`,
then $`f(\gamma(t)) - f(p) \le C \cdot \exp(-\mu \cdot t)` for some $`\mu, C > 0` and all large
$`t`. The inequality holds near a nondegenerate critical point
({name}`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`) and
near a point of a Morse–Bott critical submanifold
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.ExponentialConvergence")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_mul_abs_sub_le_norm_mgradient_sq`).
-/
theorem exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hp : p ∈ criticalPoints I f)
    (hloj : ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
      f (maximalIntegralCurve (-mgradient I f) x t) - f p ≤ C * Real.exp (-(μ * t)) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hp hconv
  set γ := maximalIntegralCurve (-mgradient I f) x
  obtain ⟨lam, hlam, hloj⟩ := hloj
  -- After some time `T ≥ 0` the trajectory stays where the Łojasiewicz inequality holds.
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hconv.eventually hloj).and (eventually_ge_atTop 0))
  let g : ℝ → ℝ := fun s ↦ f (γ s) - f p
  have hg : ∀ s ∈ Ici T, HasDerivAt g (-‖mgradient I f (γ s)‖ ^ 2) s := fun s hs ↦
    (hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf
      (hx ((hT T le_rfl).2.trans hs))).sub_const _
  have hloj' : ∀ s ∈ Ici T, lam * |g s| ≤ ‖mgradient I f (γ s)‖ ^ 2 := fun s hs ↦ (hT s hs).1
  -- On `[T, ∞)` the energy `g` satisfies `g' = -‖grad f‖² ≤ -lam * g`, so it decays exponentially.
  exact ⟨lam, hlam, exists_le_mul_exp_atTop_of_hasDerivAt_le_neg_mul (lam := lam) hg fun s hs ↦
    by linarith [hloj' s hs, mul_le_mul_of_nonneg_left (le_abs_self (g s)) hlam.le]⟩

/-! ### Length of a trajectory and distance to its limit -/

/-- *Łojasiewicz's length bound.* Let the maximal integral curve $`\gamma` of
$`-\operatorname{grad}(f)` through {lean}`x` be defined on $`[a, b]`, and let $`c \le f(\gamma(b))`.
If $`c_0 \cdot (f(\gamma(t)) - c)^{\theta} \le \|\operatorname{grad} f(\gamma(t))\|` for
$`t \in [a, b)`, with $`c_0 > 0` and $`\theta < 1`, then the Riemannian length of $`\gamma` on
$`[a, b]` is at most
$`((f(\gamma(a)) - c)^{1 - \theta} - (f(\gamma(b)) - c)^{1 - \theta}) / (c_0 \cdot (1 - \theta))`.
-/
theorem pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {a b c θ c₀ : ℝ} (hθ : θ < 1) (hc₀ : 0 < c₀) (hab : a ≤ b)
    (hsub : Icc a b ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hc : c ≤ f (maximalIntegralCurve (-mgradient I f) x b))
    (hloj : ∀ t ∈ Ico a b, c₀ * (f (maximalIntegralCurve (-mgradient I f) x t) - c) ^ θ ≤
      ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x t)‖) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) a b ≤
      ENNReal.ofReal (((f (maximalIntegralCurve (-mgradient I f) x a) - c) ^ (1 - θ) -
        (f (maximalIntegralCurve (-mgradient I f) x b) - c) ^ (1 - θ)) / (c₀ * (1 - θ))) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  set γ := maximalIntegralCurve (-mgradient I f) x
  set e : ℝ → ℝ := fun t ↦ f (γ t) - c
  set g : ℝ → ℝ := fun t ↦ ‖mgradient I f (γ t)‖
  -- The excess `e` of `f` over `c` has derivative `-g²` and stays nonnegative.
  have he : ∀ t ∈ Icc a b, HasDerivWithinAt e (-g t ^ 2) (Icc a b) t := fun t ht ↦
    ((hasDerivAt_comp_maximalIntegralCurve_neg_mgradient hf (hsub ht)).sub_const
      c).hasDerivWithinAt
  have he₀ : ∀ t ∈ Icc a b, 0 ≤ e t := fun t ht ↦ sub_nonneg.2 (hc.trans
    (antitoneOn_comp_maximalIntegralCurve_neg_mgradient hf (hsub ht)
      (hsub (right_mem_Icc.2 hab)) ht.2))
  -- The length of `γ` is the integral of its speed `g`.
  have hspeed : ∀ t ∈ uIcc a b,
      ‖curveVelocityWithin I γ (maximalIntegralCurveInterval (-mgradient I f) x) t‖ = g t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    rw [curveVelocityWithin_of_mem_nhds (isOpen_maximalIntegralCurveInterval.mem_nhds (hsub ht)),
      curveVelocity_maximalIntegralCurve_neg_mgradient hf (hsub ht), norm_neg]
  rw [(contMDiffOn_maximalIntegralCurve_neg_mgradient
    hf).pathELength_eq_ofReal_integral_norm_curveVelocityWithin hsub,
    intervalIntegral.integral_congr hspeed]
  exact ENNReal.ofReal_le_ofReal (integral_le_rpow_sub_rpow_of_lojasiewicz hab hc₀ hθ he he₀ hloj)

/-- The length bound of {name}`pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz`
with $`c = f(p)`, in the form used for convergence to an ω-limit point {lean}`p`, below which
{lean}`f` stays along the trajectory. -/
private theorem pathELength_le_of_forall_abs_le (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hle : ∀ t ∈ Ici (0 : ℝ), f p ≤ f (maximalIntegralCurve (-mgradient I f) x t))
    {θ c₀ : ℝ} (hθ : θ < 1) (hc₀ : 0 < c₀) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hloj : ∀ u ∈ Ico t s, c₀ * |f (maximalIntegralCurve (-mgradient I f) x u) - f p| ^ θ ≤
      ‖mgradient I f (maximalIntegralCurve (-mgradient I f) x u)‖) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) t s ≤
      ENNReal.ofReal
        ((f (maximalIntegralCurve (-mgradient I f) x t) - f p) ^ (1 - θ) / (c₀ * (1 - θ))) := by
  refine (pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz hf hθ hc₀ hts
    (fun u hu ↦ hx (ht.trans hu.1)) (hle s (ht.trans hts)) fun u hu ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · simpa only [abs_of_nonneg (sub_nonneg.2 (hle u (ht.trans hu.1)))] using hloj u hu
  · exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg
      (sub_nonneg.2 (hle s (ht.trans hts))) _)) (mul_pos hc₀ (sub_pos.2 hθ)).le

/-- *Łojasiewicz's tail-length bound at a limit.* If the maximal integral curve $`\gamma` of
$`-\operatorname{grad}(f)` through {lean}`x` converges to a critical point {lean}`p` near which
$`c \cdot |f(y) - f(p)|^{\theta} \le \|\operatorname{grad} f(y)\|`, with $`c > 0` and $`\theta < 1`,
then for all large $`t` every piece of $`\gamma` starting at time $`t` has Riemannian length at most
$`(f(\gamma(t)) - f(p))^{1 - \theta} / (c \cdot (1 - \theta))`. The bound involves only the
constants of the inequality, so one inequality on a neighbourhood of a set of limits bounds the
tails of all trajectories converging into that set. -/
theorem eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hp : p ∈ criticalPoints I f) {θ c : ℝ} (hθ : θ < 1)
    (hc : 0 < c) (hloj : ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p)) :
    ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) t s ≤
        ENNReal.ofReal
          ((f (maximalIntegralCurve (-mgradient I f) x t) - f p) ^ (1 - θ) / (c * (1 - θ))) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hp hconv
  -- After some time `T ≥ 0` the trajectory stays where the Łojasiewicz inequality holds.
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hconv.eventually hloj).and (eventually_ge_atTop 0))
  filter_upwards [eventually_ge_atTop T] with t ht s
  rcases le_total t s with hts | hst
  · exact pathELength_le_of_forall_abs_le hf hx
      (fun u hu ↦ le_comp_maximalIntegralCurve_neg_mgradient hf hx hconv.mapClusterPt hu)
      hθ hc ((hT T le_rfl).2.trans ht) hts fun u hu ↦ (hT u (ht.trans hu.1)).1
  · exact (Manifold.pathELength_mono le_rfl hst).trans (by simp)

/-- *Łojasiewicz's distance bound at a limit.* If the maximal integral curve $`\gamma` of
$`-\operatorname{grad}(f)` through {lean}`x` converges to a critical point {lean}`p` near which
$`c \cdot |f(y) - f(p)|^{\theta} \le \|\operatorname{grad} f(y)\|`, with $`c > 0` and $`\theta < 1`,
then for all large $`t` the Riemannian distance from $`\gamma t` to {lean}`p` is at most
$`(f(\gamma(t)) - f(p))^{1 - \theta} / (c \cdot (1 - \theta))`. -/
theorem eventually_riemannianEDist_maximalIntegralCurve_neg_mgradient_le_rpow
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hp : p ∈ criticalPoints I f) {θ c : ℝ} (hθ : θ < 1)
    (hc : 0 < c) (hloj : ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖)
    (hconv : Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p)) :
    ∀ᶠ t in atTop, Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
      ENNReal.ofReal
        ((f (maximalIntegralCurve (-mgradient I f) x t) - f p) ^ (1 - θ) / (c * (1 - θ))) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hp hconv
  filter_upwards [eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hf hp hθ hc
    hloj hconv, eventually_ge_atTop 0] with t ht ht0
  exact Manifold.riemannianEDist_le_of_tendsto_of_forall_pathELength_le
    ((contMDiffOn_maximalIntegralCurve_neg_mgradient hf).mono fun u hu ↦ hx (ht0.trans hu)) hconv
    ht

variable (hp : p ∈ criticalPoints I f)
  (hloj : ∃ lam > 0, ∀ᶠ y in 𝓝 p, lam * |f y - f p| ≤ ‖mgradient I f y‖ ^ 2)
  (hconv : Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p))
include hp hloj hconv

/-- *The tail length of a trajectory converging to a critical point with a Łojasiewicz inequality is
controlled by the square root of its energy.* If the maximal integral curve $`\gamma` of
$`-\operatorname{grad}(f)` through {lean}`x` converges to a critical point {lean}`p` near which
$`\mathit{lam} \cdot |f(y) - f(p)| \le \|\operatorname{grad} f(y)\|^2` for some $`\mathit{lam} > 0`,
then for some $`K > 0` and all large $`t`, every piece of $`\gamma` starting at time $`t` has
Riemannian length at most $`K \cdot \operatorname{sqrt}(f(\gamma(t)) - f(p))`. -/
theorem exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) t s ≤
        ENNReal.ofReal (K * √(f (maximalIntegralCurve (-mgradient I f) x t) - f p)) := by
  obtain ⟨lam, hlam, hloj⟩ := hloj
  -- This is the bound with exponent `1 / 2` and constant `√lam`, which is
  -- `2 / √lam * √(f (γ t) - f p)`.
  refine ⟨2 / √lam, by positivity, ?_⟩
  filter_upwards [eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hf hp
    (by norm_num : (1 / 2 : ℝ) < 1) (Real.sqrt_pos.2 hlam)
    (hloj.mono fun y hy ↦ sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _) hy) hconv]
    with t ht s
  refine (ht s).trans_eq ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  congr 1
  field_simp

/-- *The Riemannian distance from a trajectory to its limit is controlled by the square root of its
energy.* If the maximal integral curve $`\gamma` of $`-\operatorname{grad}(f)` through {lean}`x`
converges to a critical point {lean}`p` near which
$`\mathit{lam} \cdot |f(y) - f(p)| \le \|\operatorname{grad} f(y)\|^2` for some $`\mathit{lam} > 0`,
then for some $`K > 0` and all large $`t`, the Riemannian distance from $`\gamma t` to {lean}`p` is
at most $`K \cdot \operatorname{sqrt}(f(\gamma(t)) - f(p))`. -/
theorem exists_riemannianEDist_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ K > 0, ∀ᶠ t in atTop,
      Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
        ENNReal.ofReal (K * √(f (maximalIntegralCurve (-mgradient I f) x t) - f p)) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  obtain ⟨K, hK, hlen⟩ := exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    hp hloj hconv hf
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hp hconv
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlen, eventually_ge_atTop 0] with t ht ht0
  exact Manifold.riemannianEDist_le_of_tendsto_of_forall_pathELength_le
    ((contMDiffOn_maximalIntegralCurve_neg_mgradient hf).mono fun u hu ↦ hx (ht0.trans hu)) hconv
    ht

/-- *A trajectory converging to a critical point with a Łojasiewicz inequality converges
exponentially fast in the Riemannian distance.* If the maximal integral curve $`\gamma` of
$`-\operatorname{grad}(f)` through {lean}`x` converges to a critical point {lean}`p` near which
$`\mathit{lam} \cdot |f(y) - f(p)| \le \|\operatorname{grad} f(y)\|^2` for some $`\mathit{lam} > 0`,
such as a nondegenerate critical point or a point of a Morse–Bott critical submanifold, then the
Riemannian distance from $`\gamma t` to {lean}`p` is at most $`C \cdot \exp (-\mu \cdot t)` for some
$`\mu, C > 0` and all large $`t`. This is the manifold counterpart, for an arbitrary $`C^1` metric,
of the vector-space theorem
{name (scope := "TauCeti.Analysis.Calculus.Morse.ExponentialConvergence")}`TauCeti.IsIntegralCurveOn.exists_norm_sub_le_mul_exp_atTop`.
-/
theorem exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
      Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
        ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  obtain ⟨K, hK, hdist⟩ := exists_riemannianEDist_le_mul_sqrt_maximalIntegralCurve_neg_mgradient
    hp hloj hconv hf
  obtain ⟨μ, hμ, C, hC, henergy⟩ :=
    exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient hf hp hloj hconv
  refine ⟨μ / 2, by positivity, K * √C, by positivity, ?_⟩
  filter_upwards [hdist, henergy] with t ht hte
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  calc K * √(f (maximalIntegralCurve (-mgradient I f) x t) - f p)
      ≤ K * √(C * Real.exp (-(μ * t))) := by gcongr
    _ = K * √C * Real.exp (-(μ / 2 * t)) := by
        rw [Real.sqrt_mul hC.le, ← Real.exp_half, mul_assoc]
        ring_nf

end Decay

/-! ### Convergence to an ω-limit point with a Łojasiewicz inequality -/

section ClusterPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x p : M}

/-- *A trajectory cannot leave a Łojasiewicz ball once it is deep inside.* Let {lean}`f` stay above
{lean}`f p` along the forward trajectory $`\gamma` of $`-\operatorname{grad}(f)`, and let the
Łojasiewicz inequality hold on the Riemannian ball of radius {lean}`r` about {lean}`p`. If at some
time $`t_0 \ge 0` the point $`\gamma t_0` lies within $`r / 2` of {lean}`p` and the length bound
$`(f(\gamma(t_0)) - f(p))^{1 - \theta} / (c \cdot (1 - \theta))` is at most $`r / 2`, then $`\gamma`
stays in the ball after {lean}`t₀`: at a first exit time $`\tau`, the length of $`\gamma` on
$`[t_0, \tau]` would be at most $`r / 2`, which keeps $`\gamma \tau` inside the ball. -/
private theorem riemannianEDist_lt_of_lojasiewicz (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hle : ∀ t ∈ Ici (0 : ℝ), f p ≤ f (maximalIntegralCurve (-mgradient I f) x t))
    {θ c : ℝ} (hθ : θ < 1) (hc : 0 < c) {r : ℝ≥0}
    (hrU : ∀ y, Manifold.riemannianEDist I p y < r → c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀)
    (ht₀ : Manifold.riemannianEDist I p (maximalIntegralCurve (-mgradient I f) x t₀) < r / 2)
    (hL : ENNReal.ofReal ((f (maximalIntegralCurve (-mgradient I f) x t₀) - f p) ^ (1 - θ) /
      (c * (1 - θ))) ≤ r / 2)
    {s : ℝ} (hs : t₀ ≤ s) :
    Manifold.riemannianEDist I p (maximalIntegralCurve (-mgradient I f) x s) < r := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  set γ := maximalIntegralCurve (-mgradient I f) x
  have hγ₀ : ∀ {s}, CMDiff[Icc t₀ s] 1 γ :=
    (contMDiffOn_maximalIntegralCurve_neg_mgradient hf).mono
      (Icc_subset_Ici_self.trans ((Ici_subset_Ici.2 ht₀0).trans hx))
  by_contra! hsr
  -- The first time `τ ∈ [t₀, s]` at which `γ` is outside the ball.
  obtain ⟨τ, hτ, -, hτV, -, hin⟩ :=
    (Manifold.isOpen_setOfPred_riemannianEDist_lt I p r).exists_first_exit hγ₀.continuousOn
      (ht₀.trans_le ENNReal.half_le_self) ⟨s, ⟨hs, le_rfl⟩, not_lt.2 hsr⟩
  -- Before `τ` the trajectory stays in the ball, so its length on `[t₀, τ]` is at most `r / 2`.
  have hdist : Manifold.riemannianEDist I (γ t₀) (γ τ) ≤ r / 2 :=
    (Manifold.riemannianEDist_le_pathELength hγ₀ rfl rfl hτ.1).trans
      ((pathELength_le_of_forall_abs_le hf hx hle hθ hc ht₀0 hτ.1 fun u hu ↦
        hrU _ (hin u hu)).trans hL)
  refine hτV ?_
  calc Manifold.riemannianEDist I p (γ τ)
      ≤ Manifold.riemannianEDist I p (γ t₀) + Manifold.riemannianEDist I (γ t₀) (γ τ) :=
        Manifold.riemannianEDist_triangle
    _ < r / 2 + r / 2 :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by finiteness) hdist) ht₀ hdist
    _ = r := ENNReal.add_halves _

/-- *Łojasiewicz's convergence theorem.* If the maximal integral curve $`\gamma` of
$`-\operatorname{grad}(f)` through {lean}`x` exists for all positive time and has a cluster point
{lean}`p` as $`t \to \infty` near which
$`c \cdot |f(y) - f(p)|^{\theta} \le \|\operatorname{grad} f(y)\|` for some $`\theta < 1` and
$`c > 0`, then $`\gamma` converges to {lean}`p`.

The inequality holds with $`\theta = 1 / 2` near a nondegenerate critical point
({name}`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_mgradient_sq`) and
near a point of a Morse–Bott critical submanifold
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.ExponentialConvergence")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_mul_abs_sub_le_norm_mgradient_sq`),
where the critical points need not be isolated. -/
theorem tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hx : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
    (hp : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) x))
    (hloj : ∃ θ < (1 : ℝ), ∃ c > 0, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖) :
    Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  set γ := maximalIntegralCurve (-mgradient I f) x
  obtain ⟨θ, hθ, c, hc, hU⟩ := hloj
  have hle : ∀ t ∈ Ici (0 : ℝ), f p ≤ f (γ t) := fun t ht ↦
    le_comp_maximalIntegralCurve_neg_mgradient hf hx hp ht
  -- The bound on the length of `γ` after time `t` tends to `0`, since `f (γ t) → f p`.
  have hL0 : Tendsto (fun t ↦ ENNReal.ofReal ((f (γ t) - f p) ^ (1 - θ) / (c * (1 - θ)))) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ f (γ t) - f p) atTop (𝓝 (f p - f p)) :=
      (tendsto_comp_maximalIntegralCurve_neg_mgradient hf hx hp).sub_const _
    rw [sub_self] at hlim
    have h := ENNReal.tendsto_ofReal (((Real.continuousAt_rpow_const 0 (1 - θ)
      (Or.inr (sub_pos.2 hθ).le)).tendsto.comp hlim).div_const (c * (1 - θ)))
    rwa [Real.zero_rpow (sub_pos.2 hθ).ne', zero_div, ENNReal.ofReal_zero] at h
  -- Choose a radius `r` such that the Riemannian ball of radius `r` about `p` lies where the
  -- Łojasiewicz inequality holds, then a time `t₀ ≥ 0` at which `γ` is within `r / 2` of `p` and
  -- after which the length bound is at most `r / 2`. After `t₀` the trajectory stays in the ball.
  obtain ⟨r, hr, hrU⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hU
  have hr2 : (0 : ℝ≥0∞) < (r : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hr.ne')
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 hL0 _ hr2).and (eventually_ge_atTop 0))
  obtain ⟨t₀, ht₀, ht₀T⟩ := ((hp.frequently (eventually_riemannianEDist_lt I p hr2)).and_eventually
    (eventually_ge_atTop T)).exists
  have hstay : ∀ s ≥ t₀, Manifold.riemannianEDist I p (γ s) < r := fun s hs ↦
    riemannianEDist_lt_of_lojasiewicz hf hx hle hθ hc (fun y hy ↦ hrU hy) (hT t₀ ht₀T).2 ht₀
      (hT t₀ ht₀T).1 hs
  -- Hence the tail lengths of `γ` after `t₀` tend to `0`.
  refine Manifold.tendsto_of_mapClusterPt_of_forall_pathELength_le
    ((contMDiffOn_maximalIntegralCurve_neg_mgradient hf).mono hx) hp fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop t₀, ENNReal.tendsto_nhds_zero.1 hL0 ε hε] with t ht hLt s
  rcases le_total t s with hts | hst
  · exact (pathELength_le_of_forall_abs_le hf hx hle hθ hc ((hT t₀ ht₀T).2.trans ht) hts
      fun u hu ↦ hrU (hstay u (ht.trans hu.1))).trans hLt
  · exact (Manifold.pathELength_mono le_rfl hst).trans (by simp)

/-- *A trapped trajectory converges to a critical point with a Łojasiewicz inequality.* If the
forward part of the maximal integral curve $`\gamma` of $`-\operatorname{grad}(f)` through {lean}`x`
stays in a compact set {lean}`K`, and near every critical point $`y` of {lean}`f` in {lean}`K` the
inequality $`c \cdot |f(z) - f(y)|^{\theta} \le \|\operatorname{grad} f(z)\|` holds for some
$`\theta < 1` and $`c > 0`, then $`\gamma` converges to a critical point in {lean}`K`. The critical
points in {lean}`K` need not be isolated, and the exponent may depend on the critical point. -/
theorem exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz {K : Set M}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) K)
    (hloj : ∀ y ∈ criticalPoints I f ∩ K,
      ∃ θ < (1 : ℝ), ∃ c > 0, ∀ᶠ z in 𝓝 y, c * |f z - f y| ^ θ ≤ ‖mgradient I f z‖) :
    ∃ p ∈ criticalPoints I f ∩ K,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) := by
  have hx := Ici_subset_maximalIntegralCurveInterval_neg_mgradient hK hmem hf
  -- The trajectory has a cluster point in `K`, which is critical.
  obtain ⟨p, hpK, hp⟩ := hK.exists_mapClusterPt (f := atTop)
    (u := maximalIntegralCurve (-mgradient I f) x) (tendsto_principal.2
      (by filter_upwards [eventually_ge_atTop 0] with t ht using hmem ⟨hx ht, ht⟩))
  have hpc : p ∈ criticalPoints I f ∩ K :=
    ⟨mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient hK hmem hf hp, hpK⟩
  exact ⟨p, hpc, tendsto_maximalIntegralCurve_neg_mgradient_of_mapClusterPt hf hx hp (hloj p hpc)⟩

/-- *A trapped trajectory converges exponentially fast to a critical point with a Łojasiewicz
inequality.* If the forward part of the maximal integral curve $`\gamma` of
$`-\operatorname{grad}(f)` through {lean}`x` stays in a compact set {lean}`K`, and near every
critical point $`y` of {lean}`f` in {lean}`K` the inequality
$`\mathit{lam} \cdot |f(z) - f(y)| \le \|\operatorname{grad} f(z)\|^2` holds for some
$`\mathit{lam} > 0`, then $`\gamma` converges to a critical point $`p` in {lean}`K`, and the
Riemannian distance from $`\gamma t` to $`p` is at most $`C \cdot \exp (-\mu \cdot t)` for some
$`\mu, C > 0` and all large $`t`. The critical points in {lean}`K` need not be isolated. -/
theorem
    exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz
    {K : Set M} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) K)
    (hloj : ∀ y ∈ criticalPoints I f ∩ K,
      ∃ lam > 0, ∀ᶠ z in 𝓝 y, lam * |f z - f y| ≤ ‖mgradient I f z‖ ^ 2) :
    ∃ p ∈ criticalPoints I f ∩ K,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) ∧
        ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
          Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
            ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  -- The inequality `lam * |f z - f p| ≤ ‖grad f z‖ ^ 2` is the case `θ = 1 / 2` of Łojasiewicz's
  -- convergence theorem.
  obtain ⟨p, hpc, hconv⟩ :=
    exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz hf hK hmem fun y hy ↦ by
      obtain ⟨lam, hlam, h⟩ := hloj y hy
      exact ⟨1 / 2, by norm_num, √lam, Real.sqrt_pos.2 hlam,
        h.mono fun z hz ↦ sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _) hz⟩
  exact ⟨p, hpc, hconv,
    exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient hpc.1 (hloj p hpc)
      hconv hf⟩

end ClusterPoint

/-! ### Trapped trajectories and proper Morse functions -/

section Trapped

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x : M} {K : Set M}

/-- *A trapped trajectory converges exponentially fast.* If the forward part of the maximal integral
curve $`\gamma` of $`-\operatorname{grad}(f)` through {lean}`x` stays in a compact set {lean}`K` all
of whose critical points are nondegenerate, then $`\gamma` converges to a critical point $`p` in
{lean}`K`, and the Riemannian distance from $`\gamma t` to $`p` is at most
$`C \cdot \exp (-\mu \cdot t)` for some $`\mu, C > 0` and all large $`t`. The metric is an arbitrary
$`C^1` metric, {lean}`M` need not be compact, and the limit may be a saddle. -/
theorem exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I f) x)
      (maximalIntegralCurveInterval (-mgradient I f) x ∩ Ici 0) K)
    (hnd : ∀ y ∈ criticalPoints I f ∩ K, IsManifoldNondegenerateCriticalPoint I f y) :
    ∃ p ∈ criticalPoints I f ∩ K,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) ∧
        ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
          Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
            ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  exact
    exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_of_lojasiewicz
      hf hK hmem fun y hy ↦ (hnd y hy).exists_mul_abs_sub_le_norm_mgradient_sq

/-- *Negative gradient trajectories of a proper Morse function converge exponentially fast.* If
{lean}`f` is a proper Morse function bounded below, the maximal integral curve of
$`-\operatorname{grad}(f)` through any point {lean}`x` converges to a critical point $`p` of
{lean}`f`, and the Riemannian distance from its value at time $`t` to $`p` is at most
$`C \cdot \exp (-\mu \cdot t)` for some $`\mu, C > 0` and all large $`t`, for any $`C^1` Riemannian
metric. -/
theorem IsMorse.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient
    (hf : IsMorse I f) (hp : IsProperMap f) (hbdd : BddBelow (range f)) (x : M) :
    ∃ p ∈ criticalPoints I f,
      Tendsto (maximalIntegralCurve (-mgradient I f) x) atTop (𝓝 p) ∧
        ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
          Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t) p ≤
            ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by norm_cast)
  obtain ⟨m, hm⟩ := hbdd
  -- The forward trajectory stays in the compact band `m ≤ f ≤ f x`.
  obtain ⟨p, hp, h⟩ :=
    TauCeti.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient hf2
      (hp.isCompact_preimage (isCompact_Icc (a := m) (b := f x)))
      (fun s hs ↦
        ⟨hm (mem_range_self _), mapsTo_maximalIntegralCurve_neg_mgradient_preimage_Iic hf2 hs⟩)
      fun _ hy ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hy.1
  exact ⟨p, hp.1, h⟩

end Trapped

end TauCeti
