/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Convex.Strong
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.Analysis.GradientFlow.Slope
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.EulerLagrange
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wasserstein subdifferential

Let $`E` be a separable Hilbert space and $`\varphi : P_2(E) \to \operatorname{EReal}` an energy on
the quadratic Wasserstein space. A vector field $`\xi \in L^2(\mu; E)` is a _(Fréchet) subgradient_
of $`\varphi` at a law $`\mu` of finite energy if, as $`\nu \to \mu` in $`P_2(E)`,

$`\varphi(\nu) \ge \varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma(x, y) + o(W_2(\mu, \nu))`

for every optimal coupling $`\gamma` of $`\mu` and $`\nu` for the quadratic cost. The set of
subgradients is the _Wasserstein subdifferential_ $`\partial\varphi(\mu) \subseteq L^2(\mu; E)`
({forward}`TauCeti.wassersteinSubdifferential`). It is the object through which Ambrosio, Gigli and
Savaré describe Wasserstein gradient flows: the velocity field of a gradient flow of $`\varphi` lies
in $`-\partial\varphi(\mu_t)`, and the element of minimal norm of $`\partial\varphi(\mu)` plays the
role of the gradient. When $`E` is finite-dimensional and $`\mu` is absolutely continuous with
respect to Lebesgue measure, the optimal coupling is unique and induced by a transport map
$`t_{\mu}^{\nu}` (Brenier's theorem), and the pairing is
$`\int \langle \xi, t_{\mu}^{\nu} - \operatorname{id} \rangle \, d\mu`, as in the definition of
Ambrosio–Gigli–Savaré for regular measures. Quantifying over every optimal coupling makes the
definition meaningful for all laws of $`P_2(E)`.

The little-o is written out: for every $`\varepsilon > 0`, eventually as $`\nu \to \mu`, every
optimal coupling $`\gamma` satisfies
$`\varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma - \varepsilon W_2(\mu, \nu) \le \varphi(\nu)`.
The subdifferential is empty at laws of infinite energy.

The pairing $`\int \langle \xi(x), y - x \rangle \, d\gamma` is the $`L^2(\gamma)` inner product of
{forward_lean}`ξ ∘ Prod.fst` with the displacement, whose $`L^2(\gamma)` norm is $`W_2(\mu, \nu)`
for an optimal $`\gamma`. So it is linear in $`\xi` and at most $`\|\xi\| W_2(\mu, \nu)` in absolute
value. These two facts make $`\partial\varphi(\mu)` a closed convex subset of the Hilbert space
$`L^2(\mu; E)`, so it has a unique element of minimal norm when it is nonempty, and they bound the
descending slope: $`|\partial\varphi|(\mu) \le \|\xi\|` for every subgradient $`\xi`.

For an energy that is $`m`-convex along geodesics, the defining inequality improves from a local one
with an error $`o(W_2)` to a global one with the convexity term: at a law $`\mu` of finite energy,
$`\xi \in \partial\varphi(\mu)` exactly when
$`\varphi(\nu) \ge \varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma + (m / 2) W_2(\mu, \nu)^2`
for every law $`\nu` and every optimal coupling $`\gamma` of $`\mu` and $`\nu`. The proof applies
the subgradient inequality at the laws $`\mu_t` along the interpolation of $`\gamma`, joined to
$`\mu` by the optimal couplings $`(x, (1 - t) \cdot x + t \cdot y)_+ \gamma`, and lets $`t \to 0`.
It uses convexity only along these interpolations, so the same characterization holds for an energy
that is $`m`-convex along every generalized geodesic based at $`\mu`, the convexity assumption of
the theory of minimizing movements: the interpolation of $`\gamma` is the generalized geodesic from
$`\mu` to $`\nu` based at $`\mu` of the three-plan $`(x, x, y)_+ \gamma`, whose endpoint coupling
$`\gamma` has quadratic cost $`W_2(\mu, \nu)^2`.

The basic example is the potential energy $`\nu \mapsto \int V \, d\nu` of a differentiable
$`m`-strongly convex potential $`V` whose gradient grows at most linearly: its gradient $`\nabla V`
is a subgradient at every law of $`P_2(E)`, by the first-order condition
$`V(y) \ge V(x) + \langle \nabla V(x), y - x \rangle + (m / 2) \|y - x\|^2` integrated against an
optimal coupling ({forward}`StrongConvexOn.integral_add_add_le_of_isCoupling` integrates it against
any coupling).

The second example is the interaction energy
$`\nu \mapsto (1 / 2) \iint w(x - y) \, d\nu(x) \, d\nu(y)` of a differentiable $`m`-strongly convex
$`w`, for any real $`m`, whose gradient grows at most linearly: its interaction gradient
$`x \mapsto (1 / 2) \int (\nabla w(x - y) - \nabla w(y - x)) \, d\mu(y)` is a subgradient at every
law $`\mu` of $`P_2(E)`. The first-order inequality of the interaction energy along a coupling
$`\gamma` carries the remainder $`(m / 4) \iint \|(x - y) - (x' - y')\|^2 \, d\gamma \, d\gamma`,
whose double integral is twice the variance of the displacement $`x - y` under $`\gamma`, so at most
$`2 W_2(\mu, \nu)^2` for an optimal $`\gamma`. The remainder is therefore at least
$`(\min m 0 / 2) W_2(\mu, \nu)^2`, and the global subgradient inequality holds with the parameter
{forward_lean}`min m 0`.

## Main definitions

* {forward_lean}`TauCeti.wassersteinSubdifferential φ μ`: the set of subgradients of $`\varphi` at
  $`\mu`, a subset of $`L^2(\mu; E)`.

## Main results

* {forward}`TauCeti.convex_wassersteinSubdifferential` and
  {forward}`TauCeti.isClosed_wassersteinSubdifferential`: the subdifferential is a closed convex
  subset of $`L^2(\mu; E)`.
* {forward}`TauCeti.existsUnique_mem_wassersteinSubdifferential_forall_norm_le`: a nonempty
  subdifferential has a unique element of minimal norm.
* {forward}`TauCeti.descendingSlope_le_of_mem_wassersteinSubdifferential`: the descending slope of
  $`\varphi` at $`\mu` is at most the norm of every subgradient.
* {forward}`TauCeti.mem_wassersteinSubdifferential_of_forall_le`: a global subgradient inequality
  with a quadratic error term gives a subgradient.
* {forward}`TauCeti.add_le_of_mem_wassersteinSubdifferential`: a subgradient satisfies the global
  subgradient inequality against every optimal coupling along whose interpolation $`\varphi` is
  $`m`-convex.
* {forward}`TauCeti.ConvexAlongGeodesics.mem_wassersteinSubdifferential_iff`: for an energy that is
  $`m`-convex along geodesics, at a law of finite energy, the subgradients are exactly the fields
  satisfying the global subgradient inequality with the term $`(m / 2) W_2(\mu, \nu)^2`.
* {forward}`TauCeti.ConvexAlongGeneralizedGeodesics.mem_wassersteinSubdifferential_iff`: the same
  characterization for an energy that is $`m`-convex along every generalized geodesic based at
  $`\mu`.
* {forward}`TauCeti.IsCoupling.integral_inner_sub_congr_ae`: the pairing of a field with the
  displacement of a coupling only depends on the field almost everywhere.
* {forward}`StrongConvexOn.integral_add_add_le_of_isCoupling`: the first-order condition of an
  $`m`-strongly convex potential, integrated against a coupling.
* {forward}`StrongConvexOn.mem_wassersteinSubdifferential_potentialEnergy` and
  {forward}`StrongConvexOn.nonempty_wassersteinSubdifferential_potentialEnergy`: the gradient of an
  $`m`-strongly convex potential is a subgradient of its potential energy.
* {forward}`StrongConvexOn.mem_wassersteinSubdifferential_interactionEnergy` and
  {forward}`StrongConvexOn.nonempty_wassersteinSubdifferential_interactionEnergy`: the interaction
  gradient of a semiconvex kernel is a subgradient of its interaction energy.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, Chapter 10: §10.1 for the subdifferential at
  regular measures, its closedness, minimal selection and the slope bound, §10.3 for the
  subgradient inequality of energies convex along generalized geodesics, and §10.4 for the
  subdifferentials of the potential and interaction energies.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {φ : WassersteinSpace 2 E → EReal} {μ : WassersteinSpace 2 E}
  {ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}

/-- The *Wasserstein subdifferential* $`\partial\varphi(\mu)` of an energy {lean}`φ` on $`P_2(E)` at
a law {lean}`μ`: the set of fields $`\xi \in L^2(\mu; E)` such that {lean}`φ μ` is finite and
$`\varphi(\nu) \ge \varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma(x, y) + o(W_2(\mu, \nu))`
as $`\nu \to \mu`, for every optimal coupling $`\gamma` of {lean}`μ` and $`\nu` for the quadratic
cost. The little-o is written out: for every $`\varepsilon > 0`, eventually as $`\nu \to \mu`,
$`\varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma - \varepsilon W_2(\mu, \nu) \le \varphi(\nu)`
for every such $`\gamma`. -/
def wassersteinSubdifferential (φ : WassersteinSpace 2 E → EReal) (μ : WassersteinSpace 2 E) :
    Set (Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :=
  {ξ | φ μ ≠ ⊥ ∧ φ μ ≠ ⊤ ∧ ∀ ε > 0, ∀ᶠ ν : WassersteinSpace 2 E in 𝓝 μ, ∀ γ : Measure (E × E),
    IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) →
    φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ - ε * dist μ ν : ℝ) : EReal) ≤ φ ν}

/-- The defining property of a Wasserstein subgradient. -/
theorem mem_wassersteinSubdifferential_iff :
    ξ ∈ wassersteinSubdifferential φ μ ↔ φ μ ≠ ⊥ ∧ φ μ ≠ ⊤ ∧ ∀ ε > 0,
      ∀ᶠ ν : WassersteinSpace 2 E in 𝓝 μ, ∀ γ : Measure (E × E),
        IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
          ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) →
      φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ - ε * dist μ ν : ℝ) : EReal) ≤ φ ν :=
  Iff.rfl

/-- An energy with a subgradient at {lean}`μ` is not {lean}`(⊥ : EReal)` there. -/
theorem ne_bot_of_mem_wassersteinSubdifferential (hξ : ξ ∈ wassersteinSubdifferential φ μ) :
    φ μ ≠ ⊥ :=
  hξ.1

/-- An energy with a subgradient at {lean}`μ` is not {lean}`(⊤ : EReal)` there. -/
theorem ne_top_of_mem_wassersteinSubdifferential (hξ : ξ ∈ wassersteinSubdifferential φ μ) :
    φ μ ≠ ⊤ :=
  hξ.2.1

/-- The Wasserstein subdifferential is convex. -/
theorem convex_wassersteinSubdifferential (φ : WassersteinSpace 2 E → EReal)
    (μ : WassersteinSpace 2 E) : Convex ℝ (wassersteinSubdifferential φ μ) := by
  intro ξ hξ ζ hζ a b ha hb hab
  refine ⟨hξ.1, hξ.2.1, fun ε hε ↦ ?_⟩
  filter_upwards [hξ.2.2 ε hε, hζ.2.2 ε hε] with ν h₁ h₂ γ hγ
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  rw [hγ.toIsCoupling.integral_inner_smul_add_smul (memLp_sub_of_hasFiniteMoment
    (hγ.toIsCoupling.fst_eq ▸ μ.hasFiniteMoment) (hγ.toIsCoupling.snd_eq ▸ ν.hasFiniteMoment))]
  -- The pairing of `a • ξ + b • ζ` is a convex combination of the two pairings, so it is
  -- dominated by the larger one.
  have h₁ := h₁ γ hγ
  have h₂ := h₂ γ hγ
  generalize ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ = A at h₁ ⊢
  generalize ∫ z, ⟪ζ z.1, z.2 - z.1⟫ ∂γ = B at h₂ ⊢
  obtain rfl : b = 1 - a := by linarith
  rcases le_total A B with h | h
  · exact le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2
      (by nlinarith [mul_le_mul_of_nonneg_left h ha]))) h₂
  · exact le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2
      (by nlinarith [mul_le_mul_of_nonneg_left h hb]))) h₁

/-- The Wasserstein subdifferential is closed in $`L^2(\mu; E)`. -/
theorem isClosed_wassersteinSubdifferential (φ : WassersteinSpace 2 E → EReal)
    (μ : WassersteinSpace 2 E) : IsClosed (wassersteinSubdifferential φ μ) := by
  refine isClosed_of_closure_subset fun ξ hξ ↦ ?_
  obtain ⟨ζ₀, hζ₀, -⟩ := Metric.mem_closure_iff.1 hξ 1 one_pos
  refine ⟨hζ₀.1, hζ₀.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨ζ, hζ, hdist⟩ := Metric.mem_closure_iff.1 hξ (ε / 2) (half_pos hε)
  filter_upwards [hζ.2.2 (ε / 2) (half_pos hε)] with ν hν γ hγ
  refine le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)) (hν γ hγ)
  -- The pairings of `ξ` and `ζ` differ by at most `‖ξ - ζ‖ W₂(μ, ν) ≤ (ε / 2) W₂(μ, ν)`.
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h₁ := hγ.toIsCoupling.integral_inner_sub (memLp_sub_of_hasFiniteMoment
    (hγ.toIsCoupling.fst_eq ▸ μ.hasFiniteMoment) (hγ.toIsCoupling.snd_eq ▸ ν.hasFiniteMoment)) ξ ζ
  have h₂ := abs_le.1 (hγ.abs_integral_inner_le (ξ - ζ))
  have h₃ : ‖ξ - ζ‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact hdist.le
  nlinarith [mul_le_mul_of_nonneg_right h₃ (dist_nonneg (x := μ) (y := ν))]

/-- *Minimal selection.* A nonempty Wasserstein subdifferential has a unique element of minimal
norm. -/
theorem existsUnique_mem_wassersteinSubdifferential_forall_norm_le
    (h : (wassersteinSubdifferential φ μ).Nonempty) :
    ∃! ξ, ξ ∈ wassersteinSubdifferential φ μ ∧ ∀ ζ ∈ wassersteinSubdifferential φ μ, ‖ξ‖ ≤ ‖ζ‖ := by
  obtain ⟨ξ, hξ, hmin⟩ := exists_norm_eq_iInf_of_complete_convex h
    (isClosed_wassersteinSubdifferential φ μ).isComplete (convex_wassersteinSubdifferential φ μ) 0
  have hle : ∀ ζ ∈ wassersteinSubdifferential φ μ, ‖ξ‖ ≤ ‖ζ‖ := fun ζ hζ ↦ by
    have := ciInf_le (f := fun w : wassersteinSubdifferential φ μ ↦ ‖0 - w.val‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨ζ, hζ⟩
    simp only [zero_sub, norm_neg] at hmin this
    exact hmin ▸ this
  refine ⟨ξ, ⟨hξ, hle⟩, fun ξ' ⟨hξ', hle'⟩ ↦ ?_⟩
  -- Two minimizers have a midpoint in the subdifferential, so the parallelogram law forces them
  -- to coincide.
  have hm := hle _ (convex_wassersteinSubdifferential φ μ hξ' hξ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
  have h₁ := hle' ξ hξ
  have h₂ := hle ξ' hξ'
  have hpar := parallelogram_law_with_norm ℝ ξ' ξ
  rw [← sub_eq_zero, ← norm_eq_zero]
  nlinarith [norm_nonneg (ξ' - ξ), norm_nonneg (ξ' + ξ), norm_nonneg ξ]

/-- *The slope is at most the norm of a subgradient.* If $`\xi \in \partial\varphi(\mu)`, then the
descending slope of {lean}`φ` at {lean}`μ` is at most $`\|\xi\|`. -/
theorem descendingSlope_le_of_mem_wassersteinSubdifferential
    (hξ : ξ ∈ wassersteinSubdifferential φ μ) : descendingSlope φ μ ≤ ‖ξ‖ₑ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ descendingSlope_le_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds (hξ.2.2 ε (NNReal.coe_pos.2 hε))] with ν hν
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_edist_rpow ((μ : ProbabilityMeasure E) : Measure E)
    ((ν : ProbabilityMeasure E) : Measure E) 2
  have h := hν γ hγ
  have hA := abs_le.1 (hγ.abs_integral_inner_le ξ)
  set A := ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ μ = r := ⟨(φ μ).toReal, (EReal.coe_toReal hξ.2.1 hξ.1).symm⟩
  rw [hr, ← EReal.coe_add] at h
  -- The energy drops by at most `ε W₂(μ, ν) - A ≤ (‖ξ‖ + ε) W₂(μ, ν)`.
  have hdrop : φ μ - φ ν ≤ (((‖ξ‖ + ε) * dist μ ν : ℝ) : EReal) := by
    rw [hr]
    refine (EReal.sub_le_sub le_rfl h).trans ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith
  refine (EReal.toENNReal_le_toENNReal hdrop).trans_eq ?_
  rw [EReal.real_coe_toENNReal, ENNReal.ofReal_mul (by positivity), edist_dist,
    ENNReal.ofReal_add (norm_nonneg _) ε.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal]

/-- *A global subgradient inequality gives a subgradient.* If {lean}`φ μ` is finite and, for some
$`m : \mathbb{R}`,
$`\varphi(\nu) \ge \varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma + (m / 2) W_2(\mu, \nu)^2`
for every law $`\nu` and every optimal coupling $`\gamma` of {lean}`μ` and $`\nu`, then
$`\xi \in \partial\varphi(\mu)`. -/
theorem mem_wassersteinSubdifferential_of_forall_le {m : ℝ} (hbot : φ μ ≠ ⊥) (htop : φ μ ≠ ⊤)
    (h : ∀ (ν : WassersteinSpace 2 E) (γ : Measure (E × E)),
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) →
      φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ + m / 2 * dist μ ν ^ 2 : ℝ) : EReal) ≤ φ ν) :
    ξ ∈ wassersteinSubdifferential φ μ := by
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.ball_mem_nhds μ (show 0 < 2 * ε / (|m| + 1) by positivity)]
    with ν hν γ hγ
  refine le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)) (h ν γ hγ)
  -- Near `μ` the quadratic term is at least `-ε W₂(μ, ν)`.
  rw [Metric.mem_ball, dist_comm, lt_div_iff₀ (by positivity)] at hν
  have hd := dist_nonneg (x := μ) (y := ν)
  have hm : |m| * dist μ ν ≤ 2 * ε := by nlinarith
  nlinarith [neg_abs_le m, mul_le_mul_of_nonneg_right hm hd]

/-- The real inequality behind the subgradient inequality along geodesics: if for every
$`\varepsilon > 0` some $`t \in (0, \min 1 \varepsilon]` satisfies
$`r + t A - \varepsilon t d \le (1 - t) r + t s - (m / 2) t (1 - t) d^2`, then
$`r + A + (m / 2) d^2 \le s`. -/
private theorem add_add_le_of_forall_exists_le {r s A d m : ℝ} (hd : 0 ≤ d)
    (h : ∀ ε > 0, ∃ t ∈ Ioc (0 : ℝ) 1, t ≤ ε ∧
      r + (t * A - ε * (t * d)) ≤ (1 - t) * r + t * s - m / 2 * t * (1 - t) * d ^ 2) :
    r + (A + m / 2 * d ^ 2) ≤ s := by
  have hK : 0 < d + |m| * d ^ 2 + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨t, ht, htε, hts⟩ := h (η / (d + |m| * d ^ 2 + 1)) (by positivity)
  set ε := η / (d + |m| * d ^ 2 + 1)
  have hεK : ε * (d + |m| * d ^ 2 + 1) = η := div_mul_cancel₀ η hK.ne'
  -- After division by `t > 0`: `A - ε d ≤ s - r - (m / 2) (1 - t) d²`.
  have hdiv : A - ε * d ≤ s - r - m / 2 * (1 - t) * d ^ 2 := by
    have : t * (A - ε * d) ≤ t * (s - r - m / 2 * (1 - t) * d ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this ht.1
  have hmt : m / 2 * t * d ^ 2 ≤ |m| * ε * d ^ 2 := by
    have h₁ : m ≤ |m| := le_abs_self m
    have h₂ : 0 ≤ t * d ^ 2 := mul_nonneg ht.1.le (sq_nonneg d)
    have h₃ : t * d ^ 2 ≤ ε * d ^ 2 := mul_le_mul_of_nonneg_right htε (sq_nonneg d)
    nlinarith [abs_nonneg m]
  nlinarith [abs_nonneg m, sq_nonneg d]

/-- Let {lean}`c` be the interpolation of an optimal coupling {lean}`γ` of {lean}`μ` and {lean}`ν`,
joined to {lean}`μ` by the optimal couplings $`(x, (1 - t) \cdot x + t \cdot y)_+ \gamma`. If
$`\xi \in \partial\varphi(\mu)`, then for every $`\varepsilon > 0` the subgradient inequality with
error $`\varepsilon W_2` holds at some $`c(t)` with $`0 < t \le \min 1 \varepsilon`. -/
private theorem exists_le_apply_of_mem_wassersteinSubdifferential {ν : WassersteinSpace 2 E}
    {γ : Measure (E × E)} {c : ℝ → WassersteinSpace 2 E}
    (hξ : ξ ∈ wassersteinSubdifferential φ μ) (hc : IsGeodesicSegment c μ ν)
    (hopt : ∀ t ∈ Icc (0 : ℝ) 1, IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (γ.map fun z ↦ (z.1, (1 - t) • z.1 + t • z.2))
      ((μ : ProbabilityMeasure E) : Measure E) ((c t : ProbabilityMeasure E) : Measure E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioc (0 : ℝ) 1, t ≤ ε ∧
      φ μ + ((t * ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ - ε * (t * dist μ ν) : ℝ) : EReal) ≤ φ (c t) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hξ.2.2 ε hε)
  set d := dist μ ν
  set t := min (min 1 ε) (δ / (d + 1)) / 2
  have ht₀ : 0 < t := by positivity
  have ht₁ : t ≤ min (min 1 ε) (δ / (d + 1)) := half_le_self (by positivity)
  have htd : t * d < δ := by
    have h₁ : t ≤ δ / (d + 1) := ht₁.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.le, ht₁.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  refine ⟨t, ⟨ht₀, ht.2⟩, ht₁.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
  have hdist : dist μ (c t) = t * d := hc.dist_source_apply ht
  have := hball (by rwa [dist_comm, hdist]) _ (hopt t ht)
  rwa [(hopt t ht).toIsCoupling.integral_inner_map_smul_add_smul, hdist] at this

/-- *The subgradient inequality along a convex interpolation.* Let $`\xi \in \partial\varphi(\mu)`
and let {lean}`γ` be an optimal coupling of {lean}`μ` and {lean}`ν` for the quadratic cost. Suppose
that, when {lean}`φ ν ≠ ⊤`, {lean}`φ` is {lean}`m`-convex along every geodesic segment $`c` from
{lean}`μ` to {lean}`ν` whose laws $`c(t)`, for $`t \in [0, 1]`, are the laws of
$`(1 - t) \cdot x + t \cdot y` under {lean}`γ`. Then
$`\varphi(\nu) \ge \varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma + (m / 2) W_2(\mu, \nu)^2`.
-/
theorem add_le_of_mem_wassersteinSubdifferential {m : ℝ}
    (hξ : ξ ∈ wassersteinSubdifferential φ μ) {ν : WassersteinSpace 2 E} {γ : Measure (E × E)}
    (hγ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E))
    (hconv : φ ν ≠ ⊤ → ∀ c : ℝ → WassersteinSpace 2 E, IsGeodesicSegment c μ ν →
      (∀ t ∈ Icc (0 : ℝ) 1,
        ((c t : ProbabilityMeasure E) : Measure E) = γ.map fun z ↦ (1 - t) • z.1 + t • z.2) →
      ConvexAlong m φ c) :
    φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ + m / 2 * dist μ ν ^ 2 : ℝ) : EReal) ≤ φ ν := by
  by_cases hν : φ ν = ⊤
  · rw [hν]
    exact le_top
  obtain ⟨c, hc, hopt⟩ := WassersteinSpace.exists_isGeodesicSegment_isOptimalCoupling (p := 2)
    ENNReal.ofNat_ne_top (by rwa [ENNReal.toReal_ofNat])
  simp only [ENNReal.toReal_ofNat] at hopt
  have hconv' := hc.convexAlong_iff.1 <| hconv hν c hc fun t ht ↦ by
    rw [← (hopt t ht).snd_eq, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ μ = r :=
    ⟨(φ μ).toReal, (EReal.coe_toReal hξ.2.1 hξ.1).symm⟩
  -- The convexity inequality along `μ_t` rules out `φ ν = ⊥`.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, φ ν = s := by
    refine ⟨(φ ν).toReal, (EReal.coe_toReal hν fun hbot' ↦ ?_).symm⟩
    obtain ⟨t, ht, -, hlow⟩ := exists_le_apply_of_mem_wassersteinSubdifferential hξ hc hopt one_pos
    have hup := hconv' t ⟨ht.1.le, ht.2⟩
    rw [hbot', EReal.coe_mul_bot_of_pos ht.1, EReal.add_bot, EReal.bot_sub] at hup
    rw [hr, ← EReal.coe_add] at hlow
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hlow.trans hup))
  -- Comparing the subgradient and convexity inequalities at `μ_t` and letting `ε → 0` gives the
  -- global inequality.
  rw [hr, hs, ← EReal.coe_add]
  refine EReal.coe_le_coe_iff.2 (add_add_le_of_forall_exists_le dist_nonneg fun ε hε ↦ ?_)
  obtain ⟨t, ht, htε, hlow⟩ := exists_le_apply_of_mem_wassersteinSubdifferential hξ hc hopt hε
  have hup := hconv' t ⟨ht.1.le, ht.2⟩
  rw [hr, ← EReal.coe_add] at hlow
  rw [hr, hs, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub] at hup
  exact ⟨t, ht, htε, EReal.coe_le_coe_iff.1 (hlow.trans hup)⟩

/-- *Subgradients of energies convex along geodesics.* If {lean}`φ` is {lean}`m`-convex along
geodesics of $`P_2(E)` and {lean}`φ μ` is finite, then $`\xi \in \partial\varphi(\mu)` exactly when
$`\varphi(\nu) \ge \varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma + (m / 2) W_2(\mu, \nu)^2`
for every law $`\nu` and every optimal coupling $`\gamma` of {lean}`μ` and $`\nu`. -/
theorem ConvexAlongGeodesics.mem_wassersteinSubdifferential_iff {m : ℝ}
    (hφ : ConvexAlongGeodesics m φ) (hbot : φ μ ≠ ⊥) (htop : φ μ ≠ ⊤) :
    ξ ∈ wassersteinSubdifferential φ μ ↔ ∀ (ν : WassersteinSpace 2 E) (γ : Measure (E × E)),
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) →
      φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ + m / 2 * dist μ ν ^ 2 : ℝ) : EReal) ≤ φ ν := by
  exact ⟨fun hξ ν γ hγ ↦ add_le_of_mem_wassersteinSubdifferential hξ hγ fun hν c hc _ ↦
    convexAlongGeodesics_def.1 hφ htop hν hc, mem_wassersteinSubdifferential_of_forall_le hbot htop⟩

/-- *Subgradients of energies convex along generalized geodesics.* If {lean}`φ` is {lean}`m`-convex
along every generalized geodesic based at {lean}`μ` and {lean}`φ μ` is finite, then
$`\xi \in \partial\varphi(\mu)` exactly when
$`\varphi(\nu) \ge \varphi(\mu) + \int \langle \xi(x), y - x \rangle \, d\gamma + (m / 2) W_2(\mu, \nu)^2`
for every law $`\nu` and every optimal coupling $`\gamma` of {lean}`μ` and $`\nu`. The interpolation
of $`\gamma` is the generalized geodesic from {lean}`μ` to $`\nu` based at {lean}`μ` of the
three-plan $`(x, x, y)_+ \gamma`, whose endpoint coupling is $`\gamma` itself. -/
theorem ConvexAlongGeneralizedGeodesics.mem_wassersteinSubdifferential_iff {m : ℝ}
    (hφ : ConvexAlongGeneralizedGeodesics m φ μ) (hbot : φ μ ≠ ⊥) (htop : φ μ ≠ ⊤) :
    ξ ∈ wassersteinSubdifferential φ μ ↔ ∀ (ν : WassersteinSpace 2 E) (γ : Measure (E × E)),
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) →
      φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ + m / 2 * dist μ ν ^ 2 : ℝ) : EReal) ≤ φ ν := by
  refine ⟨fun hξ ν γ hγ ↦ add_le_of_mem_wassersteinSubdifferential hξ hγ fun hν c hc hlaw ↦ ?_,
    mem_wassersteinSubdifferential_of_forall_le hbot htop⟩
  obtain ⟨hγc, hγopt⟩ := (isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 (by rwa [ENNReal.toReal_ofNat])
  have hsnd : (γ.map fun z ↦ (z.1, z.1, z.2)).snd = γ := by
    rw [Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have h := convexAlongGeneralizedGeodesicPlan_def.1 (convexAlongGeneralizedGeodesics_def.1 hφ htop
    hν (hγc.isGeneralizedGeodesicPlan_map hγopt measurable_edist.aemeasurable))
  refine hc.convexAlong_iff.2 fun t ht ↦ ?_
  have ht' := h t ht (c t) (by rw [hlaw t ht, generalizedGeodesic_eq_map_snd, hsnd])
  rwa [hsnd, ← WassersteinSpace.dist_sq_eq_integral hγ] at ht'

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The pairing $`\int \langle f(x), y - x \rangle \, d\gamma(x, y)` against a coupling {lean}`γ` of
{lean}`ρ` and {lean}`ρ'` depends only on the class of {lean}`f` modulo {lean}`ρ`-almost everywhere
equality. -/
theorem IsCoupling.integral_inner_sub_congr_ae {ρ ρ' : Measure E} {γ : Measure (E × E)}
    {f g : E → E} (hγ : IsCoupling γ ρ ρ') (hfg : f =ᵐ[ρ] g) :
    ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ = ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ := by
  refine integral_congr_ae ?_
  filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hfg] with z hz
  simp only [Function.comp_apply] at hz
  rw [hz]

section PotentialEnergy

variable {V : E → ℝ} {m C : ℝ}

/-- *The first-order condition of a strongly convex potential along a coupling.* Let {lean}`V` be a
differentiable {lean}`m`-strongly convex potential whose gradient grows at most linearly,
$`\|\nabla V x\| \le C (1 + \|x\|)`, and let $`\xi \in L^2(\mu; E)` equal $`\nabla V` almost
everywhere. For every coupling {lean}`γ` of {lean}`μ` with a law {lean}`ν` of $`P_2(E)`,
$`\int V \, d\nu \ge \int V \, d\mu + \int \langle \xi(x), y - x \rangle \, d\gamma + (m / 2) \int \|x - y\|^2 \, d\gamma`.
-/
theorem _root_.StrongConvexOn.integral_add_add_le_of_isCoupling
    (hV : StrongConvexOn univ m V) (hVd : Differentiable ℝ V)
    (hV' : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖))
    (hξ : ξ =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] gradient V) {ν : WassersteinSpace 2 E}
    {γ : Measure (E × E)}
    (hγc : IsCoupling γ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    ∫ x, V x ∂((μ : ProbabilityMeasure E) : Measure E) +
        (∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ + m / 2 * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) ≤
      ∫ x, V x ∂((ν : ProbabilityMeasure E) : Measure E) := by
  have hint (ρ : WassersteinSpace 2 E) : Integrable V ((ρ : ProbabilityMeasure E) : Measure E) :=
    integrable_comp_of_norm_gradient_le hVd hV' ρ.hasFiniteMoment.memLp_id
  have : IsProbabilityMeasure γ := hγc.isProbabilityMeasure
  have hγ₂ := integrable_norm_sub_sq_of_hasFiniteMoment (hγc.fst_eq ▸ μ.hasFiniteMoment)
    (hγc.snd_eq ▸ ν.hasFiniteMoment)
  have hgrad : MemLp (gradient V) 2 ((μ : ProbabilityMeasure E) : Measure E) :=
    (Lp.memLp ξ).ae_eq hξ
  -- Replace `ξ` by `∇V`, and every term by an integral against `γ`.
  have hpair : ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ = ∫ z, ⟪gradient V z.1, z.2 - z.1⟫ ∂γ :=
    hγc.integral_inner_sub_congr_ae hξ
  have hinner : Integrable (fun z : E × E ↦ ⟪gradient V z.1, z.2 - z.1⟫) γ := by
    refine (hγc.integrable_inner_sub_comp_fst hγ₂ hgrad).neg.congr (.of_forall fun z ↦ ?_)
    rw [Pi.neg_apply, ← inner_neg_left, neg_sub, real_inner_comm]
  have h₁ : Integrable (fun z : E × E ↦ V z.1) γ := hγc.integrable_comp_fst (hint μ)
  have h₂ : Integrable (fun z : E × E ↦
      ⟪gradient V z.1, z.2 - z.1⟫ + m / 2 * ‖z.1 - z.2‖ ^ 2) γ :=
    hinner.add (hγ₂.const_mul _)
  have hsum : ∫ z, (V z.1 + (⟪gradient V z.1, z.2 - z.1⟫ + m / 2 * ‖z.1 - z.2‖ ^ 2)) ∂γ =
      ∫ z, V z.1 ∂γ + (∫ z, ⟪gradient V z.1, z.2 - z.1⟫ ∂γ +
        m / 2 * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) := by
    rw [integral_add h₁ h₂, integral_add hinner (hγ₂.const_mul _), integral_const_mul]
  rw [hpair, ← hγc.integral_comp_fst (hint μ).aestronglyMeasurable,
    ← hγc.integral_comp_snd (hint ν).aestronglyMeasurable, ← hsum]
  refine integral_mono (h₁.add h₂)
    (hγc.integrable_comp_snd (hint ν)) fun z ↦ ?_
  -- The first-order condition of strong convexity, at `z.1` towards `z.2`.
  have := hV.add_add_le_of_hasFDerivWithinAt (mem_univ z.1) (mem_univ z.2)
    (hVd z.1).hasFDerivAt.hasFDerivWithinAt
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    norm_sub_rev] at this
  simpa only [Pi.add_apply, add_assoc] using this

/-- *The gradient of a strongly convex potential is a subgradient of its potential energy.* Let
{lean}`V` be a differentiable {lean}`m`-strongly convex potential whose gradient grows at most
linearly, $`\|\nabla V x\| \le C (1 + \|x\|)`. At every law {lean}`μ` of $`P_2(E)`, every field
$`\xi \in L^2(\mu; E)` equal to $`\nabla V` almost everywhere is a subgradient of the potential
energy $`\nu \mapsto \int V \, d\nu`. -/
theorem _root_.StrongConvexOn.mem_wassersteinSubdifferential_potentialEnergy
    (hV : StrongConvexOn univ m V) (hVd : Differentiable ℝ V)
    (hV' : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖))
    (hξ : ξ =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] gradient V) :
    ξ ∈ wassersteinSubdifferential
      (fun ν : WassersteinSpace 2 E ↦ potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E))
      μ := by
  have hφ (ρ : WassersteinSpace 2 E) :=
    potentialEnergy_eq_integral_of_norm_gradient_le hVd hV' ρ.hasFiniteMoment.memLp_id
  refine mem_wassersteinSubdifferential_of_forall_le (m := m) (by simp [hφ]) (by simp [hφ])
    fun ν γ hγ ↦ ?_
  simp only [hφ, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [WassersteinSpace.dist_sq_eq_integral hγ]
  exact hV.integral_add_add_le_of_isCoupling hVd hV' hξ hγ.toIsCoupling

/-- The potential energy of a differentiable {lean}`m`-strongly convex potential whose gradient
grows at most linearly has a nonempty Wasserstein subdifferential at every law of $`P_2(E)`: it
contains the class of $`\nabla V` in $`L^2(\mu; E)`. -/
theorem _root_.StrongConvexOn.nonempty_wassersteinSubdifferential_potentialEnergy
    (hV : StrongConvexOn univ m V) (hVd : Differentiable ℝ V)
    (hV' : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) (μ : WassersteinSpace 2 E) :
    (wassersteinSubdifferential
      (fun ν : WassersteinSpace 2 E ↦ potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E))
      μ).Nonempty := by
  have hgrad : MemLp (gradient V) 2 ((μ : ProbabilityMeasure E) : Measure E) :=
    μ.hasFiniteMoment.memLp_id.comp_of_norm_le_mul_one_add
      (measurable_gradient V).stronglyMeasurable hV'
  exact ⟨hgrad.toLp _, hV.mem_wassersteinSubdifferential_potentialEnergy hVd hV'
    hgrad.coeFn_toLp⟩

end PotentialEnergy

section InteractionEnergy

variable {w : E → ℝ} {m C : ℝ}

/-- *The interaction gradient is a subgradient of the interaction energy.* Let {lean}`w` be a
differentiable {lean}`m`-strongly convex function, for any real {lean}`m`, whose gradient grows at
most linearly, $`\|\nabla w z\| \le C (1 + \|z\|)`. At every law {lean}`μ` of $`P_2(E)`, every field
$`\xi \in L^2(\mu; E)` equal almost everywhere to the interaction gradient
$`x \mapsto (1 / 2) \int (\nabla w(x - y) - \nabla w(y - x)) \, d\mu(y)` is a subgradient of the
interaction energy $`\nu \mapsto (1 / 2) \iint w(x - y) \, d\nu(x) \, d\nu(y)`. -/
theorem _root_.StrongConvexOn.mem_wassersteinSubdifferential_interactionEnergy
    (hw : StrongConvexOn univ m w) (hwd : Differentiable ℝ w)
    (hw' : ∀ x, ‖gradient w x‖ ≤ C * (1 + ‖x‖))
    (hξ : ξ =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
      interactionGradient w ((μ : ProbabilityMeasure E) : Measure E)) :
    ξ ∈ wassersteinSubdifferential (fun ν : WassersteinSpace 2 E ↦
      interactionEnergy (fun z ↦ w (z.1 - z.2)) ((ν : ProbabilityMeasure E) : Measure E)) μ := by
  have hφ (ρ : WassersteinSpace 2 E) : interactionEnergy (fun z ↦ w (z.1 - z.2))
      ((ρ : ProbabilityMeasure E) : Measure E) = ((∫ z, w (z.1 - z.2) ∂
        ((ρ : ProbabilityMeasure E) : Measure E).prod ((ρ : ProbabilityMeasure E) : Measure E)) /
          2 : ℝ) :=
    interactionEnergy_of_integrable
      (integrable_comp_sub_of_norm_gradient_le hwd hw' ρ.hasFiniteMoment)
  -- Along an optimal coupling the remainder of the first-order inequality of the interaction
  -- energy is at least `(min m 0 / 2) W₂(μ, ν)²`, since its double integral is twice the variance
  -- of the displacement.
  refine mem_wassersteinSubdifferential_of_forall_le (m := min m 0) (by simp [hφ])
    (by simp [hφ]) fun ν γ hγ ↦ ?_
  have hγc := hγ.toIsCoupling
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hγ₂ := integrable_norm_sub_sq_of_hasFiniteMoment (hγc.fst_eq ▸ μ.hasFiniteMoment)
    (hγc.snd_eq ▸ ν.hasFiniteMoment)
  have hpair : ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ =
      ∫ z, ⟪interactionGradient w ((μ : ProbabilityMeasure E) : Measure E) z.1, z.2 - z.1⟫ ∂γ :=
    hγc.integral_inner_sub_congr_ae hξ
  have hd : MemLp (fun z : E × E ↦ z.1 - z.2) 2 γ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hγ₂
  have hD := integral_norm_sub_sq_prod hd
  rw [probReal_univ, one_mul] at hD
  have hD₀ : 0 ≤ ∫ p, ‖(p.1.1 - p.1.2) - (p.2.1 - p.2.2)‖ ^ 2 ∂γ.prod γ :=
    integral_nonneg fun _ ↦ by positivity
  refine le_trans ?_ (hw.interactionEnergy_add_le hwd hw' hγc μ.hasFiniteMoment ν.hasFiniteMoment)
  rw [hpair, WassersteinSpace.dist_sq_eq_integral hγ]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 (add_le_add le_rfl ?_))
  rcases le_total m 0 with hm | hm
  · rw [min_eq_left hm]
    nlinarith [sq_nonneg ‖∫ z, (z.1 - z.2) ∂γ‖]
  · rw [min_eq_right hm]
    nlinarith

/-- The interaction energy of a differentiable {lean}`m`-strongly convex kernel $`w(x - y)`, for any
real {lean}`m`, whose gradient grows at most linearly has a nonempty Wasserstein subdifferential at
every law of $`P_2(E)`: it contains the class of the interaction gradient in $`L^2(\mu; E)`. -/
theorem _root_.StrongConvexOn.nonempty_wassersteinSubdifferential_interactionEnergy
    (hw : StrongConvexOn univ m w) (hwd : Differentiable ℝ w)
    (hw' : ∀ x, ‖gradient w x‖ ≤ C * (1 + ‖x‖)) (μ : WassersteinSpace 2 E) :
    (wassersteinSubdifferential (fun ν : WassersteinSpace 2 E ↦
      interactionEnergy (fun z ↦ w (z.1 - z.2)) ((ν : ProbabilityMeasure E) : Measure E))
      μ).Nonempty := by
  have h := memLp_interactionGradient hw' μ.hasFiniteMoment
  exact ⟨h.toLp _, hw.mem_wassersteinSubdifferential_interactionEnergy hwd hw' h.coeFn_toLp⟩

end InteractionEnergy

end TauCeti
