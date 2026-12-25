/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CompleteSquare
public import TauCeti.MeasureTheory.OptimalTransport.Gluing
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# Generalized geodesics in the Wasserstein space

The squared quadratic Wasserstein distance $`\nu \mapsto W_2 (\mu, \nu)^2` from a fixed law $`\mu`
is in general not convex along the Wasserstein geodesics of $`\mathbb{R}^2`; along them it satisfies
the reverse, semiconcavity inequality instead. It is, however, convex along a different family of
curves joining two laws $`\nu_0` and $`\nu_1`, the _generalized geodesics based at $`\mu`_. These
are built from a single measure $`\gamma` on $`X \times X \times X`, read as the joint law of a
triple $`(x, y_0, y_1)`, whose projection to $`(x, y_0)` is an optimal coupling of $`\mu` and
$`\nu_0` and whose projection to $`(x, y_1)` is an optimal coupling of $`\mu` and $`\nu_1`
({forward}`TauCeti.IsGeneralizedGeodesicPlan`). Such a three-plan exists on every Polish metric
space, by gluing two optimal couplings along their common first marginal
({forward}`TauCeti.exists_isGeneralizedGeodesicPlan`). In a real inner product space the generalized
geodesic of $`\gamma` is the curve of laws of $`(1 - t) \cdot y_0 + t \cdot y_1` under $`\gamma`
({forward}`TauCeti.generalizedGeodesic`), which runs from $`\nu_0` at $`t = 0` to $`\nu_1` at
$`t = 1`.

Along it, for $`t \in [0, 1]`,

$`W_2(\mu, \nu_t)^2 + t(1 - t) \int \|y_0 - y_1\|^2 \, d\gamma \le (1 - t) W_2(\mu, \nu_0)^2 + t W_2(\mu, \nu_1)^2`,

and since $`\gamma` projects to a coupling of $`\nu_0` and $`\nu_1`, the integral may be replaced by
the smaller $`W_2 (\nu_0, \nu_1)^2`: the function $`\nu \mapsto W_2 (\mu, \nu)^2 / 2` is $`1`-convex
along generalized geodesics based at $`\mu`. The reason is the pointwise Hilbert identity
$`\|x - ((1 - t) a + t b)\|^2 + t (1 - t) \|a - b\|^2 = (1 - t) \|x - a\|^2 + t \|x - b\|^2`
({name}`TauCeti.edist_smul_add_smul_sq_add`), integrated against $`\gamma`, together with the
coupling of $`\mu` and $`\nu_t` that $`\gamma` provides. All statements are inequalities in
$`[0, \infty]` and need no moment hypotheses.

This convexity is the estimate on which the theory of minimizing movements in the quadratic
Wasserstein space rests: for an energy that is $`\lambda`-convex along the generalized geodesics
based at the previous step, it makes the penalized functional of an implicit Euler step of size
$`\tau` $`(\lambda + 1 / \tau)`-convex along them, hence strictly convex when
$`\lambda + 1 / \tau > 0`, which is what yields uniqueness of the step and the discrete energy
estimates.

## Main definitions

* {forward_lean}`TauCeti.IsGeneralizedGeodesicPlan p γ μ ν₀ ν₁`: the measure $`\gamma` on
  $`X \times X \times X` projects to $`p`-optimal couplings of $`\mu` with $`\nu_0` and of
  $`\mu` with $`\nu_1`.
* {forward_lean}`TauCeti.generalizedGeodesic γ t`: the law of $`(1 - t) \cdot y_0 + t \cdot y_1`
  under $`\gamma`.

## Main statements

* {forward}`TauCeti.exists_isGeneralizedGeodesicPlan`: on a Polish metric space, every finite base
  measure $`\mu` and two measures coupled with it carry such a three-plan, for every nonzero
  exponent.
* {forward}`TauCeti.IsCoupling.isGeneralizedGeodesicPlan_map`: an optimal coupling $`\pi` of $`\mu`
  and $`\nu` gives the generalized-geodesic plan $`(x, x, y)_+ \pi` from $`\mu` to $`\nu` based at
  $`\mu`.
* {forward}`TauCeti.IsGeneralizedGeodesicPlan.generalizedGeodesic_zero` and
  {forward}`TauCeti.IsGeneralizedGeodesicPlan.generalizedGeodesic_one`: the generalized geodesic
  runs from $`\nu_0` to $`\nu_1`.
* {forward}`TauCeti.hasFiniteMoment_generalizedGeodesic` and
  {forward}`TauCeti.exists_coe_eq_generalizedGeodesic`: generalized geodesics between laws of finite
  $`q`-th moment stay in laws of finite $`q`-th moment, so those between laws of $`P_2(E)` run in
  $`P_2(E)`.
* {forward}`TauCeti.dist_sq_le_of_eq_generalizedGeodesic`: the squared $`W_2` distance between two
  points along a generalized geodesic at times $`s` and $`r` is at most $`(r - s)^2` times the
  quadratic cost of the endpoint coupling.
* {forward}`TauCeti.wassersteinEDist_generalizedGeodesic_sq_add_le`: the convexity inequality for an
  arbitrary three-plan with first marginal $`\mu`, against the three transport integrals of the
  plan.
* {forward}`TauCeti.IsGeneralizedGeodesicPlan.wassersteinEDist_sq_add_le` and
  {forward}`TauCeti.IsGeneralizedGeodesicPlan.wassersteinEDist_sq_add_wassersteinEDist_sq_le`: the
  convexity of $`\nu \mapsto W_2 (\mu, \nu)^2` along generalized geodesics based at $`\mu`.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, §7.3 for the semiconcavity along geodesics,
  §9.1 for the failure of convexity, and §9.2, Lemma 9.2.1 and Definition 9.2.2.
* F. Santambrogio, _Optimal Transport for Applied Mathematicians_, Birkhäuser 2015, §7.3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

section ThreePlan

variable {X : Type*} [MeasurableSpace X] [EDist X] {p : ℝ≥0∞} {γ : Measure (X × X × X)}
  {μ ν₀ ν₁ : Measure X}

/-- A measure {lean}`γ` on $`X \times X \times X`, read as the joint law of a triple
$`(x, y_0, y_1)`, is a _generalized-geodesic plan_ from {lean}`ν₀` to {lean}`ν₁` based at {lean}`μ`
for the exponent {lean}`p` if its projection to $`(x, y_0)` is a coupling of {lean}`μ` and
{lean}`ν₀` realizing $`W_p (\mu, \nu_0)`, and its projection to $`(x, y_1)` is a coupling of
{lean}`μ` and {lean}`ν₁` realizing $`W_p (\mu, \nu_1)`. -/
structure IsGeneralizedGeodesicPlan (p : ℝ≥0∞) (γ : Measure (X × X × X))
    (μ ν₀ ν₁ : Measure X) : Prop where
  /-- The projection to the first two coordinates couples {lean}`μ` and {lean}`ν₀`. -/
  isCoupling_left : IsCoupling (γ.map (Prod.map id Prod.fst)) μ ν₀
  /-- The projection to the first two coordinates realizes $`W_p (\mu, \nu_0)`. -/
  eLpNorm_left :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (γ.map (Prod.map id Prod.fst)) =
      wassersteinEDist p μ ν₀
  /-- The projection to the first and last coordinates couples {lean}`μ` and {lean}`ν₁`. -/
  isCoupling_right : IsCoupling (γ.map (Prod.map id Prod.snd)) μ ν₁
  /-- The projection to the first and last coordinates realizes $`W_p (\mu, \nu_1)`. -/
  eLpNorm_right :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (γ.map (Prod.map id Prod.snd)) =
      wassersteinEDist p μ ν₁

namespace IsGeneralizedGeodesicPlan

/-- The first marginal of a generalized-geodesic plan based at {lean}`μ` is {lean}`μ`. -/
theorem fst_eq (hγ : IsGeneralizedGeodesicPlan p γ μ ν₀ ν₁) : γ.fst = μ := by
  rw [← hγ.isCoupling_left.fst_eq, Measure.fst, Measure.fst,
    Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]
  rfl

/-- The projection of a generalized-geodesic plan to its last two coordinates couples {lean}`ν₀` and
{lean}`ν₁`. -/
theorem isCoupling_snd (hγ : IsGeneralizedGeodesicPlan p γ μ ν₀ ν₁) : IsCoupling γ.snd ν₀ ν₁ := by
  constructor
  · rw [← hγ.isCoupling_left.snd_eq, Measure.snd, Measure.fst, Measure.snd,
      Measure.map_map measurable_fst measurable_snd,
      Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst)]
    rfl
  · rw [← hγ.isCoupling_right.snd_eq, Measure.snd, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd measurable_snd,
      Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]
    rfl

end IsGeneralizedGeodesicPlan

end ThreePlan

section Diagonal

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableSpace X] {p : ℝ≥0∞}
  {π : Measure (X × X)} {μ ν : Measure X}

/-- *Optimal couplings out of the base law are generalized-geodesic plans.* If {lean}`π` is a
coupling of {lean}`μ` and {lean}`ν` realizing $`W_p (\mu, \nu)`, then the law of $`(x, x, y)` under
{lean}`π` is a generalized-geodesic plan from {lean}`μ` to {lean}`ν` based at {lean}`μ`: its
projection to the first two coordinates is the diagonal coupling of {lean}`μ`, of cost $`0`, and its
projection to the first and last coordinates is {lean}`π`. The ground distance only has to be almost
everywhere measurable under the diagonal coupling; this holds when it is measurable, and also when
the diagonal is measurable, since the distance then vanishes almost everywhere under the diagonal
coupling. -/
theorem IsCoupling.isGeneralizedGeodesicPlan_map (hπ : IsCoupling π μ ν)
    (hopt : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = wassersteinEDist p μ ν)
    (hd : AEMeasurable (fun z : X × X ↦ edist z.1 z.2) (graphPlan id μ)) :
    IsGeneralizedGeodesicPlan p (π.map fun z ↦ (z.1, z.1, z.2)) μ μ ν := by
  have hg : Measurable fun z : X × X ↦ (z.1, z.1, z.2) := by fun_prop
  have hleft : (π.map fun z ↦ (z.1, z.1, z.2)).map (Prod.map id Prod.fst) = graphPlan id μ := by
    rw [Measure.map_map (by fun_prop) hg, graphPlan_def, ← hπ.fst_eq, Measure.fst,
      Measure.map_map (by fun_prop) measurable_fst]
    simp [Function.comp_def]
  have hright : (π.map fun z ↦ (z.1, z.1, z.2)).map (Prod.map id Prod.snd) = π := by
    rw [Measure.map_map (by fun_prop) hg]
    simp [Function.comp_def]
  refine ⟨by rw [hleft]; exact isCoupling_graphPlan_id μ, ?_, by rw [hright]; exact hπ,
    by rw [hright]; exact hopt⟩
  rw [hleft, eLpNorm_edist_graphPlan_id_eq_zero hd p,
    wassersteinEDist_self_of_aemeasurable_edist hd p]

end Diagonal

section Polish

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞}

/-- *Existence of generalized-geodesic plans.* On a Polish metric space and for a nonzero exponent
{lean}`p`, a finite base measure {lean}`μ` and two measures {lean}`ν₀` and {lean}`ν₁` that are each
coupled with it carry a generalized-geodesic plan from {lean}`ν₀` to {lean}`ν₁` based at {lean}`μ`:
two optimal couplings out of {lean}`μ` glue along their common first marginal. -/
theorem exists_isGeneralizedGeodesicPlan (hp : p ≠ 0) (μ ν₀ ν₁ : Measure X) [IsFiniteMeasure μ]
    (h₀ : ∃ π, IsCoupling π μ ν₀) (h₁ : ∃ π, IsCoupling π μ ν₁) :
    ∃ γ : Measure (X × X × X), IsGeneralizedGeodesicPlan p γ μ ν₀ ν₁ := by
  have hopt (ν : Measure X) (h : ∃ π, IsCoupling π μ ν) : ∃ π, IsCoupling π μ ν ∧
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = wassersteinEDist p μ ν := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · exact exists_isCoupling_eLpNorm_top_eq_wassersteinEDist μ ν h
    · exact exists_isCoupling_eLpNorm_eq_wassersteinEDist hp hp' μ ν h
  obtain ⟨π₀, hπ₀, hπ₀opt⟩ := hopt ν₀ h₀
  obtain ⟨π₁, hπ₁, hπ₁opt⟩ := hopt ν₁ h₁
  have : IsFiniteMeasure π₁ := hπ₁.isFiniteMeasure
  obtain ⟨γ, hγ₀, hγ₁⟩ := π₀.exists_glue_of_fst_eq (hπ₀.fst_eq.trans hπ₁.fst_eq.symm)
  exact ⟨γ, ⟨hγ₀ ▸ hπ₀, hγ₀ ▸ hπ₀opt, hγ₁ ▸ hπ₁, hγ₁ ▸ hπ₁opt⟩⟩

end Polish

section Interpolation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- The *generalized geodesic* of a measure {lean}`γ` on $`E \times E \times E`, read as the joint
law of a triple $`(x, y_0, y_1)`: at time {lean}`t`, the law of $`(1 - t) \cdot y_0 + t \cdot y_1`
under {lean}`γ`. When {lean}`γ` is a generalized-geodesic plan from $`\nu_0` to $`\nu_1` based at
$`\mu`, this is the generalized geodesic from $`\nu_0` to $`\nu_1` based at $`\mu`. -/
def generalizedGeodesic (γ : Measure (E × E × E)) (t : ℝ) : Measure E :=
  γ.map fun w ↦ (1 - t) • w.2.1 + t • w.2.2

/-- The generalized geodesic at time {lean}`t` is the pushforward of {lean}`γ` along
$`(x, y_0, y_1) \mapsto (1 - t) \cdot y_0 + t \cdot y_1`. -/
theorem generalizedGeodesic_def (γ : Measure (E × E × E)) (t : ℝ) :
    generalizedGeodesic γ t = γ.map fun w ↦ (1 - t) • w.2.1 + t • w.2.2 := by
  rw [generalizedGeodesic]

/-- The generalized geodesic at time {lean}`t` is the interpolation at time {lean}`t` of the
endpoint coupling {lean}`γ.snd`: the law of $`(1 - t) \cdot y_0 + t \cdot y_1` under {lean}`γ.snd`.
-/
theorem generalizedGeodesic_eq_map_snd [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]
    (γ : Measure (E × E × E)) (t : ℝ) :
    generalizedGeodesic γ t = γ.snd.map fun z ↦ (1 - t) • z.1 + t • z.2 := by
  rw [generalizedGeodesic_def, Measure.snd, Measure.map_map (by fun_prop) measurable_snd]
  rfl

/-- The generalized geodesic of a probability measure is a curve of probability measures. -/
instance isProbabilityMeasure_generalizedGeodesic (γ : Measure (E × E × E))
    [IsProbabilityMeasure γ] (t : ℝ) : IsProbabilityMeasure (generalizedGeodesic γ t) := by
  rw [generalizedGeodesic_def]
  infer_instance

/-- At time $`0` the generalized geodesic is the law of the middle coordinate. -/
@[simp]
theorem generalizedGeodesic_zero (γ : Measure (E × E × E)) :
    generalizedGeodesic γ 0 = γ.snd.fst := by
  simp only [generalizedGeodesic_def, sub_zero, one_smul, zero_smul, add_zero]
  rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd]
  rfl

/-- At time $`1` the generalized geodesic is the law of the last coordinate. -/
@[simp]
theorem generalizedGeodesic_one (γ : Measure (E × E × E)) :
    generalizedGeodesic γ 1 = γ.snd.snd := by
  simp only [generalizedGeodesic_def, sub_self, zero_smul, one_smul, zero_add]
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd]
  rfl

variable [EDist E] {p : ℝ≥0∞} {γ : Measure (E × E × E)} {μ ν₀ ν₁ : Measure E}

/-- The generalized geodesic of a generalized-geodesic plan starts at {lean}`ν₀`. -/
theorem IsGeneralizedGeodesicPlan.generalizedGeodesic_zero
    (hγ : IsGeneralizedGeodesicPlan p γ μ ν₀ ν₁) : generalizedGeodesic γ 0 = ν₀ := by
  rw [TauCeti.generalizedGeodesic_zero, hγ.isCoupling_snd.fst_eq]

/-- The generalized geodesic of a generalized-geodesic plan ends at {lean}`ν₁`. -/
theorem IsGeneralizedGeodesicPlan.generalizedGeodesic_one
    (hγ : IsGeneralizedGeodesicPlan p γ μ ν₀ ν₁) : generalizedGeodesic γ 1 = ν₁ := by
  rw [TauCeti.generalizedGeodesic_one, hγ.isCoupling_snd.snd_eq]

end Interpolation

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {γ : Measure (E × E × E)} {μ ν₀ ν₁ : Measure E}
  {t : ℝ}

/-- *Convexity of the squared distance along the generalized geodesic of a three-plan.* For a
measure {lean}`γ` on $`E \times E \times E` whose first marginal is {lean}`μ`, and $`t \in [0, 1]`,
$`W_2(\mu, \nu_t)^2 + t(1 - t) \int \|y_0 - y_1\|^2 \, d\gamma \le (1 - t) \int \|x - y_0\|^2 \, d\gamma + t \int \|x - y_1\|^2 \, d\gamma`,
where $`\nu_t = \operatorname{generalizedGeodesic}(\gamma, t)`. No optimality of {lean}`γ` is
needed. -/
theorem wassersteinEDist_generalizedGeodesic_sq_add_le (hγ : γ.fst = μ) (ht : t ∈ Icc (0 : ℝ) 1) :
    wassersteinEDist 2 μ (generalizedGeodesic γ t) ^ 2 +
        ENNReal.ofReal (t * (1 - t)) * ∫⁻ w, edist w.2.1 w.2.2 ^ 2 ∂γ ≤
      ENNReal.ofReal (1 - t) * ∫⁻ w, edist w.1 w.2.1 ^ 2 ∂γ +
        ENNReal.ofReal t * ∫⁻ w, edist w.1 w.2.2 ^ 2 ∂γ := by
  have _ : Measurable fun w : E × E × E ↦ (1 - t) • w.2.1 + t • w.2.2 := by fun_prop
  -- The plan couples its base marginal `μ` with the generalized geodesic at time `t`.
  have hπ : IsCoupling (γ.map fun w ↦ (w.1, (1 - t) • w.2.1 + t • w.2.2)) μ
      (generalizedGeodesic γ t) := by
    constructor
    · rw [← hγ, Measure.fst, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), generalizedGeodesic_def]
      rfl
  have hW := wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero ENNReal.ofNat_ne_top hπ
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hW
  calc wassersteinEDist 2 μ (generalizedGeodesic γ t) ^ 2 +
        ENNReal.ofReal (t * (1 - t)) * ∫⁻ w, edist w.2.1 w.2.2 ^ 2 ∂γ
      ≤ ∫⁻ w, edist w.1 ((1 - t) • w.2.1 + t • w.2.2) ^ 2 ∂γ +
          ENNReal.ofReal (t * (1 - t)) * ∫⁻ w, edist w.2.1 w.2.2 ^ 2 ∂γ := by
        grw [hW, lintegral_map (by fun_prop) (by fun_prop)]
    _ = ∫⁻ w, (ENNReal.ofReal (1 - t) * edist w.1 w.2.1 ^ 2 +
          ENNReal.ofReal t * edist w.1 w.2.2 ^ 2) ∂γ := by
        rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
        exact lintegral_congr fun w ↦ edist_smul_add_smul_sq_add ht w.1 w.2.1 w.2.2
    _ = _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]

namespace IsGeneralizedGeodesicPlan

/-- *The squared distance is convex along generalized geodesics.* Along the generalized geodesic
$`\nu_t` of a quadratic generalized-geodesic plan {lean}`γ` from {lean}`ν₀` to {lean}`ν₁` based at
{lean}`μ`, and for $`t \in [0, 1]`,
$`W_2(\mu, \nu_t)^2 + t(1 - t) \int \|y_0 - y_1\|^2 \, d\gamma \le (1 - t) W_2(\mu, \nu_0)^2 + t W_2(\mu, \nu_1)^2`.
-/
theorem wassersteinEDist_sq_add_le (hγ : IsGeneralizedGeodesicPlan 2 γ μ ν₀ ν₁)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    wassersteinEDist 2 μ (generalizedGeodesic γ t) ^ 2 +
        ENNReal.ofReal (t * (1 - t)) * ∫⁻ w, edist w.2.1 w.2.2 ^ 2 ∂γ ≤
      ENNReal.ofReal (1 - t) * wassersteinEDist 2 μ ν₀ ^ 2 +
        ENNReal.ofReal t * wassersteinEDist 2 μ ν₁ ^ 2 := by
  -- The squared `L²` seminorm of the ground distance is its quadratic transport integral.
  have hL (π : Measure (E × E)) :
      eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π ^ 2 = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
    simpa using eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      (measurable_edist (α := E)).aemeasurable (μ := π)
  have h₀ : ∫⁻ w, edist w.1 w.2.1 ^ 2 ∂γ = wassersteinEDist 2 μ ν₀ ^ 2 := by
    rw [← hγ.eLpNorm_left, hL,
      lintegral_map (by fun_prop) (measurable_id.prodMap measurable_fst)]
    rfl
  have h₁ : ∫⁻ w, edist w.1 w.2.2 ^ 2 ∂γ = wassersteinEDist 2 μ ν₁ ^ 2 := by
    rw [← hγ.eLpNorm_right, hL,
      lintegral_map (by fun_prop) (measurable_id.prodMap measurable_snd)]
    rfl
  rw [← h₀, ← h₁]
  exact wassersteinEDist_generalizedGeodesic_sq_add_le hγ.fst_eq ht

/-- *$`\nu \mapsto W_2 (\mu, \nu)^2 / 2` is $`1`-convex along generalized geodesics based at
{lean}`μ`.* Along the generalized geodesic $`\nu_t` of a quadratic generalized-geodesic plan from
{lean}`ν₀` to {lean}`ν₁` based at {lean}`μ`, and for $`t \in [0, 1]`,
$`W_2 (\mu, \nu_t)^2 + t (1 - t) W_2 (\nu_0, \nu_1)^2 \le (1 - t) W_2 (\mu, \nu_0)^2 + t W_2 (\mu, \nu_1)^2`.
-/
theorem wassersteinEDist_sq_add_wassersteinEDist_sq_le (hγ : IsGeneralizedGeodesicPlan 2 γ μ ν₀ ν₁)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    wassersteinEDist 2 μ (generalizedGeodesic γ t) ^ 2 +
        ENNReal.ofReal (t * (1 - t)) * wassersteinEDist 2 ν₀ ν₁ ^ 2 ≤
      ENNReal.ofReal (1 - t) * wassersteinEDist 2 μ ν₀ ^ 2 +
        ENNReal.ofReal t * wassersteinEDist 2 μ ν₁ ^ 2 := by
  refine le_trans ?_ (hγ.wassersteinEDist_sq_add_le ht)
  gcongr
  calc wassersteinEDist 2 ν₀ ν₁ ^ 2 ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂γ.snd := by
        simpa using wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
          ENNReal.ofNat_ne_top hγ.isCoupling_snd
    _ = ∫⁻ w, edist w.2.1 w.2.2 ^ 2 ∂γ := lintegral_map (by fun_prop) measurable_snd

end IsGeneralizedGeodesicPlan

end InnerProductSpace

section Moment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {q : ℝ≥0∞}

/-- *Generalized geodesics stay in $`P_q`.* If the last two marginals of a finite measure {lean}`γ`
on $`E \times E \times E` have finite {lean}`q`-th moment, then so does the law of
$`(1 - t) \cdot y_0 + t \cdot y_1` under {lean}`γ`, for every {lean}`t`. -/
theorem hasFiniteMoment_generalizedGeodesic {γ : Measure (E × E × E)} [IsFiniteMeasure γ]
    (h₀ : HasFiniteMoment q γ.snd.fst) (h₁ : HasFiniteMoment q γ.snd.snd) (t : ℝ) :
    HasFiniteMoment q (generalizedGeodesic γ t) := by
  rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd] at h₀
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd] at h₁
  have h := ((memLp_of_hasFiniteMoment_map
    (measurable_fst.comp measurable_snd).aemeasurable h₀).const_smul (1 - t)).add
    ((memLp_of_hasFiniteMoment_map
      (measurable_snd.comp measurable_snd).aemeasurable h₁).const_smul t)
  rw [generalizedGeodesic_def, hasFiniteMoment_map_iff_memLp_edist (by fun_prop) 0]
  exact (memLp_congr_eNorm h.aestronglyMeasurable (by fun_prop) (.of_forall fun w ↦ by simp)).1 h

/-- A measure on $`E \times E \times E` whose last two coordinates are coupled as two laws of
$`P_2(E)`, for instance a generalized-geodesic plan between them, has its generalized geodesic in
$`P_2(E)`: at every time, {lean}`generalizedGeodesic γ t` is the law of an element of $`P_2(E)`. -/
theorem exists_coe_eq_generalizedGeodesic {γ : Measure (E × E × E)}
    {ν₀ ν₁ : WassersteinSpace 2 E}
    (hγ : IsCoupling γ.snd ((ν₀ : ProbabilityMeasure E) : Measure E)
      ((ν₁ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    ∃ ν : WassersteinSpace 2 E,
      ((ν : ProbabilityMeasure E) : Measure E) = generalizedGeodesic γ t := by
  have h₀ := hγ.fst_eq
  have h₁ := hγ.snd_eq
  have : IsProbabilityMeasure γ := ⟨by rw [← Measure.snd_univ, ← Measure.fst_univ, h₀,
    measure_univ]⟩
  have hm : HasFiniteMoment 2 (generalizedGeodesic γ t) := hasFiniteMoment_generalizedGeodesic
    (by rw [h₀]; exact ν₀.hasFiniteMoment) (by rw [h₁]; exact ν₁.hasFiniteMoment) t
  let P : ProbabilityMeasure E := ⟨generalizedGeodesic γ t, inferInstance⟩
  have hP : (P : Measure E) = generalizedGeodesic γ t := ProbabilityMeasure.coe_mk _ _
  exact ⟨WassersteinSpace.mk P (hP ▸ hm), by rw [WassersteinSpace.coe_mk, hP]⟩

variable [CompleteSpace E]

/-- *Distance between two points along a generalized geodesic.* For a measure {lean}`γ` on
$`E \times E \times E` and laws {lean}`νs`, {lean}`νr` in $`P_2(E)` equal to
{lean}`generalizedGeodesic γ s` and {lean}`generalizedGeodesic γ r`,
$`W_2(\nu_s, \nu_r)^2 \le (r - s)^2 \int \|y_0 - y_1\|^2 \, d\gamma`. -/
theorem dist_sq_le_of_eq_generalizedGeodesic {γ : Measure (E × E × E)} {s r : ℝ}
    {νs νr : WassersteinSpace 2 E}
    (hνs : ((νs : ProbabilityMeasure E) : Measure E) = generalizedGeodesic γ s)
    (hνr : ((νr : ProbabilityMeasure E) : Measure E) = generalizedGeodesic γ r) :
    dist νs νr ^ 2 ≤ (r - s) ^ 2 * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ.snd := by
  set f : E × E → E × E := fun z ↦ ((1 - s) • z.1 + s • z.2, (1 - r) • z.1 + r • z.2)
  have hf_meas : Measurable f := by fun_prop
  have hcoupl : IsCoupling (γ.snd.map f) ((νs : ProbabilityMeasure E) : Measure E)
      ((νr : ProbabilityMeasure E) : Measure E) := by
    constructor
    · rw [hνs, generalizedGeodesic_eq_map_snd, Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]
    · rw [hνr, generalizedGeodesic_eq_map_snd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
  refine (WassersteinSpace.dist_sq_le_integral hcoupl).trans ?_
  rw [integral_map (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) hf_meas.aemeasurable (by fun_prop)]
  have hpoint : ∀ z : E × E, ‖(f z).1 - (f z).2‖ ^ 2 = (r - s) ^ 2 * ‖z.1 - z.2‖ ^ 2 := fun z ↦ by
    have hsub : ((1 - s) • z.1 + s • z.2) - ((1 - r) • z.1 + r • z.2) =
        (r - s) • (z.1 - z.2) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    dsimp [f]
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hpoint, integral_const_mul]
  exact le_rfl

end Moment

end TauCeti
