/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Function.Campanato.HolderSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Normed.Module.InfDist
import scripts.DocRoles

set_option doc.verso true

/-!
# The measure density property of Lipschitz domains

A Lipschitz domain $`\Omega` with compact frontier, for instance a bounded one in a proper space,
satisfies the *interior corkscrew condition*: for every $`R > 0` there is $`\delta > 0` such that
every ball $`B(x, r)` centred in the closure of $`\Omega` with $`r \le R` contains a ball of radius
$`\delta r` lying in $`\Omega`. Consequently $`\Omega` has the *measure density property*: for an
additive Haar measure $`\mu` there is $`c > 0` with

$`c \mu(B(x, r)) \le \mu(B(x, r) \cap \Omega)`

for every $`x` in the closure of $`\Omega` and every $`0 < r \le R`. This is the geometric input of
the estimates up to the boundary that average over the sets $`B(x, r) \cap \Omega`. In particular
Campanato's characterization of Hölder continuity, proved in
{module}`TauCeti.MeasureTheory.Function.Campanato` on sets with the measure density property, holds
on every bounded Lipschitz domain: for $`p \ge 1` and $`\alpha > 0`, a locally integrable function
on $`\Omega` agrees almost everywhere with an $`\alpha`-Hölder function on $`\Omega` exactly when it
lies in the Campanato space $`\mathcal{L}^{p, n + p \alpha}(\Omega)`, where $`n` is the dimension.
By the norm bounds of {module}`TauCeti.MeasureTheory.Function.Campanato.HolderSpace`, on
$`L^p(\Omega)` the Campanato norm $`\|f\|_{L^p(\Omega)} + [f]_{p, n + p \alpha}` is moreover
equivalent to the norm of the continuous representative in the bounded Hölder space
$`C^{0,\alpha}(\operatorname{closure}(\Omega))`.

The exterior $`(\operatorname{closure}(\Omega))^c` of a Lipschitz domain is again a Lipschitz domain
with the same frontier, and its closure is $`\Omega^c` (see
{module}`TauCeti.Analysis.Sobolev.LipschitzDomain.Basic`). Applied to the exterior, these results
become their exterior forms: every ball $`B(x, r)` with centre $`x \notin \Omega` and radius
$`r \le R` contains a ball of radius $`\delta r` disjoint from the closure of $`\Omega`, and

$`c\,\mu(B(x, r)) \le \mu(B(x, r) \setminus \operatorname{closure}(\Omega))`.

This uniform exterior density at the frontier is the geometric hypothesis of De Giorgi's
oscillation estimates at the boundary, which give Hölder continuity up to the boundary of weak
solutions of divergence-form equations with Hölder boundary values (Gilbarg–Trudinger, §8.10).

## The argument

Near a frontier point $`z`, a chart presents $`\Omega` as the region above the graph of a
$`K`-Lipschitz function $`\gamma`. Moving up from $`z` by $`s` in the normal direction reaches a
point $`y` whose ball of radius $`s / (1 + K)` stays above the graph, since along that ball the
normal coordinate drops by less than $`s / (1 + K)` while the graph rises by less than
$`K s / (1 + K)`. Finitely many charts cover the compact frontier, and a Lebesgue number $`\rho` of
this cover places every ball of radius $`\rho` about a frontier point inside a single chart
cylinder. A ball $`B(x, r)` with $`r \le \rho` either has its concentric half lying in $`\Omega`, or
meets the frontier in its concentric half, and in the second case the chart construction at that
frontier point gives the inner ball. Larger radii up to $`R` reduce to the radius $`\rho` at the
cost of the factor $`\rho / R`.

## Main declarations

* {forward}`Set.IsLipschitzChart.exists_ball_subset_inter_ball`: the inner ball above a point of the
  closure inside a chart.
* {forward}`Set.IsLipschitzDomain.exists_ball_subset_inter_ball`: the interior corkscrew condition
  of a Lipschitz domain with compact frontier.
* {forward}`Set.IsLipschitzDomain.exists_closedBall_subset_inter_ball`: its form with closed inner
  balls.
* {forward}`Set.IsLipschitzDomain.exists_pos_mul_measure_ball_le_measure_ball_inter`,
  {forward}`Set.IsLipschitzDomain.exists_pos_mul_measure_closedBall_le_measure_closedBall_inter`:
  the measure density property of a Lipschitz domain with compact frontier, for open and closed
  balls.
* {forward}`Set.IsLipschitzDomain.exists_ball_subset_compl_closure_inter_ball`: the exterior
  corkscrew condition of a Lipschitz domain with compact frontier.
* {forward}`Set.IsLipschitzDomain.exists_pos_mul_measure_ball_le_measure_ball_sdiff_closure`,
  {forward}`Set.IsLipschitzDomain.exists_pos_mul_measure_closedBall_le_measure_closedBall_sdiff_closure`:
  the exterior measure density property of a Lipschitz domain with compact frontier.
* {forward}`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`: its
  real-valued form $`c\,\mu(B(x, r)) \le \mu(B(x, r) \setminus \Omega)`, the exterior density
  hypothesis of the boundary estimates.
* {forward}`Set.IsLipschitzDomain.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top`:
  Campanato's characterization $`\mathcal{L}^{p, n + p \alpha}(\Omega) = C^{0,\alpha}(\Omega)` on a
  bounded Lipschitz domain.
* {forward (full := Set.IsLipschitzDomain.exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow)}`exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow`,
  in the namespace {name}`Set.IsLipschitzDomain`: the norm of the Hölder representative in
  $`C^{0,\alpha}(\operatorname{closure}(\Omega))` is bounded by the Campanato norm, on a Lipschitz
  domain with compact frontier; the reverse bound holds on every null-measurable set, with a finite
  constant when $`\mu(\Omega) < \infty`
  ({name}`TauCeti.MeasureTheory.eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm`).

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, §5.1 and Theorem 5.5.
* P. Grisvard, _Elliptic Problems in Nonsmooth Domains_, Definition 1.2.1.1 and Theorem 1.2.2.2.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_, §8.10
  (boundary estimates under an exterior measure condition).
* D. S. Jerison, C. E. Kenig, *Boundary behavior of harmonic functions in non-tangentially
  accessible domains*, Adv. Math. 46 (1982), 80–147 (the interior and exterior corkscrew
  conditions).
-/

public section

noncomputable section

open Bornology Metric MeasureTheory Module TauCeti
open scoped NNReal ENNReal

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set F}

namespace IsLipschitzChart

variable {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {K : ℝ≥0} {h r : ℝ}

/-- *The inner ball above a point of the closure.* Let {lean}`z` be a point of the closure of
{lean}`Ω` such that, in the coordinates of a Lipschitz chart with graph constant {lean}`K`, the ball
of radius $`2 s` about {lean}`z` lies in the chart cylinder. Then the ball of radius $`2 s` about
{lean}`z` contains a ball of radius $`s / (1 + K)` lying in {lean}`Ω`: the one centred at height
{lean}`s` above {lean}`z`. -/
theorem exists_ball_subset_inter_ball (hc : Ω.IsLipschitzChart e γ K h r) {z : F}
    (hz : z ∈ closure Ω) {s : ℝ} (hs : 0 < s) (hball : ball (e z) (2 * s) ⊆ normalCylinder h r) :
    ∃ y, ball y (s / (1 + K)) ⊆ Ω ∩ ball z (2 * s) := by
  have hzC : e z ∈ normalCylinder h r := hball (mem_ball_self (by positivity))
  -- In the chart, `z` lies on or above the graph.
  have hzγ : γ (e z).snd ≤ (e z).fst := (hc.mem_closure_iff hzC).1 hz
  have hK : (0 : ℝ) ≤ K := K.val_nonneg
  set t := s / (1 + K) with ht_def
  have _ : 0 < t := by positivity
  have hts : t ≤ s := div_le_self hs.le (by linarith)
  have hst : s - t = K * t := by
    rw [ht_def]
    field_simp
    ring
  -- The centre of the inner ball, at height `s` above `z` in the chart.
  set y : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((e z).fst + s, (e z).snd) with hy_def
  have hyz : dist y (e z) = s := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp [hy_def, abs_of_pos hs, Real.sqrt_sq hs.le]
  refine ⟨e.symm y, fun x hx ↦ ?_⟩
  have hxy : dist (e x) y < t := by
    rw [← e.apply_symm_apply y, e.dist_map]
    exact hx
  have hxz : dist (e x) (e z) < 2 * s := by
    linarith [dist_triangle (e x) y (e z)]
  refine ⟨(hc.mem_iff (hball (mem_ball.2 hxz))).2 ?_, by rwa [mem_ball, ← e.dist_map]⟩
  -- The graph rises by at most `K t` over the ball, while the normal coordinate drops by less
  -- than `t` from the height `s` above `z`.
  have hsnd : dist (e x).snd (e z).snd < t := by
    have := WithLp.dist_snd_le (e x) y
    simp only [hy_def, WithLp.toLp_snd] at this
    linarith
  have hfst : y.fst - (e x).fst < t := by
    have := WithLp.dist_fst_le (e x) y
    rw [Real.dist_eq, abs_sub_comm] at this
    linarith [le_abs_self (y.fst - (e x).fst)]
  have hγ : γ (e x).snd ≤ γ (e z).snd + K * t := by
    have := hc.lipschitzWith.dist_le_mul (e x).snd (e z).snd
    rw [Real.dist_eq] at this
    nlinarith [le_abs_self (γ (e x).snd - γ (e z).snd)]
  simp only [hy_def, WithLp.toLp_fst] at hfst
  linarith

end IsLipschitzChart

namespace IsLipschitzDomain

/-- *The interior corkscrew condition.* For a Lipschitz domain {lean}`Ω` with compact frontier, for
instance a bounded Lipschitz domain in a proper space, and $`R > 0` there is $`\delta > 0` such that
for every $`x` in the closure of {lean}`Ω` and every $`0 < r \le R`, the ball $`B(x, r)` contains a
ball of radius $`\delta r` lying in {lean}`Ω`. -/
theorem exists_ball_subset_inter_ball (hΩ : Ω.IsLipschitzDomain E)
    (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ R → ∃ y, ball y (δ * r) ⊆ Ω ∩ ball x r := by
  obtain ⟨K, m, e, γ, h, ρ, hc, hcov⟩ := hΩ.exists_finite_cover hK
  obtain ⟨ρ₀, hρ₀, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (fun i ↦ (isOpen_normalCylinder (h i) (ρ i)).preimage (e i).continuous) hcov
  have hK : (0 : ℝ) ≤ K := K.val_nonneg
  -- At a frontier point `z`, a single chart gives the corkscrew condition at radii up to `ρ₀`.
  have hfr : ∀ z ∈ frontier Ω, ∀ s : ℝ, 0 < s → s ≤ ρ₀ →
      ∃ y, ball y (1 / 2 / (1 + K) * s) ⊆ ball z s ∩ Ω := by
    intro z hzF s hs hsρ₀
    obtain ⟨i, hi⟩ := hleb z hzF
    have hball : ball (e i z) (2 * (s / 2)) ⊆ normalCylinder (h i) (ρ i) := by
      intro v hv
      have hv' : (e i).symm v ∈ ball z ρ₀ := by
        rw [mem_ball, ← (e i).dist_map, (e i).apply_symm_apply]
        exact (mem_ball.1 hv).trans_le (by linarith)
      simpa using hi hv'
    obtain ⟨y, hy⟩ := (hc i).exists_ball_subset_inter_ball (frontier_subset_closure hzF)
      (half_pos hs) hball
    rw [show 2 * (s / 2) = s by ring, inter_comm] at hy
    exact ⟨y, by rwa [show 1 / 2 / (1 + (K : ℝ)) * s = s / 2 / (1 + K) by ring]⟩
  -- The corkscrew condition at radii up to `ρ₀`, with `δ = 1 / (4 (1 + K))`.
  have hsmall : ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ ρ₀ →
      ∃ y, ball y (r / 4 / (1 + K)) ⊆ Ω ∩ ball x r := by
    intro x hx r hr hrρ
    obtain ⟨y, hy⟩ := exists_ball_subset_inter_ball_of_mem_closure
      (by rw [div_le_one (by positivity)]; linarith) hfr hx hr (by linarith)
    rw [inter_comm] at hy
    exact ⟨y, by rwa [show r / 4 / (1 + (K : ℝ)) = 1 / 2 / (1 + K) / 2 * r by ring]⟩
  -- Larger radii reduce to the radius `min r ρ₀`.
  refine ⟨1 / 4 / (1 + K) * min 1 (ρ₀ / R), by positivity, fun x hx r hr hrR ↦ ?_⟩
  obtain ⟨y, hy⟩ := hsmall x hx (min r ρ₀) (lt_min hr hρ₀) (min_le_right _ _)
  have hmin : min 1 (ρ₀ / R) * r ≤ min r ρ₀ := by
    refine le_min ((mul_le_of_le_one_left hr.le (min_le_left _ _))) ?_
    calc min 1 (ρ₀ / R) * r ≤ ρ₀ / R * R := by gcongr; exact min_le_right _ _
      _ = ρ₀ := div_mul_cancel₀ _ hR.ne'
  refine ⟨y, (ball_subset_ball ?_).trans (hy.trans
    (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))))⟩
  calc 1 / 4 / (1 + K) * min 1 (ρ₀ / R) * r = 1 / 4 / (1 + K) * (min 1 (ρ₀ / R) * r) := by ring
    _ ≤ 1 / 4 / (1 + K) * min r ρ₀ := by gcongr
    _ = min r ρ₀ / 4 / (1 + K) := by ring

/-- *The interior corkscrew condition with closed balls.* For a Lipschitz domain {lean}`Ω` with
compact frontier and $`R > 0` there is $`0 < c \le 1` such that for every $`x` in the closure of
{lean}`Ω` and every $`0 < r \le R`, the ball $`B(x, r)` contains a closed ball of radius $`c r`
lying in {lean}`Ω`. This is the form of {name}`Set.IsLipschitzDomain.exists_ball_subset_inter_ball`
that estimates on closed balls centred in {lean}`Ω` use. -/
theorem exists_closedBall_subset_inter_ball (hΩ : Ω.IsLipschitzDomain E)
    (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ c > 0, c ≤ 1 ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ y, closedBall y (c * r) ⊆ Ω ∩ ball x r := by
  obtain ⟨δ, hδ, hball⟩ := hΩ.exists_ball_subset_inter_ball hK hR
  refine ⟨min δ 1 / 2, by positivity, by linarith [min_le_right δ 1], fun x hx r hr hrR ↦ ?_⟩
  obtain ⟨y, hy⟩ := hball x hx r hr hrR
  exact ⟨y, (closedBall_subset_ball (by nlinarith [min_le_left δ 1])).trans hy⟩

/-- *The exterior corkscrew condition.* For a Lipschitz domain {lean}`Ω` with compact frontier, for
instance a bounded Lipschitz domain in a proper space, and $`R > 0` there is $`\delta > 0` such that
for every $`x \notin \Omega` and every $`0 < r \le R`, the ball $`B(x, r)` contains a ball of radius
$`\delta r` disjoint from the closure of {lean}`Ω`. -/
theorem exists_ball_subset_compl_closure_inter_ball (hΩ : Ω.IsLipschitzDomain E)
    (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ x ∉ Ω, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ y, ball y (δ * r) ⊆ (closure Ω)ᶜ ∩ ball x r := by
  obtain ⟨δ, hδ, hball⟩ := hΩ.compl_closure.exists_ball_subset_inter_ball
    (by rwa [frontier_compl, hΩ.frontier_closure]) hR
  exact ⟨δ, hδ, fun x hx ↦ hball x (hΩ.closure_compl_closure ▸ mem_compl hx)⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
  [μ.IsAddHaarMeasure]

/-- *The measure density property of a Lipschitz domain.* For a Lipschitz domain {lean}`Ω` with
compact frontier, an additive Haar measure {lean}`μ` and $`R > 0`, there is $`c > 0` such that
$`c \mu(B(x, r)) \le \mu(B(x, r) \cap \Omega)` for every $`x` in the closure of {lean}`Ω` and every
$`0 < r \le R`, where $`B(x, r)` is the open ball. -/
theorem exists_pos_mul_measure_ball_le_measure_ball_inter
    (hΩ : Ω.IsLipschitzDomain E) (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ R →
      (c : ℝ≥0∞) * μ (ball x r) ≤ μ (ball x r ∩ Ω) := by
  obtain ⟨δ, hδ, hball⟩ := hΩ.exists_ball_subset_inter_ball hK hR
  refine ⟨Real.toNNReal (δ ^ finrank ℝ F), by simp [hδ], fun x hx r hr hrR ↦ ?_⟩
  obtain ⟨y, hy⟩ := hball x hx r hr hrR
  calc ((Real.toNNReal (δ ^ finrank ℝ F) : ℝ≥0) : ℝ≥0∞) * μ (ball x r)
      = μ (ball y (δ * r)) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
          Measure.addHaar_ball_of_pos μ x hr, Measure.addHaar_ball_of_pos μ y (by positivity),
          mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ μ (ball x r ∩ Ω) := measure_mono (hy.trans (inter_comm _ _).subset)

/-- *The measure density property of a Lipschitz domain.* For a Lipschitz domain {lean}`Ω` with
compact frontier, an additive Haar measure {lean}`μ` and $`R > 0`, there is $`c > 0` such that
$`c \mu(B(x, r)) \le \mu(B(x, r) \cap \Omega)` for every $`x` in the closure of {lean}`Ω` and every
$`0 < r \le R`, where $`B(x, r)` is the closed ball. -/
theorem exists_pos_mul_measure_closedBall_le_measure_closedBall_inter
    (hΩ : Ω.IsLipschitzDomain E) (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ R →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω) := by
  obtain ⟨c, hc, hdens⟩ := hΩ.exists_pos_mul_measure_ball_le_measure_ball_inter (μ := μ) hK hR
  refine ⟨c, hc, fun x hx r hr hrR ↦ ?_⟩
  rw [Measure.addHaar_closedBall μ x hr.le, ← Measure.addHaar_ball_of_pos μ x hr]
  exact (hdens x hx r hr hrR).trans
    (measure_mono (inter_subset_inter_left _ ball_subset_closedBall))

/-- *The exterior measure density property of a Lipschitz domain.* For a Lipschitz domain {lean}`Ω`
with compact frontier, an additive Haar measure {lean}`μ` and $`R > 0`, there is $`c > 0` such that
$`c\,\mu(B(x, r)) \le \mu(B(x, r) \setminus \operatorname{closure}(\Omega))` for every
$`x \notin \Omega` and every $`0 < r \le R`, where $`B(x, r)` is the open ball. -/
theorem exists_pos_mul_measure_ball_le_measure_ball_sdiff_closure
    (hΩ : Ω.IsLipschitzDomain E) (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x ∉ Ω, ∀ r : ℝ, 0 < r → r ≤ R →
      (c : ℝ≥0∞) * μ (ball x r) ≤ μ (ball x r \ closure Ω) := by
  obtain ⟨c, hc, hdens⟩ := hΩ.compl_closure.exists_pos_mul_measure_ball_le_measure_ball_inter
    (μ := μ) (by rwa [frontier_compl, hΩ.frontier_closure]) hR
  refine ⟨c, hc, fun x hx r hr hrR ↦ ?_⟩
  rw [sdiff_eq]
  exact hdens x (hΩ.closure_compl_closure ▸ mem_compl hx) r hr hrR

/-- *The exterior measure density property of a Lipschitz domain, in real form.* For a Lipschitz
domain {lean}`Ω` with compact frontier, an additive Haar measure {lean}`μ` and $`R > 0`, there is a
real $`c > 0` such that $`c\,\mu(B(x, r)) \le \mu(B(x, r) \setminus \Omega)` for every
$`x \notin \Omega` and every $`0 < r \le R`, where $`B(x, r)` is the open ball and the measures are
real-valued. -/
theorem exists_pos_mul_measureReal_ball_le_measureReal_ball_diff
    (hΩ : Ω.IsLipschitzDomain E) (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∉ Ω, ∀ r : ℝ, 0 < r → r ≤ R →
      c * μ.real (ball x r) ≤ μ.real (ball x r \ Ω) := by
  obtain ⟨c, hc, hdens⟩ :=
    hΩ.exists_pos_mul_measure_ball_le_measure_ball_sdiff_closure (μ := μ) hK hR
  refine ⟨c, hc, fun x hx r hr hrR ↦ ?_⟩
  have hdens' := (hdens x hx r hr hrR).trans
    (measure_mono (sdiff_subset_sdiff_right subset_closure))
  rw [measureReal_def, measureReal_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne hdens'

/-- *The exterior measure density property of a Lipschitz domain.* For a Lipschitz domain {lean}`Ω`
with compact frontier, an additive Haar measure {lean}`μ` and $`R > 0`, there is $`c > 0` such that
$`c\,\mu(B(x, r)) \le \mu(B(x, r) \setminus \operatorname{closure}(\Omega))` for every
$`x \notin \Omega` and every $`0 < r \le R`, where $`B(x, r)` is the closed ball. -/
theorem exists_pos_mul_measure_closedBall_le_measure_closedBall_sdiff_closure
    (hΩ : Ω.IsLipschitzDomain E) (hK : IsCompact (frontier Ω)) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x ∉ Ω, ∀ r : ℝ, 0 < r → r ≤ R →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r \ closure Ω) := by
  obtain ⟨c, hc, hdens⟩ :=
    hΩ.compl_closure.exists_pos_mul_measure_closedBall_le_measure_closedBall_inter
      (μ := μ) (by rwa [frontier_compl, hΩ.frontier_closure]) hR
  refine ⟨c, hc, fun x hx r hr hrR ↦ ?_⟩
  rw [sdiff_eq]
  exact hdens x (hΩ.closure_compl_closure ▸ mem_compl hx) r hr hrR

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : F → G}

/-- *Campanato's characterization on a bounded Lipschitz domain.* Let {lean}`Ω` be a bounded
Lipschitz domain in a space of dimension $`n`, let $`\alpha > 0` and $`p \ge 1`. A function
{lean}`f` locally integrable for {lean}`μ.restrict Ω` agrees almost everywhere on {lean}`Ω` with a
function that is {lean}`α`-Hölder continuous on {lean}`Ω` if and only if it belongs to the Campanato
space $`\mathcal{L}^{p,\lambda}(\Omega)` for $`\lambda = n + p \alpha`. -/
theorem exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top (hΩ : Ω.IsLipschitzDomain E)
    (hb : IsBounded Ω) {α : ℝ≥0} (hα : 0 < α) {p : ℝ} (hp : 1 ≤ p)
    (hf : LocallyIntegrable f (μ.restrict Ω)) :
    (∃ (K : ℝ≥0) (g : F → G), HolderOnWith K α g Ω ∧ f =ᵐ[μ.restrict Ω] g) ↔
      TauCeti.MeasureTheory.campanatoSeminormPow μ Ω p (finrank ℝ F + p * α) f ≠ ⊤ := by
  have hdiam : 2 * ediam Ω ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (isBounded_iff_ediam_ne_top.1 hb)
  obtain ⟨c, hc, hdens⟩ := hΩ.exists_pos_mul_measure_closedBall_le_measure_closedBall_inter
    (μ := μ) (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    (R := (2 * ediam Ω).toReal + 1) (by positivity)
  refine TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top hα hp hc
    hΩ.isOpen.nullMeasurableSet hf fun x hx r hr hr' ↦ hdens x (subset_closure hx) r hr ?_
  linarith [(ENNReal.ofReal_le_iff_le_toReal hdiam).1 hr']

/-- *Campanato's characterization with norms on a Lipschitz domain.* Let {lean}`Ω` be a Lipschitz
domain with compact frontier, for instance a bounded one, in a space of dimension $`n`, and let
$`\alpha > 0` and $`p \ge 1`. There is a constant $`C` such that every $`f \in L^p(\Omega)` in the
Campanato space $`\mathcal{L}^{p,\lambda}(\Omega)`, $`\lambda = n + p \alpha`, agrees almost
everywhere on {lean}`Ω` with an element $`g` of the bounded Hölder space
$`C^{0,\alpha}(\operatorname{closure}(\Omega))` of norm
$`\|g\|_\infty + [g]_\alpha \le C (\|f\|_{L^p(\Omega)} + [f]_{p,\lambda})`, where $`[f]_{p,\lambda}`
is the {lean}`p`-th root of
{name (full := TauCeti.MeasureTheory.campanatoSeminormPow)}`campanatoSeminormPow`. On a bounded
{lean}`Ω`, the reverse bound
{name}`TauCeti.MeasureTheory.eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm` has a finite
constant, and the two bounds identify $`\mathcal{L}^{p,\lambda}(\Omega)` with
$`C^{0,\alpha}(\operatorname{closure}(\Omega))` with equivalent norms. On an unbounded {lean}`Ω`,
such as an exterior domain, $`\mu(\Omega) = \infty` and the reverse bound is vacuous: only the bound
above holds in general. -/
theorem exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow
    (hΩ : Ω.IsLipschitzDomain E) (hK : IsCompact (frontier Ω)) {α : ℝ≥0} (hα : 0 < α) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ f : F → G, MemLp f (ENNReal.ofReal p) (μ.restrict Ω) →
      TauCeti.MeasureTheory.campanatoSeminormPow μ Ω p (finrank ℝ F + p * α) f ≠ ⊤ →
      ∃ g : HolderSpace α (closure Ω) G,
        (∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ closure Ω, g ⟨x, hx⟩ = f x) ∧
        ‖g‖ₑ ≤ C * (eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) +
          TauCeti.MeasureTheory.campanatoSeminormPow μ Ω p (finrank ℝ F + p * α) f ^ p⁻¹) := by
  obtain ⟨c, hc, hdens⟩ := hΩ.exists_pos_mul_measure_closedBall_le_measure_closedBall_inter
    (μ := μ) hK one_pos
  exact
    MeasureTheory.exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow
      hα hp hc one_pos hΩ.isOpen.nullMeasurableSet fun x hx ↦ hdens x (subset_closure hx)

end IsLipschitzDomain

end Set
