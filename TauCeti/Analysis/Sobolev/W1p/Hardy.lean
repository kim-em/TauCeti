/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.Analysis.Sobolev.Poincare.Pointwise
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Bornology.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# Hardy's inequality and zero boundary values under an exterior measure density condition

Let $`\Omega` be an open subset of a finite-dimensional real inner product space of dimension $`n`,
with an additive Haar measure, and write $`M` for the Hardy–Littlewood maximal function
({name}`TauCeti.maximalFunction`).

*The pointwise Poincaré inequality.* For $`u \in W^{1,p}(\Omega)` vanishing on a set
$`S \subseteq B(x, R) \subseteq \Omega` with $`\theta |B(x, R)| \le |S|`,
$`|u(x)| \le (2^{2n + 2} + 2^{n + 1} / \theta) R M(1_{\Omega} \|\nabla u\|)(x)` for almost every
$`x \in \Omega` ({name}`TauCeti.W1p.ae_enorm_value_le_of_ae_eq_zero`, in
{module}`TauCeti.Analysis.Sobolev.Poincare.Pointwise`).

*Hardy's inequality.* Suppose that $`\Omega` is bounded and that its complement has density at least
$`\theta > 0` at its points up to a scale $`r_0 > 0`:
$`\theta |B(z, r)| \le |B(z, r) \setminus \Omega|` for $`z \notin \Omega` and $`0 < r \le r_0`, as
for bounded Lipschitz domains
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity")}`TauCeti.Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`).
The zero extension of $`u \in W^{1,p}_0(\Omega)` vanishes on the part of the complement of $`\Omega`
in the ball $`B(x, 2 \operatorname{dist}(x, \partial\Omega))`, a fixed proportion of it, so there is
a constant $`C` with

$`|u(x)| \le C \operatorname{dist}(x, \partial\Omega) M(1_{\Omega} \|\nabla u\|)(x)`

for almost every $`x \in \Omega`
({forward}`TauCeti.W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction`). Since $`M` is
bounded on $`L^q` for $`q > 1`, $`u / \operatorname{dist}(\cdot, \partial\Omega)` then lies in
$`L^q(\Omega)` whenever $`\nabla u` does, for $`1 < q < \infty`.

*Zero boundary values at a larger exponent.* Under the same condition, a function
$`v \in W^{1,p}_0(\Omega)` whose gradient lies in $`L^q(\Omega)`, $`q < \infty`, is an element of
$`W^{1,q}_0(\Omega)`
({forward}`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`). For
$`1 < q < \infty`, Hardy's inequality gives
$`v / \operatorname{dist}(\cdot, \partial\Omega) \in L^q(\Omega)`, which makes the cutoffs
$`\psi_k v`, with $`\psi_k` the Lipschitz function vanishing within $`1 / (k + 1)` of
$`\partial\Omega` and equal to $`1` beyond $`2 / (k + 1)`, converge to $`v` in $`W^{1,q}(\Omega)`;
they are compactly supported in $`\Omega`. This argument fails at $`q = 1`, where
$`v / \operatorname{dist}(\cdot, \partial\Omega)` need not be integrable even on an interval; there
$`q = 1 \le p`, and $`W^{1,p}_0(\Omega) \subseteq W^{1,1}_0(\Omega)` holds on every set of finite
measure by lowering the exponent. This is the form in which a weak solution in $`H^1_0(\Omega)`
whose gradient has been shown to lie in $`L^q(\Omega)` becomes a solution in $`W^{1,q}_0(\Omega)`,
for instance in the duality arguments of Meyers' $`W^{1,p}` theory below the exponent $`2`. In
consequence of the gain theorem, zero boundary values do not depend on the exponent: an element of
$`W^{1,q}(\Omega)` with the value of an element of $`W^{1,p}_0(\Omega)` lies in $`W^{1,q}_0(\Omega)`
({forward}`TauCeti.W1p.mem_w1p0Submodule_of_value_ae_eq_of_measureReal_ball_diff`). Some condition
on the boundary is needed: on the punctured disc $`B(0, 1) \setminus \{0\}` of $`\mathbb{R}^2` a
smooth function compactly supported in $`B(0, 1)` with value $`1` at $`0` lies in $`W^{1,2}_0` but
not in $`W^{1,q}_0` for $`q > 2`.

## References

* J. L. Lewis, _Uniformly fat sets_, Trans. Amer. Math. Soc. *308* (1988), 177–196.
* P. Hajłasz, _Pointwise Hardy inequalities_, Proc. Amer. Math. Soc. *127* (1999), 417–423.
* J. Kinnunen, O. Martio, _Hardy's inequalities for Sobolev functions_, Math. Res. Lett. *4*
  (1997), 489–500.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Gradient

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Hardy's inequality under an exterior measure density condition -/

/-- The exterior part of a ball around a point of $`\Omega`. Let the complement of $`\Omega` have
density at least {lean}`θ` at its points up to the scale $`r_0 \le D`, and let $`x \in \Omega` be at
distance $`d \le D` from it. Then $`B(x, 2d)` contains a measurable set $`S` outside $`\Omega` with
$`\theta (r_0 / (2D))^n |B(x, 2d)| \le |S|`, in dimension $`n`: the part outside $`\Omega` of a ball
of radius $`\min d r_0` about a nearest point of the complement. -/
private theorem exists_subset_ball_measure_le_of_measureReal_ball_diff {θ r₀ D : ℝ}
    (hr₀ : 0 < r₀) (hr₀D : r₀ ≤ D)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    (hne : ((Omega : Set E)ᶜ).Nonempty) {x : E} (hxΩ : x ∈ (Omega : Set E))
    (hxD : infDist x (Omega : Set E)ᶜ ≤ D) :
    ∃ S ⊆ ball x (2 * infDist x (Omega : Set E)ᶜ), MeasurableSet S ∧ S ⊆ (Omega : Set E)ᶜ ∧
      ENNReal.ofReal (θ * (r₀ / (2 * D)) ^ finrank ℝ E) *
        mu (ball x (2 * infDist x (Omega : Set E)ᶜ)) ≤ mu S := by
  have hclosed : IsClosed ((Omega : Set E)ᶜ) := Omega.isOpen.isClosed_compl
  have hD : 0 < D := hr₀.trans_le hr₀D
  set d := infDist x (Omega : Set E)ᶜ
  have hd : 0 < d := Omega.isOpen.infDist_compl_pos hne hxΩ
  obtain ⟨z, hz, hzd⟩ := hclosed.exists_infDist_eq_dist hne x
  set ρ' := min d r₀ with hρ'def
  have hρ' : 0 < ρ' := lt_min hd hr₀
  refine ⟨ball z ρ' \ (Omega : Set E), fun y hy => ?_,
    measurableSet_ball.diff Omega.isOpen.measurableSet, fun y hy => hy.2, ?_⟩
  · rw [mem_ball]
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ < ρ' + d := by rw [dist_comm z x, ← hzd]; exact add_lt_add_of_lt_of_le hy.1 le_rfl
      _ ≤ 2 * d := by linarith [min_le_left d r₀]
  -- The radii compare as `r₀ / (2D) ≤ ρ' / (2d)`.
  have hρd : r₀ / (2 * D) ≤ ρ' / (2 * d) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    rcases min_cases d r₀ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hρ'def, h] <;> nlinarith
  have hratio := mu.addHaar_real_ball_div_addHaar_real_ball x z (by positivity : 0 < 2 * d) hρ'
  have hB : 0 < mu.real (ball x (2 * d)) := measureReal_ball_pos mu x (by positivity)
  have hreal : θ * (r₀ / (2 * D)) ^ finrank ℝ E * mu.real (ball x (2 * d)) ≤
      mu.real (ball z ρ' \ (Omega : Set E)) := by
    rcases le_or_gt θ 0 with hθ | hθ
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hθ
        (by positivity)) hB.le).trans measureReal_nonneg
    calc θ * (r₀ / (2 * D)) ^ finrank ℝ E * mu.real (ball x (2 * d))
        ≤ θ * ((ρ' / (2 * d)) ^ finrank ℝ E * mu.real (ball x (2 * d))) := by
          rw [mul_assoc]
          gcongr
      _ = θ * mu.real (ball z ρ') := by rw [← hratio, div_mul_cancel₀ _ hB.ne']
      _ ≤ mu.real (ball z ρ' \ (Omega : Set E)) := hdens z hz ρ' hρ' (min_le_right d r₀)
  have hSfin : mu (ball z ρ' \ (Omega : Set E)) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  rw [← ofReal_measureReal measure_ball_lt_top.ne, ← ofReal_measureReal hSfin,
    ← ENNReal.ofReal_mul' measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal

/-- *The pointwise Hardy inequality.* Let $`\Omega` be a bounded open subset of a nontrivial
finite-dimensional real inner product space whose complement has density at least $`\theta > 0` at
its points up to a scale $`r_0 > 0`: $`\theta |B(z, r)| \le |B(z, r) \setminus \Omega|` for
$`z \notin \Omega` and $`0 < r \le r_0`. There is a constant $`C`, depending only on the dimension,
{lean}`θ`, {lean}`r₀` and $`\Omega`, such that every $`u \in W^{1,p}_0(\Omega)` satisfies, for
almost every $`x \in \Omega`,

$`|u(x)| \le C \operatorname{dist}(x, \partial\Omega) M(1_{\Omega} \|\nabla u\|)(x)`,

where $`M` is the maximal function. The zero extension of $`u` vanishes on the part of the
complement of $`\Omega` in the ball $`B(x, 2 \operatorname{dist}(x, \partial\Omega))`, a fixed
proportion of that ball, so {name}`TauCeti.W1p.ae_enorm_value_le_of_ae_eq_zero` applies to it. -/
theorem W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction [Nontrivial E]
    (hb : Bornology.IsBounded (Omega : Set E)) {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E))) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 mu Omega p),
      ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value (u : W1p mu Omega p) x‖ₑ ≤
        C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) *
          maximalFunction mu ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) x := by
  have hΩ : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  have hne : ((Omega : Set E)ᶜ).Nonempty := hb.nonempty_compl
  obtain ⟨D₀, hD₀⟩ := hb.exists_forall_infDist_compl_le
  set D := max r₀ D₀
  set θ' := θ * (r₀ / (2 * D)) ^ finrank ℝ E
  have hθ' : 0 < θ' := by have : 0 < D := lt_max_of_lt_left hr₀; positivity
  set K : ℝ≥0∞ := (2 ^ (2 * finrank ℝ E + 2) + 2 ^ (finrank ℝ E + 1) / ENNReal.ofReal θ') * 2
  have hK : K ≠ ∞ := by
    have : ENNReal.ofReal θ' ≠ 0 := (ENNReal.ofReal_pos.2 hθ').ne'
    finiteness
  refine ⟨K.toNNReal, fun {p} _ u => ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  -- The zero extension of `u` to the whole space, named so that `hw` can unfold it on demand.
  set w : W1p mu ⊤ p := (W1p0.extendByZeroL (Omega' := ⊤) le_top u : W1p mu ⊤ p) with hw
  have hH := W1p.ae_enorm_value_le_of_ae_eq_zero w (ENNReal.ofReal_pos.2 hθ').ne'
  have hMw : maximalFunction mu (((⊤ : Opens E) : Set E).indicator (W1p.gradient w)) =
      maximalFunction mu ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) := by
    funext x
    refine maximalFunction_congr_ae ?_
    filter_upwards [W1p0.gradient_extendByZeroL_top_ae u] with y hy
    rw [indicator_of_mem (by simp : y ∈ ((⊤ : Opens E) : Set E)), ← hy, hw]
  filter_upwards [ae_mono (Measure.restrict_mono (by simp) le_rfl) hH,
    ae_restrict_of_ae (W1p0.value_extendByZeroL_top_ae u),
    ae_restrict_mem hΩ] with x hx hxw hxΩ
  obtain ⟨S, hSsub, hSm, hSc, hSmeas⟩ := exists_subset_ball_measure_le_of_measureReal_ball_diff
    hr₀ (le_max_left r₀ D₀) hdens hne hxΩ ((hD₀ x hxΩ).trans (le_max_right r₀ D₀))
  -- The zero extension vanishes on `S`, outside `Ω`.
  have hzero : ∀ᵐ y ∂mu.restrict S, W1p.value w y = 0 := by
    rw [hw]
    filter_upwards [ae_restrict_of_ae (W1p0.value_extendByZeroL_ae_eq_zero_compl u),
      ae_restrict_mem hSm] with y hy hyS using hy (hSc hyS)
  have hd := Omega.isOpen.infDist_compl_pos hne hxΩ
  have h := hx (2 * infDist x (Omega : Set E)ᶜ) (by positivity) (by simp) S hSsub hSmeas hzero
  rw [hMw, hw, hxw, indicator_of_mem hxΩ] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  ring

/-- *The integrated Hardy inequality, qualitatively.* Under the exterior measure density condition
of {name}`TauCeti.W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction`, if
$`u \in W^{1,p}_0(\Omega)` has its gradient in $`L^q(\Omega)` with $`1 < q < \infty`, then the
maximal function of $`1_{\Omega} \|\nabla u\|` lies in $`L^q(\Omega)`, and
$`|u| \le C \operatorname{dist}(\cdot, \partial\Omega) M(1_{\Omega} \|\nabla u\|)` almost everywhere
in $`\Omega`. -/
private theorem W1p0.exists_memLp_maximalFunction_and_ae_enorm_value_le [Nontrivial E]
    (hb : Bornology.IsBounded (Omega : Set E)) {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ∞) (u : W1p0 mu Omega p)
    (huq : MemLp (W1p.gradient (u : W1p mu Omega p)) q (mu.restrict Omega)) :
    ∃ C : ℝ≥0, MemLp (maximalFunction mu ((Omega : Set E).indicator
      (W1p.gradient (u : W1p mu Omega p)))) q (mu.restrict Omega) ∧
      ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value (u : W1p mu Omega p) x‖ₑ ≤
        C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) *
          maximalFunction mu ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) x := by
  obtain ⟨C, hC⟩ := W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction (mu := mu) hb hθ
    hr₀ hdens
  have hgq : MemLp ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) q mu :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2 huq
  exact ⟨C, (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hq1).ne').2
    ((eLpNorm_restrict_le _ _ _ _).trans_lt ((eLpNorm_maximalFunction_le mu
      hgq.aestronglyMeasurable.eNorm hq1 hq).trans_lt
        (ENNReal.mul_lt_top (by finiteness) hgq.eLpNorm_lt_top))), hC u⟩

/-! ### Zero boundary values at a larger exponent -/

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Beyond $`2\delta` from {lean}`s` the cutoff
$`\operatorname{ramp}(\delta, \delta, \operatorname{dist}(\cdot, s))` is locally constant. -/
private theorem fderiv_ramp_infDist_eq_zero {s : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (h : 2 * δ < infDist x s) : fderiv ℝ (fun y => ramp δ δ (infDist y s)) x = 0 := by
  have hev : (fun y => ramp δ δ (infDist y s)) =ᶠ[𝓝 x] fun _ => 1 :=
    (continuousAt_const.eventually_lt (continuous_infDist_pt s).continuousAt h).mono
      fun y hy => ramp_eq_one hδ (by linarith)
  rw [hev.fderiv_eq, fderiv_const_apply]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The derivative of the cutoff
$`\operatorname{ramp}(\delta, \delta, \operatorname{dist}(\cdot, s))` is at most
$`2 / \operatorname{dist}(x, s)`. -/
private theorem norm_fderiv_ramp_infDist_le {s : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : 0 < infDist x s) :
    ‖fderiv ℝ (fun y => ramp δ δ (infDist y s)) x‖ ≤ 2 / infDist x s := by
  rcases le_or_gt (infDist x s) (2 * δ) with h | h
  · refine (norm_fderiv_le_of_lipschitz ℝ
      ((lipschitzWith_ramp δ δ).comp (lipschitz_infDist_pt s))).trans ?_
    calc _ = δ⁻¹ := by simp [abs_of_pos hδ]
      _ ≤ 2 / infDist x s := by
        rw [le_div_iff₀ hx]
        field_simp
        linarith
  · rw [fderiv_ramp_infDist_eq_zero hδ h, norm_zero]
    positivity

/-- *The cutoff approximants.* For $`w \in W^{1,q}(\Omega)` on a bounded $`\Omega`, $`q < \infty`,
and the cutoff
$`\psi = \operatorname{ramp}(\delta, \delta, \operatorname{dist}(\cdot, \partial\Omega))`,
$`\delta > 0`, which vanishes within {lean}`δ` of $`\partial\Omega`, the product $`\psi w` is an
element of $`W^{1,q}_0(\Omega)` with weak gradient $`\psi \nabla w + w \nabla\psi`
({name}`TauCeti.W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith`). -/
private theorem W1p.exists_mem_w1p0Submodule_ramp_infDist_mul {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (hb : Bornology.IsBounded (Omega : Set E)) (w : W1p mu Omega q) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ u : W1p mu Omega q, u ∈ w1p0Submodule mu Omega q ∧
      W1p.value u =ᵐ[mu.restrict Omega]
        (fun x => ramp δ δ (infDist x (Omega : Set E)ᶜ) * W1p.value w x) ∧
      W1p.gradient u =ᵐ[mu.restrict Omega] (fun x => ramp δ δ (infDist x (Omega : Set E)ᶜ) •
        W1p.gradient w x +
          W1p.value w x • ∇ (fun y => ramp δ δ (infDist y (Omega : Set E)ᶜ)) x) := by
  obtain ⟨u, hu1, hu2⟩ := W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith
    (ψ := fun x => ramp δ δ (infDist x (Omega : Set E)ᶜ)) (M := 1)
    ((lipschitzWith_ramp δ δ).comp (lipschitz_infDist_pt _)).lipschitzOnWith
    (fun x _ => by rw [abs_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ _) w
  -- `ψ w` vanishes off the compact set `K = {x | δ ≤ dist(x, ∂Ω)} ⊆ Ω`.
  set K := {x | δ ≤ infDist x (Omega : Set E)ᶜ}
  have hKΩ : K ⊆ (Omega : Set E) := fun x hx =>
    by_contra fun hxΩ => (hδ.trans_le hx).ne' (infDist_zero_of_mem hxΩ)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (continuous_infDist_pt _)) (hb.subset hKΩ)
  refine ⟨u, W1p.mem_w1p0Submodule_of_isCompact hq hK hKΩ ?_, hu1, hu2⟩
  filter_upwards [hu1] with x hx hxK
  rw [hx, ramp_eq_zero hδ.le (not_le.1 hxK).le, zero_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
/-- Multiplying by the cutoffs
$`\psi_k = \operatorname{ramp}(\delta_k, \delta_k, \operatorname{dist}(\cdot, \partial\Omega))`,
$`0 < \delta_k \to 0`, converges in $`L^q(\Omega)`, $`q < \infty`: $`\psi_k f \to f`. -/
private theorem tendsto_eLpNorm_ramp_infDist_smul_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hne : ((Omega : Set E)ᶜ).Nonempty) {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) {q : ℝ≥0∞} (hq : q ≠ ∞) {f : E → F}
    (hf : MemLp f q (mu.restrict Omega)) :
    Tendsto (fun k => eLpNorm ((fun x => ramp (δ k) (δ k) (infDist x (Omega : Set E)ᶜ) • f x) - f)
      q (mu.restrict Omega)) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto (l := (atTop : Filter ℕ)) hq
    (Eventually.of_forall fun k =>
      ((continuous_ramp (δ k) (δ k)).comp (continuous_infDist_pt _)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable) hf (C := 1) (Eventually.of_forall fun k =>
        Eventually.of_forall fun x => ?_) ?_
  · rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := ramp_nonneg (δ k) (δ k) (infDist x (Omega : Set E)ᶜ)
    have h1 := ramp_le_one (δ k) (δ k) (infDist x (Omega : Set E)ᶜ)
    generalize ramp (δ k) (δ k) (infDist x (Omega : Set E)ᶜ) = t at h0 h1 ⊢
    rw [show t • f x - f x = (t - 1) • f x by rw [sub_smul, one_smul], norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact tendsto_const_nhds.congr'
      ((hδ.eventually (gt_mem_nhds (half_pos (Omega.isOpen.infDist_compl_pos hne hx)))).mono
        fun k hk => by dsimp only; rw [ramp_eq_one (hδ0 k) (by linarith), one_smul])

omit [mu.IsAddHaarMeasure] in
/-- Under the pointwise Hardy bound $`|f| \le C \operatorname{dist}(\cdot, \partial\Omega) M` with
$`M \in L^q(\Omega)`, $`q < \infty`, the terms $`f \nabla\psi_k` of the derivatives of the cutoff
products,
$`\psi_k = \operatorname{ramp}(\delta_k, \delta_k, \operatorname{dist}(\cdot, \partial\Omega))` with
$`0 < \delta_k \to 0`, tend to $`0` in $`L^q(\Omega)`: they are bounded by $`2 C M`, since
$`\|\nabla\psi_k\| \le 2 / \operatorname{dist}(\cdot, \partial\Omega)`, and vanish eventually at
each point of $`\Omega`. -/
private theorem tendsto_eLpNorm_smul_gradient_ramp_infDist (hne : ((Omega : Set E)ᶜ).Nonempty)
    {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (𝓝 0)) {q : ℝ≥0∞} (hq : q ≠ ∞)
    {f : E → ℝ} {M : E → ℝ≥0∞} (hM : MemLp M q (mu.restrict Omega))
    (hf : AEStronglyMeasurable f (mu.restrict Omega)) {C : ℝ≥0}
    (hfM : ∀ᵐ x ∂mu.restrict Omega,
      ‖f x‖ₑ ≤ C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) * M x) :
    Tendsto (fun k => eLpNorm (fun x => f x •
      ∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x) q (mu.restrict Omega)) atTop
      (𝓝 0) := by
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (l := (atTop : Filter ℕ)) hq (g := 0)
    (f := fun k x => f x • ∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x)
    (Eventually.of_forall fun k => hf.smul
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ _).aestronglyMeasurable)) hM (C := 2 * C)
    (Eventually.of_forall fun k => ?_) ?_
  · simpa only [sub_zero] using h
  · filter_upwards [hfM, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    have hd := Omega.isOpen.infDist_compl_pos hne hxΩ
    have hψd : ‖∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x‖ₑ ≤
        ENNReal.ofReal (2 / infDist x (Omega : Set E)ᶜ) := by
      rw [← ofReal_norm, _root_.gradient, LinearIsometryEquiv.norm_map]
      exact ENNReal.ofReal_le_ofReal (norm_fderiv_ramp_infDist_le (hδ0 k) hd)
    rw [Pi.zero_apply, sub_zero, eNorm_smul, eNorm_eq_self]
    calc ‖f x‖ₑ * ‖∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x‖ₑ
        ≤ C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) * M x *
            ENNReal.ofReal (2 / infDist x (Omega : Set E)ᶜ) := by gcongr
      _ = C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ * (2 / infDist x (Omega : Set E)ᶜ)) *
            M x := by
          rw [ENNReal.ofReal_mul hd.le]
          ring
      _ = ↑(2 * C) * M x := by
          rw [mul_div_cancel₀ _ hd.ne', ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_ofNat]
          ring
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact tendsto_const_nhds.congr'
      ((hδ.eventually (gt_mem_nhds (half_pos (Omega.isOpen.infDist_compl_pos hne hx)))).mono
        fun k hk => by
          dsimp only [Pi.zero_apply]
          rw [_root_.gradient, fderiv_ramp_infDist_eq_zero (hδ0 k) (by linarith), map_zero,
            smul_zero])

/-- *Gain of integrability up to the boundary for zero boundary values.* Let $`\Omega` be a bounded
open subset of a nontrivial finite-dimensional real inner product space whose complement has density
at least $`\theta > 0` at its points up to a scale $`r_0 > 0`:
$`\theta |B(z, r)| \le |B(z, r) \setminus \Omega|` for $`z \notin \Omega` and $`0 < r \le r_0`. If
$`v \in W^{1,p}_0(\Omega)` has its weak gradient in $`L^q(\Omega)`, $`q < \infty`, then {lean}`v` is
an element of $`W^{1,q}_0(\Omega)`.

Both the value and the boundary condition are recovered from the gradient. By the pointwise Hardy
inequality ({name}`TauCeti.W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction`),
$`|v| \le C \operatorname{dist}(\cdot, \partial\Omega) M(1_{\Omega} \|\nabla v\|)`, and the maximal
function is in $`L^q` for $`q > 1`. So $`v / \operatorname{dist}(\cdot, \partial\Omega)` lies in
$`L^q(\Omega)`, and the cutoffs $`\psi_k v`, with $`\psi_k = 0` within $`1 / (k + 1)` of
$`\partial\Omega`, $`\psi_k = 1` beyond $`2 / (k + 1)` and
$`\|\nabla\psi_k\| \le 2 / \operatorname{dist}(\cdot, \partial\Omega)`, are compactly supported in
$`\Omega` and converge to {lean}`v` in $`W^{1,q}(\Omega)`. For $`q = 1 \le p` the inclusion holds on
every set of finite measure ({name}`TauCeti.W1p.ofExponentLE_mem_w1p0Submodule`).

Some condition on the boundary is necessary: on the punctured disc $`B(0, 1) \setminus \{0\}` of
$`\mathbb{R}^2` a smooth function compactly supported in $`B(0, 1)` with value $`1` at $`0` lies in
$`W^{1,2}_0` but not in $`W^{1,q}_0` for $`q > 2`. Bounded Lipschitz domains satisfy the density
condition
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity")}`TauCeti.Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`).
-/
theorem W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff
    [Nontrivial E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hb : Bornology.IsBounded (Omega : Set E)) {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    {v : W1p mu Omega p} (hv : v ∈ w1p0Submodule mu Omega p)
    (hvq : MemLp (W1p.gradient v) q (mu.restrict Omega)) :
    ∃ u : W1p mu Omega q, u ∈ w1p0Submodule mu Omega q ∧
      W1p.value u =ᵐ[mu.restrict Omega] W1p.value v ∧
      W1p.gradient u =ᵐ[mu.restrict Omega] W1p.gradient v := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- For `q = 1 ≤ p` the inclusion `W^{1,p}_0(Ω) ⊆ W^{1,1}_0(Ω)` suffices.
  rcases (Fact.out : 1 ≤ q).eq_or_lt with hq1 | hq1
  · have hqp : q ≤ p := hq1 ▸ Fact.out
    exact ⟨W1p.ofExponentLE hqp v, W1p.ofExponentLE_mem_w1p0Submodule hqp hv,
      (W1p.coeFn_value_ofExponentLE hqp v).eventuallyEq,
      (W1p.coeFn_gradient_ofExponentLE hqp v).eventuallyEq⟩
  have hne : ((Omega : Set E)ᶜ).Nonempty := hb.nonempty_compl
  obtain ⟨D, hD⟩ := hb.exists_forall_infDist_compl_le
  obtain ⟨C, hMq, hH⟩ := W1p0.exists_memLp_maximalFunction_and_ae_enorm_value_le hb hθ hr₀
    hdens hq1 hq ⟨v, hv⟩ hvq
  -- By Hardy's inequality `v ∈ L^q(Ω)`, so `v ∈ W^{1,q}(Ω)`.
  have hval : MemLp (W1p.value v) q (mu.restrict Omega) := by
    refine hMq.of_eNorm_le_mul (c := C * D.toNNReal) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hH, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    calc ‖W1p.value v x‖ₑ
        ≤ C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) * maximalFunction mu
            ((Omega : Set E).indicator (W1p.gradient v)) x := hx
      _ ≤ C * D.toNNReal * maximalFunction mu
            ((Omega : Set E).indicator (W1p.gradient v)) x := by
          gcongr
          exact ENNReal.ofReal_le_coe.2 ((hD x hxΩ).trans D.le_coe_toNNReal)
      _ = ↑(C * D.toNNReal) * ‖maximalFunction mu
            ((Omega : Set E).indicator (W1p.gradient v)) x‖ₑ := by
          rw [eNorm_eq_self, ENNReal.coe_mul]
  obtain ⟨w, hw1, hw2⟩ := W1p.exists_value_gradient_ae_eq_of_memLp v hval hvq
  -- The cutoff products `ψₖ w ∈ W^{1,q}_0(Ω)`, `δₖ = 1 / (k + 1)`, converge to `w` in `W^{1,q}(Ω)`.
  have hδ0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose u hu0 hu1 hu2 using fun k : ℕ =>
    W1p.exists_mem_w1p0Submodule_ramp_infDist_mul hq hb w (hδ0 k)
  have htend : Tendsto u atTop (𝓝 w) := by
    rw [W1p.tendsto_iff_value_gradient, Lp.tendsto_Lp_iff_tendsto_eLpNorm',
      Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine ⟨(tendsto_eLpNorm_ramp_infDist_smul_sub hne hδ0 hδ hq (Lp.memLp (W1p.value w))).congr'
      (Eventually.of_forall fun k => eLpNorm_congr_ae ?_), ?_⟩
    · filter_upwards [hu1 k] with x hx
      simp only [Pi.sub_apply, hx, smul_eq_mul]
    have hA := tendsto_eLpNorm_ramp_infDist_smul_sub hne hδ0 hδ hq (Lp.memLp (W1p.gradient w))
    have hB := tendsto_eLpNorm_smul_gradient_ramp_infDist hne hδ0 hδ hq hMq
      (Lp.aestronglyMeasurable (W1p.value w)) (C := C) (by
        filter_upwards [hH, hw1] with x hx hx1 using hx1 ▸ hx)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hA.add hB) (fun _ => zero_le) (fun k => ?_)
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_add_le Fact.out)
    filter_upwards [hu2 k] with x hx
    simp only [Pi.sub_apply, Pi.add_apply, hx]
    abel
  exact ⟨w, (w1p0Submodule mu Omega q).isClosed.mem_of_tendsto htend (Eventually.of_forall hu0),
    hw1, hw2⟩

/-- *Zero boundary values do not depend on the exponent* under the exterior measure density
condition of
{name}`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`, in
particular on a bounded Lipschitz domain. Let $`1 \le q < \infty`. If $`u \in W^{1,q}(\Omega)` has
almost everywhere the value of some $`v \in W^{1,p}_0(\Omega)`, then $`u \in W^{1,q}_0(\Omega)`. For
$`q \le p` this holds on every open set of finite measure
({name}`TauCeti.W1p.ofExponentLE_mem_w1p0Submodule`); for $`p \le q` the weak gradient of {lean}`v`
is that of {lean}`u`, which lies in $`L^q(\Omega)`, and the gain of integrability of zero boundary
values applies. -/
theorem W1p.mem_w1p0Submodule_of_value_ae_eq_of_measureReal_ball_diff [Nontrivial E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hb : Bornology.IsBounded (Omega : Set E))
    {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    {u : W1p mu Omega q} {v : W1p mu Omega p} (hv : v ∈ w1p0Submodule mu Omega p)
    (huv : W1p.value v =ᵐ[mu.restrict Omega] W1p.value u) :
    u ∈ w1p0Submodule mu Omega q := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rcases le_total p q with hpq | hqp
  · -- Lowering the exponent of `u` gives `v`, so `∇v = ∇u ∈ L^q(Ω)`.
    obtain rfl : W1p.ofExponentLE hpq u = v := W1p.ext_value <| Lp.ext <| by
      rw [W1p.coeFn_value_ofExponentLE]
      exact huv.symm
    obtain ⟨w, hw0, hw1, -⟩ :=
      W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hq hb hθ hr₀ hdens
        hv (by rw [W1p.coeFn_gradient_ofExponentLE]; exact Lp.memLp _)
    obtain rfl : w = u := W1p.ext_value <| Lp.ext <| hw1.trans huv
    exact hw0
  · -- Lowering the exponent of `v` gives `u` itself.
    obtain rfl : W1p.ofExponentLE hqp v = u := W1p.ext_value <| Lp.ext <| by
      rw [W1p.coeFn_value_ofExponentLE]
      exact huv
    exact W1p.ofExponentLE_mem_w1p0Submodule hqp hv

end TauCeti
