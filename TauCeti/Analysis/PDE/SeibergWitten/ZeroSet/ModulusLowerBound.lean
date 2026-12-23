/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ConfinedLimit
public import TauCeti.Analysis.PDE.SeibergWitten.Rescaling.Compactness
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.BlowUp
import scripts.DocRoles

set_option doc.verso true

/-!
# The modulus of a large-parameter solution away from its zeros

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta u_1`, where $`u_0`
spans the canonical line and $`u_1` its complement, and $`Z` denotes the zero set of $`\alpha`. The
length scale is $`h = (2 r)^{-1/2}`. Taubes's zero localization says that for every threshold
$`\sigma < 1` there is a constant $`K` such that, once $`r` is large, every point with
$`|\alpha|^2 \le \sigma` lies within distance $`K h` of $`Z`. By the decay of the vacuum defect
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DecayLocalization")}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_div_sqrt_of_sq_le`)
this reduces to a lower bound on $`|\alpha|` for one threshold at the points at distance at least
$`\varrho h` from $`Z`, for a fixed $`\varrho > 0`. This file proves that lower bound in its
sequential form, by Taubes's blow-up argument, in a flat chart $`V`.

Let $`(b n, \alpha n 0 u_0 + \alpha n 1 u_1)` be solutions at parameters $`r n \to \infty`, blown up
by $`h n` about points $`x n` ({module}`TauCeti.Analysis.PDE.SeibergWitten.Rescaling`), and suppose
that $`\alpha n 0` has no zeros within distance $`\varrho h n` of $`x n`. Then $`\alpha n 0 (x n)`
does not tend to zero
({forward}`TauCeti.SeibergWitten.not_tendsto_zero_of_forall_mem_ball_ne_zero`). The argument runs as
follows.

* *Smooth limit.* Under uniform bounds on the derivatives of every order of the blown-up curvatures
  and spinor coefficients, a subsequence of the blown-up fields in radial gauge converges in every
  order to a smooth solution $`(b', \alpha')` of the unforced flat limiting equations
  ({name}`TauCeti.SeibergWitten.exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale`).
  The radial gauge has modulus one, so the moduli of the blown-up coefficients converge to those of
  $`\alpha'`. If the blown-up $`\alpha n 1` tend to zero, as Taubes's bound on $`\beta` gives, then
  $`\alpha' \cdot 1 = 0` and the limit is a flat pair $`(b', \alpha' \cdot 0 u_0)` for the canonical
  line alone.
* *Quadratic defect growth.* Taubes's quadratic upper bound $`E_r(B_{\sigma}) \le C \sigma^2` on the
  defect energy about $`x n` passes to the limit as
  $`\int_{B_R} (1 - |\alpha' \cdot 0|^2) \le 8 C (1 + 2 c_0^2) R^2` for every $`R \ge 1`
  ({name}`TauCeti.SeibergWitten.setIntegral_ball_one_sub_norm_sq_le_of_tendsto`).
* *No zero at the origin.* On the ball of radius $`\varrho` about the origin, $`\alpha' \cdot 0` is
  the locally uniform limit of the gauged blown-up coefficients, which have no zeros there. With the
  quadratic defect growth and the smoothness of $`b'`, Hurwitz's theorem for flat pairs excludes
  zeros of the limit on that ball
  ({name}`TauCeti.SeibergWitten.forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le`).
  If $`\alpha n 0 (x n) \to 0`, the limit would vanish at the origin.

Extracting a subsequence along which $`\alpha n 0 (x n) \to 0` turns this into the uniform form:
under the same hypotheses, $`|\alpha n 0 (x n)|^2` is eventually bounded below by a positive
constant ({forward}`TauCeti.SeibergWitten.exists_pos_eventually_le_norm_sq_of_ne_zero`).

*Uniform constants.* The constants are uniform over all solutions satisfying the hypotheses with
fixed bounds: given bounds on the derivatives of the blown-up fields, a common rate of decay for the
blown-up forcing and $`\beta`, and the defect constants, there are $`\theta > 0` and $`r_0` such
that $`|\alpha 0 x|^2 \ge \theta` for every such solution at a parameter $`r \ge r_0` and every
point $`x` at distance at least $`\varrho h` from the zeros of $`\alpha 0`
({forward}`TauCeti.SeibergWitten.exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero`).
Otherwise solutions at parameters $`r n \ge n` with $`|\alpha n 0 (x n)|^2 < 1 / (n + 1)` would
contradict the sequential statement.

The analytic inputs, namely the derivative bounds of the blown-up fields, the decay of the
blown-up $`\beta` and the quadratic defect bound, are hypotheses, as in the other files on the zero
set.

## Main results

* {forward}`TauCeti.SeibergWitten.not_tendsto_zero_of_forall_mem_ball_ne_zero`: along
  large-parameter solutions whose canonical-line coefficient has no zeros within distance
  $`\varrho h` of the points $`x n`, the coefficient at $`x n` does not tend to zero.
* {forward}`TauCeti.SeibergWitten.exists_pos_eventually_le_norm_sq_of_ne_zero`: under the same
  hypotheses, $`|\alpha n 0 (x n)|^2` is eventually bounded below by a positive constant.
* {forward}`TauCeti.SeibergWitten.exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero`: the
  lower bound with constants $`\theta` and $`r_0` uniform over all solutions satisfying the
  hypotheses with fixed bounds.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Propositions 4.2 and 4.4).
-/

public section

open CliffordAlgebra Filter Metric Module MeasureTheory Set
open scoped Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A blown-up coefficient in radial gauge is continuous, and it has no zeros on the ball of radius
{lean}`ϱ` about the origin when the coefficient has none within distance $`\varrho h` of the centre.
-/
private theorem continuousOn_radialGauge_mul_and_ne_zero {b : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {a : V → ℂ} {x : V} {h ϱ : ℝ} (hh : 0 < h) (hb : Continuous b) (ha : Continuous a)
    (hzero : ∀ y ∈ ball x (ϱ * h), a y ≠ 0) :
    ContinuousOn (fun z ↦ radialGauge 0 (fun z ↦ h • b (x + h • z)) z * a (x + h • z))
        (ball 0 ϱ) ∧
      ∀ z ∈ ball (0 : V) ϱ, radialGauge 0 (fun z ↦ h • b (x + h • z)) z * a (x + h • z) ≠ 0 := by
  have hdil : Continuous fun z : V ↦ x + h • z :=
    continuous_const.add (continuous_const.smul continuous_id)
  have hB : ContDiff ℝ 0 fun z ↦ h • b (x + h • z) :=
    contDiff_zero.2 ((hb.comp hdil).const_smul h)
  refine ⟨((contDiff_radialGauge 0 hB).continuous.mul (ha.comp hdil)).continuousOn,
    fun z hz ↦ mul_ne_zero (by simp [← norm_ne_zero_iff, norm_radialGauge]) (hzero _ ?_)⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
    mul_comm]
  exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) hh

variable [Fact (finrank ℝ V = 4)]

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalRealModulusLowerBound : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {w : Fin 2 → positiveHalfSpinors o ρ}
  (hw : cliffordProjection o ρ J.kahlerForm (w 0) = w 0) (hw₁ : ‖w 0‖ = 1)

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ in
/-- *Large-parameter solutions do not vanish in the limit away from their zeros.* Let {lean}`e` be a
positively oriented unitary frame of {lean}`V`, $`J e_0 = e_1` and $`J e_2 = e_3`, and let
$`w 0 = u_0` be a unit spinor of the canonical line and $`w 1 = u_1` any spinor. Let
$`(b n, \sum_j \alpha_{nj} w_j)` be smooth fields on {lean}`V`, with $`h n > 0`,
$`h(n)^2 \cdot r(n) = 1 / 2` and $`r n \to \infty`. Suppose that

* the hypotheses of the smooth compactness theorem
  {name}`exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale` hold for the
  blow-ups by $`h n` about $`x n`, with symplectic form $`\omega` equal to
  {name}`AlmostComplexStructure.kahlerForm` of $`J`: the large-parameter equations with vanishing
  blown-up forcing, and bounds on the derivatives of every order of the blown-up fields on every
  ball;
* the blown-up coefficients $`\alpha n 1 (x n + h n \cdot z)` of $`u_1` tend to zero at every $`z`;
* the defect energy satisfies Taubes's quadratic bound $`E_{r n}(B_{\sigma}(x n)) \le C \sigma^2`
  for $`c_0 / \sqrt{r n} \le \sigma \le \sigma_0`, for all large $`n`;
* for all large $`n`, the coefficient $`\alpha n 0` of $`u_0` has no zeros within distance
  $`\varrho h n` of $`x n`, for some $`\varrho > 0`.

Then $`\alpha n 0 (x n)` does not tend to zero. -/
theorem not_tendsto_zero_of_forall_mem_ball_ne_zero [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure]
    {h r : ℕ → ℝ} {x : ℕ → V} {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → Fin 2 → V → ℂ}
    {η : ℕ → V → ⋀[ℝ]^2 V} {C c₀ σ₀ ϱ : ℝ}
    (hh : ∀ n, 0 < h n) (hr : ∀ n, h n ^ 2 * r n = 1 / 2) (hrt : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) (hα : ∀ n j, ContDiff ℝ (⊤ : ℕ∞) (α n j))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ m R, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ n j, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C)
    (hβ : ∀ z, Tendsto (fun n ↦ α n 1 (x n + h n • z)) atTop (𝓝 0))
    (hC : 0 ≤ C) (hσ₀ : 0 < σ₀)
    (hbound : ∀ᶠ n in atTop, ∀ σ, c₀ / √(r n) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r n) (α n 0) (α n 1) (closedBall (x n) σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    (hϱ : 0 < ϱ) (hzero : ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (ϱ * h n), α n 0 y ≠ 0) :
    ¬ Tendsto (fun n ↦ α n 0 (x n)) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨ψ, hψ, b', α', hb', hα', -, hconvα, hflat⟩ :=
    exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale hkl (⇑e) w
      J.kahlerForm hr hb hα hD hF hη hFb hcov
  set F : ℕ → V → Fin 2 → ℂ := fun n z j ↦ radialGauge 0 (fun z ↦ h (ψ n) • b (ψ n)
    (x (ψ n) + h (ψ n) • z)) z * α (ψ n) j (x (ψ n) + h (ψ n) • z)
  -- The gauged blown-up coefficients converge locally uniformly to `α'`; the gauge has modulus one.
  have hconv : TendstoLocallyUniformly F α' atTop := by
    have := (continuousMultilinearCurryFin0 ℝ V (Fin 2 → ℂ)).isometry.uniformContinuous
      |>.comp_tendstoLocallyUniformly (hconvα 0)
    simpa only [Function.comp_def, continuousMultilinearCurryFin0_apply,
      iteratedFDeriv_zero_apply] using this
  have hpt (z : V) (j : Fin 2) : Tendsto (fun n ↦ F n z j) atTop (𝓝 (α' z j)) :=
    ((continuous_apply j).tendsto _).comp
      ((tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ z))
  have hptn (z : V) (j : Fin 2) :
      Tendsto (fun n ↦ ‖α (ψ n) j (x (ψ n) + h (ψ n) • z)‖) atTop (𝓝 ‖α' z j‖) := by
    simpa only [F, norm_mul, norm_radialGauge, one_mul] using (hpt z j).norm
  -- The coefficient of `u₁` vanishes in the limit, and that of `u₀` vanishes at the origin.
  have hβ' (z : V) : Tendsto (fun n ↦ ‖α (ψ n) 1 (x (ψ n) + h (ψ n) • z)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero] using ((hβ z).comp hψ.tendsto_atTop).norm
  have hα'1 (z : V) : α' z 1 = 0 := norm_eq_zero.1 (tendsto_nhds_unique (hptn z 1) (hβ' z))
  have hα'00 : α' 0 0 = 0 := by
    refine norm_eq_zero.1 (tendsto_nhds_unique (hptn 0 0) ?_)
    simpa only [Function.comp_apply, smul_zero, add_zero, norm_zero] using
      (hlim.comp hψ.tendsto_atTop).norm
  -- The limit is a flat pair for the canonical line alone.
  have hflat' := sum_covariantDeriv_smul_eq_zero_and_add_hodgeStar_eq_of_forall_apply_one_eq_zero
    hkl hα'1 hflat
  -- The defect of the limit grows at most quadratically.
  have hCR (R : ℝ) (hR : 1 ≤ R) :
      ∫ z in ball (0 : V) R, (1 - ‖α' z 0‖ ^ 2) ∂μ ≤ 8 * C * (1 + 2 * c₀ ^ 2) * R ^ 2 :=
    setIntegral_ball_one_sub_norm_sq_le_of_tendsto (Fact.out : finrank ℝ V = 4) hC hσ₀ hR
      (fun n ↦ hh (ψ n)) (fun n ↦ hr (ψ n)) (hrt.comp hψ.tendsto_atTop)
      (fun n ↦ (hα (ψ n) 0).continuous.aestronglyMeasurable)
      (fun n ↦ (hα (ψ n) 1).continuous.aestronglyMeasurable) (fun z _ ↦ hptn z 0)
      (fun z _ ↦ hβ' z) (by
        filter_upwards [hψ.tendsto_atTop.eventually hbound] with n hn
        simpa only [smul_zero, add_zero] using hn)
  -- The gauged coefficients of `u₀` are continuous and have no zeros on the ball of radius `ϱ`.
  have hFU : ∃ᶠ n in atTop,
      ContinuousOn (fun z ↦ F n z 0) (ball 0 ϱ) ∧ ∀ z ∈ ball (0 : V) ϱ, F n z 0 ≠ 0 :=
    Eventually.frequently <| (hψ.tendsto_atTop.eventually hzero).mono fun n hn ↦
      continuousOn_radialGauge_mul_and_ne_zero (hh (ψ n)) (hb (ψ n)).continuous
        (hα (ψ n) 0).continuous hn
  -- Hurwitz's theorem for flat pairs: the limit has no zeros on that ball.
  refine forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le hkl he h₀ h₂₃ hQ h₂
    hρ hw hw₁ (μ := μ) hb' (fun z ↦ differentiableAt_pi.1 (hα'.differentiable (by simp) z) 0)
    hflat'.1 hflat'.2 hCR isOpen_ball (F := fun n z ↦ F n z 0) ?_
    hFU 0 (mem_ball_self hϱ) hα'00
  exact ((Pi.uniformContinuous_proj _ 0).comp_tendstoLocallyUniformly hconv)
    |>.tendstoLocallyUniformlyOn


include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ in
/-- *The canonical-line coefficient is bounded below away from its zeros.* Under the hypotheses of
{name}`not_tendsto_zero_of_forall_mem_ball_ne_zero`, with the blown-up coefficients of $`u_1`
tending to zero in modulus, $`|\alpha n 0 (x n)|^2` is eventually bounded below by a positive
constant. -/
theorem exists_pos_eventually_le_norm_sq_of_ne_zero [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure]
    {h r : ℕ → ℝ} {x : ℕ → V} {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → Fin 2 → V → ℂ}
    {η : ℕ → V → ⋀[ℝ]^2 V} {C c₀ σ₀ ϱ : ℝ}
    (hh : ∀ n, 0 < h n) (hr : ∀ n, h n ^ 2 * r n = 1 / 2) (hrt : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) (hα : ∀ n j, ContDiff ℝ (⊤ : ℕ∞) (α n j))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ m R, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ n j, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C)
    (hβ : ∀ z, Tendsto (fun n ↦ ‖α n 1 (x n + h n • z)‖) atTop (𝓝 0))
    (hC : 0 ≤ C) (hσ₀ : 0 < σ₀)
    (hbound : ∀ᶠ n in atTop, ∀ σ, c₀ / √(r n) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r n) (α n 0) (α n 1) (closedBall (x n) σ) ≤ ENNReal.ofReal (C * σ ^ 2))
    (hϱ : 0 < ϱ) (hzero : ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (ϱ * h n), α n 0 y ≠ 0) :
    ∃ θ > 0, ∀ᶠ n in atTop, θ ≤ ‖α n 0 (x n)‖ ^ 2 := by
  by_contra! H
  -- Along a subsequence `ψ`, the coefficient at the centres tends to zero.
  obtain ⟨ψ, hψ, hψα⟩ := extraction_forall_of_frequently
    (P := fun m n ↦ ‖α n 0 (x n)‖ < 1 / (m + 1)) fun m ↦ (H _ (by positivity)).mono
      fun n hn ↦ lt_of_pow_lt_pow_left₀ 2 (by positivity) hn
  have hψ' := hψ.tendsto_atTop
  refine not_tendsto_zero_of_forall_mem_ball_ne_zero hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ (μ := μ)
    (h := h ∘ ψ) (r := r ∘ ψ) (x := x ∘ ψ) (b := b ∘ ψ) (α := α ∘ ψ) (η := η ∘ ψ)
    (fun n ↦ hh (ψ n)) (fun n ↦ hr (ψ n)) (hrt.comp hψ') (fun n ↦ hb (ψ n))
    (fun n j ↦ hα (ψ n) j) (fun y ↦ hψ'.eventually (hD y)) (fun y ↦ hψ'.eventually (hF y))
    (fun y ↦ (hη y).comp hψ') (fun m R ↦ (hFb m R).imp fun _ hA n ↦ hA (ψ n))
    (fun m R ↦ (hcov m R).imp fun _ hC n ↦ hC (ψ n))
    (fun z ↦ tendsto_zero_iff_norm_tendsto_zero.2 ((hβ z).comp hψ')) hC hσ₀
    (hψ'.eventually hbound) hϱ (hψ'.eventually hzero) ?_
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (hψα n).le) tendsto_one_div_add_atTop_nhds_zero_nat

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ in
/-- *A uniform lower bound on the canonical-line coefficient away from its zeros.* Fix bounds
$`A m R` and $`B m R` on the derivatives of order $`m` of the blown-up curvatures and spinor
coefficients on the ball of radius $`R`, a common rate $`\varepsilon z r \to 0` for the decay of the
blown-up forcing and of the coefficient of $`u_1` at each blown-up point $`z`, Taubes's quadratic
defect constants {lean}`C`, {lean}`c₀`, {lean}`σ₀`, and a radius $`\varrho > 0`. There are
$`\theta > 0` and $`r_0` with the following property. Let $`(b, \alpha 0 u_0 + \alpha 1 u_1)` be a
smooth solution of the large-parameter equations with forcing $`\eta` at a parameter $`r \ge r_0`,
$`h > 0` with $`h^2 \cdot r = 1 / 2`, and $`x` a point such that, blown up by $`h` about $`x`,

* the curvature and the spinor coefficients have their derivatives of order $`m` on the ball of
  radius $`R` bounded by $`A m R` and $`B m R`;
* the forcing $`h^2 \eta` and the coefficient $`\alpha 1` are bounded at each blown-up point $`z` by
  $`\varepsilon z r`;
* the defect energy satisfies $`E_r(B_{\sigma}(x)) \le C \sigma^2` for
  $`c_0 / \sqrt{r} \le \sigma \le \sigma_0`;
* the coefficient $`\alpha 0` has no zeros within distance $`\varrho h` of $`x`.

Then $`\theta \le |\alpha 0 x|^2`. This is the uniform form of
{name}`exists_pos_eventually_le_norm_sq_of_ne_zero`: the constants $`\theta` and $`r_0` depend only
on the bounds, not on the solution or the point. -/
theorem exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (A B : ℕ → ℝ → ℝ) {ε : V → ℝ → ℝ}
    (hε : ∀ z, Tendsto (ε z) atTop (𝓝 0)) {C c₀ σ₀ ϱ : ℝ} (hσ₀ : 0 < σ₀) (hϱ : 0 < ϱ) :
    ∃ θ > 0, ∃ r₀, ∀ {h r : ℝ} {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ}
      {η : V → ⋀[ℝ]^2 V} {x : V}, 0 < h → h ^ 2 * r = 1 / 2 → r₀ ≤ r →
      ContDiff ℝ (⊤ : ℕ∞) b → (∀ j, ContDiff ℝ (⊤ : ℕ∞) (α j)) →
      (∀ y, ∑ i, ∑ j, covariantDeriv b (α j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0) →
      (∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√r : ℝ) : ℂ) • ∑ j, α j y • w j) : ⋀[ℝ]^2 V) - η y) →
      (∀ z, ‖h ^ 2 • η (x + h • z)‖ ≤ ε z r) →
      (∀ m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h • b (x + h • z)) z‖ ≤ A m R) →
      (∀ m R j, ∀ z ∈ ball (0 : V) R,
        ‖iteratedCovariantDeriv (fun z ↦ h • b (x + h • z)) (fun z ↦ α j (x + h • z)) m z‖ ≤
          B m R) →
      (∀ z, ‖α 1 (x + h • z)‖ ≤ ε z r) →
      (∀ σ, c₀ / √r ≤ σ → σ ≤ σ₀ →
        defectMeasure μ r (α 0) (α 1) (closedBall x σ) ≤ ENNReal.ofReal (C * σ ^ 2)) →
      (∀ y ∈ ball x (ϱ * h), α 0 y ≠ 0) →
      θ ≤ ‖α 0 x‖ ^ 2 := by
  by_contra! H
  -- Otherwise there are solutions at parameters `r n ≥ n` with `|α n 0 (x n)|² < 1 / (n + 1)`.
  choose h r b α η x hh hr hrn hb hα hD hF hη hFb hcov hβ hbound hzero hlt using
    fun n : ℕ ↦ H (1 / (n + 1)) (by positivity) n
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono hrn tendsto_natCast_atTop_atTop
  have hεr (z : V) : Tendsto (fun n ↦ ε z (r n)) atTop (𝓝 0) := (hε z).comp hrt
  -- The sequential lower bound applies to these solutions.
  obtain ⟨θ, hθ, hθn⟩ := exists_pos_eventually_le_norm_sq_of_ne_zero hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁
    (μ := μ) hh hr hrt hb hα (fun y ↦ .of_forall fun n ↦ hD n _)
    (fun y ↦ .of_forall fun n ↦ hF n _) (fun z ↦ squeeze_zero_norm (fun n ↦ hη n z) (hεr z))
    (fun m R ↦ ⟨A m R, fun n ↦ hFb n m R⟩) (fun m R ↦ ⟨B m R, fun n j ↦ hcov n m R j⟩)
    (fun z ↦ squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hβ n z) (hεr z)) (le_max_right C 0)
    hσ₀ (.of_forall fun n s hs₁ hs₂ ↦ (hbound n s hs₁ hs₂).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left C 0))) hϱ (.of_forall hzero)
  -- It contradicts `|α n 0 (x n)|² < 1 / (n + 1) → 0`.
  obtain ⟨n, hn, hθn'⟩ := ((tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 θ hθ
    |>.and hθn).exists
  exact (hθn'.trans_lt (hlt n)).not_gt hn

end TauCeti.SeibergWitten
