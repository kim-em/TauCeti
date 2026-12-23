/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
public import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.ScreenedDecay
public import TauCeti.Analysis.PDE.SeibergWitten.NormSqGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential decay of the vacuum defect where the spinor is not small

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta` and vacuum defect
$`w_+ = \max(1 - |\alpha|^2, 0)`. Away from the zeros of $`\alpha` the solution is exponentially
close to the vacuum on the length scale $`h = (2 r)^{-1/2}`. This file proves the decay mechanism
behind that statement, in a flat chart: on a ball of radius $`R` on which $`|\alpha|^2 \ge \theta`,
the vacuum defect at the centre is

$`1 - |\alpha(z)|^2 \le 1216 C^2 / (\theta^3 r) + 2 \log \theta^{-1} e^{2n/3} \exp(-\sqrt{\theta r} R / 4)`

({forward}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp`), with $`n` the dimension of the
chart and $`C` the constant of Taubes's coarse bounds.

The function that decays is $`u = -\log |\alpha|^2`, not $`1 - |\alpha|^2`. The projected
Weitzenböck equation
$`\nabla^*\nabla\alpha = (r / 4) (1 - |\alpha|^2 - |\beta|^2) \alpha + \mathfrak{a}` gives

$`\Delta |\alpha|^2 / 2 = |\nabla_a \alpha|^2 - (r / 4) (1 - |\alpha|^2 - |\beta|^2) |\alpha|^2 - \operatorname{Re} \langle \mathfrak{a}, \alpha \rangle`,

whose gradient term $`|\nabla_a \alpha|^2`, of size $`r w_+`, has the wrong sign for a maximum
principle. Taking the logarithm adds $`|\nabla |\alpha|^2|^2 / |\alpha|^4`, and for a complex-linear
$`\nabla_a \alpha` the identity $`|\nabla |\alpha|^2|^2 = 2 |\alpha|^2 |\nabla_a \alpha|^2` cancels
it exactly: then $`\Delta \log |\alpha|^2` sees only the curvature, as for the vortex equations. In
general the defect is controlled by the $`J`-antilinear part $`\bar\partial_a \alpha`
({name}`TauCeti.SeibergWitten.covariantDBar`): for every $`\varepsilon > 0`,

$`2 |\alpha|^2 ((1 - \varepsilon) |\nabla_a \alpha|^2 - (2 + 18 / \varepsilon) |\bar\partial_a \alpha|^2) \le |\nabla |\alpha|^2|^2`

with Hilbert–Schmidt norms over an orthonormal basis
({name}`TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`, in
{module}`TauCeti.Analysis.PDE.SeibergWitten.NormSqGradient`). The Laplacian of the logarithm is
{name}`ContDiffAt.laplacian_log`.

With $`\varepsilon = \theta / (8 C)`, the coarse bounds $`|\beta|^2 \le (C / r) w_+ + C / r^2`,
$`|\nabla_a \alpha|^2 + r |\nabla\beta|^2 \le C r w_+ + C`, $`|\alpha|^2 \le 1 + C / r` and
$`|\bar\partial_a \alpha|^2 \le C` absorb every error into a quarter of the potential
$`(r / 2) w_+`, and $`1 - |\alpha|^2 \ge |\alpha|^2 u \ge \theta u` turns the rest into the screened
inequality $`\Delta u \ge (\theta r / 4) u - 304 C^2 / \theta^2` on the ball. The interior decay
estimate for subsolutions of $`-\Delta + c^2`
({name}`TauCeti.le_div_sq_add_two_mul_mul_exp_of_mul_sub_le_laplacian`), with $`c^2 = \theta r / 4`,
and $`1 - |\alpha|^2 \le u` conclude.

On a manifold the estimate is read in a chart, where the Laplace–Beltrami operator of the metric
$`g` is the operator in non-divergence form
$`L = \sum_{ij} A^{ij} \partial_i\partial_j + \partial_v` with $`A = g^{-1}` and the drift
$`v = -g^{ij} \Gamma^k_{ij}`, and $`|\nabla |\alpha|^2|^2` is
$`\sum_{ij} A^{ij} \partial_i|\alpha|^2 \, \partial_j|\alpha|^2`. The pointwise inequality is the
same, since $`L(\log s) = L s / s - \sum_{ij} A^{ij} \partial_i s \, \partial_j s / s^2`
({name}`TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_log`), and the decay estimate for screened
subsolutions in non-divergence form
({name}`TauCeti.PDE.le_div_sq_add_exp_mul_mul_exp_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv`)
replaces the flat one. With $`0 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`\|v\| \le B` on the
ball, the vacuum defect at the centre is

$`1 - |\alpha(x)|^2 \le 1216 C^2 / (\theta^3 r) + e^{n/8} \log \theta^{-1} \exp(-\theta r R / (8 (\sqrt{\theta r} \sqrt{\Lambda} + B)))`

({forward}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_exp_mul_mul_exp`), whose rate is again a
multiple of $`R / h` for large $`r`, the multiple depending on the metric only through $`\Lambda`
and $`B`.

The analytic inputs are hypotheses, in the form in which Taubes's coarse bounds are stated
elsewhere: the projected Weitzenböck equation is used in the direction opposite to
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.PointwiseBounds")}`TauCeti.SeibergWitten.norm_sq_add_norm_sq_le_one_add_div`,
the bound on $`\beta` is the conclusion of
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.PointwiseBounds")}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_add_div_sq`,
and the lower bound $`|\alpha|^2 \ge \theta` on the ball is assumed. The estimates are the decay
mechanism behind the off-zero bound taken as a hypothesis by
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Localization")}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_of_le`.
Combined with a lower bound on $`|\alpha|` at distance at least a fixed multiple of $`h` from the
zeros of $`\alpha`, they give that bound for a family of solutions in a flat chart
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization")}`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`);
the hypotheses still have to be derived in a chart from an actual solution on the manifold.

## Main results

* {forward}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp`: exponential decay of the vacuum
  defect on balls of a flat chart where $`|\alpha|^2 \ge \theta`.
* {forward}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_exp_mul_mul_exp`: the same in a chart of a
  curved metric, for the Laplace–Beltrami operator in non-divergence form.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III (exponential decay of vortices through $`\log |\alpha|^2`).
-/

public section

open InnerProductSpace Laplacian Metric
open scoped Gradient

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### $`-\log |\alpha|^2` is a screened subsolution where $`|\alpha|` is bounded below -/

/-- A real number with $`t^2 \le 2 C`, $`C \ge 1`, satisfies $`|t| \le 2 C`. -/
private theorem abs_le_two_mul_of_sq_le {t C : ℝ} (hC : 1 ≤ C) (ht : t ^ 2 ≤ 2 * C) :
    |t| ≤ 2 * C :=
  abs_le.mpr (abs_le_of_sq_le_sq' (ht.trans (by nlinarith)) (by linarith))

/-- Where $`\theta \le s \le 1 + C / r`, the potential term $`(r / 2) (1 - s)`, after absorbing a
quarter of the vacuum defect $`w_+ = \max (1 - s) 0`, dominates $`(\theta r / 4) (-\log s)` up to
$`C / 2`. -/
private theorem mul_neg_log_sub_le {s r w θ C : ℝ} (hr0 : 0 < r) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hθs : θ ≤ s) (hw : w = max (1 - s) 0) (hup : s ≤ 1 + C / r) :
    θ * r / 4 * -Real.log s - C / 2 ≤ r / 2 * (1 - s) - r * w / 4 := by
  have hs : 0 < s := hθ.trans_le hθs
  rcases le_or_gt s 1 with hs1 | hs1
  · have hw' : w = 1 - s := hw ▸ max_eq_left (by linarith)
    have hl : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.le hs1)
    -- `s (-log s) ≤ 1 - s` is `log s ≥ 1 - 1 / s`.
    have hsl : s * -Real.log s ≤ 1 - s := by
      have h := Real.one_sub_inv_le_log_of_pos hs
      have h' : s * (1 - s⁻¹) = s - 1 := by field_simp
      nlinarith
    have h := (mul_le_mul_of_nonneg_right hθs hl).trans hsl
    rw [hw']
    nlinarith
  · have hw' : w = 0 := hw ▸ max_eq_right (by linarith)
    have hl : Real.log s > 0 := Real.log_pos hs1
    have hup' : r * (s - 1) ≤ C := by
      have := mul_le_mul_of_nonneg_left (show s - 1 ≤ C / r by linarith) hr0.le
      rwa [mul_div_cancel₀ _ hr0.ne'] at this
    rw [hw']
    nlinarith [mul_pos (mul_pos hθ hr0) hl]

/-- The error from $`\nabla_a \alpha`: with $`\varepsilon = \theta / (8 C)` and
$`|\nabla_a \alpha|^2 \le C r w_+ + C`, $`2 \varepsilon |\nabla_a \alpha|^2 \le s (r w_+ + 1) / 4`
wherever $`\theta \le s`. -/
private theorem two_mul_mul_sq_le {da ε θ C r w s : ℝ} (hC0 : 0 < C) (hθ : 0 ≤ θ)
    (hε : ε = θ / (8 * C)) (hθs : θ ≤ s) (hr0 : 0 < r) (hw0 : 0 ≤ w)
    (hda : da ^ 2 ≤ C * r * w + C) :
    2 * ε * da ^ 2 ≤ s * ((r * w + 1) / 4) := by
  have hε0 : 0 ≤ ε := hε ▸ by positivity
  calc 2 * ε * da ^ 2 ≤ 2 * ε * (C * r * w + C) := by gcongr
    _ = θ * ((r * w + 1) / 4) := by rw [hε]; field_simp; ring
    _ ≤ s * ((r * w + 1) / 4) := by gcongr

/-- For $`C \ge 1` and $`0 < \theta \le 1`, $`C \le C^2 / \theta^k`. -/
private theorem le_sq_div_pow {C θ : ℝ} (k : ℕ) (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    C ≤ C ^ 2 / θ ^ k := by
  rw [le_div_iff₀ (pow_pos hθ k)]
  calc C * θ ^ k ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ1) (by linarith)
    _ ≤ C ^ 2 := by nlinarith

/-- The error from $`\bar\partial_a \alpha`: with $`\varepsilon = \theta / (8 C)`,
$`|\bar\partial_a \alpha|^2 \le C`, $`C \ge 1` and $`\theta \le 1`,
$`2 (2 + 18 / \varepsilon) |\bar\partial_a \alpha|^2 \le s \cdot 292 C^2 / \theta^2` wherever
$`\theta \le s`. -/
private theorem two_mul_two_add_div_mul_sq_le {q ε θ C s : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hε : ε = θ / (8 * C)) (hθs : θ ≤ s) (hq : q ^ 2 ≤ C) :
    2 * (2 + 18 / ε) * q ^ 2 ≤ s * (292 * C ^ 2 / θ ^ 2) := by
  have hK : 2 + 18 / ε = 2 + 144 * C / θ := by
    rw [hε]
    field_simp
    ring
  rw [hK]
  have e1 : 2 * (2 + 144 * C / θ) * q ^ 2 ≤ 2 * (2 + 144 * C / θ) * C :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have e2 : 2 * (2 + 144 * C / θ) * C = 4 * C + 288 * (C ^ 2 / θ) := by ring
  have e3 : C ≤ C ^ 2 / θ := by simpa using le_sq_div_pow 1 hC hθ hθ1
  have e4 : θ * (292 * C ^ 2 / θ ^ 2) ≤ s * (292 * C ^ 2 / θ ^ 2) :=
    mul_le_mul_of_nonneg_right hθs (by positivity)
  have e5 : θ * (292 * C ^ 2 / θ ^ 2) = 292 * (C ^ 2 / θ) := by
    field_simp
  linarith

/-- The error from the zeroth-order terms of the Weitzenböck equation: with
$`|\nabla\beta| \le 2 C`, $`|\beta| \le 2 C` and $`\theta \le |\alpha|`,
$`2 C \alpha (|\nabla\beta| + \alpha + |\beta|) \le |\alpha|^2 (2 C + 8 C^2 / \theta)`. -/
private theorem two_mul_mul_add_add_le {a b db C θ : ℝ} (hC0 : 0 < C) (hθ : 0 < θ)
    (ha : θ ≤ |a|) (hdb : |db| ≤ 2 * C) (hb : |b| ≤ 2 * C) :
    2 * C * a * (db + a + b) ≤ a ^ 2 * (2 * C + 8 * C ^ 2 / θ) := by
  have ha0 : 0 < |a| := hθ.trans_le ha
  have h1 : a * db + a * b ≤ |a| * (4 * C) := by
    have : a * db + a * b ≤ |a| * (|db| + |b|) := by
      rw [mul_add, ← abs_mul, ← abs_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) ha0.le)
  -- `|a| = |a|² / |a| ≤ |a|² / θ`.
  have h2 : |a| * (4 * C) ≤ a ^ 2 * (4 * C / θ) := by
    rw [← sq_abs, mul_div_assoc', le_div_iff₀ hθ]
    have := mul_le_mul_of_nonneg_left ha (mul_nonneg ha0.le (by positivity : (0 : ℝ) ≤ 4 * C))
    nlinarith
  calc 2 * C * a * (db + a + b) = 2 * C * (a * db + a * b) + 2 * C * a ^ 2 := by ring
    _ ≤ 2 * C * (a ^ 2 * (4 * C / θ)) + 2 * C * a ^ 2 := by gcongr; exact h1.trans h2
    _ = a ^ 2 * (2 * C + 8 * C ^ 2 / θ) := by ring

/-- The constants collected in the pointwise inequality: for $`C \ge 1` and $`0 < \theta \le 1`,
$`1 / 4 + C + 292 C^2 / \theta^2 + 2 C + 8 C^2 / \theta + C / 2 \le 304 C^2 / \theta^2`. -/
private theorem const_le {C θ : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    1 / 4 + C + 292 * C ^ 2 / θ ^ 2 + (2 * C + 8 * C ^ 2 / θ) + C / 2 ≤ 304 * C ^ 2 / θ ^ 2 := by
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  have hCθ : C ≤ C ^ 2 / θ ^ 2 := le_sq_div_pow 2 hC hθ hθ1
  have h8 : 8 * C ^ 2 / θ ≤ 8 * C ^ 2 / θ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hθ2
  have e : 304 * C ^ 2 / θ ^ 2 = 292 * C ^ 2 / θ ^ 2 + 8 * C ^ 2 / θ ^ 2 + 4 * (C ^ 2 / θ ^ 2) := by
    ring
  linarith

/-- Dividing the gradient inequality by $`|\alpha|^4` and the projected Weitzenböck equation by
$`|\alpha|^2` gives
$`\Delta (-\log |\alpha|^2) \ge (r / 2) (1 - |\alpha|^2 - |\beta|^2) - N / |\alpha|^2`, where $`N`
collects the error terms of $`\nabla_a \alpha`, $`\bar\partial_a \alpha` and of the zeroth-order
terms. -/
private theorem sub_sub_div_le_div_sub_div {a b da db q L G r C ε : ℝ} (hs : 0 < a ^ 2)
    (hW : -(C * a * (db + a + b)) ≤ -L / 2 + da ^ 2 + r / 4 * (a ^ 2 + b ^ 2 - 1) * a ^ 2)
    (hG : 2 * a ^ 2 * ((1 - ε) * da ^ 2 - (2 + 18 / ε) * q ^ 2) ≤ G) :
    r / 2 * (1 - a ^ 2) - r / 2 * b ^ 2 -
        (2 * ε * da ^ 2 + 2 * (2 + 18 / ε) * q ^ 2 + 2 * C * a * (db + a + b)) / a ^ 2 ≤
      G / (a ^ 2) ^ 2 - L / a ^ 2 := by
  have hGs : 2 * ((1 - ε) * da ^ 2 - (2 + 18 / ε) * q ^ 2) / a ^ 2 ≤ G / (a ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ hs (by positivity)]
    nlinarith
  have hLs : (-(2 * C * a * (db + a + b)) - 2 * da ^ 2 -
      r / 2 * (a ^ 2 + b ^ 2 - 1) * a ^ 2) / a ^ 2 ≤ -L / a ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) hs.le
  have hsplit : 2 * ((1 - ε) * da ^ 2 - (2 + 18 / ε) * q ^ 2) / a ^ 2 +
      (-(2 * C * a * (db + a + b)) - 2 * da ^ 2 - r / 2 * (a ^ 2 + b ^ 2 - 1) * a ^ 2) / a ^ 2 =
        r / 2 * (1 - a ^ 2) - r / 2 * b ^ 2 -
          (2 * ε * da ^ 2 + 2 * (2 + 18 / ε) * q ^ 2 + 2 * C * a * (db + a + b)) / a ^ 2 := by
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hs
    field_simp
    ring
  rw [neg_div] at hLs
  linarith

/-- The pointwise inequality behind the decay: at a point where $`\theta \le |\alpha|^2`, the
projected Weitzenböck equation for $`\alpha`, the gradient inequality of
{name}`two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq` at $`\varepsilon = \theta / (8 C)` and
Taubes's coarse bounds give
$`\Delta (-\log |\alpha|^2) \ge (\theta r / 4) (-\log |\alpha|^2) - 304 C^2 / \theta^2`. Here
{lean}`a`, {lean}`b`, {lean}`da`, {lean}`db`, {lean}`q` stand for $`|\alpha|`, $`|\beta|`,
$`|\nabla_a \alpha|`, $`|\nabla\beta|`, $`|\bar\partial_a \alpha|`, and {lean}`L`, {lean}`G` for
$`\Delta |\alpha|^2` and $`|\nabla |\alpha|^2|^2`. -/
private theorem mul_neg_log_sub_le_div_sub_div {a b da db q L G r C θ : ℝ} (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθa : θ ≤ a ^ 2)
    (hW : -(C * a * (db + a + b)) ≤ -L / 2 + da ^ 2 + r / 4 * (a ^ 2 + b ^ 2 - 1) * a ^ 2)
    (hG : 2 * a ^ 2 * ((1 - θ / (8 * C)) * da ^ 2 - (2 + 18 / (θ / (8 * C))) * q ^ 2) ≤ G)
    (hβ : b ^ 2 ≤ C / r * max (1 - a ^ 2) 0 + C / r ^ 2)
    (hgrad : da ^ 2 + r * db ^ 2 ≤ C * r * max (1 - a ^ 2) 0 + C)
    (hup : a ^ 2 ≤ 1 + C / r) (hq : q ^ 2 ≤ C) :
    θ * r / 4 * -Real.log (a ^ 2) - 304 * C ^ 2 / θ ^ 2 ≤ G / (a ^ 2) ^ 2 - L / a ^ 2 := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hC0 : 0 < C := one_pos.trans_le hC
  have hs : 0 < a ^ 2 := hθ.trans_le hθa
  obtain ⟨w, hw⟩ : ∃ w, w = max (1 - a ^ 2) 0 := ⟨_, rfl⟩
  rw [← hw] at hβ hgrad
  have hw0 : 0 ≤ w := hw ▸ le_max_right _ _
  have hw1 : w ≤ 1 := hw ▸ max_le (by nlinarith) zero_le_one
  obtain ⟨ε, hε⟩ : ∃ ε, ε = θ / (8 * C) := ⟨_, rfl⟩
  rw [← hε] at hG
  -- Coarse consequences: `|∇β|, |β| ≤ 2 C`, `(r / 2) |β|² ≤ C`, `|α| ≥ θ`.
  have hb2r := sq_le_two_mul_div hr hC0.le hw1 hβ
  have hb2 : r / 2 * b ^ 2 ≤ C := by
    calc r / 2 * b ^ 2 ≤ r / 2 * (2 * C / r) := by gcongr
      _ = C := by field_simp
  have hCrw : C * r * w ≤ C * r := by
    nlinarith [mul_le_mul_of_nonneg_left hw1 (mul_nonneg hC0.le hr0.le)]
  have hdb2 : db ^ 2 ≤ 2 * C :=
    le_of_mul_le_mul_left (show r * db ^ 2 ≤ r * (2 * C) by nlinarith [sq_nonneg da]) hr0
  have hdb := abs_le_two_mul_of_sq_le hC hdb2
  have hb := abs_le_two_mul_of_sq_le hC (hb2r.trans (div_le_self (by positivity) hr))
  have ha : θ ≤ |a| := (pow_le_pow_iff_left₀ hθ.le (abs_nonneg a) two_ne_zero).mp
    (by rw [sq_abs]; nlinarith)
  -- The three error terms, each at most `|α|²` times a constant.
  have hN₁ := two_mul_mul_sq_le hC0 hθ.le hε hθa hr0 hw0 (by nlinarith [sq_nonneg db] :
    da ^ 2 ≤ C * r * w + C)
  have hN₂ := two_mul_two_add_div_mul_sq_le hC hθ hθ1 hε hθa hq
  have hN₃ := two_mul_mul_add_add_le hC0 hθ ha hdb hb
  have hlog := mul_neg_log_sub_le hr0 hC0.le hθ hθa hw hup
  have hdiv := sub_sub_div_le_div_sub_div hs hW hG
  have hNs : (2 * ε * da ^ 2 + 2 * (2 + 18 / ε) * q ^ 2 + 2 * C * a * (db + a + b)) / a ^ 2 ≤
      (r * w + 1) / 4 + 292 * C ^ 2 / θ ^ 2 + (2 * C + 8 * C ^ 2 / θ) := by
    rw [div_le_iff₀ hs]
    linarith
  have hconst := const_le hC hθ hθ1
  linarith

/-- *Exponential decay of the vacuum defect where $`|\alpha|` is bounded below.* Consider, on the
closed ball of radius {lean}`R` about {lean}`z` in a finite-dimensional real inner product space,
functions {lean}`a`, {lean}`b`, {lean}`da`, {lean}`db`, {lean}`q` standing for $`|\alpha|`,
$`|\beta|`, $`|\nabla_a \alpha|`, $`|\nabla\beta|`, $`|\bar\partial_a \alpha|` of a solution of
Taubes's large-parameter Seiberg–Witten equations at parameter $`r \ge 1`, with $`|\alpha|^2` of
class $`C^2`. Assume, with a constant $`C \ge 1`,

* the projected Weitzenböck equation for $`\alpha`, in the direction
  $`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 + (r / 4) (|\alpha|^2 + |\beta|^2 - 1) |\alpha|^2 \ge -C |\alpha| (|\nabla\beta| + |\alpha| + |\beta|)`;
* the gradient inequality
  $`2 |\alpha|^2 ((1 - \varepsilon) |\nabla_a \alpha|^2 - (2 + 18 / \varepsilon) |\bar\partial_a \alpha|^2) \le |\nabla |\alpha|^2|^2`
  at $`\varepsilon = \theta / (8 C)`, which {name}`two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`
  supplies;
* Taubes's coarse bounds $`|\beta|^2 \le (C / r) w_+ + C / r^2`,
  $`|\nabla_a \alpha|^2 + r |\nabla\beta|^2 \le C r w_+ + C`, $`|\alpha|^2 \le 1 + C / r` and
  $`|\bar\partial_a \alpha|^2 \le C`, with $`w_+ = \max(1 - |\alpha|^2, 0)`.

If $`|\alpha|^2 \ge \theta` on the whole ball, $`0 < \theta \le 1`, then at its centre

$`1 - |\alpha(z)|^2 \le 1216 C^2 / (\theta^3 r) + 2 \log \theta^{-1} e^{2n/3} \exp(-\sqrt{\theta r} R / 4)`,
$`n = \dim E`.

So, with the length scale $`h = (2 r)^{-1/2}`, the vacuum defect is $`O(1 / r)` up to an error
$`\exp(-c(R) / h)`, with $`c = \sqrt{\theta} / (4 \sqrt{2})`, on balls of radius {lean}`R` where
$`|\alpha|` stays bounded below.
-/
theorem one_sub_sq_le_div_add_mul_exp [Nontrivial E] {a b da db q : E → ℝ} {z : E} {r R C θ : ℝ}
    (hr : 1 ≤ r) (hR : 0 ≤ R) (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcont : ContinuousOn (fun y ↦ a y ^ 2) (closedBall z R))
    (hcd : ∀ x ∈ ball z R, ContDiffAt ℝ 2 (fun y ↦ a y ^ 2) x)
    (hθa : ∀ x ∈ closedBall z R, θ ≤ a x ^ 2)
    (hW : ∀ x ∈ ball z R, -(C * a x * (db x + a x + b x)) ≤
      -Δ (fun y ↦ a y ^ 2) x / 2 + da x ^ 2 + r / 4 * (a x ^ 2 + b x ^ 2 - 1) * a x ^ 2)
    (hG : ∀ x ∈ ball z R, 2 * a x ^ 2 * ((1 - θ / (8 * C)) * da x ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q x ^ 2) ≤ ‖∇ (fun y ↦ a y ^ 2) x‖ ^ 2)
    (hβ : ∀ x ∈ ball z R, b x ^ 2 ≤ C / r * max (1 - a x ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ x ∈ ball z R, da x ^ 2 + r * db x ^ 2 ≤ C * r * max (1 - a x ^ 2) 0 + C)
    (hup : ∀ x ∈ ball z R, a x ^ 2 ≤ 1 + C / r) (hq : ∀ x ∈ ball z R, q x ^ 2 ≤ C) :
    1 - a z ^ 2 ≤ 1216 * C ^ 2 / (θ ^ 3 * r) +
      2 * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) *
        Real.exp (-(√(θ * r) * R / 4)) := by
  have hpos : ∀ x ∈ closedBall z R, 0 < a x ^ 2 := fun x hx ↦ hθ.trans_le (hθa x hx)
  set u : E → ℝ := fun y ↦ -Real.log (a y ^ 2) with hu
  -- `u = -log |α|²` is a subsolution of `-Δ + θ r / 4` with forcing `304 C² / θ²`.
  set c := √(θ * r) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = θ * r / 4 := by
    rw [hc, div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsub : ∀ x ∈ ball z R, (fun _ ↦ θ * r / 4) x * u x - 304 * C ^ 2 / θ ^ 2 ≤ Δ u x := by
    intro x hx
    have hΔ := (hcd x hx).laplacian_log (hpos x (ball_subset_closedBall hx)).ne'
    rw [hu, ← Pi.neg_def, laplacian_neg]
    simp only [Pi.neg_apply, hΔ, neg_sub]
    exact mul_neg_log_sub_le_div_sub_div hr hC hθ hθ1 (hθa x (ball_subset_closedBall hx)) (hW x hx)
      (hG x hx) (hβ x hx) (hgrad x hx) (hup x hx) (hq x hx)
  have hbdry : ∀ x ∈ sphere z R, u x ≤ Real.log θ⁻¹ := by
    intro x hx
    rw [hu, Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hθ (hθa x (sphere_subset_closedBall hx))
  have hucont : ContinuousOn u (closedBall z R) :=
    (hcont.log fun x hx ↦ (hpos x hx).ne').neg
  have hucd : ∀ x ∈ ball z R, ContDiffAt ℝ 2 u x := fun x hx ↦
    ((hcd x hx).log (hpos x (ball_subset_closedBall hx)).ne').neg
  have hdecay := le_div_sq_add_two_mul_mul_exp_of_mul_sub_le_laplacian hR
    (by positivity : (0 : ℝ) ≤ c / 2) (by linarith : c / 2 < c)
    (Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)) (by positivity) hucont hucd
    (fun _ _ ↦ hc2.le) hsub hbdry
  -- `1 - |α|² ≤ -log |α|²`.
  have hz := hpos z (mem_closedBall_self hR)
  have hlog : 1 - a z ^ 2 ≤ u z := by
    have := Real.log_le_sub_one_of_pos hz
    simp only [hu]
    linarith
  -- Simplify the constants of the decay estimate.
  have hB : 304 * C ^ 2 / θ ^ 2 / c ^ 2 = 1216 * C ^ 2 / (θ ^ 3 * r) := by
    rw [hc2]
    field_simp
    ring
  have hexp : -(c / 2 * (R - Module.finrank ℝ E * c / (c ^ 2 - (c / 2) ^ 2))) =
      2 * Module.finrank ℝ E / 3 + -(√(θ * r) * R / 4) := by
    rw [hc]
    field_simp
    ring
  rw [hB, hexp, Real.exp_add] at hdecay
  linarith [mul_assoc (2 * Real.log θ⁻¹) (Real.exp (2 * Module.finrank ℝ E / 3))
    (Real.exp (-(√(θ * r) * R / 4)))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Exponential decay of the vacuum defect in a chart of a curved metric.* Consider, on the ball of
radius $`R > 0` about {lean}`x` in $`\mathbb{R}^n`, that is {lean}`EuclideanSpace ℝ ι`, the operator
in non-divergence form $`L = \sum_{ij} A^{ij} \partial_i\partial_j + \partial_v`, with
$`0 \le \xi^T A(y) \xi \le \Lambda \|\xi\|^2` and $`\|v(y)\| \le B`. For the Laplace–Beltrami
operator of a metric $`g` written in a chart, $`A = g^{-1}` and {lean}`v` is the drift
$`-g^{ij} \Gamma^k_{ij}`, and $`\sum_{ij} A^{ij} \partial_i s \, \partial_j s` is the squared
$`g`-norm of the gradient of $`s`. Let functions {lean}`a`, {lean}`b`, {lean}`da`, {lean}`db`,
{lean}`q` stand for $`|\alpha|`, $`|\beta|`, $`|\nabla_a \alpha|`, $`|\nabla\beta|`,
$`|\bar\partial_a \alpha|` of a solution of Taubes's large-parameter Seiberg–Witten equations at
parameter $`r \ge 1`, with $`|\alpha|^2` of class $`C^2` on the ball. Assume, with a constant
$`C \ge 1`,

* the projected Weitzenböck equation for $`\alpha`, in the direction
  $`-L|\alpha|^2 / 2 + |\nabla_a \alpha|^2 + (r / 4) (|\alpha|^2 + |\beta|^2 - 1) |\alpha|^2 \ge -C |\alpha| (|\nabla\beta| + |\alpha| + |\beta|)`;
* the gradient inequality
  $`2 |\alpha|^2 ((1 - \varepsilon) |\nabla_a \alpha|^2 - (2 + 18 / \varepsilon) |\bar\partial_a \alpha|^2) \le |\nabla |\alpha|^2|^2_g`
  at $`\varepsilon = \theta / (8 C)`, with norms taken in the metric $`g`; for the flat metric it is
  {name}`two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`;
* Taubes's coarse bounds $`|\beta|^2 \le (C / r) w_+ + C / r^2`,
  $`|\nabla_a \alpha|^2 + r |\nabla\beta|^2 \le C r w_+ + C`, $`|\alpha|^2 \le 1 + C / r` and
  $`|\bar\partial_a \alpha|^2 \le C`, with $`w_+ = \max(1 - |\alpha|^2, 0)`.

If $`|\alpha|^2 \ge \theta` on the ball, $`0 < \theta \le 1`, then at its centre

$`1 - |\alpha(x)|^2 \le 1216 C^2 / (\theta^3 r) + e^{n/8} \log \theta^{-1} \exp(-\theta r R / (8 (\sqrt{\theta r} \sqrt{\Lambda} + B)))`.

For large {lean}`r` the rate is $`\sqrt{\theta r} R / (8 \sqrt{\Lambda})` up to a factor
$`1 + O(B / \sqrt{\theta r \Lambda})`: as in the flat chart ({name}`one_sub_sq_le_div_add_mul_exp`),
the vacuum defect is $`O(1 / r)` up to an error $`\exp(-c(R) / h)` with $`h = (2 r)^{-1/2}`, and
$`c` depends on the metric only through {lean}`Λ` and {lean}`B`.
-/
theorem one_sub_sq_le_div_add_exp_mul_mul_exp {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {a b da db q : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} {r R C θ Λ B : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hC : 1 ≤ C)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hA : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (A y).toQuadraticForm' ξ)
    (hΛ : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, (A y).toQuadraticForm' ξ ≤ Λ * ‖ξ‖ ^ 2)
    (hv : ∀ y ∈ ball x R, ‖v y‖ ≤ B)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun z ↦ a z ^ 2) y)
    (hθa : ∀ y ∈ ball x R, θ ≤ a y ^ 2)
    (hW : ∀ y ∈ ball x R, -(C * a y * (db y + a y + b y)) ≤
      -(∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ fun z ↦ a z ^ 2) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (fun z ↦ a z ^ 2) y (v y)) / 2 +
        da y ^ 2 + r / 4 * (a y ^ 2 + b y ^ 2 - 1) * a y ^ 2)
    (hG : ∀ y ∈ ball x R, 2 * a y ^ 2 * ((1 - θ / (8 * C)) * da y ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q y ^ 2) ≤
        ∑ i, ∑ j, A y i j * (fderiv ℝ (fun z ↦ a z ^ 2) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ a z ^ 2) y (EuclideanSpace.single j 1)))
    (hβ : ∀ y ∈ ball x R, b y ^ 2 ≤ C / r * max (1 - a y ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ ball x R, da y ^ 2 + r * db y ^ 2 ≤ C * r * max (1 - a y ^ 2) 0 + C)
    (hup : ∀ y ∈ ball x R, a y ^ 2 ≤ 1 + C / r) (hq : ∀ y ∈ ball x R, q y ^ 2 ≤ C) :
    1 - a x ^ 2 ≤ 1216 * C ^ 2 / (θ ^ 3 * r) +
      Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ *
        Real.exp (-(θ * r * R / (8 * (√(θ * r) * √Λ + B)))) := by
  have hpos : ∀ y ∈ ball x R, 0 < a y ^ 2 := fun y hy ↦ hθ.trans_le (hθa y hy)
  -- `u = -log |α|²` is a subsolution of `-L + θ r / 4` with forcing `304 C² / θ²`.
  set c := √(θ * r) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = θ * r / 4 := by
    rw [hc, div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsub : ∀ y ∈ ball x R, (fun _ ↦ θ * r / 4) y * (-fun z ↦ Real.log (a z ^ 2)) y -
      304 * C ^ 2 / θ ^ 2 ≤
        ∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ (-fun z ↦ Real.log (a z ^ 2))) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (-fun z ↦ Real.log (a z ^ 2)) y (v y) := by
    intro y hy
    rw [PDE.sum_mul_fderiv_fderiv_add_fderiv_neg,
      PDE.sum_mul_fderiv_fderiv_add_fderiv_log _ (hcd y hy) (hpos y hy).ne', neg_sub]
    exact mul_neg_log_sub_le_div_sub_div hr hC hθ hθ1 (hθa y hy) (hW y hy) (hG y hy) (hβ y hy)
      (hgrad y hy) (hup y hy) (hq y hy)
  have hdecay := PDE.le_div_sq_add_exp_mul_mul_exp_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv
    hc0 hR (by positivity) (Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)) hA hΛ hv
    (fun y hy ↦ ((hcd y hy).log (hpos y hy).ne').neg) (fun _ _ ↦ hc2.le) hsub
    (fun y hy ↦ by
      rw [Real.log_inv, neg_le_neg_iff]
      exact Real.log_le_log hθ (hθa y hy))
  -- `1 - |α|² ≤ -log |α|²`.
  have hlog : 1 - a x ^ 2 ≤ -Real.log (a x ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos (hpos x (mem_ball_self hR))]
  -- Simplify the constants of the decay estimate.
  have hK : 304 * C ^ 2 / θ ^ 2 / c ^ 2 = 1216 * C ^ 2 / (θ ^ 3 * r) := by
    rw [hc2]
    field_simp
    ring
  have hden : 4 * c * √Λ + 2 * B = 2 * (√(θ * r) * √Λ + B) := by
    rw [hc]
    ring
  have hrate : c ^ 2 * R / (4 * c * √Λ + 2 * B) = θ * r * R / (8 * (√(θ * r) * √Λ + B)) := by
    rw [hden, hc2]
    generalize √(θ * r) * √Λ + B = S
    ring
  rw [hK, hrate] at hdecay
  exact hlog.trans hdecay

end TauCeti.SeibergWitten
