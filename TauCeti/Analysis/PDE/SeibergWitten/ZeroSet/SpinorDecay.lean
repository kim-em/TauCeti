/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DecayLocalization
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential decay of $`\beta` and of the covariant derivatives away from the zeros

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta`, and $`Z` denotes the
zero set of $`\alpha`. Taubes's coarse bounds control $`\beta` and the covariant derivatives of
$`\alpha` and $`\beta` by the vacuum defect $`w_+ = \max(1 - |\alpha|^2, 0)`:

$`|\beta|^2 \le (C / r) w_+ + C / r^2`,  $`|\nabla_a \alpha|^2 + r |\nabla\beta|^2 \le C r w_+ + C`.

Away from $`Z` the vacuum defect is exponentially small on the length scale $`r^{-1/2}`: if the ball
of radius $`R` about $`x` misses $`Z`, and $`|\alpha|^2 \ge \theta` at distance at least
$`\rho \le R / 2` from $`Z`, then
$`1 - |\alpha(x)|^2 \le 1216 C^2 / (\theta^3 r) + D \exp(-\sqrt{\theta r} R / 8)` with
$`D = 2 \log \theta^{-1} e^{2n/3}`
({name}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp_of_forall_le_dist`). Substituting this
off-zero bound into the coarse bounds at $`x` gives the decay of $`\beta` and of the covariant
derivatives away from $`Z`, the remaining spinor estimates of Taubes's Proposition 4.4:

* $`|\beta(x)|^2 \le (1216 C^3 / \theta^3 + C) / r^2 + (C D / r) \exp(-\sqrt{\theta r} R / 8)`
  ({forward}`TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist`);
* $`|\nabla_a \alpha(x)|^2 + r |\nabla\beta(x)|^2 \le 1216 C^3 / \theta^3 + C + C D r \exp(-\sqrt{\theta r} R / 8)`
  ({forward}`TauCeti.SeibergWitten.sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist`).

So $`|\beta|^2` is $`O(r^{-2})` and $`|\nabla_a \alpha|^2 + r |\nabla\beta|^2` is $`O(1)` up to
terms that decay like $`\exp(-c(\sqrt{r}, R))`. These floors are those of the coarse bounds, which
also hold where $`\alpha` has no zeros at all; the exponential terms carry the concentration of
$`\beta` and of the covariant derivatives near $`Z`. As for the vacuum defect, the statements are
for functions $`a`, $`b`, $`da`, $`db`, $`q` standing for $`|\alpha|`, $`|\beta|`,
$`|\nabla_a \alpha|`, $`|\nabla\beta|`, $`|\bar\partial_a \alpha|`, and the projected Weitzenböck
equation, the gradient inequality, the coarse bounds and the lower bound on $`|\alpha|^2` away from
$`Z` are hypotheses.

*In a chart of a curved metric.* With the Laplace–Beltrami operator written in a chart as
$`L = \sum_{ij} A^{ij} \partial_i \partial_j + \partial_v`, under
$`0 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and $`\|v\| \le B`, the off-zero bound in a chart
({name}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist`) gives the
same two estimates with $`D = e^{n/8} \log \theta^{-1}` and the rate
$`\theta r R / (16 (\sqrt{\theta r} \sqrt{\Lambda} + B))`, which depends on the metric only through
$`\Lambda` and $`B` (in the namespace TauCeti.SeibergWitten,
{forward (full := TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv)}`sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv`
and
{forward (full := TauCeti.SeibergWitten.sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv)}`sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv`).

## Main results

* {forward}`TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist`: decay of
  $`|\beta|^2` away from the zeros of $`\alpha`, in a flat chart.
* {forward}`TauCeti.SeibergWitten.sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist`: decay of
  $`|\nabla_a \alpha|^2 + r |\nabla\beta|^2` away from the zeros of $`\alpha`, in a flat chart.
* in the namespace TauCeti.SeibergWitten,
  {forward (full := TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv)}`sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv`
  and
  {forward (full := TauCeti.SeibergWitten.sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv)}`sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv`:
  the same two estimates in a chart of a curved metric.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Proposition 4.4.
-/

public section

open InnerProductSpace Laplacian Metric
open scoped Gradient

namespace TauCeti.SeibergWitten

/-- The coarse bound on $`\beta` under an off-zero bound: if $`1 - s \le A / r + D` with $`0 \le A`
and $`0 \le D`, then $`b \le (C / r) \max (1 - s) 0 + C / r^2` gives
$`b \le (C A + C) / r^2 + C D / r`. -/
theorem le_div_sq_add_div_of_one_sub_le {s b r C A D : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hs : 1 - s ≤ A / r + D)
    (hb : b ≤ C / r * max (1 - s) 0 + C / r ^ 2) :
    b ≤ (C * A + C) / r ^ 2 + C * D / r := by
  have hm : max (1 - s) 0 ≤ A / r + D := max_le hs (by positivity)
  calc b ≤ C / r * (A / r + D) + C / r ^ 2 := hb.trans (by gcongr)
    _ = (C * A + C) / r ^ 2 + C * D / r := by field_simp; ring

/-- The coarse gradient bound under an off-zero bound: if $`1 - s \le A / r + D` with $`0 \le A` and
$`0 \le D`, then $`g \le C r \max (1 - s) 0 + C` gives $`g \le C A + C + C D r`. -/
theorem le_add_mul_of_one_sub_le {s g r C A D : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hs : 1 - s ≤ A / r + D)
    (hg : g ≤ C * r * max (1 - s) 0 + C) :
    g ≤ C * A + C + C * D * r := by
  have hm : max (1 - s) 0 ≤ A / r + D := max_le hs (by positivity)
  calc g ≤ C * r * (A / r + D) + C := hg.trans (by gcongr)
    _ = C * A + C + C * D * r := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- *Decay of $`\beta` away from the zeros.* Consider functions {lean}`a`, {lean}`b`, {lean}`da`,
{lean}`db`, {lean}`q` on a finite-dimensional real inner product space, standing for $`|\alpha|`,
$`|\beta|`, $`|\nabla_a \alpha|`, $`|\nabla\beta|`, $`|\bar\partial_a \alpha|` of a solution of
Taubes's large-parameter Seiberg–Witten equations at parameter $`r \ge 1`, and a set {lean}`Z` (the
zero set of $`\alpha`). Let $`0 < \theta \le 1` and $`C \ge 1`, and suppose that on the open ball of
radius $`R > 0` about {lean}`x` the hypotheses of the off-zero bound
{name}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp_of_forall_le_dist` hold: the projected
Weitzenböck equation, the gradient inequality at $`\varepsilon = \theta / (8 C)`, Taubes's coarse
bounds, and $`|\alpha|^2 \ge \theta` at every point at distance at least {lean}`ρ` from {lean}`Z`.
If $`2 \rho \le R` and the ball misses {lean}`Z`, then

$`|\beta(x)|^2 \le (1216 C^3 / \theta^3 + C) / r^2 + (2 C \log \theta^{-1} e^{2n/3} / r) \exp(-\sqrt{\theta r} R / 8)`,
$`n = \dim E`. -/
theorem sq_le_div_sq_add_div_mul_exp_of_forall_le_dist {a b da db q : E → ℝ} {Z : Set E} {x : E}
    {r R ρ C θ : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun y ↦ a y ^ 2) y)
    (hW : ∀ y ∈ ball x R, -(C * a y * (db y + a y + b y)) ≤
      -Δ (fun y ↦ a y ^ 2) y / 2 + da y ^ 2 + r / 4 * (a y ^ 2 + b y ^ 2 - 1) * a y ^ 2)
    (hG : ∀ y ∈ ball x R, 2 * a y ^ 2 * ((1 - θ / (8 * C)) * da y ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q y ^ 2) ≤ ‖∇ (fun y ↦ a y ^ 2) y‖ ^ 2)
    (hβ : ∀ y ∈ ball x R, b y ^ 2 ≤ C / r * max (1 - a y ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ ball x R, da y ^ 2 + r * db y ^ 2 ≤ C * r * max (1 - a y ^ 2) 0 + C)
    (hup : ∀ y ∈ ball x R, a y ^ 2 ≤ 1 + C / r) (hq : ∀ y ∈ ball x R, q y ^ 2 ≤ C) :
    b x ^ 2 ≤ (1216 * C ^ 3 / θ ^ 3 + C) / r ^ 2 +
      2 * C * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) / r *
        Real.exp (-(√(θ * r) * R / 8)) := by
  have hoff := one_sub_sq_le_div_add_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hlow hcd hW
    hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ 2 * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) *
      Real.exp (-(√(θ * r) * R / 8)) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_div_sq_add_div_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hβ x (mem_ball_self hR))).trans_eq ?_
  ring

/-- *Decay of the covariant derivatives away from the zeros.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sq_le_div_sq_add_div_mul_exp_of_forall_le_dist` (with {lean}`a`,
{lean}`da`, {lean}`db` standing for $`|\alpha|`, $`|\nabla_a \alpha|`, $`|\nabla\beta|`, on the open
ball of radius {lean}`R` about {lean}`x`, which misses the zero set {lean}`Z` of $`\alpha`, and
$`2 \rho \le R`),

$`|\nabla_a \alpha(x)|^2 + r |\nabla\beta(x)|^2 \le 1216 C^3 / \theta^3 + C + 2 C \log \theta^{-1} e^{2n/3} r \exp(-\sqrt{\theta r} R / 8)`,
$`n = \dim E`. -/
theorem sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist {a b da db q : E → ℝ} {Z : Set E}
    {x : E} {r R ρ C θ : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R) (hC : 1 ≤ C)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun y ↦ a y ^ 2) y)
    (hW : ∀ y ∈ ball x R, -(C * a y * (db y + a y + b y)) ≤
      -Δ (fun y ↦ a y ^ 2) y / 2 + da y ^ 2 + r / 4 * (a y ^ 2 + b y ^ 2 - 1) * a y ^ 2)
    (hG : ∀ y ∈ ball x R, 2 * a y ^ 2 * ((1 - θ / (8 * C)) * da y ^ 2 -
      (2 + 18 / (θ / (8 * C))) * q y ^ 2) ≤ ‖∇ (fun y ↦ a y ^ 2) y‖ ^ 2)
    (hβ : ∀ y ∈ ball x R, b y ^ 2 ≤ C / r * max (1 - a y ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ ball x R, da y ^ 2 + r * db y ^ 2 ≤ C * r * max (1 - a y ^ 2) 0 + C)
    (hup : ∀ y ∈ ball x R, a y ^ 2 ≤ 1 + C / r) (hq : ∀ y ∈ ball x R, q y ^ 2 ≤ C) :
    da x ^ 2 + r * db x ^ 2 ≤ 1216 * C ^ 3 / θ ^ 3 + C +
      2 * C * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) * r *
        Real.exp (-(√(θ * r) * R / 8)) := by
  have hoff := one_sub_sq_le_div_add_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hlow hcd hW
    hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ 2 * Real.log θ⁻¹ * Real.exp (2 * Module.finrank ℝ E / 3) *
      Real.exp (-(√(θ * r) * R / 8)) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_add_mul_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hgrad x (mem_ball_self hR))).trans_eq ?_
  ring

/-! ### In a chart of a curved metric -/

section Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Decay of $`\beta` away from the zeros in a chart of a curved metric.* On $`\mathbb{R}^n` =
{lean}`EuclideanSpace ℝ ι`, let $`L = \sum_{ij} A^{ij} \partial_i \partial_j + \partial_v` be an
operator in non-divergence form, such as the Laplace–Beltrami operator of a metric $`g` written in a
chart. Consider functions {lean}`a`, {lean}`b`, {lean}`da`, {lean}`db`, {lean}`q`, standing for
$`|\alpha|`, $`|\beta|`, $`|\nabla_a \alpha|`, $`|\nabla\beta|`, $`|\bar\partial_a \alpha|` of a
solution of Taubes's large-parameter Seiberg–Witten equations at parameter $`r \ge 1`, and a set
{lean}`Z` (the zero set of $`\alpha`). Let $`0 < \theta \le 1` and $`C \ge 1`, and suppose that on
the open ball of radius $`R > 0` about {lean}`x` the hypotheses of the off-zero bound in a chart
{name}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist` hold:
$`0 \le \xi^T A \xi \le \Lambda \|\xi\|^2`, $`\|v\| \le B`, the projected Weitzenböck equation
written with $`L`, the gradient inequality in the metric $`g` at $`\varepsilon = \theta / (8 C)`,
Taubes's coarse bounds, and $`|\alpha|^2 \ge \theta` at every point at distance at least {lean}`ρ`
from {lean}`Z`. If $`2 \rho \le R` and the ball misses {lean}`Z`, then

$`|\beta(x)|^2 \le (1216 C^3 / \theta^3 + C) / r^2 + (C e^{n/8} \log \theta^{-1} / r) \exp(-\theta r R / (16 (\sqrt{\theta r} \sqrt{\Lambda} + B)))`,
$`n = \operatorname{card} \iota`. -/
theorem sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {a b da db q : EuclideanSpace ℝ ι → ℝ} {Z : Set (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} {r R ρ C θ Λ B : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R)
    (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hA : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (A y).toQuadraticForm' ξ)
    (hΛ : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, (A y).toQuadraticForm' ξ ≤ Λ * ‖ξ‖ ^ 2)
    (hv : ∀ y ∈ ball x R, ‖v y‖ ≤ B)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun z ↦ a z ^ 2) y)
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
    b x ^ 2 ≤ (1216 * C ^ 3 / θ ^ 3 + C) / r ^ 2 +
      C * Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ / r *
        Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
  have hoff := one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hA
    hΛ hv hlow hcd hW hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ *
      Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_div_sq_add_div_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hβ x (mem_ball_self hR))).trans_eq ?_
  ring

/-- *Decay of the covariant derivatives away from the zeros in a chart of a curved metric.* Under
the hypotheses of TauCeti.SeibergWitten.
{name}`sq_le_div_sq_add_div_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv` (with
{lean}`a`, {lean}`da`, {lean}`db` standing for $`|\alpha|`, $`|\nabla_a \alpha|`, $`|\nabla\beta|`,
on the open ball of radius {lean}`R` about {lean}`x`, which misses the zero set {lean}`Z` of
$`\alpha`, and $`2 \rho \le R`),

$`|\nabla_a \alpha(x)|^2 + r |\nabla\beta(x)|^2 \le 1216 C^3 / \theta^3 + C + C e^{n/8} \log \theta^{-1} r \exp(-\lambda R)`,
$`\lambda = \theta r / (16 (\sqrt{\theta r} \sqrt{\Lambda} + B))`, $`n = \operatorname{card} \iota`.
-/
theorem sq_add_mul_sq_le_add_mul_mul_exp_of_forall_le_dist_of_sum_mul_fderiv_fderiv_add_fderiv
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {a b da db q : EuclideanSpace ℝ ι → ℝ} {Z : Set (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} {r R ρ C θ Λ B : ℝ} (hr : 1 ≤ r) (hR : 0 < R) (hρ : 2 * ρ ≤ R)
    (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hZ : ∀ z ∈ Z, R ≤ dist x z)
    (hA : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (A y).toQuadraticForm' ξ)
    (hΛ : ∀ y ∈ ball x R, ∀ ξ : EuclideanSpace ℝ ι, (A y).toQuadraticForm' ξ ≤ Λ * ‖ξ‖ ^ 2)
    (hv : ∀ y ∈ ball x R, ‖v y‖ ≤ B)
    (hlow : ∀ y ∈ ball x R, (∀ z ∈ Z, ρ ≤ dist y z) → θ ≤ a y ^ 2)
    (hcd : ∀ y ∈ ball x R, ContDiffAt ℝ 2 (fun z ↦ a z ^ 2) y)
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
    da x ^ 2 + r * db x ^ 2 ≤ 1216 * C ^ 3 / θ ^ 3 + C +
      C * Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ * r *
        Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
  have hoff := one_sub_sq_le_div_add_exp_mul_mul_exp_of_forall_le_dist hr hR hρ hC hθ hθ1 hZ hA
    hΛ hv hlow hcd hW hG hβ hgrad hup hq
  rw [← div_div (1216 * C ^ 2)] at hoff
  have hD : 0 ≤ Real.exp ((Fintype.card ι : ℝ) / 8) * Real.log θ⁻¹ *
      Real.exp (-(θ * r * R / (16 * (√(θ * r) * √Λ + B)))) := by
    have := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩)
    positivity
  refine (le_add_mul_of_one_sub_le (by linarith) (by linarith) (by positivity) hD hoff
    (hgrad x (mem_ball_self hR))).trans_eq ?_
  ring

end Chart

end TauCeti.SeibergWitten
