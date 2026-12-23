/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.ODE.CenterEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# The center equation with an exponentially small remainder

The center amplitude $`\beta` of a trajectory that lies on a center graph solves the scalar center
equation $`\beta' = -\kappa \beta^2 + o(\beta^2)` ({name}`TauCeti.IsCenterEquationSolution`). A
trajectory that only approaches the center graph exponentially fast, as the solutions converging to
the critical point do in center manifold theory (Carr, Chapter 2), picks up an additional
exponentially small remainder:

$`\beta' = -\kappa \beta^2 + o(\beta^2) + O(e^{-c s})`, with $`c > 0`.

Such an amplitude need not decay at the rate $`s^{-1}` of the fold: the trajectory may instead
approach the critical point along a transverse stable direction, with an exponentially small
amplitude. This file shows that, for $`\kappa > 0`, these are the only two possibilities
({forward}`TauCeti.isBigO_exp_or_isCenterEquationSolution`): if $`\beta \to 0`, then

* either $`\beta` and $`\beta'` are both $`O(e^{-c s})`,
* or the remainder $`O(e^{-c s})` is itself $`o(\beta^2)`, so that $`\beta` solves the center
  equation $`\beta' = -\kappa \beta^2 + o(\beta^2)` and is eventually positive.

In the second case $`\beta =\Theta s^{-1}` and $`\beta' =\Theta (s^2)^{-1}`
({name (full := TauCeti.IsCenterEquationSolution.isTheta)}`IsCenterEquationSolution.isTheta`,
{name (full := TauCeti.IsCenterEquationSolution.isTheta_deriv)}`IsCenterEquationSolution.isTheta_deriv`);
so an amplitude that is not $`O(e^{-c s})` decays exactly like the model $`(\kappa s)^{-1}`
({forward}`TauCeti.isTheta_of_not_isBigO_exp`).

## Implementation notes

Write the remainder as $`r + \varepsilon` with $`r = o(\beta^2)` and
$`|\varepsilon| \le C e^{-c s}`. Where $`\beta^2 \ge M e^{-c s}`, for $`M = 4 C / \kappa`, the
remainder is at most $`(\kappa / 2) \beta^2`, so
$`-(3 \kappa / 2) \beta^2 \le \beta' \le -(\kappa / 2) \beta^2`. A negative value of $`\beta` in
this region can then only decrease, which is incompatible with $`\beta \to 0`. A positive one makes
$`\beta e^{c s / 4}` increase, since $`\beta` is small; so $`\beta \ge p e^{-c s / 4}` from then on,
with $`p > 0`, and $`e^{-c s} = o(\beta^2)`. If neither happens, $`\beta^2 \le M e^{-c s}` from some
point on, so $`\beta' = O(e^{-c s})`, and integrating from $`+\infty` gives $`\beta = O(e^{-c s})`
({name}`TauCeti.abs_le_of_abs_deriv_le_neg_deriv`). Both trapping arguments cross a level in one
direction only ({name}`TauCeti.lt_image_of_deriv_pos_boundary`).

## References

* J. Carr, _Applications of Centre Manifold Theory_, Springer, 1981, Chapter 2: the reduced
  equation on a center manifold, which solutions of the full system approach exponentially.
-/

public section

open Filter Topology Asymptotics Set Real

namespace TauCeti

/-- Where $`\beta^2 \ge (4 C / \kappa) e^{-c x}`, the remainder $`r + \varepsilon`, with
$`|r| \le (\kappa / 4) \beta^2` and $`|\varepsilon| \le C e^{-c x}`, is at most
$`(\kappa / 2) \beta^2`, so $`-(3 \kappa / 2) \beta^2 \le \beta' \le -(\kappa / 2) \beta^2`. -/
private lemma deriv_bounds_of_le_sq {κ C c x b b' e : ℝ} (hκ : 0 < κ)
    (hr : |b' + κ * b ^ 2 - e| ≤ κ / 4 * b ^ 2) (he : |e| ≤ C * exp (-c * x))
    (hreg : 4 * C / κ * exp (-c * x) ≤ b ^ 2) :
    -(3 * κ / 2) * b ^ 2 ≤ b' ∧ b' ≤ -(κ / 2) * b ^ 2 := by
  have hCe : C * exp (-c * x) ≤ κ / 4 * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left hreg (by positivity : 0 ≤ κ / 4)
    rwa [← mul_assoc, show κ / 4 * (4 * C / κ) = C by field_simp] at this
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 hr
  obtain ⟨he₁, he₂⟩ := abs_le.1 he
  constructor <;> nlinarith

/-- The data of the proof of {forward}`TauCeti.isBigO_exp_or_isCenterEquationSolution`: from some
point $`S` on, {lean}`β` has derivative {lean}`β'`, the remainder splits as $`r + \varepsilon` with
$`|r| \le (\kappa / 4) \beta^2` and $`|\varepsilon| \le C e^{-c x}`, and
$`|\beta| < c / (6 \kappa)`. -/
private lemma exists_forall_ge_bounds {κ c : ℝ} {β β' ε : ℝ → ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hβ : ∀ᶠ s in atTop, HasDerivAt β (β' s) s)
    (hr : (fun s ↦ β' s + κ * β s ^ 2 - ε s) =o[atTop] fun s ↦ β s ^ 2)
    (hε : ε =O[atTop] fun s ↦ exp (-c * s)) (hlim : Tendsto β atTop (𝓝 0)) :
    ∃ C > 0, ∃ S, ∀ x ≥ S, HasDerivAt β (β' x) x ∧
      |β' x + κ * β x ^ 2 - ε x| ≤ κ / 4 * β x ^ 2 ∧ |ε x| ≤ C * exp (-c * x) ∧
      |β x| < c / (6 * κ) := by
  obtain ⟨C, hC, hCε⟩ := hε.exists_pos
  have hsmall : ∀ᶠ s in atTop, |β s| < c / (6 * κ) := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 hlim _ (by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.1
    (hβ.and ((hr.def (by positivity : 0 < κ / 4)).and (hCε.bound.and hsmall)))
  refine ⟨C, hC, S, fun x hx ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hS x hx
  refine ⟨h₁, ?_, ?_, h₄⟩
  · simpa only [Real.norm_eq_abs, norm_pow, sq_abs] using h₂
  · simpa only [Real.norm_eq_abs, Real.abs_exp] using h₃

variable {κ c C S : ℝ} {β β' ε : ℝ → ℝ}

/-- Where $`\beta^2 \ge (4 C / \kappa) e^{-c s}`, {lean}`β` is nonnegative: a negative value there
could only decrease further, while $`\beta \to 0`. -/
private lemma nonneg_of_le_sq (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C)
    (hS : ∀ x ≥ S, HasDerivAt β (β' x) x ∧ |β' x + κ * β x ^ 2 - ε x| ≤ κ / 4 * β x ^ 2 ∧
      |ε x| ≤ C * exp (-c * x) ∧ |β x| < c / (6 * κ))
    (hlim : Tendsto β atTop (𝓝 0)) {s₁ : ℝ} (hs₁ : S ≤ s₁)
    (hreg : 4 * C / κ * exp (-c * s₁) ≤ β s₁ ^ 2) : 0 ≤ β s₁ := by
  by_contra! hneg
  obtain ⟨y, hy, hys⟩ :=
    ((hlim.eventually (lt_mem_nhds hneg)).and (eventually_gt_atTop s₁)).exists
  -- `-β` crosses the level `-β s₁` only upwards, so `β y < β s₁`.
  have key : -β s₁ < -β y := lt_image_of_deriv_pos_boundary (g := fun x ↦ -β x)
    (fun x hx ↦ (hS x (hs₁.trans hx.1)).1.continuousAt.neg.continuousWithinAt)
    (fun x hx hx₁ ↦ ⟨(hS x (hs₁.trans hx.1)).1.neg, by
      obtain ⟨-, hrx, hex, -⟩ := hS x (hs₁.trans hx.1)
      rw [neg_inj] at hx₁
      have hregx : 4 * C / κ * exp (-c * x) ≤ β x ^ 2 := by
        rw [hx₁]
        exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [hx.1]))
          (by positivity)) hreg
      have := (deriv_bounds_of_le_sq hκ hrx hex hregx).2
      rw [hx₁] at this
      nlinarith [sq_pos_of_neg hneg]⟩) le_rfl ⟨hys, le_rfl⟩
  linarith

/-- Where $`\beta^2 \ge (4 C / \kappa) e^{-c s}` and $`\beta > 0`, $`\beta e^{c s / 4}` can only
increase from then on, so {lean}`β` stays above $`p e^{-c s / 4}` for some $`p > 0`. -/
private lemma le_mul_exp_of_le_sq (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C)
    (hS : ∀ x ≥ S, HasDerivAt β (β' x) x ∧ |β' x + κ * β x ^ 2 - ε x| ≤ κ / 4 * β x ^ 2 ∧
      |ε x| ≤ C * exp (-c * x) ∧ |β x| < c / (6 * κ))
    {s₁ : ℝ} (hs₁ : S ≤ s₁) (hreg : 4 * C / κ * exp (-c * s₁) ≤ β s₁ ^ 2) (hpos₁ : 0 < β s₁) :
    ∀ x ≥ s₁, β s₁ * exp (c / 4 * s₁) ≤ β x * exp (c / 4 * x) := by
  have hd : ∀ x ≥ s₁, HasDerivAt (fun x ↦ β x * exp (c / 4 * x))
      (exp (c / 4 * x) * (β' x + c / 4 * β x)) x := fun x hx ↦ by
    convert ((hS x (hs₁.trans hx)).1.mul ((hasDerivAt_id' x).const_mul (c / 4)).exp) using 1
    ring
  -- `β e^{c x / 4}` crosses its value at `s₁` only upwards.
  suffices key : ∀ x ≥ s₁, β x * exp (c / 4 * x) = β s₁ * exp (c / 4 * s₁) →
      0 < exp (c / 4 * x) * (β' x + c / 4 * β x) by
    intro x hx
    rcases hx.eq_or_lt with rfl | hlt
    · exact le_rfl
    exact (lt_image_of_deriv_pos_boundary (fun y hy ↦ (hd y hy.1).continuousAt.continuousWithinAt)
      (fun y hy hy₁ ↦ ⟨hd y hy.1, key y hy.1 hy₁⟩) le_rfl ⟨hlt, le_rfl⟩).le
  intro x hx hx₁
  obtain ⟨-, hrx, hex, hsx⟩ := hS x (hs₁.trans hx)
  -- The squares of the two sides of `hx₁` give `β x² e^{c x / 2} = β s₁² e^{c s₁ / 2}`.
  have hsq : β x ^ 2 * exp (c / 2 * x) = β s₁ ^ 2 * exp (c / 2 * s₁) := by
    have := congrArg (· ^ 2) hx₁
    simp only [mul_pow, ← exp_natCast_mul] at this
    convert this using 3 <;> push_cast <;> ring
  -- Hence `β x² ≥ (4 C / κ) e^{-c x}` as well.
  have hregx : 4 * C / κ * exp (-c * x) ≤ β x ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (exp_pos (c / 2 * x))
    rw [hsq, mul_assoc, ← exp_add]
    calc 4 * C / κ * exp (-c * x + c / 2 * x)
        ≤ 4 * C / κ * exp (-c * s₁ + c / 2 * s₁) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)
      _ = 4 * C / κ * exp (-c * s₁) * exp (c / 2 * s₁) := by rw [mul_assoc, ← exp_add]
      _ ≤ β s₁ ^ 2 * exp (c / 2 * s₁) := mul_le_mul_of_nonneg_right hreg (exp_pos _).le
  have hpos : 0 < β x := by
    have h₁ : 0 < β x * exp (c / 4 * x) := hx₁ ▸ mul_pos hpos₁ (exp_pos _)
    exact pos_of_mul_pos_left h₁ (exp_pos _).le
  have hsmall : 3 * κ / 2 * β x < c / 4 := by
    have := (abs_lt.1 hsx).2
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have := (deriv_bounds_of_le_sq hκ hrx hex hregx).1
  have : 0 < β' x + c / 4 * β x := by nlinarith
  exact mul_pos (exp_pos _) this

/-- If $`p e^{-c s / 4} \le \beta` eventually, with $`p > 0`, then $`e^{-c s} = o(\beta^2)`. -/
private lemma isLittleO_exp_sq_of_le_mul_exp (hc : 0 < c) {p : ℝ} (hp : 0 < p)
    (h : ∀ᶠ x in atTop, p ≤ β x * exp (c / 4 * x)) :
    (fun x ↦ exp (-c * x)) =o[atTop] fun x ↦ β x ^ 2 := by
  -- First `e^{-c x} ≤ p⁻² β² e^{-c x / 2}`.
  have h₁ : (fun x ↦ exp (-c * x)) =O[atTop] fun x ↦ β x ^ 2 * exp (-(c / 2) * x) := by
    refine IsBigO.of_bound (p ^ 2)⁻¹ ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hsq : p ^ 2 ≤ (β x * exp (c / 4 * x)) ^ 2 := pow_le_pow_left₀ hp.le hx 2
    have he : exp (c / 4 * x) ^ 2 * exp (-c * x) = exp (-(c / 2) * x) := by
      rw [← exp_natCast_mul, ← exp_add]
      congr 1
      push_cast
      ring
    calc exp (-c * x) * p ^ 2 ≤ exp (-c * x) * (β x * exp (c / 4 * x)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (exp_pos _).le
      _ = β x ^ 2 * (exp (c / 4 * x) ^ 2 * exp (-c * x)) := by ring
      _ = β x ^ 2 * exp (-(c / 2) * x) := by rw [he]
  -- Then `β² e^{-c x / 2} = o(β²)`, since `e^{-c x / 2} → 0`.
  have h₂ : (fun x ↦ exp (-(c / 2) * x)) =o[atTop] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith)))
  exact h₁.trans_isLittleO (((isBigO_refl (fun x ↦ β x ^ 2) atTop).mul_isLittleO h₂).congr_right
    fun x ↦ mul_one _)

/-- If $`\beta^2 \le (4 C / \kappa) e^{-c s}` from {lean}`S` on, then {lean}`β` and {lean}`β'` are
$`O(e^{-c s})`. -/
private lemma isBigO_exp_of_forall_sq_le (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C)
    (hS : ∀ x ≥ S, HasDerivAt β (β' x) x ∧ |β' x + κ * β x ^ 2 - ε x| ≤ κ / 4 * β x ^ 2 ∧
      |ε x| ≤ C * exp (-c * x) ∧ |β x| < c / (6 * κ))
    (hlim : Tendsto β atTop (𝓝 0)) (hsq : ∀ x ≥ S, β x ^ 2 ≤ 4 * C / κ * exp (-c * x)) :
    β =O[atTop] (fun s ↦ exp (-c * s)) ∧ β' =O[atTop] fun s ↦ exp (-c * s) := by
  -- `|β'| ≤ (5 κ / 4) β² + |ε| ≤ 6 C e^{-c x}`.
  have hd : ∀ x ≥ S, |β' x| ≤ 6 * C * exp (-c * x) := fun x hx ↦ by
    obtain ⟨-, hrx, hex, -⟩ := hS x hx
    have h5 : 5 * κ / 4 * β x ^ 2 ≤ 5 * C * exp (-c * x) := by
      have := mul_le_mul_of_nonneg_left (hsq x hx) (by positivity : 0 ≤ 5 * κ / 4)
      rwa [← mul_assoc, show 5 * κ / 4 * (4 * C / κ) = 5 * C by field_simp] at this
    obtain ⟨hr₁, hr₂⟩ := abs_le.1 hrx
    obtain ⟨he₁, he₂⟩ := abs_le.1 hex
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (β x)], by nlinarith [sq_nonneg (β x)]⟩
  -- Integrating from `+∞`, `|β| ≤ (6 C / c) e^{-c x}`.
  have hE : ∀ x, HasDerivAt (fun x ↦ 6 * C / c * exp (-c * x)) (-(6 * C * exp (-c * x))) x :=
    fun x ↦ by
      convert (((hasDerivAt_id' x).const_mul (-c)).exp).const_mul (6 * C / c) using 1
      field_simp
  have hE₀ : Tendsto (fun x ↦ 6 * C / c * exp (-c * x)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul (6 * C / c)
  have hb := abs_le_of_abs_deriv_le_neg_deriv (fun x hx ↦ (hS x hx).1) (fun x _ ↦ hE x)
    (fun x hx ↦ (hd x hx).trans_eq (neg_neg _).symm) hlim hE₀
  refine ⟨IsBigO.of_bound (6 * C / c) ?_, IsBigO.of_bound (6 * C) ?_⟩ <;>
    filter_upwards [eventually_ge_atTop S] with x hx <;>
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  exacts [hb x hx, hd x hx]

/-- *Exponential decay or the fold rate.* Let $`\kappa > 0` and $`c > 0`, and let {lean}`β` tend to
$`0` at $`+\infty`, with derivative {lean}`β'` near $`+\infty`, and solve the center equation up to
an exponentially small remainder: $`\beta' + \kappa \beta^2 = r + \varepsilon` with
$`r = o(\beta^2)` and $`\varepsilon = O(e^{-c s})`. Then either {lean}`β` and {lean}`β'` are both
$`O(e^{-c s})`, or {lean}`β` solves the center equation $`\beta' = -\kappa \beta^2 + o(\beta^2)` and
is eventually positive, so that it decays like $`(\kappa s)^{-1}`
({name}`IsCenterEquationSolution.isEquivalent`). -/
theorem isBigO_exp_or_isCenterEquationSolution (hκ : 0 < κ) (hc : 0 < c)
    (hβ : ∀ᶠ s in atTop, HasDerivAt β (β' s) s)
    (hr : (fun s ↦ β' s + κ * β s ^ 2 - ε s) =o[atTop] fun s ↦ β s ^ 2)
    (hε : ε =O[atTop] fun s ↦ exp (-c * s)) (hlim : Tendsto β atTop (𝓝 0)) :
    (β =O[atTop] (fun s ↦ exp (-c * s)) ∧ β' =O[atTop] fun s ↦ exp (-c * s)) ∨
      (IsCenterEquationSolution κ β β' ∧ ∀ᶠ s in atTop, 0 < β s) := by
  obtain ⟨C, hC, S, hS⟩ := exists_forall_ge_bounds hκ hc hβ hr hε hlim
  by_cases h : ∃ s₁ ≥ S, 4 * C / κ * exp (-c * s₁) ≤ β s₁ ^ 2 ∧ β s₁ ≠ 0
  · -- Polynomial branch: `β` enters the region `β² ≥ (4 C / κ) e^{-c s}` at a positive value,
    -- then stays above `p e^{-c s / 4}`, which makes `ε = o(β²)`.
    obtain ⟨s₁, hs₁, hreg, hne⟩ := h
    have hpos₁ : 0 < β s₁ := (nonneg_of_le_sq hκ hc hC hS hlim hs₁ hreg).lt_of_ne' hne
    have hle : ∀ᶠ x in atTop, β s₁ * exp (c / 4 * s₁) ≤ β x * exp (c / 4 * x) :=
      eventually_atTop.2 ⟨s₁, le_mul_exp_of_le_sq hκ hc hC hS hs₁ hreg hpos₁⟩
    have hεo : ε =o[atTop] fun s ↦ β s ^ 2 :=
      hε.trans_isLittleO (isLittleO_exp_sq_of_le_mul_exp hc (mul_pos hpos₁ (exp_pos _)) hle)
    refine Or.inr ⟨⟨hβ, (hr.add hεo).congr_left fun s ↦ by ring, hlim⟩, ?_⟩
    filter_upwards [hle] with x hx
    exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hpos₁ (exp_pos _)) hx) (exp_pos _).le
  · -- Exponential branch: `β² < (4 C / κ) e^{-c s}` wherever `β ≠ 0`.
    push Not at h
    refine Or.inl (isBigO_exp_of_forall_sq_le hκ hc hC hS hlim fun x hx ↦ ?_)
    by_cases hreg : 4 * C / κ * exp (-c * x) ≤ β x ^ 2
    · rw [h x hx hreg, zero_pow two_ne_zero]
      positivity
    · exact (not_le.1 hreg).le

/-- *The fold rate when the decay is not exponential.* Let $`\kappa > 0` and $`c > 0`, and let
{lean}`β` tend to $`0` at $`+\infty`, with derivative {lean}`β'` near $`+\infty`, and solve
$`\beta' + \kappa \beta^2 = r + \varepsilon` with $`r = o(\beta^2)` and
$`\varepsilon = O(e^{-c s})`. If {lean}`β` is not $`O(e^{-c s})`, then $`\beta =\Theta s^{-1}` and
$`\beta' =\Theta (s^2)^{-1}` at $`+\infty`. -/
theorem isTheta_of_not_isBigO_exp (hκ : 0 < κ) (hc : 0 < c)
    (hβ : ∀ᶠ s in atTop, HasDerivAt β (β' s) s)
    (hr : (fun s ↦ β' s + κ * β s ^ 2 - ε s) =o[atTop] fun s ↦ β s ^ 2)
    (hε : ε =O[atTop] fun s ↦ exp (-c * s)) (hlim : Tendsto β atTop (𝓝 0))
    (hne : ¬β =O[atTop] fun s ↦ exp (-c * s)) :
    β =Θ[atTop] (fun s ↦ s⁻¹) ∧ β' =Θ[atTop] fun s ↦ (s ^ 2)⁻¹ := by
  obtain h | ⟨h, hpos⟩ := isBigO_exp_or_isCenterEquationSolution hκ hc hβ hr hε hlim
  · exact absurd h.1 hne
  · have hne' : ¬β =ᶠ[atTop] 0 := fun h0 ↦ by
      obtain ⟨x, hx, hx0⟩ := (hpos.and h0).exists
      exact hx.ne' hx0
    exact ⟨h.isTheta hκ hne', h.isTheta_deriv hκ hne'⟩

end TauCeti
