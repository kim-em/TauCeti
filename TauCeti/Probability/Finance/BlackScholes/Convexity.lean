/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.BlackScholes.Greeks
public import TauCeti.Probability.Finance.Comparison
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Probability.Finance.BlackScholes.Variation
import scripts.DocRoles

set_option doc.verso true

/-!
# Gamma and vega of convex claims

A claim whose payoff $`h` is convex in the spot has a price $`C(s, t)` which is convex in the spot
at every earlier time, and which increases with the volatility. In terms of the Greeks: the gamma
$`\Gamma = \partial^2 C/\partial s^2` and the vega $`V = \partial C/\partial\sigma` are nonnegative.
These signs enter the first-order theory of feedback prices from dynamic hedging: the source of the
first-order correction of a claim's price is minus its gamma times a weighted sum of the gammas of
the hedged claims, and the first-order shift of the implied volatility is a ratio of integrals
against the vega.

Both follow from the minimum principle for backward equations of pricing type
({name}`TauCeti.Finance.nonneg_of_pde_nonpos_of_terminal_nonneg`), applied to the equations that the
Greeks satisfy, and neither uses a closed form for the price:

* Differentiating the Black–Scholes equation
  $`C_t + \frac{\sigma^2 s^2}{2} C_{ss} + r (s C_s - C) = 0` twice in the spot, for a volatility
  $`\sigma(t)` and a rate $`r(t)` depending only on time, gives the equation
  $`\Gamma_t + \frac{\sigma^2 s^2}{2} \Gamma_{ss} + (2 \sigma^2 + r) s \Gamma_s + (\sigma^2 + r) \Gamma = 0`
  for the gamma ({forward}`TauCeti.BlackScholes.pde_deriv_deriv_of_residual_eq_zero`). It has
  bounded coefficients, so a gamma of two-ended polynomial growth which is nonnegative at maturity
  stays nonnegative ({forward}`TauCeti.BlackScholes.deriv_deriv_nonneg_of_residual_eq_zero`); for a
  convex differentiable payoff the gamma is nonnegative at maturity
  ({forward}`TauCeti.BlackScholes.deriv_deriv_nonneg_of_convexOn`).
* Differentiating in the volatility gives the Black–Scholes equation for the vega with the source
  $`-\sigma s^2 \Gamma` ({name}`TauCeti.BlackScholes.residual_deriv_eq_neg_mul_deriv_deriv`). For
  $`\sigma \ge 0` and $`\Gamma \ge 0` the source is nonpositive, so a vega of two-ended polynomial
  growth which is nonnegative at maturity, for instance zero when the payoff does not depend on the
  volatility, stays nonnegative
  ({forward}`TauCeti.BlackScholes.deriv_volatility_nonneg_of_residual_eq_zero`).

The growth class $`|u| \le A (s^p + s^{-p})` of the minimum principle contains gammas which blow
up like $`1 / s` at zero spot, so no condition at $`s = 0` is imposed.

## Main declarations

* {forward}`TauCeti.BlackScholes.pde_deriv_deriv_of_residual_eq_zero`: the equation for the gamma.
* {forward}`TauCeti.BlackScholes.deriv_deriv_nonneg_of_convexOn`: the gamma of a convex claim is
  nonnegative.
* {forward}`TauCeti.BlackScholes.deriv_volatility_nonneg_of_residual_eq_zero`: the vega of a claim
  with nonnegative gamma is nonnegative.

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, §4.
* P. Wilmott, S. Howison, J. Dewynne, _The Mathematics of Financial Derivatives_, Cambridge
  University Press, 1995.
-/

public section

open Set Filter Topology

namespace TauCeti.BlackScholes

/-! ### The equation for gamma -/

section Gamma

variable {C : ℝ → ℝ → ℝ} {σ r : ℝ → ℝ} {t₀ T : ℝ}

/-- Differentiating twice in the spot $`x` an identity $`e_0 + a x^2 d_2 + b (x d_1 - d_0) = 0`
which holds near {lean}`s`, where $`d_{k+1}` is the derivative of $`d_k` and $`e_{k+1}` that of
$`e_k`. -/
private theorem add_mul_add_mul_eq_zero_of_eventually {d₀ d₁ d₂ d₃ d₄ e₀ e₁ : ℝ → ℝ}
    {e₂ a b s : ℝ} (hd₀ : ∀ᶠ x in 𝓝 s, HasDerivAt d₀ (d₁ x) x)
    (hd₁ : ∀ᶠ x in 𝓝 s, HasDerivAt d₁ (d₂ x) x) (hd₂ : ∀ᶠ x in 𝓝 s, HasDerivAt d₂ (d₃ x) x)
    (hd₃ : HasDerivAt d₃ (d₄ s) s) (he₀ : ∀ᶠ x in 𝓝 s, HasDerivAt e₀ (e₁ x) x)
    (he₁ : HasDerivAt e₁ e₂ s)
    (h : ∀ᶠ x in 𝓝 s, e₀ x + a * x ^ 2 * d₂ x + b * (x * d₁ x - d₀ x) = 0) :
    e₂ + a * s ^ 2 * d₄ s + (4 * a + b) * s * d₃ s + (2 * a + b) * d₂ s = 0 := by
  -- The first derivative of the identity vanishes near `s`.
  have h₁ : ∀ᶠ x in 𝓝 s, e₁ x + a * (2 * x * d₂ x + x ^ 2 * d₃ x) + b * (x * d₂ x) = 0 := by
    filter_upwards [hd₀, hd₁, hd₂, he₀, h.eventually_nhds] with x hd₀ hd₁ hd₂ he₀ hx
    have hQ := (he₀.add (((hasDerivAt_pow 2 x).const_mul a).mul hd₂)).add
      ((((hasDerivAt_id x).mul hd₁).sub hd₀).const_mul b)
    have := hQ.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (hx.mono fun y hy ↦ by simpa using hy))
    simp only [id] at this
    linear_combination this
  have hQ₁ := (he₁.add ((((((hasDerivAt_id s).const_mul 2).mul hd₂.self_of_nhds).add
    ((hasDerivAt_pow 2 s).mul hd₃))).const_mul a)).add
    (((hasDerivAt_id s).mul hd₂.self_of_nhds).const_mul b)
  have := hQ₁.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    (h₁.mono fun y hy ↦ by simpa using hy))
  simp only [id] at this
  linear_combination this

/-- *The equation for gamma.* If {lean}`C` is jointly $`C^4` and solves the Black–Scholes equation
$`C_t + \frac{\sigma(t)^2 s^2}{2} C_{ss} + r(t) (s C_s - C) = 0` for $`s > 0`, $`t_0 < t < T`, with
volatility $`\sigma(t)` and rate $`r(t)` depending only on time, then its gamma $`\Gamma = C_{ss}`
solves
$`\Gamma_t + \frac{\sigma(t)^2 s^2}{2} \Gamma_{ss} + (2 \sigma(t)^2 + r(t)) s \Gamma_s + (\sigma(t)^2 + r(t)) \Gamma = 0`
there. This is not the Black–Scholes equation: differentiating twice in the spot changes the first-
and zeroth-order coefficients. -/
theorem pde_deriv_deriv_of_residual_eq_zero
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 4 (Function.uncurry C) (s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → residual (r t) (σ t) C s t = 0)
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo t₀ T) :
    deriv (fun u ↦ deriv (deriv fun x ↦ C x u) s) t +
        σ t ^ 2 * s ^ 2 / 2 * deriv (deriv (deriv (deriv fun x ↦ C x t))) s +
        (2 * σ t ^ 2 + r t) * s * deriv (deriv (deriv fun x ↦ C x t)) s +
        (σ t ^ 2 + r t) * deriv (deriv fun x ↦ C x t) s = 0 := by
  set U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo t₀ T
  set g : ℝ × ℝ → ℝ := Function.uncurry C with hg
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hCU : ContDiffOn ℝ 4 g U := fun p hp ↦ (hC hp.1 hp.2).contDiffWithinAt
  have hst : (s, t) ∈ U := ⟨hs, ht⟩
  have hiter {k : ℕ} (hk : k ≤ 4) {x u : ℝ} (hxu : (x, u) ∈ U) :
      deriv^[k] (fun y ↦ C y u) x = iteratedFDerivAlong ℝ (List.replicate k (1, 0)) g (x, u) :=
    hCU.iterate_deriv_slice_left_eq_iteratedFDerivAlong hU (by exact_mod_cast hk) hxu
  have hnear : ∀ᶠ x in 𝓝 s, (x, t) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hst)
  -- Along the spot line through `(s, t)`, each `iteratedFDerivAlong ℝ l g (·, t)` has derivative
  -- `iteratedFDerivAlong ℝ ((1, 0) :: l) g`.
  have hspot (l : List (ℝ × ℝ)) (hl : l.length ≤ 3) : ∀ᶠ x in 𝓝 s,
      HasDerivAt (fun y ↦ iteratedFDerivAlong ℝ l g (y, t))
        (iteratedFDerivAlong ℝ ((1, 0) :: l) g (x, t)) x :=
    hnear.mono fun _ hx ↦ (hC hx.1 hx.2).hasDerivAt_iteratedFDerivAlong_slice_left l
      (by norm_cast; omega)
  have h2 := hiter (k := 2) (by norm_num) hst
  have h3 := hiter (k := 3) (by norm_num) hst
  have h4 := hiter (k := 4) le_rfl hst
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, List.replicate] at h2 h3 h4
  -- The time derivative of gamma is `iteratedFDerivAlong ℝ [(0, 1), (1, 0), (1, 0)] g`, in which
  -- the directions may be reordered.
  have hΓ : (fun u ↦ deriv (deriv fun x ↦ C x u) s) =ᶠ[𝓝 t]
      fun u ↦ iteratedFDerivAlong ℝ [(1, 0), (1, 0)] g (s, u) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hst)] with u hu using hiter (k := 2) (by norm_num) hu
  rw [hΓ.deriv_eq, ((hC hs ht).hasDerivAt_iteratedFDerivAlong_slice_right _ (by norm_num)).deriv,
    ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))).iteratedFDerivAlong_eq_of_contDiffAt
      (hC hs ht) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num), h2, h3, h4]
  -- Differentiate twice in the spot the pricing equation along the spot line through `(s, t)`.
  have h := add_mul_add_mul_eq_zero_of_eventually (a := σ t ^ 2 / 2) (b := r t)
    (d₄ := fun x ↦ iteratedFDerivAlong ℝ [(1, 0), (1, 0), (1, 0), (1, 0)] g (x, t))
    (hspot [] (by simp)) (hspot [(1, 0)] (by simp)) (hspot [(1, 0), (1, 0)] (by simp))
    (hspot [(1, 0), (1, 0), (1, 0)] (by simp)).self_of_nhds (hspot [(0, 1)] (by simp))
    (hspot [(1, 0), (0, 1)] (by simp)).self_of_nhds ?_
  · linear_combination h
  filter_upwards [hnear] with x hx
  have hres := hpde (s := x) hx.1 ht
  rw [residual_eq_iteratedFDerivAlong ((hC hx.1 ht).of_le (by norm_num))] at hres
  simp only [hg, iteratedFDerivAlong_nil, Function.uncurry_apply_pair]
  linear_combination hres

/-- *Gamma stays nonnegative.* Let the volatility $`\sigma(t)` and the rate $`r(t)` satisfy
$`\sigma^2 \le \Lambda` and $`|r| \le R` for $`t_0 < t < T`, and let {lean}`C` be jointly $`C^4` and
solve the Black–Scholes equation $`C_t + \frac{\sigma(t)^2 s^2}{2} C_{ss} + r(t) (s C_s - C) = 0`
for $`s > 0`, $`t_0 < t < T`. If its gamma $`\Gamma = C_{ss}` is continuous on $`s > 0`,
$`t_0 \le t \le T`, satisfies the two-ended growth bound $`-\Gamma \le A (s^p + s^{-p})` there, and
is nonnegative at maturity, then $`\Gamma \ge 0` for $`s > 0` and $`t_0 \le t \le T`. -/
theorem deriv_deriv_nonneg_of_residual_eq_zero {Λ R A p : ℝ}
    (hσ : ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ t ^ 2 ≤ Λ) (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 4 (Function.uncurry C) (s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → residual (r t) (σ t) C s t = 0)
    (hΓ : ContinuousOn (Function.uncurry fun s t ↦ deriv (deriv fun x ↦ C x t) s)
      (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      -deriv (deriv fun x ↦ C x t) s ≤ A * (s ^ p + s ^ (-p)))
    (hterminal : ∀ ⦃s⦄, 0 < s → 0 ≤ deriv (deriv fun x ↦ C x T) s) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → 0 ≤ deriv (deriv fun x ↦ C x t) s := by
  refine Finance.nonneg_of_pde_nonpos_of_terminal_nonneg (σ := fun _ t ↦ σ t)
    (β := fun _ t ↦ 2 * σ t ^ 2 + r t) (c := fun _ t ↦ σ t ^ 2 + r t) (B := 2 * Λ + R)
    (γ := Λ + R) (fun _ _ _ ht ↦ hσ ht) (fun _ _ t ht ↦ ?_) (fun _ _ t ht ↦ ?_) hΓ hgrowth
    (fun s hs t ht ↦ ?_) (fun s hs t ht ↦ ?_)
    (fun s hs t ht ↦ (pde_deriv_deriv_of_residual_eq_zero hC hpde hs ht).le) hterminal
  · have := abs_le.1 (hr ht)
    rw [abs_le]
    constructor <;> nlinarith [hσ ht, sq_nonneg (σ t)]
  · linarith [hσ ht, le_abs_self (r t), hr ht]
  · exact ((hC hs ht).contDiffAt_iterate_deriv_fst (m := 2) (k := 2) (by norm_num)).comp
      (f := fun x : ℝ ↦ (x, t)) s (by fun_prop)
  · exact (((hC hs ht).contDiffAt_iterate_deriv_fst (m := 1) (k := 2) (by norm_num)).comp
      (f := fun u : ℝ ↦ (s, u)) t (by fun_prop)).differentiableAt one_ne_zero

/-- *Gamma of a convex claim is nonnegative.* Let the volatility $`\sigma(t)` and the rate $`r(t)`
satisfy $`\sigma^2 \le \Lambda` and $`|r| \le R` for $`t_0 < t < T`, and let {lean}`C` be jointly
$`C^4` and solve the Black–Scholes equation
$`C_t + \frac{\sigma(t)^2 s^2}{2} C_{ss} + r(t) (s C_s - C) = 0` for $`s > 0`, $`t_0 < t < T`, with
a payoff $`C(\cdot, T)` which is convex and differentiable on $`s > 0`. If its gamma
$`\Gamma = C_{ss}` is continuous on $`s > 0`, $`t_0 \le t \le T` and satisfies the two-ended growth
bound $`-\Gamma \le A (s^p + s^{-p})` there, then $`\Gamma \ge 0` for $`s > 0` and
$`t_0 \le t \le T`. -/
theorem deriv_deriv_nonneg_of_convexOn {Λ R A p : ℝ}
    (hσ : ∀ ⦃t⦄, t ∈ Ioo t₀ T → σ t ^ 2 ≤ Λ) (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ContDiffAt ℝ 4 (Function.uncurry C) (s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → residual (r t) (σ t) C s t = 0)
    (hΓ : ContinuousOn (Function.uncurry fun s t ↦ deriv (deriv fun x ↦ C x t) s)
      (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      -deriv (deriv fun x ↦ C x t) s ≤ A * (s ^ p + s ^ (-p)))
    (hconvex : ConvexOn ℝ (Ioi 0) fun s ↦ C s T)
    (hdiff : ∀ ⦃s⦄, 0 < s → DifferentiableAt ℝ (fun x ↦ C x T) s) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → 0 ≤ deriv (deriv fun x ↦ C x t) s :=
  deriv_deriv_nonneg_of_residual_eq_zero hσ hr hC hpde hΓ hgrowth fun s hs ↦ by
    rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hs)]
    exact (hconvex.monotoneOn_deriv fun x hx ↦ hdiff hx).derivWithin_nonneg

end Gamma

/-! ### Vega -/

section Vega

variable {C : ℝ → ℝ → ℝ → ℝ} {r : ℝ → ℝ} {σ t₀ T R A p : ℝ}

/-- *Vega is nonnegative where gamma is.* Let $`C(v, s, t)` be the price at volatility $`v`, with a
rate $`r(t)` satisfying $`|r| \le R` for $`t_0 < t < T`, and let $`\sigma \ge 0`. Suppose that near
every $`(\sigma, s, t)` with $`s > 0`, $`t_0 < t < T` the family is jointly $`C^3` and solves the
Black–Scholes equation with volatility $`v` for $`v` near {lean}`σ`, and that its gamma
$`\partial_{ss} C(\sigma, \cdot, \cdot)` is nonnegative there. If the vega
$`V = \partial_v C(\sigma, \cdot, \cdot)` is continuous on $`s > 0`, $`t_0 \le t \le T`, satisfies
the two-ended growth bound $`-V \le A (s^p + s^{-p})` there and is nonnegative at maturity (for
instance zero, when the payoff does not depend on the volatility), then $`V \ge 0` for $`s > 0` and
$`t_0 \le t \le T`. -/
theorem deriv_volatility_nonneg_of_residual_eq_zero (hσ : 0 ≤ σ)
    (hr : ∀ ⦃t⦄, t ∈ Ioo t₀ T → |r t| ≤ R)
    (hC : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T →
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) (σ, s, t))
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → ∀ᶠ v in 𝓝 σ, residual (r t) v (C v) s t = 0)
    (hΓ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo t₀ T → 0 ≤ deriv (deriv fun x ↦ C σ x t) s)
    (hV : ContinuousOn (Function.uncurry fun s t ↦ deriv (fun v ↦ C v s t) σ)
      (Ioi 0 ×ˢ Icc t₀ T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T →
      -deriv (fun v ↦ C v s t) σ ≤ A * (s ^ p + s ^ (-p)))
    (hterminal : ∀ ⦃s⦄, 0 < s → 0 ≤ deriv (fun v ↦ C v s T) σ) :
    ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc t₀ T → 0 ≤ deriv (fun v ↦ C v s t) σ := by
  refine Finance.nonneg_of_pde_nonpos_of_terminal_nonneg (σ := fun _ _ ↦ σ)
    (β := fun _ t ↦ r t) (c := fun _ t ↦ -r t) (Λ := σ ^ 2) (B := R) (γ := R)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ ht ↦ hr ht) (fun _ _ _ ht ↦ (neg_le_abs _).trans (hr ht))
    hV hgrowth (fun s hs t ht ↦ ?_) (fun s hs t ht ↦ ?_) (fun s hs t ht ↦ ?_) hterminal
  · exact ((hC hs ht).contDiffAt_deriv_fst (m := 2) (by norm_num)).comp
      (f := fun x : ℝ ↦ (σ, x, t)) s (by fun_prop)
  · exact (((hC hs ht).contDiffAt_deriv_fst (m := 1) (by norm_num)).comp
      (f := fun u : ℝ ↦ (σ, s, u)) t (by fun_prop)).differentiableAt one_ne_zero
  · have h := residual_deriv_eq_neg_mul_deriv_deriv (hC hs ht) (hpde hs ht)
    rw [residual_def] at h
    have : 0 ≤ σ * s ^ 2 * deriv (deriv fun x ↦ C σ x t) s := by
      have := hΓ hs ht
      positivity
    linarith

end Vega

end TauCeti.BlackScholes
