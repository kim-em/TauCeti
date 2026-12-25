/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.MarketImpact.FeedbackVolatility
import scripts.DocRoles

set_option doc.verso true

/-!
# Feedback prices in residual-cash coordinates

For a claim of strike $`K` maturing at $`T`, with price $`C(x, t)` and constant short rate $`r`, the
_residual-cash price_ ({forward}`TauCeti.Finance.residualCashPrice`) is

$`P(x, t) = C(x, t) - x + K e^{-r (T - t)}`,

the value of the claim after selling one share and lending the discounted strike. For the
Black–Scholes call $`C(x, t) =` {forward_lean}`TauCeti.BlackScholes.callPrice x r σ K (T - t)` it
is, by put–call parity ({name}`TauCeti.BlackScholes.putPrice_eq_callPrice`), the Black–Scholes put
{forward_lean}`TauCeti.BlackScholes.putPrice x r σ K (T - t)`. For $`\sigma > 0`, $`K > 0` and
$`T - t > 0` this put vanishes far out of the money
({name (scope := "TauCeti.Probability.Finance.BlackScholes.Limits")}`TauCeti.BlackScholes.tendsto_putPrice_spot_atTop`).
A price vanishing at zero spot has residual-cash price $`K e^{-r (T - t)}` there. The coordinate
change shifts the delta by one and keeps the gamma: $`\partial_x C = \partial_x P + 1`,
$`\partial_{xx} C = \partial_{xx} P` and $`\partial_t C = \partial_t P - r K e^{-r (T - t)}`.

Program traders hedging finitely many claims $`i` with weights $`q_i(t)` demand
$`H = \sum_i q_i \partial_x C_i`, which in residual-cash coordinates is
$`\sum_i q_i (1 + \partial_x P_i)`. The static portfolio $`x - K e^{-r(T-t)}` solves the feedback
pricing equation for every demand, so the feedback residual of $`C_i` equals that of $`P_i` under
the rewritten demand ({forward}`TauCeti.Finance.linearFeedbackResidual_eq_residualCashPrice`). If
moreover every spot delta $`\partial_x P_j` is differentiable at $`x`, the rewritten demand has spot
derivative $`\sum_j q_j \partial_{xx} P_j` there, and with $`Q = \sum_i q_i` the feedback equation
of $`P_i` at $`(x, t)` expands to

$`\partial_t P_i + \left(\frac{\sigma x (1 - Q - \sum_j q_j \partial_x P_j)}{1 - Q - \sum_j q_j (\partial_x P_j + x \partial_{xx} P_j)}\right)^2 \frac{\partial_{xx} P_i}{2} + r (x \partial_x P_i - P_i) = 0`.

The coefficient starts from the baseline $`1 - Q`, the total program-trader weight; for $`n` claims
with weights $`\rho / n` this is $`1 - \rho`, and with weights $`\rho` it is $`1 - n \rho`. For
constant weights the aggregate $`S = \sum_i q_i P_i` therefore solves a closed scalar feedback
equation with demand $`Q + \partial_x S`
({forward}`TauCeti.Finance.linearFeedbackResidual_sum_mul_residualCashPrice`); time-dependent
weights add the terms $`\sum_i q_i' P_i` ({name}`TauCeti.Finance.linearFeedbackResidual_sum_mul`).
The coordinate change preserves these residual equations; it does not turn the nonlinear call
pricing operator into a put pricing operator.

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, §5.1,
  (5.1)–(5.4); the weights in (5.4) enter through their total mass $`Q`.
-/

public section

noncomputable section

open Real Filter Topology

namespace TauCeti.Finance

/-! ### The residual-cash price -/

/-- The residual-cash price $`C(x, t) - x + K e^{-r (T - t)}` of a spot-first price $`C(x, t)`
of a claim with strike {lean}`K` maturing at {lean}`T`, for the short rate {lean}`r`. -/
def residualCashPrice (r T K : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  C x t - x + K * exp (-r * (T - t))

/-- Unfold the residual-cash price. -/
theorem residualCashPrice_def (r T K : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) :
    residualCashPrice r T K C x t = C x t - x + K * exp (-r * (T - t)) :=
  (rfl)

variable {r T K x t : ℝ} {C : ℝ → ℝ → ℝ}

/-- At zero spot, a price vanishing there has the discounted strike as residual-cash price. -/
theorem residualCashPrice_zero_spot (h : C 0 t = 0) :
    residualCashPrice r T K C 0 t = K * exp (-r * (T - t)) := by
  simp [residualCashPrice_def, h]

/-- The spot derivative of the residual-cash price is the delta minus one. -/
theorem hasDerivAt_residualCashPrice_spot {C' : ℝ} (hC : HasDerivAt (fun y ↦ C y t) C' x) :
    HasDerivAt (fun y ↦ residualCashPrice r T K C y t) (C' - 1) x :=
  (hC.sub (hasDerivAt_id x)).add_const _

/-- The time derivative of the residual-cash price is the time derivative of the price plus the
interest $`r K e^{-r (T - t)}` on the discounted strike. -/
theorem hasDerivAt_residualCashPrice_time {C' : ℝ} (hC : HasDerivAt (fun u ↦ C x u) C' t) :
    HasDerivAt (fun u ↦ residualCashPrice r T K C x u) (C' + r * K * exp (-r * (T - t))) t := by
  have he : HasDerivAt (fun u ↦ -r * (T - u)) r t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul (-r)
  simp only [residualCashPrice_def]
  convert (hC.sub_const x).add (he.exp.const_mul K) using 1
  ring

/-- The spot derivative of the residual-cash price, where the price is differentiable in the
spot. -/
theorem deriv_residualCashPrice_spot (hC : DifferentiableAt ℝ (fun y ↦ C y t) x) :
    deriv (fun y ↦ residualCashPrice r T K C y t) x = deriv (fun y ↦ C y t) x - 1 :=
  (hasDerivAt_residualCashPrice_spot hC.hasDerivAt).deriv

/-- The residual-cash price has the same gamma as the price, where the price is differentiable in
the spot near {lean}`x`. -/
theorem deriv_deriv_residualCashPrice_spot
    (hC : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y ↦ C y t) y) :
    deriv (deriv fun y ↦ residualCashPrice r T K C y t) x = deriv (deriv fun y ↦ C y t) x := by
  have h : (deriv fun y ↦ residualCashPrice r T K C y t) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun y ↦ C y t) y - 1 :=
    hC.mono fun _ hy ↦ deriv_residualCashPrice_spot hy
  rw [h.deriv_eq, deriv_sub_const]

/-- The time derivative of the residual-cash price, where the price is differentiable in time. -/
theorem deriv_residualCashPrice_time (hC : DifferentiableAt ℝ (fun u ↦ C x u) t) :
    deriv (fun u ↦ residualCashPrice r T K C x u) t =
      deriv (fun u ↦ C x u) t + r * K * exp (-r * (T - t)) :=
  (hasDerivAt_residualCashPrice_time hC.hasDerivAt).deriv

/-! ### The feedback equations in residual-cash coordinates -/

variable {ι : Type*} [Fintype ι] {σ : ℝ}

/-- The residual-cash demand $`\sum_j q_j(t) (1 + \partial_x P_j)` agrees near {lean}`x` with the
hedging demand $`\sum_j q_j(t) \partial_x C_j` when every price is differentiable in the spot near
{lean}`x`. -/
private theorem residualCashDemand_eventuallyEq {q : ι → ℝ → ℝ} {K : ι → ℝ}
    {C : ι → ℝ → ℝ → ℝ} (hCx : ∀ j, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y ↦ C j y t) y) :
    (fun y ↦ ∑ j, q j t * deriv (fun z ↦ C j z t) y) =ᶠ[𝓝 x]
      fun y ↦ ∑ j, q j t * (1 + deriv (fun z ↦ residualCashPrice r T (K j) (C j) z t) y) := by
  filter_upwards [eventually_all.2 hCx] with y hy
  exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_residualCashPrice_spot (hy j), add_sub_cancel]

/-- *The feedback system in residual-cash coordinates.* For prices $`C_j` of claims with strikes
$`K_j` maturing at {lean}`T`, differentiable in the spot near {lean}`x`, and with $`C_i`
differentiable in time at $`(x, t)`, the feedback residual of claim {lean}`i` under the demand
$`\sum_j q_j(t) \partial_x C_j` equals the feedback residual of its residual-cash price $`P_i` under
the same demand written as $`\sum_j q_j(t) (1 + \partial_x P_j)`. -/
theorem linearFeedbackResidual_eq_residualCashPrice {q : ι → ℝ → ℝ} {K : ι → ℝ}
    {C : ι → ℝ → ℝ → ℝ} (i : ι) (hCt : DifferentiableAt ℝ (fun u ↦ C i x u) t)
    (hCx : ∀ j, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y ↦ C j y t) y) :
    linearFeedbackResidual r σ (fun y u ↦ ∑ j, q j u * deriv (fun z ↦ C j z u) y) (C i) x t =
      linearFeedbackResidual r σ
        (fun y u ↦ ∑ j, q j u * (1 + deriv (fun z ↦ residualCashPrice r T (K j) (C j) z u) y))
        (residualCashPrice r T (K i) (C i)) x t := by
  rw [linearFeedbackResidual_congr_demand
      (H := fun y u ↦ ∑ j, q j u * deriv (fun z ↦ C j z u) y)
      (H' := fun y u ↦ ∑ j, q j u * (1 + deriv (fun z ↦ residualCashPrice r T (K j) (C j) z u) y))
      (residualCashDemand_eventuallyEq hCx),
    linearFeedbackResidual_def, linearFeedbackResidual_def, deriv_residualCashPrice_time hCt,
    deriv_deriv_residualCashPrice_spot (hCx i), deriv_residualCashPrice_spot (hCx i).self_of_nhds,
    residualCashPrice_def]
  ring

/-- *The aggregate residual-cash equation.* For constant program-trader weights $`q_j`, total weight
$`Q = \sum_j q_j`, and prices $`C_j` differentiable in time at $`(x, t)` and in the spot near
{lean}`x` with spot derivatives differentiable at {lean}`x`, the aggregate residual-cash price
$`S = \sum_j q_j P_j` has, under the closed demand $`Q + \partial_x S`, the feedback residual
$`\sum_i q_i R_i`, where $`R_i` is the feedback residual of claim $`i` under the hedging demand
$`\sum_j q_j \partial_x C_j`. In particular, when every claim solves its feedback equation at
$`(x, t)`, so does $`S`, for a coefficient whose baseline is $`1 - Q`. -/
theorem linearFeedbackResidual_sum_mul_residualCashPrice {q : ι → ℝ} {K : ι → ℝ}
    {C : ι → ℝ → ℝ → ℝ} (hCt : ∀ j, DifferentiableAt ℝ (fun u ↦ C j x u) t)
    (hCx : ∀ j, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y ↦ C j y t) y)
    (hCxx : ∀ j, DifferentiableAt ℝ (deriv fun y ↦ C j y t) x) :
    linearFeedbackResidual r σ
        (fun y u ↦ ∑ j, q j + deriv (fun z ↦ ∑ j, q j * residualCashPrice r T (K j) (C j) z u) y)
        (fun y u ↦ ∑ j, q j * residualCashPrice r T (K j) (C j) y u) x t =
      ∑ i, q i * linearFeedbackResidual r σ
        (fun y u ↦ ∑ j, q j * deriv (fun z ↦ C j z u) y) (C i) x t := by
  -- Each residual-cash price inherits the regularity of its price.
  have hPx (j : ι) : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (fun y ↦ residualCashPrice r T (K j) (C j) y t) y :=
    (hCx j).mono fun y hy ↦ (hasDerivAt_residualCashPrice_spot hy.hasDerivAt).differentiableAt
  have hPxx (j : ι) :
      DifferentiableAt ℝ (deriv fun y ↦ residualCashPrice r T (K j) (C j) y t) x := by
    have h : (deriv fun y ↦ residualCashPrice r T (K j) (C j) y t) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun y ↦ C j y t) y - 1 :=
      (hCx j).mono fun _ hy ↦ deriv_residualCashPrice_spot hy
    exact ((hCxx j).sub_const 1).congr_of_eventuallyEq h
  have hPt (j : ι) : DifferentiableAt ℝ (fun u ↦ residualCashPrice r T (K j) (C j) x u) t :=
    (hasDerivAt_residualCashPrice_time (hCt j).hasDerivAt).differentiableAt
  -- The closed demand `Q + ∂ₓS` is the residual-cash demand `∑ⱼ qⱼ (1 + ∂ₓPⱼ)` near `x`.
  have hdemand : (fun y ↦ ∑ j, q j +
        deriv (fun z ↦ ∑ j, q j * residualCashPrice r T (K j) (C j) z t) y) =ᶠ[𝓝 x]
      fun y ↦ ∑ j, q j * (1 + deriv (fun z ↦ residualCashPrice r T (K j) (C j) z t) y) := by
    filter_upwards [eventually_all.2 hPx] with y hy
    rw [(HasDerivAt.fun_sum fun j _ ↦ (hy j).hasDerivAt.const_mul (q j)).deriv,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [linearFeedbackResidual_congr_demand (H' := fun y u ↦
      ∑ j, q j * (1 + deriv (fun z ↦ residualCashPrice r T (K j) (C j) z u) y)) hdemand,
    linearFeedbackResidual_sum_mul (w := fun j _ ↦ q j) (fun _ ↦ differentiableAt_const _) hPt hPx
      hPxx]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [linearFeedbackResidual_eq_residualCashPrice (q := fun j _ ↦ q j) i (hCt i) hCx, deriv_const,
      zero_mul, add_zero]

end TauCeti.Finance
