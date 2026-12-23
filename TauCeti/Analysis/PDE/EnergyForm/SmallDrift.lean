/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.EnergyForm.Garding
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy form under a small drift, and splitting off the mass term

Facts about the energy form {name}`TauCeti.PDE.energyFormH1` of
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`, used to treat the drift and the
mass term separately.

* {forward}`TauCeti.PDE.energyFormH1_eq_energyFormH1_zero_add_setIntegral`: with bounded
  coefficients, $`a_{b,c}(u, v) = a_{b,0}(u, v) + \int_{\Omega} c u v`, so the mass term can be
  moved to the right-hand side of an equation.
* {forward}`TauCeti.PDE.energyFormH1_add_const_left_eq_add_setIntegral`: consequently, on a domain
  of finite measure, $`a_{b,c}(u + \delta, v) = a_{b,c}(u, v) + \int_{\Omega} c \delta v` for every
  constant $`\delta`.
* {forward}`TauCeti.PDE.energyFormH1_add_const_left_eq_of_ae_mul_eq`: the shift can instead be
  absorbed into the mass coefficient, $`a_{b,c'}(u + \delta, v) = a_{b,c}(u, v)` when
  $`c' (u + \delta) = c u`.
* {forward}`TauCeti.PDE.exists_forall_energyFormH1_add_const_eq_zero`: in particular, a weak
  solution $`u \ge -T` of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0` shifted
  by $`\delta \ge 2T` is a weak solution with a mass coefficient $`c'`, $`|c'| \le |c|`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sq_le_energyFormH1_self_of_small_drift`:
  Gårding's inequality absorbs a drift that is small against the gradient,
  $`2\beta \|u\|_{L^2} \le \lambda \|\nabla u\|_{L^2}`, giving
  $`(\lambda/4) \|\nabla u\|^2_{L^2} \le a(u, u)`. On $`H^1_0` of a ball of radius $`\rho` this
  holds when $`2\beta\rho \le \lambda`, by the Poincaré inequality
  {name (scope := "TauCeti.Analysis.Sobolev.FiniteMeasure")}`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_eq_ball`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma : ℝ}

/-- *Splitting off the mass term.* With an essentially bounded energy density for the principal and
drift coefficients and a bounded mass coefficient {lean}`c`, the energy form of
$`-\partial_i(a^{ij} \partial_j \cdot) + b^i \partial_i + c` is that of
$`-\partial_i(a^{ij} \partial_j \cdot) + b^i \partial_i` plus the $`L^2` pairing of $`c u` with
{lean}`v`:

$`a_{b,c}(u, v) = a_{b,0}(u, v) + \int_{\Omega} c u v`. -/
theorem energyFormH1_eq_energyFormH1_zero_add_setIntegral {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v =
      energyFormH1 a b 0 u v + ∫ x in Omega, c x * W1p.value u x * W1p.value v x ∂mu := by
  have hC : MemLp (fun x => c x * W1p.value u x) 2 (mu.restrict Omega) :=
    hc.fun_mul (Lp.memLp _)
  have hCv : Integrable (fun x => c x * W1p.value u x * W1p.value v x) (mu.restrict Omega) :=
    hC.integrable_mul (Lp.memLp _)
  rw [energyFormH1_def, energyFormH1_def,
    ← integral_add (integrable_energyIntegrand_jetField (c := 0) hab u v) hCv]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    Pi.zero_apply]
  ring

/-- *Shifting by a constant in the presence of a mass term.* On a domain of finite measure, with an
essentially bounded energy density for the principal and drift coefficients and a bounded mass
coefficient {lean}`c`, adding a constant {lean}`δ` to the left argument of the energy form adds the
pairing of $`c \delta` with the right argument:

$`a_{b,c}(u + \delta, v) = a_{b,c}(u, v) + \int_{\Omega} c \delta v`.

Without a mass term this is {name}`TauCeti.PDE.energyFormH1_add_const_left`. -/
theorem energyFormH1_add_const_left_eq_add_setIntegral [IsFiniteMeasure (mu.restrict Omega)]
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (u v : W1p mu Omega 2) (δ : ℝ) :
    energyFormH1 a b c (u + W1p.const δ) v =
      energyFormH1 a b c u v + ∫ x in Omega, c x * δ * W1p.value v x ∂mu := by
  have hint : ∀ w : W1p mu Omega 2,
      Integrable (fun x => c x * W1p.value w x * W1p.value v x) (mu.restrict Omega) :=
    fun w => by
      have hC : MemLp (fun x => c x * W1p.value w x) 2 (mu.restrict Omega) :=
        hc.fun_mul (Lp.memLp _)
      exact hC.integrable_mul (Lp.memLp _)
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc (u + W1p.const δ),
    energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc u, energyFormH1_add_const_left,
    add_assoc, ← integral_add (hint u) ((hint (W1p.const δ)).congr ?_)]
  · refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [W1p.value_add_const_ae u δ] with x hx
    rw [hx]
    ring
  · filter_upwards [W1p.value_const_ae (mu := mu) (Omega := Omega) (p := 2) δ] with x hx
    rw [hx]

/-- *Absorbing a constant shift into the mass coefficient.* On a domain of finite measure, if the
mass coefficients {lean}`c` and {lean}`c'` satisfy $`c' (u + \delta) = c u` almost everywhere on
$`\Omega`, then the energy forms agree:

$`a_{b,c'}(u + \delta, v) = a_{b,c}(u, v)`.

So if {lean}`u` solves $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0` weakly, then
$`u + \delta` solves the equation with the mass coefficient {lean}`c'`, for instance
$`c' = c u / (u + \delta)` where $`u + \delta` does not vanish. -/
theorem energyFormH1_add_const_left_eq_of_ae_mul_eq [IsFiniteMeasure (mu.restrict Omega)]
    {c' : EuclideanSpace ℝ ι → ℝ} (u v : W1p mu Omega 2) {δ : ℝ}
    (h : ∀ᵐ x ∂mu.restrict Omega, c' x * (W1p.value u x + δ) = c x * W1p.value u x) :
    energyFormH1 a b c' (u + W1p.const δ) v = energyFormH1 a b c u v := by
  rw [energyFormH1_def, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_add_const_ae u δ, h] with x hx hc
  simp only [energyIntegrand_apply, jetField_apply, W1p.gradient_add_const, massForm_apply, hx,
    hc]

/-- *A shifted solution with an adjusted mass coefficient.* On a domain of finite measure, let
$`u \in H^1(\Omega)` solve $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0` weakly
with $`u \ge -T` almost everywhere, $`T \ge 0`, and let $`\delta \ge 2T`. Then $`u + \delta` solves
the same equation with a measurable mass coefficient $`c'`, $`|c'| \le |c|`, namely
$`c' = c u / (u + \delta)` where $`u \ge -T`
({name}`TauCeti.PDE.energyFormH1_add_const_left_eq_of_ae_mul_eq`). -/
theorem exists_forall_energyFormH1_add_const_eq_zero [IsFiniteMeasure (mu.restrict Omega)]
    (hc : AEStronglyMeasurable c (mu.restrict Omega)) {u : W1p mu Omega 2} {T δ : ℝ}
    (hT : 0 ≤ T) (hδ : 2 * T ≤ δ)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0)
    (hlow : ∀ᵐ x ∂mu.restrict Omega, -T ≤ W1p.value u x) :
    ∃ c' : EuclideanSpace ℝ ι → ℝ, AEStronglyMeasurable c' (mu.restrict Omega) ∧
      (∀ x, ‖c' x‖ ≤ ‖c x‖) ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c' (u + W1p.const δ) (v : W1p mu Omega 2) = 0 := by
  set m : EuclideanSpace ℝ ι → ℝ := fun x => max (W1p.value u x) (-T)
  have hm : AEMeasurable m (mu.restrict Omega) :=
    (Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.max aemeasurable_const
  refine ⟨fun x => c x * (m x / (m x + δ)),
    hc.mul (hm.div (hm.add_const _)).aestronglyMeasurable, fun x => ?_, fun v => ?_⟩
  · -- `|m| ≤ m + δ` since `m ≥ -T` and `δ ≥ 2T`.
    have hmx : -T ≤ m x := le_max_right _ _
    rw [norm_mul, Real.norm_eq_abs (m x / _), abs_div,
      abs_of_nonneg (by linarith : 0 ≤ m x + δ)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith))
  rw [energyFormH1_add_const_left_eq_of_ae_mul_eq u _ ?_, hu v]
  filter_upwards [hlow] with x hx
  have hmx : m x = W1p.value u x := max_eq_left hx
  rw [hmx]
  rcases eq_or_ne (W1p.value u x + δ) 0 with h0 | h0
  · -- Then `u = -δ ≥ -T` and `δ ≥ 2T ≥ 0`, so `u = 0`.
    have : W1p.value u x = 0 := by linarith
    simp [this]
  · field_simp

namespace UniformlyEllipticOn

variable [DecidableEq ι]

/-- *Coercivity under a small drift.* Let {lean}`a` be uniformly elliptic on $`\Omega` with
constants $`\lambda, \Lambda`, let the drift satisfy $`\|b\| \le \beta`, and let the mass
coefficient satisfy $`0 \le c \le \gamma` on $`\Omega`. If the drift is small against the gradient
of {lean}`u`, $`2\beta \|u\|_{L^2} \le \lambda \|\nabla u\|_{L^2}`, then Gårding's inequality
absorbs the drift term:

$`(\lambda/4) \|\nabla u\|^2_{L^2} \le a(u, u)`.

On $`H^1_0(\Omega)` the smallness holds when $`2\beta P \le \lambda` for a Poincaré constant $`P` of
$`\Omega`, for instance when $`2\beta\rho \le \lambda` on a ball of radius $`\rho`. -/
theorem mul_norm_gradient_sq_le_energyFormH1_self_of_small_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : 2 * beta * ‖W1p.value u‖ ≤ lam * ‖W1p.gradient u‖) :
    lam / 4 * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hlam := h.pos
  -- Gårding's inequality with the drift bound `max β 0`, which is nonnegative.
  have hg := garding_energyFormH1_self h ha hb hc
    (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg u
  have hsmall : 2 * max beta 0 * ‖W1p.value u‖ ≤ lam * ‖W1p.gradient u‖ := by
    rcases le_total beta 0 with hβ | hβ
    · rw [max_eq_right hβ, mul_zero, zero_mul]
      positivity
    · rwa [max_eq_left hβ]
  -- `β²‖u‖² ≤ (λ²/4)‖∇u‖²`, so the drift defect is at most `(λ/8)‖∇u‖²`.
  have hsq := mul_self_le_mul_self (by positivity) hsmall
  have hdefect : max beta 0 ^ 2 / (2 * lam) * ‖W1p.value u‖ ^ 2 ≤
      lam / 8 * ‖W1p.gradient u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [sq_nonneg ‖W1p.gradient u‖]

end UniformlyEllipticOn

end PDE

end TauCeti
