/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.LaplaceTransform.GammaKernel
import TauCeti.Analysis.ODE.VariationOfConstants
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Slowly varying fast systems

Let $`A(t)` be a family of bounded operators on a Banach space $`F`, defined for $`t \in [a, b]`,
each of which is exponentially stable with the same constants,
$`\|\exp (s A t)\| \le C e^{-2 \gamma s}` for $`s \ge 0`, and which varies slowly in $`t`:
$`\|A t - A t'\| \le q |t - t'|`. For a small parameter $`\varepsilon > 0`, solutions of the fast
system

$`\varepsilon z' = A t z + r t`

with a forcing $`\|r t\| \le \rho` decay on the fast time scale $`t / \varepsilon`, at rate
$`\gamma / \varepsilon`, up to a term of the size of the forcing, as soon as
$`\varepsilon C q \le \gamma^2 / 2`:

* {forward}`TauCeti.norm_le_of_slowlyVarying`: for $`a \le s \le t \le b`,
  $`\|z t\| \le 2 C e^{-\gamma (t - s) / \varepsilon} \|z s\| + 2 C \rho / \gamma`.

This is the linear estimate behind the theory of singularly perturbed systems
$`x' = f (x, y, \varepsilon)`, $`\varepsilon y' = g (x, y, \varepsilon)`: along a slow trajectory
$`x(t)` the linearisation of the fast equation at the critical manifold is such a slowly varying
system, with $`A(t)` the fast Jacobian at $`x(t)`. The pointwise exponential stability of each
$`A(t)` does not suffice by itself (the Markus–Yamabe family is stable at every time but has growing
solutions); it is the smallness of $`\varepsilon` relative to the variation $`q` that makes the
frozen-time decay persist.

## Proof

Freeze the coefficient at the final time $`\tau`. By variation of constants
({name}`TauCeti.eq_exp_smul_apply_add_integral_of_hasDerivWithinAt`) for the constant operator
$`\varepsilon^{-1} A \tau`, with forcing
$`\varepsilon^{-1} ((A \sigma - A \tau) z \sigma + r \sigma)`,

$`z(\tau) = \exp\left(\frac{\tau - s}{\varepsilon} A(\tau)\right) z(s) + \int_s^\tau \exp\left(\frac{\tau - \sigma}{\varepsilon} A(\tau)\right) \varepsilon^{-1} \left((A(\sigma) - A(\tau)) z(\sigma) + r(\sigma)\right) d\sigma`.

If $`\|z \sigma\| \le M e^{-\gamma (\sigma - s) / \varepsilon} + 2 C \rho / \gamma` on $`[s, \tau]`,
the kernel bounds $`C e^{-2 \gamma (\tau - \sigma) / \varepsilon} q (\tau - \sigma)` and
$`C e^{-2 \gamma (\tau - \sigma) / \varepsilon}`, together with
$`\int_0^\infty u e^{-\gamma u / \varepsilon} du = \varepsilon^2 / \gamma^2` and
$`\int_0^\infty e^{-\gamma u / \varepsilon} du = \varepsilon / \gamma`, give
$`\|z \tau\| \le (C \|z s\| + M / 2) e^{-\gamma (\tau - s) / \varepsilon} + 2 C \rho / \gamma`.
Taking for $`M` the maximum over $`[s, t]` of
$`\max (\|z \sigma\| - 2 C \rho / \gamma) 0 \cdot e^{\gamma(\sigma - s) / \varepsilon}` and applying
this at a point where the maximum is attained gives $`M \le C \|z s\| + M / 2`, that is
$`M \le 2 C \|z s\|`.

## References

* E. Shchepakina, V. Sobolev, M. P. Mortell, *Singular Perturbations: Introduction to System Order
  Reduction Methods with Applications*, Lecture Notes in Mathematics 2114, Springer, 2014, §9.2,
  Lemma 2 (a propagator bound $`K e^{-\gamma (t - s) / \varepsilon}` for small $`\varepsilon`, here
  with explicit constants and a forcing term).
-/

public section

open MeasureTheory Set intervalIntegral Real

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The integrand of the frozen variation of constants formula. Write
$`\kappa = \gamma / \varepsilon`. If $`\|z \sigma\| \le M e^{-\kappa (\sigma - s)} + Q`, then the
kernel $`\exp (((\tau - \sigma) / \varepsilon) A \tau)` applied to
$`\varepsilon^{-1} ((A \sigma - A \tau) z \sigma + r \sigma)` is at most
$`\varepsilon^{-1} C ((q M e^{-\kappa (\tau - s)} + q Q) (\tau - \sigma) e^{-\kappa (\tau - \sigma)} + \rho e^{-\kappa (\tau - \sigma)})`.
-/
private theorem norm_exp_smul_apply_le {A : ℝ → F →L[ℝ] F} {r z : ℝ → F}
    {C γ q ρ ε s τ σ M Q : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (hσ : σ ∈ Icc s τ)
    (hA : ‖NormedSpace.exp (((τ - σ) / ε) • A τ)‖ ≤ C * exp (-2 * γ * ((τ - σ) / ε)))
    (hq : ‖A σ - A τ‖ ≤ q * (τ - σ)) (hρ : ‖r σ‖ ≤ ρ) (hQ : 0 ≤ Q)
    (hzM : ‖z σ‖ ≤ M * exp (-(γ / ε) * (σ - s)) + Q) :
    ‖NormedSpace.exp (((τ - σ) / ε) • A τ) (ε⁻¹ • ((A σ - A τ) (z σ) + r σ))‖ ≤
      ε⁻¹ * C * ((q * M * exp (-(γ / ε) * (τ - s)) + q * Q) *
        ((τ - σ) * exp (-(γ / ε) * (τ - σ))) + ρ * exp (-(γ / ε) * (τ - σ))) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hA) (exp_pos _)
  have hqu : 0 ≤ q * (τ - σ) := (norm_nonneg _).trans hq
  have hv : ‖ε⁻¹ • ((A σ - A τ) (z σ) + r σ)‖ ≤
      ε⁻¹ * (q * (τ - σ) * (M * exp (-(γ / ε) * (σ - s)) + Q) + ρ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    gcongr
    calc ‖(A σ - A τ) (z σ) + r σ‖ ≤ ‖A σ - A τ‖ * ‖z σ‖ + ‖r σ‖ :=
          (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.le_opNorm _ _) _)
      _ ≤ q * (τ - σ) * (M * exp (-(γ / ε) * (σ - s)) + Q) + ρ := by gcongr
  -- The decay of the kernel absorbs the growth of the weight `e^{κ (σ - s)}`.
  have hexp : exp (-2 * γ * ((τ - σ) / ε)) * exp (-(γ / ε) * (σ - s)) =
      exp (-(γ / ε) * (τ - s)) * exp (-(γ / ε) * (τ - σ)) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  have hexp' : exp (-2 * γ * ((τ - σ) / ε)) ≤ exp (-(γ / ε) * (τ - σ)) := by
    have h₁ : 0 ≤ γ / ε * (τ - σ) := mul_nonneg (by positivity) (sub_nonneg.2 hσ.2)
    have h₂ : -2 * γ * ((τ - σ) / ε) = -(γ / ε) * (τ - σ) - γ / ε * (τ - σ) := by ring
    exact exp_le_exp.2 (by linarith)
  calc _ ≤ ‖NormedSpace.exp (((τ - σ) / ε) • A τ)‖ * ‖ε⁻¹ • ((A σ - A τ) (z σ) + r σ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * exp (-2 * γ * ((τ - σ) / ε)) *
          (ε⁻¹ * (q * (τ - σ) * (M * exp (-(γ / ε) * (σ - s)) + Q) + ρ)) :=
        mul_le_mul hA hv (norm_nonneg _) (by positivity)
    _ = ε⁻¹ * C * (q * M * (τ - σ) * (exp (-2 * γ * ((τ - σ) / ε)) * exp (-(γ / ε) * (σ - s))) +
          (q * (τ - σ) * Q + ρ) * exp (-2 * γ * ((τ - σ) / ε))) := by ring
    _ ≤ ε⁻¹ * C * (q * M * (τ - σ) * (exp (-(γ / ε) * (τ - s)) * exp (-(γ / ε) * (τ - σ))) +
          (q * (τ - σ) * Q + ρ) * exp (-(γ / ε) * (τ - σ))) := by
        rw [hexp]
        have : 0 ≤ q * (τ - σ) * Q + ρ := add_nonneg (mul_nonneg hqu hQ) ((norm_nonneg _).trans hρ)
        gcongr
    _ = _ := by ring

omit [CompleteSpace F] in
/-- The integral term of the frozen variation of constants formula. Write
$`\kappa = \gamma / \varepsilon` and $`Q = 2 C \rho / \gamma`. If
$`\|z \sigma\| \le M e^{-\kappa (\sigma - s)} + Q` on $`[s, \tau]` and
$`\varepsilon C q \le \gamma^2 / 2`, then
$`\left\|\int_s^\tau \exp\left(\frac{\tau - \sigma}{\varepsilon} A(\tau)\right) \varepsilon^{-1} \left((A(\sigma) - A(\tau)) z(\sigma) + r(\sigma)\right) d\sigma\right\| \le (M / 2) e^{-\kappa (\tau - s)} + Q`.
-/
private theorem norm_integral_exp_smul_apply_le {A : ℝ → F →L[ℝ] F} {r z : ℝ → F}
    {C γ q ρ ε s τ M : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hsτ : s ≤ τ)
    (hA : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp (u • A τ)‖ ≤ C * exp (-2 * γ * u))
    (hq0 : 0 ≤ q) (hq : ∀ σ ∈ Icc s τ, ‖A σ - A τ‖ ≤ q * (τ - σ))
    (hsmall : ε * C * q ≤ γ ^ 2 / 2) (hρ : ∀ σ ∈ Icc s τ, ‖r σ‖ ≤ ρ) (hM : 0 ≤ M)
    (hzM : ∀ σ ∈ Icc s τ, ‖z σ‖ ≤ M * exp (-(γ / ε) * (σ - s)) + 2 * C * ρ / γ) :
    ‖∫ σ in s..τ, NormedSpace.exp (((τ - σ) / ε) • A τ) (ε⁻¹ • ((A σ - A τ) (z σ) + r σ))‖ ≤
      M / 2 * exp (-(γ / ε) * (τ - s)) + 2 * C * ρ / γ := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 0 le_rfl)) (exp_pos _)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ s ⟨le_rfl, hsτ⟩)
  have hκ : 0 < γ / ε := div_pos hγ hε
  set Q := 2 * C * ρ / γ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set E₀ := exp (-(γ / ε) * (τ - s))
  set K : ℝ := ε⁻¹ * C * (q * M * E₀ + q * Q) with hK
  set I₁ := ∫ σ in s..τ, (τ - σ) * exp (-(γ / ε) * (τ - σ))
  set I₀ := ∫ σ in s..τ, exp (-(γ / ε) * (τ - σ))
  have hc₁ : Continuous fun σ ↦ (τ - σ) * exp (-(γ / ε) * (τ - σ)) := by fun_prop
  have hc₀ : Continuous fun σ ↦ exp (-(γ / ε) * (τ - σ)) := by fun_prop
  -- Integrate the pointwise bound on the integrand.
  have hint : ‖∫ σ in s..τ,
      NormedSpace.exp (((τ - σ) / ε) • A τ) (ε⁻¹ • ((A σ - A τ) (z σ) + r σ))‖ ≤
      K * I₁ + ε⁻¹ * C * ρ * I₀ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add ((hc₁.const_mul K).intervalIntegrable _ _)
        ((hc₀.const_mul (ε⁻¹ * C * ρ)).intervalIntegrable _ _)]
    refine norm_integral_le_of_norm_le hsτ (.of_forall fun σ hσ ↦ ?_)
      (((hc₁.const_mul K).add (hc₀.const_mul (ε⁻¹ * C * ρ))).intervalIntegrable _ _)
    have hσ' := Ioc_subset_Icc_self hσ
    refine (norm_exp_smul_apply_le hγ.le hε hσ' (hA _ (div_nonneg (sub_nonneg.2 hσ'.2) hε.le))
      (hq σ hσ') (hρ σ hσ') hQ0 (hzM σ hσ')).trans_eq ?_
    ring
  have hsmall' : ε * C * q / γ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- `I₁ ≤ (ε / γ)²` and `I₀ ≤ ε / γ`.
  calc _ ≤ K * I₁ + ε⁻¹ * C * ρ * I₀ := hint
    _ ≤ K * (1 / (γ / ε) ^ 2) + ε⁻¹ * C * ρ * (1 / (γ / ε)) := by
        gcongr
        · -- The Gamma kernel `u ↦ u e^{-κ u}` has mass `1 / κ²` on `(0, ∞)`.
          have h := setIntegral_pow_mul_exp_neg_mul_div_factorial_le 1 hκ
            (s := Ioc 0 (τ - s)) (ae_of_all _ Ioc_subset_Ioi_self)
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
          simp only [I₁, neg_mul]
          rw [integral_comp_sub_left (fun u ↦ u * exp (-(γ / ε * u))) τ, sub_self,
            integral_of_le (sub_nonneg.2 hsτ), one_div]
          exact h
        · simp only [I₀, neg_mul]
          rw [integral_comp_sub_left (fun u ↦ exp (-(γ / ε * u))) τ, sub_self]
          exact integral_exp_neg_mul_le hκ (τ - s)
    _ = ε * C * q / γ ^ 2 * (M * E₀ + Q) + Q / 2 := by
        simp only [hK, hQ]
        field_simp
    _ ≤ 1 / 2 * (M * E₀ + Q) + Q / 2 := by gcongr
    _ = M / 2 * E₀ + Q := by ring

/-- One step of the bootstrap. Write $`\kappa = \gamma / \varepsilon`. If
$`\|z \sigma\| \le M e^{-\kappa (\sigma - s)} + 2 C \rho / \gamma` on $`[s, \tau]`, then at the
final time the bound improves to $`(C \|z s\| + M / 2) e^{-\kappa (\tau - s)} + 2 C \rho / \gamma`.
-/
private theorem norm_le_of_slowlyVarying_of_le {A : ℝ → F →L[ℝ] F} {r z : ℝ → F}
    {C γ q ρ ε s τ M : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hsτ : s ≤ τ)
    (hA : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp (u • A τ)‖ ≤ C * exp (-2 * γ * u))
    (hq0 : 0 ≤ q) (hq : ∀ σ ∈ Icc s τ, ‖A σ - A τ‖ ≤ q * (τ - σ))
    (hsmall : ε * C * q ≤ γ ^ 2 / 2) (hAc : ContinuousOn A (Icc s τ))
    (hr : ContinuousOn r (Icc s τ)) (hρ : ∀ σ ∈ Icc s τ, ‖r σ‖ ≤ ρ)
    (hz : ∀ σ ∈ Icc s τ, HasDerivWithinAt z (ε⁻¹ • (A σ (z σ) + r σ)) (Icc s τ) σ)
    (hM : 0 ≤ M) (hzM : ∀ σ ∈ Icc s τ, ‖z σ‖ ≤ M * exp (-(γ / ε) * (σ - s)) + 2 * C * ρ / γ) :
    ‖z τ‖ ≤ (C * ‖z s‖ + M / 2) * exp (-(γ / ε) * (τ - s)) + 2 * C * ρ / γ := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 0 le_rfl)) (exp_pos _)
  -- The free term: `‖exp (((τ - s) / ε) A τ) z s‖ ≤ C e^{-2 κ (τ - s)} ‖z s‖`.
  have h₀ : ‖NormedSpace.exp (((τ - s) / ε) • A τ) (z s)‖ ≤
      C * exp (-(γ / ε) * (τ - s)) * ‖z s‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hA _ (div_nonneg (sub_nonneg.2 hsτ) hε.le)).trans ?_) (norm_nonneg _))
    have h₁ : 0 ≤ γ / ε * (τ - s) := mul_nonneg (div_pos hγ hε).le (sub_nonneg.2 hsτ)
    have h₂ : -2 * γ * ((τ - s) / ε) = -(γ / ε) * (τ - s) - γ / ε * (τ - s) := by ring
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hC
  -- Variation of constants for the frozen operator `ε⁻¹ A τ`, with forcing
  -- `ε⁻¹ ((A σ - A τ) z σ + r σ)`.
  have hzc : ContinuousOn z (Icc s τ) := fun σ hσ ↦ (hz σ hσ).continuousWithinAt
  have hf : ContinuousOn (fun σ ↦ ε⁻¹ • ((A σ - A τ) (z σ) + r σ)) (Icc s τ) :=
    (((hAc.sub continuousOn_const).clm_apply hzc).add hr).const_smul _
  have hfrozen := eq_exp_smul_apply_add_integral_of_hasDerivWithinAt (B := ε⁻¹ • A τ) hsτ
    hf.integrableOn_Icc fun σ hσ ↦ (hz σ hσ).congr_deriv (by
      simp only [smul_apply, sub_apply, smul_add, smul_sub]
      abel)
  simp only [smul_smul, ← div_eq_mul_inv] at hfrozen
  rw [hfrozen]
  calc _ ≤ C * exp (-(γ / ε) * (τ - s)) * ‖z s‖ +
        (M / 2 * exp (-(γ / ε) * (τ - s)) + 2 * C * ρ / γ) := (norm_add_le _ _).trans
        (add_le_add h₀ (norm_integral_exp_smul_apply_le hγ hε hsτ hA hq0 hq hsmall hρ hM hzM))
    _ = _ := by ring

/-- The bootstrap closing {forward}`TauCeti.norm_le_of_slowlyVarying`. Let {lean}`φ` be continuous
on $`[s, t]` and $`P \ge 0`. Suppose that whenever $`\varphi \sigma \le M e^{-c (\sigma - s)} + Q`
on $`[s, \tau]`, with $`M \ge 0` and $`\tau \in [s, t]`, the bound improves at $`\tau` to
$`\varphi \tau \le (P + M / 2) e^{-c (\tau - s)} + Q`. Then $`\varphi t \le 2 P e^{-c (t - s)} + Q`.
-/
private theorem le_two_mul_exp_add_of_forall_le {φ : ℝ → ℝ} {c P Q s t : ℝ} (hst : s ≤ t)
    (hφ : ContinuousOn φ (Icc s t)) (hP : 0 ≤ P)
    (h : ∀ τ ∈ Icc s t, ∀ M, 0 ≤ M → (∀ σ ∈ Icc s τ, φ σ ≤ M * exp (-c * (σ - s)) + Q) →
      φ τ ≤ (P + M / 2) * exp (-c * (τ - s)) + Q) :
    φ t ≤ 2 * P * exp (-c * (t - s)) + Q := by
  set w : ℝ → ℝ := fun σ ↦ max (φ σ - Q) 0 * exp (c * (σ - s)) with hw
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := w) (nonempty_Icc.2 hst)
    (((hφ.sub continuousOn_const).sup continuousOn_const).mul
      (by fun_prop : Continuous fun σ ↦ exp (c * (σ - s))).continuousOn)
  have hcancel (σ : ℝ) : exp (c * (σ - s)) * exp (-c * (σ - s)) = 1 := by
    rw [← exp_add, show c * (σ - s) + -c * (σ - s) = 0 by ring, exp_zero]
  have hM : 0 ≤ w τ := mul_nonneg (le_max_right _ _) (exp_pos _).le
  have hφM : ∀ σ ∈ Icc s t, φ σ ≤ w τ * exp (-c * (σ - s)) + Q := by
    intro σ hσ
    have h₁ : φ σ - Q ≤ w σ * exp (-c * (σ - s)) := by
      rw [hw, mul_assoc, hcancel, mul_one]
      exact le_max_left _ _
    have h₂ : w σ ≤ w τ := hmax hσ
    linarith [mul_le_mul_of_nonneg_right h₂ (exp_pos (-c * (σ - s))).le]
  have key := h τ hτ (w τ) hM fun σ hσ ↦ hφM σ ⟨hσ.1, hσ.2.trans hτ.2⟩
  -- `M = w τ` is the maximum of `max (φ σ - Q) 0 e^{c (σ - s)}` on `[s, t]`; at the point `τ`
  -- where it is attained, `key` gives `M ≤ P + M / 2`.
  have hMle : w τ ≤ P + w τ / 2 := by
    have hwτ : w τ = max (φ τ - Q) 0 * exp (c * (τ - s)) := rfl
    rcases le_total (φ τ - Q) 0 with h | h
    · rw [hwτ, max_eq_right h, zero_mul]
      positivity
    · calc w τ = (φ τ - Q) * exp (c * (τ - s)) := by rw [hwτ, max_eq_left h]
        _ ≤ (P + w τ / 2) * exp (-c * (τ - s)) * exp (c * (τ - s)) := by
            gcongr
            linarith
        _ = P + w τ / 2 := by rw [mul_assoc, mul_comm (exp _), hcancel, mul_one]
  calc φ t ≤ w τ * exp (-c * (t - s)) + Q := hφM t ⟨hst, le_rfl⟩
    _ ≤ 2 * P * exp (-c * (t - s)) + Q := by gcongr; linarith

/-- *Decay for slowly varying fast systems.* Let {lean}`A t` be exponentially stable with the
uniform bound $`\|\exp (\sigma A t)\| \le C e^{-2 \gamma \sigma}` for $`\sigma \ge 0` and
$`t \in [a, b]`, let {lean}`A` be {lean}`q`-Lipschitz on $`[a, b]`, and let $`\varepsilon > 0` be
small, $`\varepsilon C q \le \gamma^2 / 2`. If {lean}`r` is continuous with {lean}`‖r t‖ ≤ ρ`, every
solution of $`\varepsilon z' = A t z + r t` on $`[a, b]` satisfies, for $`a \le s \le t \le b`,
$`\|z t\| \le 2 C e^{-\gamma (t - s) / \varepsilon} \|z s\| + 2 C \rho / \gamma`. -/
theorem norm_le_of_slowlyVarying {A : ℝ → F →L[ℝ] F} {r z : ℝ → F} {C γ q ρ ε a b : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε)
    (hA : ∀ t ∈ Icc a b, ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A t)‖ ≤ C * exp (-2 * γ * s))
    (hq : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ‖A t - A t'‖ ≤ q * |t - t'|)
    (hsmall : ε * C * q ≤ γ ^ 2 / 2)
    (hr : ContinuousOn r (Icc a b)) (hρ : ∀ t ∈ Icc a b, ‖r t‖ ≤ ρ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (ε⁻¹ • (A t (z t) + r t)) (Icc a b) t) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      ‖z t‖ ≤ 2 * C * exp (-γ * (t - s) / ε) * ‖z s‖ + 2 * C * ρ / γ := by
  intro s hs t ht
  have hst : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA s hs 0 le_rfl)) (exp_pos _)
  -- Replace `q` by `max q 0`, so that the Lipschitz constant is nonnegative.
  have hq' : ∀ σ ∈ Icc a b, ∀ τ ∈ Icc a b, ‖A σ - A τ‖ ≤ max q 0 * |σ - τ| := fun σ hσ τ hτ ↦
    (hq σ hσ τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hsmall' : ε * C * max q 0 ≤ γ ^ 2 / 2 := by
    rcases le_total 0 q with h | h
    · rwa [max_eq_left h]
    · rw [max_eq_right h, mul_zero]
      positivity
  have hAc : ContinuousOn A (Icc a b) :=
    (LipschitzOnWith.of_dist_le' (K := max q 0) fun x hx y hy ↦ by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hq' x hx y hy).continuousOn
  have hzc : ContinuousOn z (Icc a b) := fun σ hσ ↦ (hz σ hσ).continuousWithinAt
  rw [show -γ * (t - s) / ε = -(γ / ε) * (t - s) by ring, mul_right_comm, mul_assoc 2 C]
  refine le_two_mul_exp_add_of_forall_le (P := C * ‖z s‖) ht.1 (hzc.mono hst).norm (by positivity)
    fun τ hτ M hM hzM ↦ ?_
  have hτsub : Icc s τ ⊆ Icc a b := (Icc_subset_Icc_right hτ.2).trans hst
  exact norm_le_of_slowlyVarying_of_le hγ hε hτ.1 (hA τ (hst hτ)) (le_max_right q 0)
    (fun σ hσ ↦ (hq' σ (hτsub hσ) τ (hst hτ)).trans_eq (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hσ.2)])) hsmall' (hAc.mono hτsub)
    (hr.mono hτsub) (fun σ hσ ↦ hρ σ (hτsub hσ)) (fun σ hσ ↦ (hz σ (hτsub hσ)).mono hτsub) hM
    hzM

end TauCeti
