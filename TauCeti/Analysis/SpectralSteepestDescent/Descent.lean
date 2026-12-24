/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.MeanValue
public import TauCeti.Analysis.InnerProductSpace.Polar.NewtonSchulz
import scripts.DocRoles

set_option doc.verso true

/-!
# Steepest descent under the operator norm

Let $`E`, $`F` be finite-dimensional real inner product spaces and let $`f` be a real function on
the space of continuous $`\mathbb{R}`-linear maps from $`E` to $`F`, which carries its operator
norm. Its gradient at $`W` for the trace pairing {name}`LinearMap.traceInner`, which over
$`\mathbb{R}` is $`\langle G, Z\rangle = \operatorname{tr}(G^\dagger Z)`, is an $`\mathbb{R}`-linear
map $`G : E \to F` with $`\operatorname{fderiv}(\mathbb{R}, f, W)(Z) = \langle G, Z\rangle` for
every $`Z`. The dual norm of the derivative is then the nuclear seminorm $`\|G\|_1`
({forward}`TauCeti.norm_fderiv_eq_nuclear`, from the general
{name}`TauCeti.UnitarilyInvariantSeminorm.norm_eq_nuclear_of_forall_apply_eq_trace_adjoint_comp`),
and the steepest-descent direction is the canonical polar factor $`U_G`, which is a contraction with
$`\langle G, U_G\rangle = \|G\|_1`.

This file combines that duality with the descent lemma
{name}`TauCeti.le_add_fderiv_add_of_lipschitz`. If the derivative of $`f` is $`L`-Lipschitz, with
$`L \ge 0`, along the segment from $`W` to $`W - \eta D`, then any step $`D` with operator norm at
most $`\rho` that captures a fraction $`\kappa` of the nuclear seminorm,
$`\kappa \|G\|_1 \le \langle G, D\rangle`, decreases $`f` by the explicit amount

$`f(W - \eta D) \le f(W) - \eta \kappa \|G\|_1 + (L / 2) \eta^2 \rho^2`

for every step size $`\eta \ge 0` ({forward}`TauCeti.spectral_descent`). For the polar factor,
$`\kappa = \rho = 1` ({forward}`TauCeti.spectral_descent_polarFactor`), and for $`L > 0` the step
size $`\eta = \|G\|_1 / L` gives a decrease of at least $`\|G\|_1^2 / (2 L)`
({forward}`TauCeti.spectral_descent_polarFactor_nuclear_div`). Approximations of the polar factor
enter {forward}`TauCeti.spectral_descent` through their constants $`\kappa` and $`\rho`. For the
five-step direction {name}`TauCeti.muonDirection` $`5` $`G` of the Muon optimizer, when every
nonzero singular value of $`G` is at least $`\|G\|_F / 270`, these are $`\kappa = 17/25` and
$`\rho = 5/4` ({forward}`TauCeti.spectral_descent_muonDirection_five`).

## References

* J. Bernstein and L. Newhouse, _Old optimizer, new norm: an anthology_, arXiv:2409.20325,
  Proposition 5.
* K. Jordan et al., _Muon: an optimizer for hidden layers in neural networks_, 2024,
  {url}`https://kellerjordan.github.io/posts/muon/`, for the Muon direction.
-/

public section

open TauCeti.UnitarilyInvariantSeminorm

namespace TauCeti

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : (E →L[ℝ] F) → ℝ} {W : E →L[ℝ] F} {G : E →ₗ[ℝ] F} {L η : ℝ}

/-- *The dual norm of the derivative is the nuclear seminorm.* If {lean}`G` is the gradient of
{lean}`f` at {lean}`W` for the trace pairing,
$`\operatorname{fderiv}(\mathbb{R}, f, W)(Z) = \langle G, Z\rangle`, then
$`\|\operatorname{fderiv}(\mathbb{R}, f, W)\| = \|G\|_1`. -/
theorem norm_fderiv_eq_nuclear
    (hG : ∀ Z : E →L[ℝ] F, fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F)) :
    ‖fderiv ℝ f W‖ = nuclear ℝ E F G :=
  norm_eq_nuclear_of_forall_apply_eq_trace_adjoint_comp fun Z ↦ by
    rw [hG, LinearMap.traceInner_def, RCLike.re_to_real]

/-- *Spectral steepest descent.* Let {lean}`G` be the gradient of {lean}`f` at {lean}`W` for the
trace pairing, $`\operatorname{fderiv}(\mathbb{R}, f, W)(Z) = \langle G, Z\rangle`, and let the
derivative of {lean}`f` be {lean}`L`-Lipschitz, with $`L \ge 0`, along the segment from {lean}`W` to
$`W - \eta D`, for a step size $`\eta \ge 0`. If $`\|D\| \le \rho` and
$`\kappa \|G\|_1 \le \langle G, D\rangle`, then
$`f(W - \eta D) \le f(W) - \eta \kappa \|G\|_1 + (L / 2) \eta^2 \rho^2`. -/
theorem spectral_descent {D : E →ₗ[ℝ] F} {κ ρ : ℝ} (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hD : opNorm ℝ E F D ≤ ρ)
    (hκ : κ * nuclear ℝ E F G ≤ LinearMap.traceInner G D)
    (hf : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap D),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap D),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • LinearMap.toContinuousLinearMap D) ≤
      f W - η * κ * nuclear ℝ E F G + L / 2 * η ^ 2 * ρ ^ 2 := by
  rw [sub_eq_add_neg] at hf hL ⊢
  refine (le_add_fderiv_add_of_lipschitz hf hL).trans ?_
  have hderiv : fderiv ℝ f W (-(η • LinearMap.toContinuousLinearMap D)) =
      -(η * LinearMap.traceInner G D) := by
    rw [map_neg, map_smul, hG, LinearMap.coe_toContinuousLinearMap, smul_eq_mul]
  have hnorm : ‖-(η • LinearMap.toContinuousLinearMap D)‖ ≤ η * ρ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη, ← opNorm_apply]
    exact mul_le_mul_of_nonneg_left hD hη
  have hsq : ‖-(η • LinearMap.toContinuousLinearMap D)‖ ^ 2 ≤ η ^ 2 * ρ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hderiv]
  have h₁ : η * (κ * nuclear ℝ E F G) ≤ η * LinearMap.traceInner G D :=
    mul_le_mul_of_nonneg_left hκ hη
  have h₂ := mul_le_mul_of_nonneg_left hsq (div_nonneg hL₀ zero_le_two)
  linarith

/-- *Steepest descent along the polar factor.* Let {lean}`G` be the gradient of {lean}`f` at
{lean}`W` for the trace pairing, and let the derivative of {lean}`f` be {lean}`L`-Lipschitz, with
$`L \ge 0`, along the segment from {lean}`W` to $`W - \eta U_G`, for a step size $`\eta \ge 0`. Then
$`f(W - \eta U_G) \le f(W) - \eta \|G\|_1 + (L / 2) \eta^2`.
-/
theorem spectral_descent_polarFactor (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hf : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap G.polarFactor),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap G.polarFactor),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • LinearMap.toContinuousLinearMap G.polarFactor) ≤
      f W - η * nuclear ℝ E F G + L / 2 * η ^ 2 := by
  have hκ : 1 * nuclear ℝ E F G ≤ LinearMap.traceInner G G.polarFactor := by
    rw [one_mul, G.traceInner_polarFactor]
  simpa using spectral_descent hη hL₀ hG G.opNorm_polarFactor_le_one hκ hf hL

/-- *Steepest descent with step size $`\|G\|_1 / L`.* Let {lean}`G` be the gradient of {lean}`f` at
{lean}`W` for the trace pairing, let $`L > 0`, and let the derivative of {lean}`f` be
{lean}`L`-Lipschitz along the segment from {lean}`W` to $`W - (\|G\|_1 / L) U_G`. Then this step
decreases {lean}`f` by at least $`\|G\|_1^2 / (2 L)`. -/
theorem spectral_descent_polarFactor_nuclear_div (hL₀ : 0 < L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hf : ∀ y ∈ segment ℝ W
        (W - (nuclear ℝ E F G / L) • LinearMap.toContinuousLinearMap G.polarFactor),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W
        (W - (nuclear ℝ E F G / L) • LinearMap.toContinuousLinearMap G.polarFactor),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - (nuclear ℝ E F G / L) • LinearMap.toContinuousLinearMap G.polarFactor) ≤
      f W - nuclear ℝ E F G ^ 2 / (2 * L) := by
  have h := spectral_descent_polarFactor (div_nonneg (apply_nonneg _ G) hL₀.le) hL₀.le hG hf hL
  have hcalc : f W - nuclear ℝ E F G / L * nuclear ℝ E F G + L / 2 * (nuclear ℝ E F G / L) ^ 2 =
      f W - nuclear ℝ E F G ^ 2 / (2 * L) := by
    field_simp
    ring
  exact h.trans hcalc.le

/-- *Steepest descent along the five-step Muon direction.* Let {lean}`G` be the gradient of
{lean}`f` at {lean}`W` for the trace pairing, with every nonzero singular value of {lean}`G` at
least $`\|G\|_F / 270`, and let the derivative of {lean}`f` be {lean}`L`-Lipschitz, with $`L \ge 0`,
along the segment from {lean}`W` to $`W - \eta D`, where $`D = \operatorname{muonDirection}(5, G)`
and $`\eta \ge 0`. Then $`f(W - \eta D) \le f(W) - (17/25) \eta \|G\|_1 + (L / 2) \eta^2 (5/4)^2`.
-/
theorem spectral_descent_muonDirection_five (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hσ : ∀ i, G.singularValues i ≠ 0 → frobenius ℝ E F G / 270 ≤ G.singularValues i)
    (hf : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap (muonDirection 5 G)),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap (muonDirection 5 G)),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • LinearMap.toContinuousLinearMap (muonDirection 5 G)) ≤
      f W - η * (17 / 25) * nuclear ℝ E F G + L / 2 * η ^ 2 * (5 / 4) ^ 2 :=
  spectral_descent hη hL₀ hG (opNorm_muonDirection_le 5 G)
    (mul_nuclear_le_traceInner_muonDirection_five hσ) hf hL

end TauCeti
