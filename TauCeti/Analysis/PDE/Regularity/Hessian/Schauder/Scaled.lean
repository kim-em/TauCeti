/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Interior
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Regularity
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.LowerOrder
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.Absorption
import scripts.DocRoles

set_option doc.verso true

/-!
# The interior Schauder estimate in scaled form

Let $`0 < \alpha < 1`, and let
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u` be a non-divergence-form
operator on $`\mathbb{R}^{n+1}` whose principal part is uniformly elliptic and bounded with
constants $`0 < \lambda \le \Lambda` on the ball $`B_{2r} = B(x_0, 2r)`
({name}`TauCeti.PDE.UniformlyEllipticOn`), with coefficients $`\alpha`-Hölder there. This file
proves the interior $`C^{2,\alpha}` estimate in scaled form,
{forward (full := TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul)}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`:
for every bound $`M` there is a constant $`C`, depending only on $`n`, $`\alpha`, $`\lambda`,
$`\Lambda` and $`M`, such that whenever the dimensionless coefficient quantities

$`r^{\alpha} [a]_{\alpha}`, $`r \|b\|_{\infty}`, $`r^{1+\alpha} [b]_{\alpha}`,
$`r^2 \|c\|_{\infty}`, $`r^{2+\alpha} [c]_{\alpha}`

are at most $`M`, every $`u` which is $`C^2` on $`B_{2r}` satisfies

$`[D^2u]_{\alpha; \operatorname{closedBall}(x_0, r)} \le C (r^{-2-\alpha} \sup_{B_{2r}} |u| + [L u]_{\alpha; B_{2r}})`.

Both sides scale in the same way under $`u \mapsto u(x_0 + r \cdot)`, and $`C` depends neither on
$`r` nor on the centre. Unlike the estimate on small balls
({name}`TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv`),
only the supremum of $`|u|` remains among the lower-order terms: no bounds on $`Du` or $`D^2u` and
no supremum of $`L u` are needed. No Hölder continuity of $`D^2u` is assumed: a $`C^2` solution with
Hölder data has a Hessian which is $`\alpha`-Hölder on every closed ball
$`\operatorname{closedBall}(x_0, \rho)`, $`\rho < 2r` (in the TauCeti.PDE namespace,
{name (full := TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul)}`exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`),
and the estimate bounds its constant on $`\operatorname{closedBall}(x_0, r)`.

Dividing $`a`, $`b` and $`c` by $`\lambda` divides $`L u` by $`\lambda` and normalizes the
ellipticity constants to $`1` and $`\Lambda / \lambda`. So the estimate also holds with a constant
depending only on $`n`, $`\alpha`, a bound for the ratio $`\Lambda / \lambda` and a bound $`M` for
the dimensionless coefficient quantities divided by $`\lambda`, with $`[L u]_{\alpha} / \lambda` in
place of $`[L u]_{\alpha}`
({forward (full := TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_le_mul)}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_le_mul`).

## The argument

Dilating the estimate on small balls by $`y \mapsto \delta y`
({name}`TauCeti.norm_iteratedFDeriv_comp_dilation_le`,
{name}`HolderOnWith.iteratedFDeriv_comp_dilation`,
{name}`TauCeti.PDE.holderOnWith_sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation`,
{name}`HolderOnWith.iteratedFDeriv_of_comp_dilation`) gives it on every ball $`B(y, \delta)` with
$`[a]_{\alpha} \delta^{\alpha}` below a threshold depending only on $`n`, $`\alpha`, $`\lambda` and
$`\Lambda`: there $`[D^2u]_{\alpha}` on $`\operatorname{closedBall}(y, \delta / 2)` is at most a
constant times
$`[L u]_{\alpha} + \delta^{-2-\alpha} \sup |u| + \delta^{-1-\alpha} \sup \|Du\| + \delta^{-\alpha} \sup \|D^2u\|`.
The lower-order part $`b \cdot \nabla u + c u` is moved to the right side. On $`B(y, \delta)` the
functions $`u` and $`Du` are Hölder with constants controlled by $`\sup \|Du\|` and $`\sup \|D^2u\|`
(the ball is convex, and Mathlib's {name}`HolderOnWith.of_le` lowers the exponent on a bounded set),
so once $`\delta \le r` the Hölder constant of $`b \cdot \nabla u + c u`, times
$`\delta^{2+\alpha}`, is at most $`3 M` times
$`\sup |u| + \delta \sup \|Du\| + \delta^2 \sup \|D^2u\|`, the quantity the estimate already
carries.

For $`r \le s < t` with $`t - s` small compared with $`r`, put $`\delta = (t - s) / 2`. The local
interpolation inequalities $`\|Du\| \le M_u / \varepsilon + H \varepsilon^{1+\alpha}` and
$`\|D^2u\| \le 2 M_u / \varepsilon^2 + 3 H \varepsilon^{\alpha}`
({name}`HolderOnWith.norm_fderiv_le_of_contDiffOn`,
{name}`HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn`), at a scale
$`\varepsilon = \kappa \delta` with a small fixed $`\kappa`, bound the first and second derivatives
on $`\operatorname{closedBall}(x_0, s + \delta)` by $`\sup |u|` and a small multiple of the Hölder
constant $`\Phi(t)` of $`D^2u` on $`\operatorname{closedBall}(x_0, t)`. Covering
$`\operatorname{closedBall}(x_0, s)` by the balls $`\operatorname{closedBall}(y, \delta / 2)`
({forward}`TauCeti.PDE.nnHolderNorm_domRestrict_le_of_schauder_covering`) then gives

$`\Phi(s) \le \Phi(t) / 2 + A (t - s)^{-2-\alpha} + C [L u]_{\alpha}`

with $`A` a multiple of $`\sup |u|`, and the absorption lemma
({name}`TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add`) bounds $`\Phi(r)`
({forward}`TauCeti.PDE.exists_holderOnWith_of_schauder_covering_step`). The estimate at a flat
boundary shares these two steps.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 6.2 and Lemma 6.32 (the interior Schauder estimate with lower-order terms, and
  interpolation).
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

noncomputable section

open Metric Set
open scoped NNReal ENNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The estimate on small balls at every radius.* Dilating
{name}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv` by
$`y \mapsto \delta y` gives a threshold $`c_0` and a constant $`C`, depending only on {lean}`n`,
{lean}`α`, $`\lambda` and $`\Lambda`, such that on every ball $`B(x_0, \delta)` with
$`[a]_{\alpha} \delta^{\alpha} \le c_0` the Hölder constant of $`D^2u` on
$`\operatorname{closedBall}(x_0, \delta / 2)` is at most
$`C (\delta^{2+\alpha} K + N_0 + \delta N_1 + \delta^2 N_2) \delta^{-2-\alpha}`, where $`K` bounds
$`[L u]_{\alpha}` and $`N_0`, $`N_1`, $`N_2` bound $`|u|`, $`\|Du\|` and $`\|D^2u\|` on the ball. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_half_of_mul_rpow_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∃ C : ℝ≥0,
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x₀ : E} {δ Ka : ℝ≥0}, 0 < δ →
      Ka * δ ^ (α : ℝ) ≤ c₀ →
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ) →
      (∀ ξ : E, (a x₀).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (closedBall x₀ δ)) →
      (∀ x ∈ closedBall x₀ δ, ∀ i j, |a x i j| ≤ Lam) →
      ∀ {u : E → ℝ} {N₀ N₁ N₂ K V : ℝ≥0}, ContDiffOn ℝ 2 u (ball x₀ δ) →
        (∀ x ∈ ball x₀ δ, |u x| ≤ N₀) → (∀ x ∈ ball x₀ δ, ‖fderiv ℝ u x‖ ≤ N₁) →
        (∀ x ∈ ball x₀ δ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N₂) →
        HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ δ) →
        HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ δ) →
        HolderOnWith (C * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (N₀ + δ * N₁ + δ ^ 2 * N₂)) *
          δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α (iteratedFDeriv ℝ 2 u) (closedBall x₀ (δ / 2)) := by
  obtain ⟨C₀, -, hball⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv hα hα1 (n := n)
  -- The threshold `c₀` makes the scale condition of the small-ball estimate hold at radius `1`.
  set D : ℝ := 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + α / 2)) * ((n : ℝ) + 1) ^ 2 *
    (1 + 2 ^ (α : ℝ))
  set c₀ : ℝ≥0 := ⟨lam / (|D| + 1), by positivity⟩
  have hc₀ : 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + α / 2)) * ((n : ℝ) + 1) ^ 2 *
      ((1 + 2 ^ (α : ℝ)) * c₀ * (1 : ℝ) ^ (α : ℝ)) ≤ lam := by
    have hc : (c₀ : ℝ) = lam / (|D| + 1) := NNReal.coe_mk _ _
    have hD : (|D| + 1) * (c₀ : ℝ) = lam := by rw [hc]; field_simp
    calc _ = D * c₀ := by rw [Real.one_rpow, mul_one]; ring
      _ ≤ |D| * c₀ := mul_le_mul_of_nonneg_right (le_abs_self D) c₀.coe_nonneg
      _ ≤ lam := by nlinarith [c₀.coe_nonneg]
  obtain ⟨C₁, hC₁⟩ := hball (L := c₀) (M := Lam.toNNReal) hlam hc₀ (ρ := 1 / 2)
    (by norm_num)
  refine ⟨c₀, by rw [← NNReal.coe_pos]; exact div_pos hlam (by positivity), C₁, ?_⟩
  intro a x₀ δ Ka hδ hKa hlo hup hhol hent u N₀ N₁ N₂ K V hu hN₀ hN₁ hN₂ hV hK
  -- The dilation `e y = δ y` maps `B(x₁, ρ)` onto `B(x₀, δ ρ)`, where `x₁ = δ⁻¹ x₀`.
  have hδ' : (0 : ℝ) < δ := hδ
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (δ : ℝ) hδ'.ne')
  have he : ∀ y, e y = (δ : ℝ) • y := fun y => by simp [e, Units.smul_def]
  set x₁ : E := (δ : ℝ)⁻¹ • x₀
  have hx₁ : e x₁ = x₀ := by rw [he, smul_inv_smul₀ hδ'.ne']
  have hlip := lipschitzWith_dilation he
  have hmB : MapsTo e (ball x₁ 1) (ball x₀ δ) := by
    rw [mapsTo_iff_subset_preimage, preimage_ball_dilation hδ he, div_self hδ'.ne']
  have hmC : MapsTo e (closedBall x₁ 1) (closedBall x₀ δ) := by
    rw [mapsTo_iff_subset_preimage, preimage_closedBall_dilation hδ he, div_self hδ'.ne']
  have hpre : e ⁻¹' closedBall x₀ (δ / 2) = closedBall x₁ (1 / 2) := by
    rw [preimage_closedBall_dilation hδ he, div_right_comm, div_self hδ'.ne']
  -- The bounds for `v = u ∘ e`, which scale with `δ`, and the operator applied to `v`, which is
  -- `δ²` times the operator applied to `u` at `e y`. The estimate takes the sum
  -- `N₀ + δ N₁ + δ² N₂` of the bounds as one bound.
  have hb1 : ∀ y ∈ ball x₁ 1, ‖fderiv ℝ (u ∘ e) y‖ ≤ (N₀ + δ * N₁ + δ ^ 2 * N₂ : ℝ≥0) :=
    fun y hy => by
      rw [← norm_iteratedFDeriv_one]
      refine (norm_iteratedFDeriv_comp_dilation_le he hmB
        (fun x hx => by rw [norm_iteratedFDeriv_one]; exact hN₁ x hx) y hy).trans ?_
      rw [pow_one]
      exact_mod_cast le_add_right (le_add_left le_rfl)
  have hb2 : ∀ y ∈ ball x₁ 1, ‖iteratedFDeriv ℝ 2 (u ∘ e) y‖ ≤ (N₀ + δ * N₁ + δ ^ 2 * N₂ : ℝ≥0) :=
    fun y hy => (norm_iteratedFDeriv_comp_dilation_le he hmB hN₂ y hy).trans
      (by exact_mod_cast le_add_left le_rfl)
  have hVv := hV.iteratedFDeriv_comp_dilation he hmB
  have hKv := holderOnWith_sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation he hmB
    (b := 0) (c := 0) (by simpa only [Pi.zero_apply, map_zero, zero_mul, add_zero] using hK)
  simp only [Pi.zero_apply, smul_zero, map_zero, mul_zero, zero_mul, add_zero] at hKv
  have hres := hC₁ (a := fun y => a (e y)) (x₀ := x₁) (by simpa only [hx₁] using hlo)
    (by simpa only [hx₁] using hup)
    (fun i j => by
      have h := (hhol i j).comp (hlip.holderWith.holderOnWith (closedBall x₁ 1)) hmC
      rw [mul_one] at h
      exact h.mono_const hKa)
    (fun y hy i j => (hent (e y) (hmC hy) i j).trans (Real.le_coe_toNNReal _))
    (u := u ∘ e) (hu.comp e.contDiff.contDiffOn hmB)
    (fun y hy => (hN₀ (e y) (hmB hy)).trans
      (by exact_mod_cast le_add_right (le_add_right le_rfl)))
    hb1 hb2 hVv hKv
  -- Back to `u`: precompose with `e⁻¹`, which costs `δ^{-2-α}`.
  exact HolderOnWith.iteratedFDeriv_of_comp_dilation hδ he (by rw [hpre]; exact hres)

/-- The arithmetic of the lower-order terms on a ball of radius {lean}`δ`. If $`\delta \|b\|`,
$`\delta^{1+\alpha} [b]_{\alpha}`, $`\delta^2 \|c\|` and $`\delta^{2+\alpha} [c]_{\alpha}` are at
most {lean}`M`, and $`u` and $`Du` are Lipschitz on the ball with constants {lean}`N₁` and
{lean}`N₂`, hence {lean}`α`-Hölder with constants $`N_1 (2\delta)^{1-\alpha}` and
$`N_2 (2\delta)^{1-\alpha}`, then the Hölder constant of $`b \cdot \nabla u + c u`
({name}`TauCeti.PDE.holderOnWith_fderiv_apply_add_mul`), times $`\delta^{2+\alpha}`, is at most
$`3 M (N_0 + \delta N_1 + \delta^2 N_2)`, where {lean}`N₀` bounds $`|u|`. -/
private theorem lowerOrder_holder_le {δ α N₀ N₁ N₂ Kb Mb Kc Mc M : ℝ} (hδ : 0 < δ) (hα0 : 0 ≤ α)
    (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (hMbM : Mb * δ ≤ M) (hKbM : Kb * δ ^ (1 + α) ≤ M) (hMcM : Mc * δ ^ 2 ≤ M)
    (hKcM : Kc * δ ^ (2 + α) ≤ M) :
    δ ^ 2 * δ ^ α * (N₁ * Kb + Mb * (N₂ * (2 * δ) ^ (1 - α)) +
      (Mc * (N₁ * (2 * δ) ^ (1 - α)) + N₀ * Kc)) ≤ 3 * M * (N₀ + δ * N₁ + δ ^ 2 * N₂) := by
  set p := δ ^ α
  have hp0 : 0 < p := Real.rpow_pos_of_pos hδ α
  have hX : (2 : ℝ) ^ (1 - α) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 - α ≤ 1)
  have h1 : (2 * δ) ^ (1 - α) = 2 ^ (1 - α) * (δ / p) := by
    rw [Real.mul_rpow (by norm_num) hδ.le, Real.rpow_sub hδ, Real.rpow_one]
  rw [Real.rpow_add hδ, Real.rpow_one] at hKbM
  rw [Real.rpow_add hδ, Real.rpow_two] at hKcM
  rw [h1]
  have e : δ ^ 2 * p * (N₁ * Kb + Mb * (N₂ * (2 ^ (1 - α) * (δ / p))) +
      (Mc * (N₁ * (2 ^ (1 - α) * (δ / p))) + N₀ * Kc)) =
      N₁ * δ * (Kb * (δ * p)) + 2 ^ (1 - α) * (Mb * δ) * (δ ^ 2 * N₂) +
        2 ^ (1 - α) * (Mc * δ ^ 2) * (δ * N₁) + N₀ * (Kc * (δ ^ 2 * p)) := by
    field_simp
    ring
  have hM : 0 ≤ M := (mul_nonneg hMb hδ.le).trans hMbM
  rw [e]
  calc _ ≤ N₁ * δ * M + 2 * M * (δ ^ 2 * N₂) + 2 * M * (δ * N₁) + N₀ * M := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hM hN₀, mul_nonneg hM (mul_nonneg (sq_nonneg δ) hN₂)]

/-- *The estimate on small balls with lower-order terms.* The threshold $`c_0` and the constant
$`C_1` of {name}`exists_holderOnWith_iteratedFDeriv_two_closedBall_half_of_mul_rpow_le`, the latter
multiplied by {lean}`1 + 3 * M`, give the same estimate for
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u` on every ball
$`B(x_0, \delta)` on which $`\delta \|b\|`, $`\delta^{1+\alpha} [b]_{\alpha}`, $`\delta^2 \|c\|` and
$`\delta^{2+\alpha} [c]_{\alpha}` are at most {lean}`M`: the lower-order part is moved to the right
side, where its Hölder constant on the ball is controlled by the bounds $`N_0`, $`N_1`, $`N_2` of
$`u`, $`Du` and $`D^2u` at the same scale. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_half_of_lowerOrder
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) (M : ℝ≥0) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∃ C : ℝ≥0,
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ} {x₀ : E}
        {δ Ka Kb Mb Kc Mc : ℝ≥0}, 0 < δ → Ka * δ ^ (α : ℝ) ≤ c₀ → Mb * δ ≤ M →
      Kb * δ ^ (1 + (α : ℝ)) ≤ M → Mc * δ ^ 2 ≤ M → Kc * δ ^ (2 + (α : ℝ)) ≤ M →
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ) →
      (∀ ξ : E, (a x₀).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (closedBall x₀ δ)) →
      (∀ x ∈ closedBall x₀ δ, ∀ i j, |a x i j| ≤ Lam) →
      HolderOnWith Kb α b (ball x₀ δ) → (∀ x ∈ ball x₀ δ, ‖b x‖ ≤ Mb) →
      HolderOnWith Kc α c (ball x₀ δ) → (∀ x ∈ ball x₀ δ, |c x| ≤ Mc) →
      ∀ {u : E → ℝ} {N₀ N₁ N₂ K V : ℝ≥0}, ContDiffOn ℝ 2 u (ball x₀ δ) →
        (∀ x ∈ ball x₀ δ, |u x| ≤ N₀) → (∀ x ∈ ball x₀ δ, ‖fderiv ℝ u x‖ ≤ N₁) →
        (∀ x ∈ ball x₀ δ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N₂) →
        HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ δ) →
        HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
            c x * u x) (ball x₀ δ) →
        HolderOnWith (C * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (N₀ + δ * N₁ + δ ^ 2 * N₂)) *
          δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α (iteratedFDeriv ℝ 2 u) (closedBall x₀ (δ / 2)) := by
  obtain ⟨c₀, hc₀, C₁, hC₁⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_half_of_mul_rpow_le hα hα1 hlam Lam (n := n)
  refine ⟨c₀, hc₀, C₁ * (1 + 3 * M), ?_⟩
  intro a b c x₀ δ Ka Kb Mb Kc Mc hδ hKa hMbM hKbM hMcM hKcM hlo hup hhol hent hb hbM hc hcM
    u N₀ N₁ N₂ K V hu hN₀ hN₁ hN₂ hV hK
  -- `u` and `Du` are `α`-Hölder on the ball, with constants `N₁ (2 δ)^{1-α}` and
  -- `N₂ (2 δ)^{1-α}`.
  have hHu := holderOnWith_ball_of_norm_fderiv_le hα1.le (hu.differentiableOn two_ne_zero) hN₁
  have hHDu := holderOnWith_fderiv_ball_of_norm_iteratedFDeriv_two_le hα1.le hu hN₂
  rw [show (2 * (δ : ℝ)).toNNReal = 2 * δ by
    rw [← NNReal.coe_ofNat, ← NNReal.coe_mul, Real.toNNReal_coe]] at hHu hHDu
  -- The principal part `L u - (b · ∇u + c u)` is `α`-Hölder on the ball.
  have hlow := holderOnWith_fderiv_apply_add_mul hHu hHDu hN₀ hN₁ hb hbM hc hcM
  have hprin := hK.sub hlow
  simp only [Pi.sub_def, add_sub_add_right_eq_sub, add_sub_cancel_right] at hprin
  refine (hC₁ hδ hKa hlo hup hhol hent hu hN₀ hN₁ hN₂ hV hprin).mono_const ?_
  -- It remains to absorb `δ^{2+α}` times the Hölder constant of the lower-order part.
  have hδ' : (0 : ℝ) < δ := hδ
  have harith := lowerOrder_holder_le hδ' α.coe_nonneg N₀.coe_nonneg N₁.coe_nonneg N₂.coe_nonneg
    Mb.coe_nonneg Mc.coe_nonneg
    (by exact_mod_cast hMbM) (by exact_mod_cast hKbM) (by exact_mod_cast hMcM)
    (by exact_mod_cast hKcM)
  rw [← NNReal.coe_le_coe]
  push_cast
  have hKδ : (0 : ℝ) ≤ δ ^ 2 * (K * δ ^ (α : ℝ)) := by positivity
  have hM : (0 : ℝ) ≤ M := M.coe_nonneg
  rw [mul_assoc (C₁ : ℝ) (1 + 3 * (M : ℝ))]
  gcongr (C₁ : ℝ) * ?_ * _ * _
  have key : ∀ L : ℝ, (δ : ℝ) ^ 2 * δ ^ (α : ℝ) * L ≤ 3 * M * (N₀ + δ * N₁ + δ ^ 2 * N₂) →
      (δ : ℝ) ^ 2 * ((K + L) * δ ^ (α : ℝ)) + (N₀ + δ * N₁ + δ ^ 2 * N₂) ≤
        (1 + 3 * M) * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (N₀ + δ * N₁ + δ ^ 2 * N₂)) := fun L hL => by
    nlinarith [mul_nonneg hM hKδ]
  exact key _ harith

/-- *The arithmetic of one covering step* in the scaled Schauder estimates, interior and up to a
flat boundary. Let $`C_1 (\delta^{2+\alpha} K + M_u + \delta N_1 + \delta^2 N_2) \delta^{-2-\alpha}`
be the constant of a local estimate on a ball of radius {lean}`δ`, where
$`N_1 = p_1 M_u / \varepsilon + p_2 H \varepsilon^{1+\alpha}` and
$`N_2 = 2 M_u / \varepsilon^2 + p_3 H \varepsilon^{\alpha}` are interpolation bounds for $`\|Du\|`
and $`\|D^2u\|` at the scale $`\varepsilon = \kappa \delta`, $`0 < \kappa \le 1`. Adding the
contribution $`2 N_2 (\delta / 2)^{-\alpha}` of points at distance at least $`\delta / 2` gives at
most
$`C_1 K + ((p_1 + 3) C_1 + 8) \kappa^{-2} \delta^{-2-\alpha} M_u + ((p_2 + p_3) C_1 + 4 p_3) \kappa^{\alpha} H`.
-/
private theorem schauder_covering_step_le {C₁ K Mu H δ κ α p₁ p₂ p₃ : ℝ} (hC₁ : 0 ≤ C₁)
    (hMu : 0 ≤ Mu) (hH : 0 ≤ H) (hδ : 0 < δ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) :
    C₁ * (δ ^ 2 * (K * δ ^ α) + (Mu + δ * (p₁ * Mu / (κ * δ) + p₂ * H * (κ * δ) ^ (1 + α)) +
        δ ^ 2 * (2 * Mu / (κ * δ) ^ 2 + p₃ * H * (κ * δ) ^ α))) * δ⁻¹ ^ 2 * δ⁻¹ ^ α +
      2 * (2 * Mu / (κ * δ) ^ 2 + p₃ * H * (κ * δ) ^ α) * (δ / 2) ^ (-α) ≤
    C₁ * K + ((p₁ + 3) * C₁ + 8) * κ⁻¹ ^ 2 * δ ^ (-(2 + α)) * Mu +
      ((p₂ + p₃) * C₁ + 4 * p₃) * κ ^ α * H := by
  have hk0 : 0 ≤ κ ^ α := (Real.rpow_pos_of_pos hκ α).le
  have h2α : (2 : ℝ) ^ α ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have hkδ : (κ * δ) ^ α = κ ^ α * δ ^ α := Real.mul_rpow hκ.le hδ.le
  have hkδ1 : (κ * δ) ^ (1 + α) = κ * δ * (κ ^ α * δ ^ α) := by
    rw [Real.rpow_add' (by positivity) (by linarith), Real.rpow_one, hkδ]
  have hδinv : δ⁻¹ ^ α = (δ ^ α)⁻¹ := Real.inv_rpow hδ.le α
  have hδneg : δ ^ (-(2 + α)) = (δ ^ 2 * δ ^ α)⁻¹ := by
    rw [Real.rpow_neg hδ.le, Real.rpow_add hδ, Real.rpow_two]
  have hhalf : (δ / 2) ^ (-α) = 2 ^ α * (δ ^ α)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hδ.le (by norm_num), inv_div,
      div_eq_mul_inv]
  rw [hkδ, hkδ1, hδinv, hδneg, hhalf]
  -- With `Y = Mu / (κ² δ² δ^α)`, both sides are linear in `Y` and in `κ^α H`.
  set Y := Mu / (κ ^ 2 * δ ^ 2 * δ ^ α)
  have hY : 0 ≤ Y := by positivity
  have e1 : C₁ * (δ ^ 2 * (K * δ ^ α) + (Mu + δ * (p₁ * Mu / (κ * δ) +
        p₂ * H * (κ * δ * (κ ^ α * δ ^ α))) +
        δ ^ 2 * (2 * Mu / (κ * δ) ^ 2 + p₃ * H * (κ ^ α * δ ^ α)))) * δ⁻¹ ^ 2 * (δ ^ α)⁻¹ +
      2 * (2 * Mu / (κ * δ) ^ 2 + p₃ * H * (κ ^ α * δ ^ α)) * (2 ^ α * (δ ^ α)⁻¹) =
      C₁ * K + C₁ * κ ^ 2 * Y + p₁ * C₁ * κ * Y + 2 * C₁ * Y + 4 * 2 ^ α * Y +
        p₂ * C₁ * κ * (κ ^ α * H) + p₃ * C₁ * (κ ^ α * H) + 2 * p₃ * 2 ^ α * (κ ^ α * H) := by
    simp only [Y]
    field_simp
    ring
  have e2 : C₁ * K + ((p₁ + 3) * C₁ + 8) * κ⁻¹ ^ 2 * (δ ^ 2 * δ ^ α)⁻¹ * Mu +
      ((p₂ + p₃) * C₁ + 4 * p₃) * κ ^ α * H =
      C₁ * K + ((p₁ + 3) * C₁ + 8) * Y + ((p₂ + p₃) * C₁ + 4 * p₃) * (κ ^ α * H) := by
    simp only [Y]
    field_simp
  rw [e1, e2]
  have hkH : 0 ≤ κ ^ α * H := mul_nonneg hk0 hH
  have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
  nlinarith [mul_nonneg (mul_nonneg hC₁ hY) (sub_nonneg.2 hκ2),
    mul_nonneg (mul_nonneg (mul_nonneg hp₁ hC₁) hY) (sub_nonneg.2 hκ1),
    mul_nonneg hY (sub_nonneg.2 h2α),
    mul_nonneg (mul_nonneg (mul_nonneg hp₂ hC₁) hkH) (sub_nonneg.2 hκ1),
    mul_nonneg (mul_nonneg hp₃ hkH) (sub_nonneg.2 h2α)]

/-- *The covering step* in the scaled Schauder estimates, interior and up to a flat boundary. Let
$`s < t` and $`\delta = (t - s) / 2`, and let
$`N_1 = p_1 M_u / \varepsilon + p_2 H \varepsilon^{1+\alpha}` and
$`N_2 = 2 M_u / \varepsilon^2 + p_3 H \varepsilon^{\alpha}` at the scale
$`\varepsilon = \kappa \delta`, $`0 < \kappa \le 1`, with
$`((p_2 + p_3) C_1 + 4 p_3) \kappa^{\alpha} \le 1 / 2`. Suppose that $`\|f\| \le N_2` on {lean}`S`
and that, for every $`y \in S`, the function {lean}`f` is {lean}`α`-Hölder on
$`\operatorname{closedBall}(y, \delta / 2) \cap S` with the constant
$`C_1 (\delta^{2+\alpha} K + M_u + \delta N_1 + \delta^2 N_2) \delta^{-2-\alpha}` of a local
estimate. Then the Hölder constant of {lean}`f` on {lean}`S` is at most
$`H / 2 + ((p_1 + 3) C_1 + 8) \kappa^{-2} 2^{2+\alpha} M_u (t - s)^{-2-\alpha} + C_1 K`.

Points of {lean}`S` at distance at least $`\delta / 2` are compared through the bound on $`\|f\|`
({name}`HolderOnWith.of_dist_lt_of_dist_le`), and the rest is arithmetic. -/
theorem nnHolderNorm_domRestrict_le_of_schauder_covering {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {f : X → Y} {S : Set X} {α : ℝ≥0} (hα1 : α ≤ 1)
    {C₁ K Mu H δ N₁ N₂ : ℝ≥0} {κ s t p₁ p₂ p₃ : ℝ} (hδ : (δ : ℝ) = (t - s) / 2) (hst : s < t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hκα : ((p₂ + p₃) * C₁ + 4 * p₃) * κ ^ (α : ℝ) ≤ 1 / 2)
    (hN₁ : (N₁ : ℝ) = p₁ * Mu / (κ * δ) + p₂ * H * (κ * δ) ^ (1 + (α : ℝ)))
    (hN₂ : (N₂ : ℝ) = 2 * Mu / (κ * δ) ^ 2 + p₃ * H * (κ * δ) ^ (α : ℝ))
    (hloc : ∀ y ∈ S, HolderOnWith (C₁ * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (Mu + δ * N₁ + δ ^ 2 * N₂)) *
      δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α f (closedBall y (δ / 2) ∩ S))
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ N₂) :
    (nnHolderNorm α (S.domRestrict f) : ℝ) ≤ 1 / 2 * H + ((p₁ + 3) * C₁ + 8) * κ⁻¹ ^ 2 *
      2 ^ (2 + (α : ℝ)) * Mu * (t - s) ^ (-(2 + (α : ℝ))) + C₁ * K := by
  have hδ0' : (0 : ℝ) < δ := by rw [hδ]; linarith
  have hδ0 : 0 < δ := hδ0'
  have hfar : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ ((2 * N₂ : ℝ≥0) : ℝ) := fun x hx y hy => by
    refine (dist_le_norm_add_norm _ _).trans ?_
    push_cast
    linarith [hbd x hx, hbd y hy]
  have hcov := HolderOnWith.of_dist_lt_of_dist_le (half_pos hδ0)
    (fun x hx y hy hxy => (hloc x hx).dist_le ⟨mem_closedBall_self (by positivity), hx⟩
      ⟨by rw [mem_closedBall, dist_comm]; exact_mod_cast hxy.le, hy⟩) hfar
  have hΦs := NNReal.coe_le_coe.2 hcov.holderWith.nnholderNorm_le
  push_cast at hΦs
  rw [hN₁, hN₂] at hΦs
  have harith := schauder_covering_step_le (K := K) C₁.coe_nonneg Mu.coe_nonneg H.coe_nonneg hδ0'
    hκ hκ1 α.coe_nonneg (by exact_mod_cast hα1) hp₁ hp₂ hp₃
  -- `δ^{-2-α} = 2^{2+α} (t - s)^{-2-α}`.
  have hδp : (δ : ℝ) ^ (-(2 + (α : ℝ))) = 2 ^ (2 + (α : ℝ)) * (t - s) ^ (-(2 + (α : ℝ))) := by
    rw [hδ, Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  calc _ ≤ C₁ * K + ((p₁ + 3) * C₁ + 8) * κ⁻¹ ^ 2 * δ ^ (-(2 + (α : ℝ))) * Mu +
        ((p₂ + p₃) * C₁ + 4 * p₃) * κ ^ (α : ℝ) * H := hΦs.trans (harith.trans_eq (by ring))
    _ ≤ C₁ * K + ((p₁ + 3) * C₁ + 8) * κ⁻¹ ^ 2 * δ ^ (-(2 + (α : ℝ))) * Mu + 1 / 2 * H := by
        gcongr
    _ = _ := by
        rw [hδp]
        ring

/-- *The absorption step* of the scaled Schauder estimates, interior and up to a flat boundary. Let
$`0 < \alpha` and $`c_0 > 0`, and let {lean}`M`, $`A_0 \ge 0`, $`B \ge 0` and $`C_1 \ge 0` be given.
Then there is a constant $`C \ge 0`, depending only on these, with the following property. Let
$`r > 0`, let $`S \colon \mathbb{R} \to \operatorname{Set}(X)` be a monotone family of sets, and let
$`r^{\alpha} \mathit{Ka}`, $`r \mathit{Mb}`, $`r^{1+\alpha} \mathit{Kb}`, $`r^2 \mathit{Mc}` and
$`r^{2+\alpha} \mathit{Kc}` be at most {lean}`M`. Suppose that $`f` is {lean}`α`-Hölder, with some
constant, on every $`S(s)` with $`s < 2 r`, and that the covering step holds: whenever
$`0 < \kappa \le 1 / 4` with $`B \kappa^{\alpha} \le 1 / 2`, $`s < t < 2 r`, and
$`\delta = (t - s) / 2` satisfies $`\mathit{Ka} \delta^{\alpha} \le c_0` and $`\mathit{Mb} \delta`,
$`\mathit{Kb} \delta^{1+\alpha}`, $`\mathit{Mc} \delta^2`, $`\mathit{Kc} \delta^{2+\alpha} \le M`,
every Hölder constant $`\Psi` of $`f` on $`S(t)` gives
$`[f]_{\alpha; S(s)} \le \Psi / 2 + A_0 \kappa^{-2} 2^{2+\alpha} M_u (t - s)^{-2-\alpha} + C_1 K`.
Then $`f` is {lean}`α`-Hölder on $`S(r)` with constant $`C (r^{-2-\alpha} M_u + K)`.

The step is used for $`r \le s < t \le r + 2 \theta r` with a small fixed $`\theta`, where the
conditions at the scale $`\delta` follow from those at the scale $`r`, and the absorption lemma
({name}`TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add`) bounds $`[f]_{\alpha; S(r)}`. -/
theorem exists_holderOnWith_of_schauder_covering_step {X Y : Type*} [MetricSpace X]
    [EMetricSpace Y] {α : ℝ≥0} (hα : 0 < α) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (M : ℝ≥0)
    {A₀ B C₁ : ℝ} (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → Y} {S : ℝ → Set X} {r : ℝ} {Ka Kb Mb Kc Mc Mu K : ℝ≥0},
      0 < r → Monotone S → Ka * r ^ (α : ℝ) ≤ M → Mb * r ≤ M → Kb * r ^ (1 + (α : ℝ)) ≤ M →
      Mc * r ^ 2 ≤ M → Kc * r ^ (2 + (α : ℝ)) ≤ M →
      (∀ s < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α f (S s)) →
      (∀ {κ : ℝ}, 0 < κ → 4 * κ ≤ 1 → B * κ ^ (α : ℝ) ≤ 1 / 2 →
        ∀ {s t : ℝ} {Ψ : ℝ≥0}, s < t → t < 2 * r → Ka * ((t - s) / 2) ^ (α : ℝ) ≤ c₀ →
        Mb * ((t - s) / 2) ≤ M → Kb * ((t - s) / 2) ^ (1 + (α : ℝ)) ≤ M →
        Mc * ((t - s) / 2) ^ 2 ≤ M → Kc * ((t - s) / 2) ^ (2 + (α : ℝ)) ≤ M →
        HolderOnWith Ψ α f (S t) →
        (nnHolderNorm α ((S s).domRestrict f) : ℝ) ≤ 1 / 2 * Ψ +
          A₀ * κ⁻¹ ^ 2 * 2 ^ (2 + (α : ℝ)) * Mu * (t - s) ^ (-(2 + (α : ℝ))) + C₁ * K) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α f (S r) := by
  have hα' : (0 : ℝ) < α := hα
  -- The relative radius `θ` below which the covering step applies, and the ratio `κ` of the
  -- interpolation scale to the radius, small enough to absorb the Hölder constant.
  obtain ⟨θ₀, hθ₀, hθ₀1, hθ₀M⟩ :=
    Real.exists_pos_le_one_mul_rpow_le (M : ℝ) hα' (NNReal.coe_pos.2 hc₀)
  obtain ⟨κ₀, hκ₀, hκ₀1, hκ₀C⟩ :=
    Real.exists_pos_le_one_mul_rpow_le B hα' (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C₃, hC₃, habs⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2)
    (by norm_num) (by norm_num) (2 + (α : ℝ))
  set θ := θ₀ / 4
  set κ := κ₀ / 4
  set A₁ : ℝ := A₀ * κ⁻¹ ^ 2 * 2 ^ (2 + (α : ℝ))
  have hθ : 0 < θ := by positivity
  have hκ : 0 < κ := by positivity
  refine ⟨C₃ * (A₁ * (2 * θ) ^ (-(2 + (α : ℝ))) + C₁), by positivity, ?_⟩
  intro f S r Ka Kb Mb Kc Mc Mu K hr hS hKaM hMbr hKbr hMcr hKcr hV hstep₀
  set r₁ := r + 2 * θ * r
  have hr₁ : r₁ < 2 * r := by simp only [r₁, θ]; nlinarith
  have hrr₁ : r < r₁ := by simp only [r₁]; nlinarith
  -- `ΦN s` is the Hölder constant of `f` on `S s`.
  set ΦN : ℝ → ℝ≥0 := fun s => nnHolderNorm α ((S s).domRestrict f)
  have hΦhol : ∀ s < 2 * r, HolderOnWith (ΦN s) α f (S s) := fun s hs => by
    obtain ⟨V, hV'⟩ := hV s hs
    exact HolderWith.restrict_iff.1 hV'.holderWith.memHolder.holderWith
  have hΦle : ∀ s (V : ℝ≥0), HolderOnWith V α f (S s) → (ΦN s : ℝ) ≤ V := fun s V h =>
    NNReal.coe_le_coe.2 h.holderWith.nnholderNorm_le
  set A : ℝ := A₁ * Mu
  -- The covering step: `Φ(s) ≤ Φ(t) / 2 + A (t - s)^{-2-α} + C₁ K` for `r ≤ s < t ≤ r₁`.
  have hstep : ∀ s t, r ≤ s → s < t → t ≤ r₁ →
      (ΦN s : ℝ) ≤ 1 / 2 * ΦN t + A * (t - s) ^ (-(2 + (α : ℝ))) + C₁ * K := by
    intro s t hrs hst ht
    have ht2 : t < 2 * r := ht.trans_lt hr₁
    -- The scale conditions hold at radius `(t - s) / 2 ≤ θ₀ r ≤ r`.
    have hδθ : (t - s) / 2 ≤ θ₀ * r := by simp only [r₁, θ] at ht; nlinarith
    have hδ0 : 0 ≤ (t - s) / 2 := by linarith
    have hδr : (t - s) / 2 ≤ r := hδθ.trans (mul_le_of_le_one_left hr.le hθ₀1)
    have hscale : (Ka : ℝ) * ((t - s) / 2) ^ (α : ℝ) ≤ c₀ := by
      calc (Ka : ℝ) * ((t - s) / 2) ^ (α : ℝ) ≤ Ka * (θ₀ * r) ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hδθ α.coe_nonneg)
              Ka.coe_nonneg
        _ = θ₀ ^ (α : ℝ) * (Ka * r ^ (α : ℝ)) := by rw [Real.mul_rpow hθ₀.le hr.le]; ring
        _ ≤ θ₀ ^ (α : ℝ) * M := by gcongr
        _ ≤ c₀ := by linarith
    have hκα : B * κ ^ (α : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκ.le (by simp only [κ]; linarith)
        α.coe_nonneg) hB).trans hκ₀C
    exact hstep₀ hκ (by simp only [κ]; linarith) hκα hst ht2 hscale
      ((mul_le_mul_of_nonneg_left hδr Mb.coe_nonneg).trans hMbr)
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0 hδr (by positivity))
        Kb.coe_nonneg).trans hKbr)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδr 2) Mc.coe_nonneg).trans hMcr)
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0 hδr (by positivity))
        Kc.coe_nonneg).trans hKcr) (hΦhol t ht2)
  -- The absorption lemma on `[r, r₁]`, where `r₁ - r = 2 θ r`.
  have hbdd : BddAbove ((fun s => (ΦN s : ℝ)) '' Icc r r₁) := by
    refine ⟨ΦN r₁, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hΦle s _ ((hΦhol r₁ hr₁).mono (hS hs.2))
  have hΦr := habs (f := fun s => (ΦN s : ℝ)) hrr₁ (by positivity) (by positivity) hbdd hstep
  have hr₁r : r₁ - r = 2 * θ * r := by simp only [r₁]; ring
  rw [hr₁r, Real.mul_rpow (by positivity) hr.le] at hΦr
  refine (hΦhol r (by linarith)).mono_const ?_
  rw [Real.le_toNNReal_iff_coe_le (by positivity)]
  refine hΦr.trans ?_
  simp only [A]
  have h1 : 0 ≤ (C₃ : ℝ) * (A₁ * (2 * θ) ^ (-(2 + (α : ℝ))) * K) := by positivity
  have h2 : 0 ≤ (C₃ : ℝ) * (C₁ * (r ^ (-(2 + (α : ℝ))) * Mu)) := by positivity
  nlinarith

/-- *One covering step.* There are a threshold $`c_0 > 0` and a constant $`C_1`, depending only on
{lean}`n`, {lean}`α`, $`\lambda`, $`\Lambda` and {lean}`M`, with the following property. Let
$`0 < \kappa \le 1 / 4` with $`(4 C_1 + 12) \kappa^{\alpha} \le 1 / 2`, let $`a` be uniformly
elliptic and bounded on $`\operatorname{ball}(x_0, R)` with entrywise Hölder constant
$`[a]_{\alpha}`, let $`b` and $`c` be bounded and {lean}`α`-Hölder there, and let $`u` be $`C^2` on
$`\operatorname{ball}(x_0, R)` with $`|u| \le M_u` there and $`[L u]_{\alpha} \le K`, where
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u`. Let $`s < t < R` and
$`\delta = (t - s) / 2`, with $`[a]_{\alpha} \delta^{\alpha} \le c_0` and with $`\delta \|b\|`,
$`\delta^{1+\alpha} [b]_{\alpha}`, $`\delta^2 \|c\|` and $`\delta^{2+\alpha} [c]_{\alpha}` at most
{lean}`M`. If $`D^2u` is {lean}`α`-Hölder on $`\operatorname{closedBall}(x_0, t)` with constant
$`H`, then the Hölder constant of $`D^2u` on $`\operatorname{closedBall}(x_0, s)` is at most
$`H / 2 + (4 C_1 + 8) \kappa^{-2} 2^{2+\alpha} M_u (t - s)^{-2-\alpha} + C_1 K`.

The estimate on small balls is applied on the balls $`B(y, \delta)` centred in
$`\operatorname{closedBall}(x_0, s)`, with $`\|Du\|` and $`\|D^2u\|` interpolated at scale
$`\kappa \delta`; points at distance at least $`\delta / 2` are compared through the bound on
$`\|D^2u\|`. -/
private theorem exists_nnHolderNorm_closedBall_le_of_lt
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) (M : ℝ≥0) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∃ C₁ : ℝ≥0, ∀ {κ : ℝ}, 0 < κ → 4 * κ ≤ 1 →
      (4 * C₁ + 12) * κ ^ (α : ℝ) ≤ 1 / 2 →
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ} {x₀ : E}
        {R s t : ℝ} {Ka Kb Mb Kc Mc Mu K H : ℝ≥0} {u : E → ℝ},
      UniformlyEllipticOn (ball x₀ R) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ R)) →
      HolderOnWith Kb α b (ball x₀ R) → (∀ x ∈ ball x₀ R, ‖b x‖ ≤ Mb) →
      HolderOnWith Kc α c (ball x₀ R) → (∀ x ∈ ball x₀ R, |c x| ≤ Mc) →
      ContDiffOn ℝ 2 u (ball x₀ R) → (∀ x ∈ ball x₀ R, |u x| ≤ Mu) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ R) →
      s < t → t < R → Ka * ((t - s) / 2) ^ (α : ℝ) ≤ c₀ → Mb * ((t - s) / 2) ≤ M →
      Kb * ((t - s) / 2) ^ (1 + (α : ℝ)) ≤ M → Mc * ((t - s) / 2) ^ 2 ≤ M →
      Kc * ((t - s) / 2) ^ (2 + (α : ℝ)) ≤ M →
      HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closedBall x₀ t) →
      (nnHolderNorm α ((closedBall x₀ s).domRestrict (iteratedFDeriv ℝ 2 u)) : ℝ) ≤
        1 / 2 * H + (4 * C₁ + 8) * κ⁻¹ ^ 2 * 2 ^ (2 + (α : ℝ)) * Mu *
          (t - s) ^ (-(2 + (α : ℝ))) + C₁ * K := by
  obtain ⟨c₀, hc₀, C₁, hC₁⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_half_of_lowerOrder hα hα1 hlam Lam M (n := n)
  refine ⟨c₀, hc₀, C₁, ?_⟩
  intro κ hκ hκ4 hκα a b c x₀ R s t Ka Kb Mb Kc Mc Mu K H u hA hKa hKb hMb hKc hMc hu hMu hK hst
    ht hscale hMbs hKbs hMcs hKcs hH
  set δ : ℝ≥0 := ⟨(t - s) / 2, by linarith⟩
  have hδ : (δ : ℝ) = (t - s) / 2 := NNReal.coe_mk _ _
  have hδ0 : 0 < δ := by rw [← NNReal.coe_pos, hδ]; linarith
  have hδ0' : (0 : ℝ) < δ := hδ0
  have hε : 0 < κ * δ := by positivity
  -- Points within `s + δ` of `x₀` have their `2 κ δ`-balls in `closedBall x₀ t`, where the
  -- local interpolation inequalities bound `‖Du‖` and `‖D²u‖`.
  have hint : ∀ z, dist z x₀ ≤ s + δ →
      ‖fderiv ℝ u z‖ ≤ Mu / (κ * δ) + H * (κ * δ) ^ (1 + (α : ℝ)) ∧
        ‖iteratedFDeriv ℝ 2 u z‖ ≤ 2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ) :=
    fun z hz => by
      have hsub : closedBall z (2 * (κ * δ)) ⊆ closedBall x₀ t := fun w hw => by
        rw [mem_closedBall] at hw ⊢
        have : 2 * (κ * δ) ≤ δ / 2 := by nlinarith
        linarith [dist_triangle w z x₀]
      have hM' : ∀ y ∈ closedBall x₀ t, ‖u y‖ ≤ Mu := fun y hy => by
        rw [Real.norm_eq_abs]
        exact hMu y (closedBall_subset_ball ht hy)
      exact ⟨hH.norm_fderiv_le_of_contDiffOn isOpen_ball hu (closedBall_subset_ball ht) hM' hε
        ((closedBall_subset_closedBall (by linarith)).trans hsub),
        hH.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu (closedBall_subset_ball ht)
          hM' hε hsub⟩
  set N₁ : ℝ≥0 := (Mu / (κ * δ) + H * (κ * δ) ^ (1 + (α : ℝ))).toNNReal
  set N₂ : ℝ≥0 := (2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ)).toNNReal
  have hN₁ : (N₁ : ℝ) = Mu / (κ * δ) + H * (κ * δ) ^ (1 + (α : ℝ)) :=
    Real.coe_toNNReal _ (by positivity)
  have hN₂ : (N₂ : ℝ) = 2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hscale' : Ka * δ ^ (α : ℝ) ≤ c₀ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [hδ]
  have hMbs' : Mb * δ ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hKbs' : Kb * δ ^ (1 + (α : ℝ)) ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hMcs' : Mc * δ ^ 2 ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hKcs' : Kc * δ ^ (2 + (α : ℝ)) ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  -- The estimate on small balls on `closedBall y (δ / 2)`, for each `y ∈ closedBall x₀ s`.
  have hloc : ∀ y ∈ closedBall x₀ s, HolderOnWith (C₁ * (δ ^ 2 * (K * δ ^ (α : ℝ)) +
      (Mu + δ * N₁ + δ ^ 2 * N₂)) * δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α (iteratedFDeriv ℝ 2 u)
      (closedBall y (δ / 2)) := fun y hy => by
    have hy' : dist y x₀ ≤ s := hy
    have hCB : closedBall y δ ⊆ ball x₀ R := fun w hw => by
      rw [mem_ball]
      rw [mem_closedBall] at hw
      linarith [dist_triangle w y x₀]
    have hB : ball y δ ⊆ closedBall x₀ t := fun w hw => by
      rw [mem_closedBall]
      rw [mem_ball] at hw
      linarith [dist_triangle w y x₀]
    have hBs : ∀ w ∈ ball y δ, dist w x₀ ≤ s + δ := fun w hw => by
      rw [mem_ball] at hw
      linarith [dist_triangle w y x₀]
    have hyB : y ∈ ball x₀ R := hCB (mem_closedBall_self δ.coe_nonneg)
    have hBR : ball y δ ⊆ ball x₀ R := ball_subset_closedBall.trans hCB
    exact hC₁ hδ0 hscale' hMbs' hKbs' hMcs' hKcs' (hA.lower_bound hyB) (hA.toQuadraticForm'_le hyB)
      (fun i j => (hKa i j).mono hCB) (fun w hw i j => hA.abs_apply_le (hCB hw) i j)
      (hKb.mono hBR) (fun w hw => hMb w (hBR hw)) (hKc.mono hBR) (fun w hw => hMc w (hBR hw))
      (hu.mono (ball_subset_closedBall.trans hCB))
      (fun w hw => hMu w (hCB (ball_subset_closedBall hw)))
      (fun w hw => hN₁ ▸ (hint w (hBs w hw)).1) (fun w hw => hN₂ ▸ (hint w (hBs w hw)).2)
      (hH.mono hB) (hK.mono (ball_subset_closedBall.trans hCB))
  -- Covering `closedBall x₀ s` by the balls `closedBall y (δ / 2)`.
  refine (nnHolderNorm_domRestrict_le_of_schauder_covering (p₁ := 1) (p₂ := 1) (p₃ := 3) hα1.le
    hδ hst hκ (by linarith) zero_le_one zero_le_one (by norm_num) ((le_of_eq (by ring)).trans hκα)
    (by rw [hN₁]; ring) hN₂ (fun y hy => (hloc y hy).mono inter_subset_left)
    (fun z hz => hN₂ ▸ (hint z (by linarith [mem_closedBall.1 hz])).2)).trans_eq ?_
  ring

/-- A $`C^2` solution of $`L u = f` on {lean}`ball x₀ R` with uniformly elliptic principal part and
{lean}`α`-Hölder coefficients and datum has a Hessian which is {lean}`α`-Hölder, with some constant,
on every closed ball {lean}`closedBall x₀ ρ` with $`\rho < R`. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_of_lt {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c u : E → ℝ}
    {x₀ : E} {R lam Lam : ℝ} {Ka Kb Kc K : ℝ≥0} (hA : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (hKa : ∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ R))
    (hKb : HolderOnWith Kb α b (ball x₀ R)) (hKc : HolderOnWith Kc α c (ball x₀ R))
    (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (hK : HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
        c x * u x) (ball x₀ R)) {ρ : ℝ} (hρ : ρ < R) :
    ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ) := by
  refine (isCompact_closedBall x₀ ρ).exists_holderOnWith_of_forall_mem_nhds_inter subset_rfl
    fun y hy => ?_
  have hy : y ∈ ball x₀ R := closedBall_subset_ball hρ hy
  have hB := isOpen_ball.mem_nhds hy
  obtain ⟨T, hT, V, hV⟩ :=
    exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      hα hα1 isOpen_ball hu (fun _ hz _ hξ => hA.quadraticForm_pos hz hξ) hy ⟨_, hB, Ka, hKa⟩
      ⟨_, hB, Kb, hKb⟩ ⟨_, hB, Kc, hKc⟩ ⟨_, hB, K, hK⟩
  exact ⟨T, hT, V, hV.mono inter_subset_left⟩

/-- *The interior Schauder estimate in scaled form, with lower-order terms.* Let $`0 < \alpha < 1`,
and let $`\lambda`, $`\Lambda` and {lean}`M` be given. Then there is a constant $`C \ge 0`,
depending only on {lean}`n`, {lean}`α`, $`\lambda`, $`\Lambda` and {lean}`M`, with the following
property. Let $`r > 0` and $`B_{2r} = \operatorname{ball}(x_0, 2 r)`. Let $`a` be a matrix-valued
coefficient which is uniformly elliptic and bounded with constants $`0 < \lambda \le \Lambda` on
$`B_{2r}` and {lean}`α`-Hölder there entrywise with constant $`[a]_{\alpha}`, let $`b` be a vector
field and $`c` a function, {lean}`α`-Hölder on $`B_{2r}` with constants $`[b]_{\alpha}`,
$`[c]_{\alpha}` and bounded there by $`\|b\|`, $`\|c\|`, and suppose that the dimensionless
quantities

$`r^{\alpha} [a]_{\alpha}`, $`r \|b\|`, $`r^{1+\alpha} [b]_{\alpha}`, $`r^2 \|c\|`,
$`r^{2+\alpha} [c]_{\alpha}`

are at most {lean}`M`. Put
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u`. Let $`u` be $`C^2` on
$`B_{2r}` with $`|u| \le M_u` there. If $`L u` is {lean}`α`-Hölder on $`B_{2r}` with constant $`K`,
then $`D^2u` is {lean}`α`-Hölder on $`\operatorname{closedBall}(x_0, r)` with constant
$`C (r^{-2-\alpha} M_u + K)`.

The constant is independent of $`r`, $`x_0` and $`u`, no Hölder continuity of $`D^2u` is assumed,
and no sign condition on $`c` is needed (Gilbarg–Trudinger, Theorem 6.2). -/
theorem
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
      {x₀ : E} {r : ℝ} {Ka Kb Mb Kc Mc Mu K : ℝ≥0} {u : E → ℝ}, 0 < r →
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) →
      Ka * r ^ (α : ℝ) ≤ M →
      HolderOnWith Kb α b (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), ‖b x‖ ≤ Mb) →
      Mb * r ≤ M → Kb * r ^ (1 + (α : ℝ)) ≤ M →
      HolderOnWith Kc α c (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), |c x| ≤ Mc) →
      Mc * r ^ 2 ≤ M → Kc * r ^ (2 + (α : ℝ)) ≤ M →
      ContDiffOn ℝ 2 u (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ (2 * r)) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun _ hA => absurd hA.pos (not_lt.2 hlam)⟩
  obtain ⟨c₀, hc₀, C₁, hstep₀⟩ :=
    exists_nnHolderNorm_closedBall_le_of_lt hα hα1 hlam Lam M (n := n)
  obtain ⟨C, hC, habs⟩ := exists_holderOnWith_of_schauder_covering_step (X := E)
    (Y := E [×2]→L[ℝ] ℝ) hα hc₀ M (A₀ := 4 * C₁ + 8) (B := 4 * C₁ + 12) (by positivity)
    (by positivity) C₁.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a b c x₀ r Ka Kb Mb Kc Mc Mu K u hr hA hKa hKaM hKb hMb hMbr hKbr hKc hMc hMcr hKcr hu hMu
    hK
  exact habs hr (fun _ _ h => closedBall_subset_closedBall h) hKaM hMbr hKbr hMcr hKcr
    (fun ρ hρ => exists_holderOnWith_iteratedFDeriv_two_closedBall_of_lt hα hα1 hA hKa hKb hKc hu hK
      hρ)
    (fun {_} hκ hκ4 hκα {_ _ _} hst ht hscale hMbs hKbs hMcs hKcs hH => hstep₀ hκ hκ4 hκα hA hKa
      hKb hMb hKc hMc hu hMu hK hst ht hscale hMbs hKbs hMcs hKcs hH)

/-! ### Normalizing the ellipticity constant

Dividing the coefficients $`a`, $`b`, $`c` of $`L` by $`\lambda > 0` divides $`L u` by $`\lambda`
and turns the ellipticity constants $`\lambda`, $`\Lambda` into $`1`, $`\Lambda / \lambda`. The
scaled estimate therefore holds with a constant depending on $`\lambda` and $`\Lambda` only through
the ratio $`\Lambda / \lambda`, once the Hölder constant of $`L u` and the dimensionless coefficient
quantities are measured relative to $`\lambda`. -/

/-- *The interior Schauder estimate in scaled form, normalized by the ellipticity constant.* Let
$`0 < \alpha < 1`. For every bound {lean}`ratio` of the ellipticity ratio $`\Lambda / \lambda` and
every bound {lean}`M` there is a constant $`C`, depending only on {lean}`n`, {lean}`α`,
{lean}`ratio` and {lean}`M`, with the following property. Let $`r > 0`,
$`B_{2r} = \operatorname{ball}(x_0, 2 r)`, and let $`a` be uniformly elliptic and bounded with
constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` on $`B_{2r}` and
{lean}`α`-Hölder there entrywise with constant $`[a]_{\alpha}`; let $`b` be a vector field and $`c`
a function, {lean}`α`-Hölder on $`B_{2r}` with constants $`[b]_{\alpha}`, $`[c]_{\alpha}` and
bounded there by $`\|b\|`, $`\|c\|`, and suppose that the dimensionless quantities

$`r^{\alpha} [a]_{\alpha}`, $`r \|b\|`, $`r^{1+\alpha} [b]_{\alpha}`, $`r^2 \|c\|`,
$`r^{2+\alpha} [c]_{\alpha}`

are at most $`M \lambda`. Put
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u`. Let $`u` be $`C^2` on
$`B_{2r}` with $`|u| \le M_u` there. If $`L u` is {lean}`α`-Hölder on $`B_{2r}` with constant $`K`,
then $`D^2u` is {lean}`α`-Hölder on $`\operatorname{closedBall}(x_0, r)` with constant
$`C (r^{-2-\alpha} M_u + K / \lambda)`.

Replacing $`(a, b, c)` by $`(a / \lambda, b / \lambda, c / \lambda)` divides $`L u` by $`\lambda`,
so the estimate is invariant under this normalization: $`\lambda` and $`\Lambda` enter only through
$`\Lambda / \lambda`, while the coefficient quantities and the Hölder constant of $`L u` are
measured relative to $`\lambda`. Compare
{name}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`,
whose constant depends on $`\lambda`, $`\Lambda` and {lean}`M` separately. -/
theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_le_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (ratio : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
      {x₀ : E} {r lam Lam : ℝ} {Ka Kb Mb Kc Mc Mu K : ℝ≥0} {u : E → ℝ}, 0 < r →
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam → Lam ≤ ratio * lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) →
      Ka * r ^ (α : ℝ) ≤ M * lam →
      HolderOnWith Kb α b (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), ‖b x‖ ≤ Mb) →
      Mb * r ≤ M * lam → Kb * r ^ (1 + (α : ℝ)) ≤ M * lam →
      HolderOnWith Kc α c (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), |c x| ≤ Mc) →
      Mc * r ^ 2 ≤ M * lam → Kc * r ^ (2 + (α : ℝ)) ≤ M * lam →
      ContDiffOn ℝ 2 u (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ (2 * r)) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K / lam)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) hα hα1 1 ratio M
  refine ⟨C, hC, ?_⟩
  intro a b c x₀ r lam Lam Ka Kb Mb Kc Mc Mu K u hr hA hratio hKa hKaM hKb hMb hMbr hKbr hKc hMc
    hMcr hKcr hu hMu hK
  have hlam := hA.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  have hK' := hK.smul lam⁻¹
  rw [← sum_smul_fderiv_fderiv_add_fderiv_add_mul_smul_coefficients] at hK'
  have h := hmain hr (hA.inv_smul_of_le_mul hratio) (fun i j => (hKa i j).smul lam⁻¹)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKaM) (hKb.smul lam⁻¹)
    (fun x hx => by
      simp only [Pi.smul_apply, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_comm ‖lam⁻¹‖]
      gcongr
      exact hMb x hx)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hMbr) (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKbr)
    (hKc.smul lam⁻¹)
    (fun x hx => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
        mul_comm |lam⁻¹|]
      gcongr
      exact hMc x hx)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hMcr) (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKcr)
    hu hMu hK'
  simpa only [NNReal.coe_mul, coe_nnNorm, hnorm, div_eq_mul_inv] using h

end TauCeti.PDE
