/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# Local quadratic convergence of Newton's method under a radial Lipschitz condition

Let $`E` be a real Banach space, $`F` a real normed space, $`f : E \to F` with derivative $`f'(x)`
at every point of the open ball $`B(x^\star, \kappa)` about a zero $`x^\star` of $`f`, and suppose
that the derivative $`A = f'(x^\star)` is a continuous linear equivalence satisfying the radial
Lipschitz condition

$`\|A^{-1} (f'(x) - f'(x^\star + \tau (x - x^\star)))\| \le K (1 - \tau) \|x - x^\star\|` for
$`x \in B(x^\star, \kappa)`, $`\tau \in [0, 1]`.

This is Ferreira's majorant condition for the quadratic majorant $`t \mapsto K t^2 / 2 - t`. The
condition is stated for $`A^{-1} \circ f'`, so it does not change when $`f` is replaced by
$`T \circ f` for an invertible $`T`. Then, with $`r = \min \kappa (2 / (3 K))`, the Newton iterates
from any $`x_0 \in B(x^\star, r)` stay in $`B(x^\star, r)`, converge to $`x^\star`, and satisfy

$`\|x_{k+1} - x^\star\| \le K \|x_k - x^\star\|^2 / (2 (1 - K \|x_k - x^\star\|))`;

and $`x^\star` is the only zero of $`f` in $`B(x^\star, \min(\kappa, 2 / K))`. For
$`f(x) = x - (K / 2) x |x|` on $`\mathbb{R}` the bound is an equality and the iterates from
$`2 / (3 K)` alternate in sign, so the radius $`2 / (3 K)` cannot be enlarged.

The one-step estimate writes $`M = A^{-1} \circ f' x`. The case $`\tau = 0` of the condition gives
$`\|M - 1\| \le K \|x - x^\star\| < 1`, so $`M` is invertible with
$`\|M^{-1}\| \le 1 / (1 - K \|x - x^\star\|)` by the Neumann series
({name}`ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt`). The Newton error is
$`M^{-1} A^{-1} (f'(x)(x - x^\star) - f(x))`. On the segment from $`x^\star` to $`x` the condition
reads $`\|A^{-1} (f' y - f' x)\| \le K \|y - x\|`, so the quadratic mean value inequality
({name}`Convex.norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le`) bounds
$`\|A^{-1} (f'(x)(x - x^\star) - f(x))\|` by $`K \|x - x^\star\|^2 / 2`. No integral is used, so
$`f'` need not be continuous. Uniqueness of the zero follows from the same inequality, centred at
$`x^\star`.

## Main results

* {forward}`TauCeti.norm_newtonMap_sub_le_of_radialLipschitz`: the one-step estimate
  $`\|\operatorname{newtonMap}(f, x) - x^\star\| \le K \|x - x^\star\|^2 / (2 (1 - K \|x - x^\star\|))`.
* {forward}`TauCeti.norm_newtonSeq_sub_le_pow_of_radialLipschitz`: the errors decrease at least
  geometrically, with ratio $`K \|x_0 - x^\star\| / (2 (1 - K \|x_0 - x^\star\|)) < 1`.
* {forward}`TauCeti.newtonSeq_local_quadratic`: local quadratic convergence with the radius
  $`\min \kappa (2 / (3 K))`.
* {forward}`TauCeti.norm_newtonSeq_succ_sub_le_of_lipschitzOnWith`: the usual form, for
  $`\|A^{-1}\| \le \beta` and an $`L_0`-Lipschitz derivative,
  $`\|x_{k+1} - x^\star\| \le \beta L_0 \|x_k - x^\star\|^2` from
  $`\|x_0 - x^\star\| < \min(\kappa, 1 / (2 \beta L_0))`.
* {forward}`TauCeti.eq_of_mem_ball_of_eq_zero`: $`x^\star` is the only zero of $`f` in
  $`B(x^\star, \min(\kappa, 2 / K))`.

## References

* O. P. Ferreira, _Local convergence of Newton's method under majorant condition_,
  arXiv:1002.4534, version 1 (2010): Theorem 13 with $`p = 1` (p. 8), inequality (14) in the
  proof of Proposition 12 (p. 7), and Theorem 2 (pp. 2–3) for the uniqueness radius.
-/

public section

open ContinuousLinearMap Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The segment from the centre $`x^\star` to a point {lean}`x` of $`B(x^\star, \kappa)` lies in the
ball. -/
private lemma segment_subset_ball_of_mem {κ : ℝ} {x xStar : E} (hx : x ∈ ball xStar κ) :
    segment ℝ xStar x ⊆ ball xStar κ :=
  (convex_ball xStar κ).segment_subset (mem_ball_self (dist_nonneg.trans_lt hx)) hx

/-- The remainder of {lean}`f` at {lean}`x` along the segment to $`x^\star`: under the radial
Lipschitz condition at {lean}`x`,
$`\|A^{-1} (f'(x)(x - x^\star) - (f(x) - f(x^\star)))\| \le K \|x - x^\star\|^2 / 2`. On the segment
the condition reads $`\|A^{-1} (f' y - f' x)\| \le K \|y - x\|`, which is the hypothesis of the
quadratic mean value inequality for $`A^{-1} \circ f` centred at {lean}`x`. -/
private lemma norm_symm_fderiv_sub_sub_le_of_radialLipschitz {f : E → F} {f' : E → E →L[ℝ] F}
    {A : E ≃L[ℝ] F} {K : ℝ} {x xStar : E}
    (hf : ∀ y ∈ segment ℝ xStar x, HasFDerivAt f (f' y) y)
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
      K * (1 - τ) * ‖x - xStar‖) :
    ‖(A.symm : F →L[ℝ] E) (f' x (x - xStar) - (f x - f xStar))‖ ≤ K * ‖x - xStar‖ ^ 2 / 2 := by
  set A' : F →L[ℝ] E := (A.symm : F →L[ℝ] E)
  have h := (convex_segment xStar x).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (f := fun y ↦ A' (f y)) (f' := fun y ↦ A' ∘L f' y) (φ := A' ∘L f' x) (z := x) (L := K)
    (fun y hy ↦ (A'.hasFDerivAt.comp y (hf y hy)).hasFDerivWithinAt) ?_
    (left_mem_segment ℝ xStar x) (right_mem_segment ℝ xStar x)
  · rw [sub_self, norm_zero, add_zero, norm_sub_rev xStar x] at h
    rw [← norm_neg]
    convert h using 2
    · simp only [comp_apply, map_sub]
      abel
    · ring
  · rw [segment_eq_image']
    rintro _ ⟨τ, hτ, rfl⟩
    -- The point `x⋆ + τ (x - x⋆)` is at distance `(1 - τ) ‖x - x⋆‖` from `x`.
    have hy : xStar + τ • (x - xStar) - x = -((1 - τ) • (x - xStar)) := by module
    rw [norm_sub_rev, ← comp_sub, hy]
    simpa [norm_smul, abs_of_nonneg (sub_nonneg.2 hτ.2), mul_assoc] using hK τ hτ

/-- *One Newton step under the radial Lipschitz condition.* Let {lean}`E` be complete, let {lean}`f`
have derivative $`f'(y)` at every point $`y` of the segment from a zero $`x^\star` of {lean}`f` to
{lean}`x`, let $`f'(x^\star) = A` for a continuous linear equivalence {lean}`A`, and suppose
$`\|A^{-1} (f'(x) - f'(x^\star + \tau (x - x^\star)))\| \le K (1 - \tau) \|x - x^\star\|` for
$`\tau \in [0, 1]`. If $`K \|x - x^\star\| < 1`, then
$`\|\operatorname{newtonMap}(f, x) - x^\star\| \le K \|x - x^\star\|^2 / (2 (1 - K \|x - x^\star\|))`.
-/
theorem norm_newtonMap_sub_le_of_radialLipschitz [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {K : ℝ} {x xStar : E}
    (hf : ∀ y ∈ segment ℝ xStar x, HasFDerivAt f (f' y) y) (hA : f' xStar = A)
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
      K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) (hKx : K * ‖x - xStar‖ < 1) :
    ‖newtonMap f x - xStar‖ ≤ K * ‖x - xStar‖ ^ 2 / (2 * (1 - K * ‖x - xStar‖)) := by
  set e := x - xStar
  set A' : F →L[ℝ] E := (A.symm : F →L[ℝ] E)
  set M : E →L[ℝ] E := A' ∘L f' x
  -- The case `τ = 0` of the condition: `M` is within `K ‖e‖ < 1` of the identity, so the
  -- Neumann series makes it invertible with `‖M⁻¹‖ ≤ 1 / (1 - K ‖e‖)`.
  have hM1 : ‖M - .id ℝ E‖ ≤ K * ‖e‖ := by
    simpa [hA, comp_sub, M, A'] using hK 0 ⟨le_rfl, zero_le_one⟩
  have hid : ‖(ContinuousLinearMap.id ℝ E).inverse‖ ≤ 1 := by
    rw [inverse_id]
    exact norm_id_le
  have hlt : 1 * ‖M - .id ℝ E‖ < 1 := by linarith
  have hMinv : M.IsInvertible := IsInvertible.of_mul_norm_sub_lt (isInvertible_id ..) hid hlt
  have hden : 0 < 1 - K * ‖e‖ := sub_pos.2 hKx
  have hMnorm : ‖M.inverse‖ ≤ (1 - K * ‖e‖)⁻¹ := by
    refine (IsInvertible.norm_inverse_le_of_mul_norm_sub_lt (isInvertible_id ..) hid hlt).trans ?_
    rw [one_div, one_mul]
    exact inv_anti₀ hden (by linarith)
  -- The Newton error is `M⁻¹` applied to `M e - A⁻¹ (f x)`, and `f x⋆ = 0`.
  have hfx : fderiv ℝ f x = f' x := (hf x (right_mem_segment ℝ xStar x)).fderiv
  have hinv : (f' x).inverse = M.inverse ∘L A' := by
    have hfac : f' x = (A : E →L[ℝ] F) ∘L M := by
      ext v
      simp [M, A']
    rw [hfac, inverse_equiv_comp]
  have hMe : M.inverse (A' (f' x e)) = e := hMinv.inverse_apply_self e
  have herr : newtonMap f x - xStar = M.inverse (A' (f' x e - (f x - f xStar))) := by
    rw [newtonMap_def, hfx, hinv, hzero]
    simp only [sub_zero, map_sub, comp_apply, hMe]
    simp only [e]
    abel
  rw [herr]
  calc ‖M.inverse (A' (f' x e - (f x - f xStar)))‖
      ≤ ‖M.inverse‖ * ‖A' (f' x e - (f x - f xStar))‖ := le_opNorm _ _
    _ ≤ (1 - K * ‖e‖)⁻¹ * (K * ‖e‖ ^ 2 / 2) :=
      mul_le_mul hMnorm (norm_symm_fderiv_sub_sub_le_of_radialLipschitz hf hK) (norm_nonneg _)
        (inv_nonneg.2 hden.le)
    _ = K * ‖e‖ ^ 2 / (2 * (1 - K * ‖e‖)) := by
      field_simp

/-- The one-step estimate of {name}`TauCeti.norm_newtonMap_sub_le_of_radialLipschitz` at the iterate
$`x_k`, under the radial Lipschitz condition on $`B(x^\star, \kappa)` and for
$`x_k \in B(x^\star, \kappa)`. -/
private lemma norm_newtonSeq_succ_sub_le_of_mem_ball [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ K : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hA : f' xStar = A)
    (hK : ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) {k : ℕ} (hk : newtonSeq f x₀ k ∈ ball xStar κ)
    (hKk : K * ‖newtonSeq f x₀ k - xStar‖ < 1) :
    ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤
      K * ‖newtonSeq f x₀ k - xStar‖ ^ 2 / (2 * (1 - K * ‖newtonSeq f x₀ k - xStar‖)) := by
  rw [newtonSeq_succ]
  exact norm_newtonMap_sub_le_of_radialLipschitz
    (fun y hy ↦ hf y (segment_subset_ball_of_mem hk hy)) hA (hK _ hk) hzero hKk

/-- The ratio $`q = K \rho / (2 (1 - K \rho))` of successive Newton errors from $`\rho < 2 / (3 K)`.
-/
private lemma radialLipschitz_rate {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 2 / (3 * K)) :
    0 < K ∧ K * ρ < 1 ∧ 0 ≤ K * ρ / (2 * (1 - K * ρ)) ∧ K * ρ / (2 * (1 - K * ρ)) < 1 := by
  have hK : 0 < K := by
    have h3 : 0 < 3 * K := (div_pos_iff_of_pos_left two_pos).1 (hρ0.trans_lt hρ)
    linarith
  have hKρ : K * ρ < 2 / 3 := by
    rw [lt_div_iff₀ (by positivity)] at hρ
    linarith
  have hden : 0 < 2 * (1 - K * ρ) := by linarith
  refine ⟨hK, by linarith, by positivity, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- The geometric bound $`q^k \rho` with $`q = K \rho / (2 (1 - K \rho))` never exceeds {lean}`ρ`.
-/
private lemma radialLipschitz_rate_pow_mul_le {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 2 / (3 * K))
    (k : ℕ) : (K * ρ / (2 * (1 - K * ρ))) ^ k * ρ ≤ ρ := by
  obtain ⟨-, -, hq0, hq1⟩ := radialLipschitz_rate hρ0 hρ
  exact mul_le_of_le_one_left hρ0 (pow_le_one₀ hq0 hq1.le)

/-- *The Newton errors decrease geometrically.* Under the radial Lipschitz condition on
$`B(x^\star, \kappa)`, with $`f'(x^\star) = A`, the Newton iterates from
$`x_0 \in B(x^\star, \min(\kappa, 2 / (3 K)))` satisfy
$`\|x_k - x^\star\| \le q^k \|x_0 - x^\star\|` with
$`q = K \|x_0 - x^\star\| / (2 (1 - K \|x_0 - x^\star\|)) < 1`. -/
theorem norm_newtonSeq_sub_le_pow_of_radialLipschitz [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ K : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hA : f' xStar = A)
    (hK : ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ ball xStar (min κ (2 / (3 * K)))) (k : ℕ) :
    ‖newtonSeq f x₀ k - xStar‖ ≤
      (K * ‖x₀ - xStar‖ / (2 * (1 - K * ‖x₀ - xStar‖))) ^ k * ‖x₀ - xStar‖ := by
  set ρ := ‖x₀ - xStar‖
  set q := K * ρ / (2 * (1 - K * ρ))
  rw [mem_ball_iff_norm, lt_min_iff] at hx₀
  obtain ⟨hK0, hKρ, hq0, -⟩ := radialLipschitz_rate (norm_nonneg _) hx₀.2
  induction k with
  | zero => simp [ρ]
  | succ k ih =>
    set d := ‖newtonSeq f x₀ k - xStar‖
    have hdρ : d ≤ ρ := ih.trans (radialLipschitz_rate_pow_mul_le (norm_nonneg _) hx₀.2 k)
    have hmem : newtonSeq f x₀ k ∈ ball xStar κ :=
      mem_ball_iff_norm.2 (hdρ.trans_lt hx₀.1)
    have hKd : K * d ≤ K * ρ := mul_le_mul_of_nonneg_left hdρ hK0.le
    have hstep := norm_newtonSeq_succ_sub_le_of_mem_ball hf hA hK hzero hmem (hKd.trans_lt hKρ)
    -- `K d² / (2 (1 - K d)) ≤ q d`, since the ratio increases with `d ≤ ρ`.
    have hratio : K * d ^ 2 / (2 * (1 - K * d)) ≤ q * d := by
      have hd0 : 0 ≤ d := norm_nonneg _
      have hq : q * d * (2 * (1 - K * d)) = K * ρ * d * (1 - K * d) / (1 - K * ρ) := by
        simp only [q]
        field_simp
      rw [div_le_iff₀ (by linarith), hq, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg hK0.le hd0) (sub_nonneg.2 hdρ)]
    calc ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤ q * d := hstep.trans hratio
      _ ≤ q * (q ^ k * ρ) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) * ρ := by ring

/-- Under the hypotheses of {name}`TauCeti.norm_newtonSeq_sub_le_pow_of_radialLipschitz`, every
Newton iterate is at least as close to $`x^\star` as {lean}`x₀`. -/
private lemma norm_newtonSeq_sub_le_of_radialLipschitz [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ K : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hA : f' xStar = A)
    (hK : ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ ball xStar (min κ (2 / (3 * K)))) (k : ℕ) :
    ‖newtonSeq f x₀ k - xStar‖ ≤ ‖x₀ - xStar‖ :=
  (norm_newtonSeq_sub_le_pow_of_radialLipschitz hf hA hK hzero hx₀ k).trans
    (radialLipschitz_rate_pow_mul_le (norm_nonneg _)
      (lt_min_iff.1 (mem_ball_iff_norm.1 hx₀)).2 k)

/-- *Local quadratic convergence of Newton's method* (Ferreira, Theorem 13 with $`p = 1`, and
inequality (14)). Let {lean}`E` be complete, let {lean}`f` have derivative $`f'(x)` at every
$`x \in B(x^\star, \kappa)`, $`f(x^\star) = 0`, $`f'(x^\star) = A` for a continuous linear
equivalence {lean}`A`, and
$`\|A^{-1} (f'(x) - f'(x^\star + \tau (x - x^\star)))\| \le K (1 - \tau) \|x - x^\star\|` for
$`x \in B(x^\star, \kappa)` and $`\tau \in [0, 1]`. Then from every $`x_0 \in B(x^\star, r)`,
$`r = \min \kappa (2 / (3 K))`, the Newton iterates stay in $`B(x^\star, r)`, satisfy
$`\|x_{k+1} - x^\star\| \le K \|x_k - x^\star\|^2 / (2 (1 - K \|x_k - x^\star\|))`, and converge to
$`x^\star`. Neither {lean}`F` complete nor {lean}`f'` continuous is needed. -/
theorem newtonSeq_local_quadratic [CompleteSpace E] {f : E → F} {f' : E → E →L[ℝ] F}
    {A : E ≃L[ℝ] F} {κ K : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hA : f' xStar = A)
    (hK : ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ ball xStar (min κ (2 / (3 * K)))) :
    (∀ k, newtonSeq f x₀ k ∈ ball xStar (min κ (2 / (3 * K)))) ∧
    (∀ k, ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤
      K * ‖newtonSeq f x₀ k - xStar‖ ^ 2 / (2 * (1 - K * ‖newtonSeq f x₀ k - xStar‖))) ∧
    Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) := by
  have H := norm_newtonSeq_sub_le_pow_of_radialLipschitz hf hA hK hzero hx₀
  set ρ := ‖x₀ - xStar‖
  set q := K * ρ / (2 * (1 - K * ρ))
  have hρ := hx₀
  rw [mem_ball_iff_norm, lt_min_iff] at hρ
  obtain ⟨hK0, hKρ, hq0, hq1⟩ := radialLipschitz_rate (norm_nonneg _) hρ.2
  have hle := norm_newtonSeq_sub_le_of_radialLipschitz hf hA hK hzero hx₀
  have hmem (k : ℕ) : newtonSeq f x₀ k ∈ ball xStar (min κ (2 / (3 * K))) :=
    mem_ball_iff_norm.2 ((hle k).trans_lt (mem_ball_iff_norm.1 hx₀))
  refine ⟨hmem, fun k ↦ ?_, ?_⟩
  · have hk := hmem k
    rw [mem_ball_iff_norm, lt_min_iff] at hk
    exact norm_newtonSeq_succ_sub_le_of_mem_ball hf hA hK hzero (mem_ball_iff_norm.2 hk.1)
      ((mul_le_mul_of_nonneg_left (hle k) hK0.le).trans_lt hKρ)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * ρ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ρ
    exact squeeze_zero (fun _ ↦ norm_nonneg _) H hlim

/-- An {lean}`L₀`-Lipschitz derivative on $`B(x^\star, \kappa)` together with
$`\|A^{-1}\| \le \beta` gives the radial Lipschitz condition of
{name}`TauCeti.newtonSeq_local_quadratic` with $`K = \beta L_0`: the point
$`x^\star + \tau (x - x^\star)` lies in the ball at distance $`(1 - \tau) \|x - x^\star\|` from
{lean}`x`. -/
private lemma radialLipschitz_of_lipschitzOnWith {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ β : ℝ}
    {L₀ : ℝ≥0} {xStar : E} (hf' : LipschitzOnWith L₀ f' (ball xStar κ))
    (hβ : ‖(A.symm : F →L[ℝ] E)‖ ≤ β) :
    ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        β * L₀ * (1 - τ) * ‖x - xStar‖ := by
  intro x hx τ hτ
  have hz : xStar + τ • (x - xStar) ∈ ball xStar κ :=
    segment_subset_ball_of_mem hx (by rw [segment_eq_image']; exact ⟨τ, hτ, rfl⟩)
  have hxz : x - (xStar + τ • (x - xStar)) = (1 - τ) • (x - xStar) := by module
  have hL := lipschitzOnWith_iff_norm_sub_le.1 hf' hx hz
  rw [hxz, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)] at hL
  calc ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖
      ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖f' x - f' (xStar + τ • (x - xStar))‖ := opNorm_comp_le _ _
    _ ≤ β * (L₀ * ((1 - τ) * ‖x - xStar‖)) := by gcongr; exact (norm_nonneg _).trans hβ
    _ = β * L₀ * (1 - τ) * ‖x - xStar‖ := by ring

/-- *Local quadratic convergence for a Lipschitz derivative.* Let {lean}`E` be complete, let
{lean}`f` have derivative $`f'(x)` at every $`x \in B(x^\star, \kappa)` with {lean}`f'`
{lean}`L₀`-Lipschitz there, $`f(x^\star) = 0`, and $`f'(x^\star) = A` for a continuous linear
equivalence {lean}`A` with $`\|A^{-1}\| \le \beta`. From every
$`x_0 \in B(x^\star, \min(\kappa, 1 / (2 \beta L_0)))`, the Newton iterates satisfy
$`\|x_{k+1} - x^\star\| \le \beta L_0 \|x_k - x^\star\|^2`. -/
theorem norm_newtonSeq_succ_sub_le_of_lipschitzOnWith [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ β : ℝ} {L₀ : ℝ≥0} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hf' : LipschitzOnWith L₀ f' (ball xStar κ))
    (hA : f' xStar = A) (hβ : ‖(A.symm : F →L[ℝ] E)‖ ≤ β) (hzero : f xStar = 0)
    (hx₀ : x₀ ∈ ball xStar (min κ (1 / (2 * (β * L₀))))) (k : ℕ) :
    ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤ β * L₀ * ‖newtonSeq f x₀ k - xStar‖ ^ 2 := by
  set K := β * L₀
  set ρ := ‖x₀ - xStar‖
  rw [mem_ball_iff_norm, lt_min_iff] at hx₀
  have hK0 : 0 < K := by
    have h2 : 0 < 2 * K := (div_pos_iff_of_pos_left one_pos).1 ((norm_nonneg _).trans_lt hx₀.2)
    linarith
  have hKρ : K * ρ < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hx₀
    linarith [hx₀.2]
  have hrad := radialLipschitz_of_lipschitzOnWith (f' := f') (A := A) hf' hβ
  have hρ3 : ρ < 2 / (3 * K) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hx₀' : x₀ ∈ ball xStar (min κ (2 / (3 * K))) :=
    mem_ball_iff_norm.2 (lt_min hx₀.1 hρ3)
  obtain ⟨-, hquad, -⟩ := newtonSeq_local_quadratic hf hA hrad hzero hx₀'
  set d := ‖newtonSeq f x₀ k - xStar‖
  have hdρ : d ≤ ρ := norm_newtonSeq_sub_le_of_radialLipschitz hf hA hrad hzero hx₀' k
  have hKd : K * d ≤ K * ρ := mul_le_mul_of_nonneg_left hdρ hK0.le
  -- From `K d ≤ K ρ < 1 / 2`, the denominator `2 (1 - K d)` is at least `1`.
  refine (hquad k).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ K * d ^ 2 := by positivity
  nlinarith

/-- *Uniqueness of the zero* (Ferreira, Theorem 2 for the majorant $`t \mapsto K t^2 / 2 - t`). Let
{lean}`f` have derivative $`f'(x)` at every $`x \in B(x^\star, \kappa)`, $`f(x^\star) = 0`, and let
{lean}`A` be a continuous linear equivalence with $`\|A^{-1} (f'(x) - A)\| \le K \|x - x^\star\|`
for $`x \in B(x^\star, \kappa)`, which forces $`f'(x^\star) = A` when $`\kappa > 0`. With
$`f'(x^\star) = A` this is the case $`\tau = 0` of the radial Lipschitz condition of
{name}`TauCeti.newtonSeq_local_quadratic`. Then $`x^\star` is the only zero of {lean}`f` in
$`B(x^\star, \min(\kappa, 2 / K))`. Neither space needs to be complete. -/
theorem eq_of_mem_ball_of_eq_zero {f : E → F} {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ K : ℝ}
    {xStar z : E} (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hK : ∀ x ∈ ball xStar κ, ‖(A.symm : F →L[ℝ] E) ∘L (f' x - (A : E →L[ℝ] F))‖ ≤
      K * ‖x - xStar‖)
    (hzero : f xStar = 0) (hz : z ∈ ball xStar (min κ (2 / K))) (hfz : f z = 0) :
    z = xStar := by
  set e := z - xStar
  set A' : F →L[ℝ] E := (A.symm : F →L[ℝ] E)
  rw [mem_ball_iff_norm, lt_min_iff] at hz
  -- The quadratic mean value inequality for `A⁻¹ ∘ f` on the ball, with `φ = id` and centre `x⋆`,
  -- gives `‖e‖ ≤ K ‖e‖² / 2`.
  have key := (convex_ball xStar κ).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (f := fun y ↦ A' (f y)) (f' := fun y ↦ A' ∘L f' y) (φ := .id ℝ E) (z := xStar) (L := K)
    (fun y hy ↦ (A'.hasFDerivAt.comp y (hf y hy)).hasFDerivWithinAt)
    (fun y hy ↦ by simpa [A', comp_sub] using hK y hy)
    (mem_ball_self ((norm_nonneg _).trans_lt hz.1)) (mem_ball_iff_norm.2 hz.1)
  simp only [hfz, hzero, map_zero, sub_self, zero_sub, id_apply, norm_neg, norm_zero,
    zero_add] at key
  -- So `‖e‖ ≤ K ‖e‖² / 2`, which forces `e = 0` when `‖e‖ < 2 / K`.
  by_contra hne
  have h0 : 0 < ‖e‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hK0 : 0 < K := (div_pos_iff_of_pos_left two_pos).1 (h0.trans hz.2)
  have h2 := hz.2
  rw [lt_div_iff₀ hK0] at h2
  nlinarith

end TauCeti
