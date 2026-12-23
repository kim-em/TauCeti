/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower bounds for parabolic inequalities with a quadratic reaction term

Let $`c` be a real constant, of either sign. A function $`u` with
$`\partial_t u \ge \Delta u + c u^2` satisfies $`\partial_t u \ge c u^2` at every spatial minimum,
because the Laplacian is nonnegative there. This file shows that this weaker condition alone forces
$`u` to stay above every subsolution $`\varphi` of the ODE $`\varphi' = c \varphi^2` that lies below
$`u` on the parabolic boundary of a cylinder $`[a, b] \times K`. In particular a lower bound
$`u \ge \rho` at the initial time $`a` propagates to the explicit bound
$`u(t, x) \ge \rho / (1 - c \rho (t - a))` for as long as the barrier has not blown up, that is
while $`1 - c \rho (t - a) > 0`. For $`c \rho \le 0` this holds for all later times.

Only spatial local minima enter the hypotheses, so the results apply to any elliptic operator that
is nonnegative at a minimum. This includes a Laplacian depending on time through a moving metric.
The main application is the scalar curvature of a Ricci flow $`\partial_t g = -2 \operatorname{Ric}`
on a closed $`n`-manifold: it evolves by $`\partial_t R = \Delta R + 2|\operatorname{Ric}|^2`, and
$`|\operatorname{Ric}|^2 \ge R^2 / n`. So $`R` is a supersolution with $`c = 2 / n`. In dimension
three, a lower bound $`R \ge -6` at time zero propagates to $`R \ge -6 / (1 + 4t)`.

The proof applies the comparison with a time-dependent bound,
{name}`TauCeti.le_of_deriv_sub_deriv_le_mul_of_isLocalMax_le_parabolicBoundary`, to $`-u` and
$`-\varphi`. Both $`u` and $`\varphi` are bounded on the compact cylinder, say
$`|\varphi + u| \le M`. At an interior spatial maximum of $`\varphi - u` with $`u < \varphi`, the
time derivative of $`\varphi - u` is at most
$`c (\varphi^2 - u^2) = c (\varphi + u)(\varphi - u) \le |c| M (\varphi - u)`, which is the growth
that comparison allows.

## Main results

* {forward}`TauCeti.ge_of_mul_sq_le_deriv_of_isLocalMin_ge_parabolicBoundary`: comparison with an
  ODE subsolution on a cylinder $`[a, b] \times K`.
* {forward}`TauCeti.div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin_ge_parabolicBoundary`: the
  explicit lower bound $`\rho / (1 - c \rho (t - a))` on such a cylinder.
* {forward}`TauCeti.div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin`: the same bound on a
  compact space without lateral boundary, such as a closed manifold.

The three-dimensional normalization $`-6 / (1 + 4t)` is in
{module -checked}`TauCeti.Geometry.RicciFlow.Scalar.CurvatureComparison`.

## References

* R. S. Hamilton, _Three-manifolds with positive Ricci curvature_, J. Differential Geom. 17
  (1982), 255–306 (comparison of a reaction–diffusion inequality with its ODE).
* J. W. Morgan and G. Tian, _Ricci Flow and the Poincaré Conjecture_, Clay Mathematics
  Monographs 3 (2007), Chapter 4 (the maximum principle and the scalar curvature lower bound
  for normalized initial metrics).
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [TopologicalSpace X] {K : Set X} {a b c : ℝ} {u : ℝ → X → ℝ}

/-- *Comparison with an ODE subsolution for a quadratic reaction.*

Let {lean}`K` be compact, and let {lean}`φ` be a subsolution $`\varphi' \le c \varphi^2` of the ODE
$`\varphi' = c \varphi^2` on $`[a, b]`. Let {lean}`u` be continuous on the closed cylinder
$`[a, b] \times K` and differentiable in time on the open cylinder
$`(a, b) \times \operatorname{interior}(K)`. Suppose that $`\partial_t u \ge c u^2` at every point
of the open cylinder at which {lean}`x` is a spatial local minimum of {lean}`u t` and
{lean}`u t x < φ t`. If $`\varphi \le u` on the parabolic boundary, then $`\varphi \le u` on all of
$`[a, b] \times K`. -/
theorem ge_of_mul_sq_le_deriv_of_isLocalMin_ge_parabolicBoundary (hK : IsCompact K)
    {φ : ℝ → ℝ} (hφcont : ContinuousOn φ (Icc a b))
    (hφdiff : ∀ ⦃t⦄, t ∈ Ioo a b → DifferentiableAt ℝ φ t)
    (hφ : ∀ ⦃t⦄, t ∈ Ioo a b → deriv φ t ≤ c * φ t ^ 2)
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hloc : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ ⦃x⦄, x ∈ interior K → IsLocalMin (u t) x → u t x < φ t →
      c * u t x ^ 2 ≤ deriv (fun s ↦ u s x) t)
    (hinit : ∀ ⦃x⦄, x ∈ K → φ a ≤ u a x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc a b → ∀ ⦃x⦄, x ∈ frontier K → φ t ≤ u t x) :
    ∀ ⦃t⦄, t ∈ Icc a b → ∀ ⦃x⦄, x ∈ K → φ t ≤ u t x := by
  -- With `|φ| ≤ A` and `|u| ≤ B` on the cylinder, `c (φ² - u²) = c (φ + u) (φ - u)` is at most
  -- `|c| (A + B) (φ - u)` where `u < φ`; compare `-u` with `-φ` at this rate.
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hφcont
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hcont
  have h := le_of_deriv_sub_deriv_le_mul_of_isLocalMax_le_parabolicBoundary
    (u := fun s y ↦ -u s y) (φ := fun s ↦ -φ s) (L := |c| * (A + B)) hK hcont.neg hφcont.neg
    (fun t ht x hx ↦ (hdiff ht hx).neg) (fun t ht ↦ (hφdiff ht).neg)
    (fun t ht x hx hmax hlt ↦ by
      have hmin : IsLocalMin (u t) x := hmax.mono fun y hy ↦ neg_le_neg_iff.mp hy
      have hlt' : u t x < φ t := neg_lt_neg_iff.mp hlt
      have hsum : |φ t + u t x| ≤ A + B := (abs_add_le _ _).trans (add_le_add
        (by simpa using hA t (Ioo_subset_Icc_self ht))
        (by simpa using hB (t, x) ⟨Ioo_subset_Icc_self ht, interior_subset hx⟩))
      have hcsum : c * (φ t + u t x) ≤ |c| * (A + B) :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      rw [deriv.fun_neg, deriv.fun_neg]
      nlinarith [hloc ht hx hmin hlt', hφ ht,
        mul_le_mul_of_nonneg_right hcsum (sub_pos.mpr hlt').le])
    (fun x hx ↦ neg_le_neg (hinit hx)) (fun t ht x hx ↦ neg_le_neg (hlat ht hx))
  exact fun t ht x hx ↦ neg_le_neg_iff.mp (h ht hx)

/-- *The explicit lower bound for a quadratic reaction on a cylinder.*

Let {lean}`K` be compact, and let {lean}`ρ` satisfy $`0 < 1 - c \rho (b - a)`, so that the barrier
$`\rho / (1 - c \rho (t - a))` has not blown up by time {lean}`b`. Let {lean}`u` be continuous on
$`[a, b] \times K` and differentiable in time on $`(a, b) \times \operatorname{interior}(K)`, with
$`\partial_t u \ge c u^2` at every interior spatial local minimum lying below the bound. If
{lean}`u` satisfies the bound $`\rho / (1 - c \rho (t - a))` on the parabolic boundary, in
particular $`\rho \le u` at time {lean}`a`, then it satisfies it on all of $`[a, b] \times K`. -/
theorem div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin_ge_parabolicBoundary
    (hK : IsCompact K) {ρ : ℝ} (hb : 0 < 1 - c * ρ * (b - a))
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hloc : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ ⦃x⦄, x ∈ interior K → IsLocalMin (u t) x →
      u t x < ρ / (1 - c * ρ * (t - a)) → c * u t x ^ 2 ≤ deriv (fun s ↦ u s x) t)
    (hinit : ∀ ⦃x⦄, x ∈ K → ρ ≤ u a x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc a b → ∀ ⦃x⦄, x ∈ frontier K → ρ / (1 - c * ρ * (t - a)) ≤ u t x) :
    ∀ ⦃t⦄, t ∈ Icc a b → ∀ ⦃x⦄, x ∈ K → ρ / (1 - c * ρ * (t - a)) ≤ u t x := by
  have hden {t : ℝ} (ht : t ∈ Icc a b) : 0 < 1 - c * ρ * (t - a) := by
    rcases le_total 0 (c * ρ) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) h]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.2 ht.1)]
  have hderiv {t : ℝ} (ht : t ∈ Icc a b) : HasDerivAt (fun s ↦ ρ / (1 - c * ρ * (s - a)))
      (c * (ρ / (1 - c * ρ * (t - a))) ^ 2) t := by
    have hlin : HasDerivAt (fun s ↦ 1 - c * ρ * (s - a)) (-(c * ρ)) t := by
      simpa using (((hasDerivAt_id t).sub_const a).const_mul (c * ρ)).const_sub 1
    convert (hasDerivAt_const t ρ).div hlin (hden ht).ne' using 1
    field_simp
    ring
  refine ge_of_mul_sq_le_deriv_of_isLocalMin_ge_parabolicBoundary hK
    (fun t ht ↦ (hderiv ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv (Ioo_subset_Icc_self ht)).differentiableAt)
    (fun t ht ↦ (hderiv (Ioo_subset_Icc_self ht)).deriv.le) hcont hdiff hloc
    (fun x hx ↦ by simpa using hinit hx) hlat

/-- *The explicit lower bound for a quadratic reaction on a compact space.*

On a compact space {lean}`X` without lateral boundary, such as a closed manifold, let {lean}`ρ`
satisfy $`0 < 1 - c \rho (b - a)`. Let {lean}`u` be continuous on $`[a, b] \times X` and
differentiable in time on $`(a, b) \times X`, with $`\partial_t u \ge c u^2` at every spatial local
minimum lying below the bound. If $`\rho \le u` at time {lean}`a`, then
$`\rho / (1 - c \rho (t - a)) \le u` at every time $`t \in [a, b]`. -/
theorem div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin [CompactSpace X] {ρ : ℝ}
    (hb : 0 < 1 - c * ρ * (b - a))
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hloc : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ x, IsLocalMin (u t) x →
      u t x < ρ / (1 - c * ρ * (t - a)) → c * u t x ^ 2 ≤ deriv (fun s ↦ u s x) t)
    (hinit : ∀ x, ρ ≤ u a x) :
    ∀ ⦃t⦄, t ∈ Icc a b → ∀ x, ρ / (1 - c * ρ * (t - a)) ≤ u t x := fun t ht x ↦
  div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin_ge_parabolicBoundary isCompact_univ hb
    hcont (fun s hs y _ ↦ hdiff hs y) (fun s hs y _ ↦ hloc hs y) (fun y _ ↦ hinit y)
    (fun s _ y hy ↦ by simp at hy) ht (mem_univ x)

end TauCeti
