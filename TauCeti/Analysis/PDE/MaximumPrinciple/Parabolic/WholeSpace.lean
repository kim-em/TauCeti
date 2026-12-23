/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence

import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.Young
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison principle for parabolic equations on the whole space

On the slab $`Q = [0, T] \times \mathbb{R}^n`, with
$`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)`, consider the parabolic operator
in non-divergence form

$`P u = \partial_t u - \sum_{i,j} a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u`

with time-dependent coefficients
$`a : \mathbb{R} \to \mathbb{R}^n \to \operatorname{Matrix}(\iota, \iota, \mathbb{R})`,
$`b : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}^n` and
$`c : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}`. A function
$`u : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}` (time first, so $`u(t)` is the spatial slice at
time $`t`) is a classical solution when it is continuous on $`Q`, $`C^2` in space and differentiable
in time for $`0 < t < T`. In Lean $`\partial_i \partial_j u` at $`(t, x)` is
$`\operatorname{fderiv}(\mathbb{R}, \operatorname{fderiv}(\mathbb{R}, u(t)), x, e_i, e_j)` with
$`e_i = \operatorname{EuclideanSpace.single}(i, 1)`,
$`b^i \partial_i u` is $`\operatorname{fderiv}(\mathbb{R}, u(t), x, b(t, x))` and $`\partial_t u` is
$`\operatorname{deriv}(s \mapsto u(s, x), t)`, as in
{module}`TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic` and
{module}`TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic`.

The coefficients are only required to satisfy, for $`0 < t < T`,

* $`0 \le \xi^T a(t, x) \xi` (degenerate ellipticity) and
  $`\operatorname{tr} a(t, x) \le \Lambda (1 + \|x\|^2)`;
* $`\|b(t, x)\| \le \beta (1 + \|x\|)`;
* $`c(t, x) \le \gamma`, an upper bound only.

No regularity of the coefficients is needed, since the argument is pointwise. These growth
conditions contain bounded coefficients: a uniformly elliptic $`a` with
$`\xi^T a \xi \le \Lambda' \|\xi\|^2` has $`tr a \le n \Lambda'`, and $`tr a \le \Lambda`,
$`\|b\| \le \beta` imply the bounds above with the same $`\Lambda`, $`\beta`. They also allow
unbounded coefficients such as the Ornstein–Uhlenbeck drift $`b(x) = -x`. If a classical solution
$`u`, bounded above, satisfies $`P u \le F` and $`u(\cdot, 0) \le M`, where $`0 \le \gamma`,
$`0 \le M` and $`0 \le F`, then

$`u(t, x) \le \exp(\gamma(t), M + t(F))`.

Taking $`\gamma = C_+ = \max(0, \sup c)`, $`M = \sup u(\cdot, 0)^+` and $`F = \sup (P u)^+` gives
$`\sup u^+ \le \exp (C_+ T) (\sup u(\cdot, 0)^+ + T \sup (P u)^+)`. The comparison principle and
uniqueness for the Cauchy problem among classical solutions with bounded difference follow. These
are the whole-space analogues of the maximum principle on bounded cylinders
({module}`TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence`); on $`\mathbb{R}^n` the
parabolic boundary is the initial slice alone, and the boundedness hypothesis replaces the lateral
boundary condition.

## The argument

First let $`c \le 0`, $`P u \le 0` and $`u(\cdot, 0) \le 0`. The barrier
$`\psi(t, x) = \exp(K t) (1 + \|x\|^2)` with $`K = 2 |\Lambda| + 3 |\beta| + 1` satisfies
$`P \psi > 0` wherever $`u > 0`, because
$`\sum_{i,j} a^{ij} \partial_i \partial_j \|x\|^2 = 2 \operatorname{tr} a \le 2 |\Lambda| (1 + \|x\|^2)`
and $`2 \langle x, b \rangle \le 3 |\beta| (1 + \|x\|^2)`. Since $`u` is bounded above,
$`u - \varepsilon \psi` is negative outside a ball, so if it were positive somewhere on
$`[0, \tau] \times \mathbb{R}^n` it would attain a positive maximum on a compact cylinder, at a
point with $`t > 0`. There its spatial gradient vanishes, its principal part is nonpositive and its
time derivative is nonnegative, which contradicts $`P(u - \varepsilon \psi) < 0`. Letting
$`\varepsilon \to 0` gives $`u \le 0`. The general bound follows by applying this to
$`\exp(-\gamma t) u - (M + t F)`, which satisfies the same kind of inequality with the zeroth-order
coefficient $`c - \gamma \le 0`.

## Main declarations

All declarations are in the TauCeti.PDE namespace.

* {forward (full := TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add)}`le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`:
  *the a priori bound* $`u \le \exp(\gamma(t), M + t(F))` for subsolutions $`P u \le F`.
* {forward (full := TauCeti.PDE.abs_le_exp_mul_mul_add_mul_of_abs_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le)}`abs_le_exp_mul_mul_add_mul_of_abs_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le`:
  the two-sided bound for $`|P u| \le F`.
* {forward (full := TauCeti.PDE.le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial)}`le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial`:
  *the comparison principle*.
* {forward (full := TauCeti.PDE.eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial)}`eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial`:
  uniqueness for the Cauchy problem among classical solutions with bounded difference.

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2, Section 4
  (Theorem 9 and its corollaries).
* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes (2004),
  Chapter 4.
-/

public section

namespace TauCeti

namespace PDE

open RealInnerProductSpace Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T Lam β γ : ℝ}

/-- The barrier step of the maximum principle: if $`c \le 0` and $`P u \le 0`, then at a point
$`(t_0, x_0)` of the open slab where {lean}`u` is positive, the function
$`u - \varepsilon \exp(K t) (1 + \|x\|^2)` with $`K = 2 |\Lambda| + 3 |\beta| + 1` does not attain
its maximum over $`[0, t_0] \times \mathbb{R}^n`. -/
private theorem not_forall_sub_mul_exp_mul_le
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ 0)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    {ε : ℝ} (hε : 0 < ε) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) {x₀ : EuclideanSpace ℝ ι}
    (hu₀ : 0 < u t₀ x₀) :
    ¬∀ s ∈ Icc 0 t₀, ∀ y, u s y - ε * (Real.exp ((2 * |Lam| + 3 * |β| + 1) * s) * (1 + ‖y‖ ^ 2)) ≤
      u t₀ x₀ - ε * (Real.exp ((2 * |Lam| + 3 * |β| + 1) * t₀) * (1 + ‖x₀‖ ^ 2)) := by
  intro hglob
  set K := 2 * |Lam| + 3 * |β| + 1
  set e := Real.exp (K * t₀)
  have he : 0 < e := Real.exp_pos _
  set q := ‖x₀‖
  -- In space, `u t₀ - ε e ‖·‖²` has a local maximum at `x₀`, so its operator is nonpositive.
  set f : EuclideanSpace ℝ ι → ℝ := u t₀ + (-(ε * e)) • fun y ↦ ‖y‖ ^ 2
  have hf : ∀ y, f y = u t₀ y - ε * (e * (1 + ‖y‖ ^ 2)) + ε * e := fun y ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfmax : IsLocalMax f x₀ := Filter.Eventually.of_forall fun y ↦ by
    rw [hf, hf]
    linarith [hglob t₀ ⟨ht₀.1.le, le_rfl⟩ y]
  have hnormcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x₀ :=
    contDiff_norm_sq ℝ |>.contDiffAt
  have hfcd : ContDiffAt ℝ 2 f x₀ := (hcd ht₀ x₀).add (hnormcd.const_smul (-(ε * e)))
  have hLf : ∑ i, ∑ j, a t₀ x₀ i j * fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x₀ (b t₀ x₀) ≤ 0 := by
    rw [hfmax.fderiv_eq_zero, _root_.zero_apply, add_zero]
    exact sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (ha ht₀ x₀) hfcd hfmax
  rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hcd ht₀ x₀) hnormcd,
    sum_mul_fderiv_fderiv_add_fderiv_norm_sq] at hLf
  -- In time, `t₀` maximizes `s ↦ u s x₀ - ε exp (K s) (1 + q²)` from the left, so its derivative
  -- `∂ₜu - ε K e (1 + q²)` is nonnegative.
  have hg := (hdiff ht₀ x₀).hasDerivAt.sub
    (((Real.hasDerivAt_exp_mul K t₀).mul_const (1 + q ^ 2)).const_mul ε)
  have hleft : IsLocalMaxOn (fun s ↦ u s x₀ - ε * (Real.exp (K * s) * (1 + q ^ 2))) (Iic t₀) t₀ :=
    Filter.mem_of_superset (Icc_mem_nhdsLE ht₀.1) fun s hs ↦ hglob s hs x₀
  have htime := hleft.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt
  -- The zeroth-order term is nonpositive, since `c ≤ 0` and `u t₀ x₀ > 0`.
  have hcu : c t₀ x₀ * u t₀ x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hc ht₀ x₀) hu₀.le
  -- Bound the barrier terms: `tr a ≤ |Λ| (1 + q²)` and `2 ⟪x₀, b⟫ ≤ 3 |β| (1 + q²)`.
  have htr' : (a t₀ x₀).trace ≤ |Lam| * (1 + q ^ 2) :=
    (htr ht₀ x₀).trans (mul_le_mul_of_nonneg_right (le_abs_self Lam) (by positivity))
  have hinner : 2 * ⟪x₀, b t₀ x₀⟫ ≤ 3 * |β| * (1 + q ^ 2) := by
    simpa using two_mul_re_inner_le_of_norm_le_mul_add_norm (𝕜 := ℝ)
      ((hb ht₀ x₀).trans (mul_le_mul_of_nonneg_right (le_abs_self β) (by positivity)))
  -- Hence `ε e K (1 + q²) ≤ ∂ₜu ≤ ε e (2 |Λ| + 3 |β|) (1 + q²)`, contradicting the choice of `K`.
  have hεe : 0 < ε * e := mul_pos hε he
  have hkey := hsub ht₀ x₀
  have hpos : 0 < ε * e * (1 + q ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left htr' hεe.le, mul_le_mul_of_nonneg_left hinner hεe.le]

/-- The perturbed bound behind the maximum principle: if $`c \le 0`, $`P u \le 0` and
$`u(\cdot, 0) \le 0`, then $`u \le \varepsilon \exp(K t) (1 + \|x\|^2)` below the top slice, for
every $`\varepsilon > 0`, where $`K = 2 |\Lambda| + 3 |\beta| + 1`. -/
private theorem le_mul_exp_mul_of_deriv_le_of_nonpos
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hinit : ∀ x, u 0 x ≤ 0) {ε : ℝ} (hε : 0 < ε) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 T)
    (x₁ : EuclideanSpace ℝ ι) :
    u t₁ x₁ ≤ ε * (Real.exp ((2 * |Lam| + 3 * |β| + 1) * t₁) * (1 + ‖x₁‖ ^ 2)) := by
  set K := 2 * |Lam| + 3 * |β| + 1
  have hK : 0 < K := by positivity
  set w : ℝ × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ u p.1 p.2 - ε * (Real.exp (K * p.1) * (1 + ‖p.2‖ ^ 2))
  obtain ⟨Mu, hMu⟩ := hbdd
  have hsub' : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2.le
  -- Outside the ball of radius `R`, the perturbation dominates the bound on `u`, so `w < 0`.
  set R := |Mu| / ε + 1
  have hout : ∀ ⦃s⦄, s ∈ Icc 0 t₁ → ∀ y, R < ‖y‖ → w (s, y) < 0 := fun s hs y hy ↦
    sub_mul_mul_one_add_sq_neg_of_lt (Real.one_le_exp (mul_nonneg hK.le hs.1)) hε
      (hMu ⟨(s, y), ⟨hsub' hs, mem_univ y⟩, rfl⟩)
      ((div_le_div_of_nonneg_right (le_abs_self _) hε.le).trans_lt ((lt_add_one _).trans hy))
  by_contra hlt
  have hw₁ : 0 < w (t₁, x₁) := by simp only [w]; linarith
  have hx₁ : x₁ ∈ Metric.closedBall 0 R := by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact (hout ⟨ht₁.1, le_rfl⟩ x₁ (not_le.mp h)).not_gt hw₁
  -- `w` attains its maximum over the compact cylinder `[0, t₁] × closedBall 0 R`.
  have hwcont : ContinuousOn w (Icc 0 t₁ ×ˢ Metric.closedBall 0 R) :=
    ((hcont.mono (prod_mono hsub' (subset_univ _)))).sub
      (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
        ε * (Real.exp (K * p.1) * (1 + ‖p.2‖ ^ 2))).continuousOn |>.mono
      (prod_mono le_rfl (subset_univ _))
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, -⟩, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall 0 R)).exists_isMaxOn
      ⟨(t₁, x₁), ⟨ht₁.1, le_rfl⟩, hx₁⟩ hwcont
  have hw₀ : 0 < w (t₀, x₀) := hw₁.trans_le (hmax ⟨⟨ht₁.1, le_rfl⟩, hx₁⟩)
  -- The maximum over the cylinder is a maximum over the whole slab `[0, t₁] × ℝⁿ`.
  have hglob : ∀ ⦃s⦄, s ∈ Icc 0 t₁ → ∀ y, w (s, y) ≤ w (t₀, x₀) := by
    intro s hs y
    by_cases hy : ‖y‖ ≤ R
    · exact hmax ⟨hs, mem_closedBall_zero_iff.mpr hy⟩
    · exact ((hout hs y (not_le.mp hy)).trans hw₀).le
  -- The maximum is not attained on the initial slice, where `w < 0`.
  rcases ht₀.1.eq_or_lt with h0 | hpos
  · subst h0
    have : w (0, x₀) < 0 := by
      have := hinit x₀
      simp only [w, mul_zero, Real.exp_zero, one_mul]
      nlinarith [sq_nonneg ‖x₀‖]
    exact this.not_gt hw₀
  -- Nor at a point of the open slab, by the barrier step.
  have hu₀ : 0 < u t₀ x₀ := by
    have : 0 < ε * (Real.exp (K * t₀) * (1 + ‖x₀‖ ^ 2)) := by positivity
    simp only [w] at hw₀
    linarith
  exact not_forall_sub_mul_exp_mul_le ha htr hb hc hcd hdiff hsub hε
    ⟨hpos, ht₀.2.trans_lt ht₁.2⟩ hu₀ fun s hs y ↦ hglob ⟨hs.1, hs.2.trans ht₀.2⟩ y

/-- The maximum principle for $`P` when $`c \le 0`: a classical solution of $`P u \le 0` that is
bounded above on $`[0, T] \times \mathbb{R}^n` and nonpositive on the initial slice is nonpositive.
-/
private theorem nonpos_of_deriv_le_of_nonpos
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hinit : ∀ x, u 0 x ≤ 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ 0 := by
  intro t ht x
  refine le_of_continuousOn_of_forall_mem_Ico_le hcont (mem_univ x) (hinit x) (fun s hs ↦ ?_) ht
  -- Below the top, let `ε → 0` in the perturbed bound.
  refine le_of_forall_pos_mul_le (C := Real.exp ((2 * |Lam| + 3 * |β| + 1) * s) * (1 + ‖x‖ ^ 2))
    fun ε hε ↦ ?_
  rw [zero_add]
  exact le_mul_exp_mul_of_deriv_le_of_nonpos ha htr hb hc hcont hbdd hcd hdiff hsub hinit hε hs x

/-- *The a priori bound for parabolic equations on the whole space.* Let
$`P u = \partial_t u - \sum_{i,j} a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u` where,
for $`0 < t < T`, the matrix $`a(t, x)` has nonnegative quadratic form and trace at most
$`\Lambda (1 + \|x\|^2)`, $`\|b(t, x)\| \le \beta (1 + \|x\|)` and $`c(t, x) \le \gamma` with
$`0 \le \gamma`. Let {lean}`u` be continuous on $`[0, T] \times \mathbb{R}^n` and bounded above
there, $`C^2` in space and differentiable in time for $`0 < t < T`, with $`P u \le F` there and
$`u(\cdot, 0) \le M`, where $`0 \le M` and $`0 \le F`. Then $`u(t, x) \le \exp(\gamma(t), M + t(F))`
on $`[0, T] \times \mathbb{R}^n`. -/
theorem le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ) (hγ : 0 ≤ γ) {M F : ℝ} (hM : 0 ≤ M)
    (hF : 0 ≤ F)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x + F)
    (hinit : ∀ x, u 0 x ≤ M) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ Real.exp (γ * t) * (M + t * F) := by
  -- Apply the maximum principle to `w = exp (-γ t) u - (M + t F)` and the coefficient `c - γ`.
  set w : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun t ↦ (fun _ ↦ -(M + t * F)) + Real.exp (-(γ * t)) • u t
  have hw : ∀ t x, w t x = Real.exp (-(γ * t)) * u t x - (M + t * F) := fun t x ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hwcont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ fun p _ ↦ hw p.1 p.2
    exact (((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
      Real.exp (-(γ * p.1))).continuousOn.mul hcont).sub
      (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ M + p.1 * F).continuousOn)
  have hwbdd : BddAbove (Function.uncurry w '' Icc 0 T ×ˢ univ) := by
    obtain ⟨Mu, hMu0, hMu⟩ := hbdd.exists_ge 0
    refine ⟨Mu, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    have h1 : Real.exp (-(γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have h2 : u t x ≤ Mu := hMu _ ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, hw]
    nlinarith [ht.1, mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(γ * t))).le,
      mul_le_mul_of_nonneg_right h1 hMu0]
  have hwle := nonpos_of_deriv_le_of_nonpos (u := w) (c := fun t x ↦ c t x - γ) ha htr hb
    (fun t ht x ↦ sub_nonpos.mpr (hc ht x)) hwcont hwbdd
    (fun t ht x ↦ contDiffAt_const.add ((hcd ht x).const_smul (Real.exp (-(γ * t)))))
    (fun t ht x ↦ by
      simp only [hw]
      fun_prop (disch := exact hdiff ht x))
    (fun t ht x ↦ deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_of_eq_exp_neg_mul_mul_sub hw
      (hc ht x) (mul_nonneg hγ ht.1.le) (add_nonneg hM (mul_nonneg ht.1.le hF)) hF (hcd ht x)
      (hdiff ht x) (hsub ht x))
    (fun x ↦ by simpa [hw] using hinit x)
  intro t ht x
  have h := hwle ht x
  rwa [hw, sub_nonpos, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h

/-- *The two-sided a priori bound for parabolic equations on the whole space.* Under the hypotheses
on {lean}`a`, {lean}`b`, {lean}`c` of
{name}`le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`, a function
{lean}`u` that is continuous and bounded on $`[0, T] \times \mathbb{R}^n`, $`C^2` in space and
differentiable in time for $`0 < t < T`, with $`|P u| \le F` there and $`|u(\cdot, 0)| \le M`,
satisfies $`|u(t, x)| \le \exp (\gamma t) (M + t F)`. -/
theorem abs_le_exp_mul_mul_add_mul_of_abs_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ) (hγ : 0 ≤ γ) {M F : ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hbdd' : BddBelow (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |deriv (fun s ↦ u s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)| ≤ F)
    (hinit : ∀ x, |u 0 x| ≤ M) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ Real.exp (γ * t) * (M + t * F) := by
  intro t ht x
  -- `M` and `F` are nonnegative, as bounds for absolute values; at `t = 0` there is nothing to do.
  have hM : 0 ≤ M := (abs_nonneg _).trans (hinit 0)
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simpa using hinit x
  have hF : 0 ≤ F := (abs_nonneg _).trans (hP ⟨half_pos ht₀, by linarith [ht.2]⟩ 0)
  have hle := le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add ha htr
    hb hc hγ hM hF hcont hbdd hcd hdiff
    (fun s hs y ↦ by linarith [(abs_le.mp (hP hs y)).2]) (fun y ↦ (abs_le.mp (hinit y)).2) ht x
  -- The lower bound is the upper bound for `-u`.
  have hge := le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
    (u := -u) ha htr hb hc hγ hM hF
    (hcont.neg.congr fun _ _ ↦ by simp [Function.uncurry_def])
    (by
      obtain ⟨m, hm⟩ := hbdd'
      refine ⟨-m, ?_⟩
      rintro _ ⟨⟨s, y⟩, hp, rfl⟩
      have : m ≤ u s y := hm ⟨(s, y), hp, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.neg_apply]
      linarith)
    (fun s hs y ↦ (hcd hs y).neg) (fun s hs y ↦ (hdiff hs y).neg)
    (fun s hs y ↦ by
      simp only [Pi.neg_apply, deriv.fun_neg]
      rw [sum_mul_fderiv_fderiv_add_fderiv_neg]
      linarith [(abs_le.mp (hP hs y)).1])
    (fun y ↦ by
      simp only [Pi.neg_apply]
      linarith [(abs_le.mp (hinit y)).1]) ht x
  simp only [Pi.neg_apply] at hge
  exact abs_le.mpr ⟨by linarith, hle⟩

/-- *The comparison principle for parabolic equations on the whole space.* Let {lean}`a`, {lean}`b`
be as in {name}`le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add` and
let {lean}`c` be bounded above for $`0 < t < T`. Let {lean}`u` and {lean}`v` be continuous on
$`[0, T] \times \mathbb{R}^n`, $`C^2` in space and differentiable in time for $`0 < t < T`, with
$`u - v` bounded above. If $`P u \le P v` for $`0 < t < T` and $`u(\cdot, 0) \le v(\cdot, 0)`, then
$`u \le v` on $`[0, T] \times \mathbb{R}^n`. -/
theorem le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry (u - v) '' Icc 0 T ×ˢ univ))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x) ≤
      deriv (fun s ↦ v s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (v t) x (b t x) + c t x * v t x))
    (hinit : ∀ x, u 0 x ≤ v 0 x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ v t x := by
  -- Apply the a priori bound to `w = u - v` with `M = F = 0`.
  set w : ℝ → EuclideanSpace ℝ ι → ℝ := fun t ↦ u t + (-1 : ℝ) • v t
  have hw : ∀ t x, w t x = u t x - v t x := fun t x ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨Mw, hMw⟩ := hbdd
  have h := le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add (u := w)
    (γ := max γ 0) (M := 0) (F := 0) ha htr hb (fun t ht x ↦ (hc ht x).trans (le_max_left _ _))
    (le_max_right _ _) le_rfl le_rfl
    ((hucont.sub hvcont).congr fun p _ ↦ hw p.1 p.2)
    ⟨Mw, by
      rintro _ ⟨⟨t, x⟩, hp, rfl⟩
      have h1 : u t x - v t x ≤ Mw := hMw ⟨(t, x), hp, rfl⟩
      simpa only [Function.uncurry_apply_pair, hw] using h1⟩
    (fun t ht x ↦ (hucd ht x).add ((hvcd ht x).const_smul (-1 : ℝ)))
    (fun t ht x ↦ by
      simp only [hw]
      exact (hudiff ht x).sub (hvdiff ht x))
    (fun t ht x ↦ by
      rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hucd ht x) (hvcd ht x)]
      simp only [hw]
      rw [deriv_fun_sub (hudiff ht x) (hvdiff ht x)]
      linarith [hP ht x])
    (fun x ↦ by simpa [hw] using hinit x)
  intro t ht x
  have := h ht x
  rw [hw, mul_zero, add_zero, mul_zero] at this
  linarith

/-- *Uniqueness for the Cauchy problem on the whole space.* With {lean}`a`, {lean}`b`, {lean}`c` as
in {name}`le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial`, two functions
that are continuous on $`[0, T] \times \mathbb{R}^n` with bounded difference there, $`C^2` in space
and differentiable in time for $`0 < t < T`, with $`P u = P v` there and
$`u(\cdot, 0) = v(\cdot, 0)`, agree on $`[0, T] \times \mathbb{R}^n`. -/
theorem eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hbdd : Bornology.IsBounded (Function.uncurry (u - v) '' Icc 0 T ×ˢ univ))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x) =
      deriv (fun s ↦ v s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (v t) x (b t x) + c t x * v t x))
    (hinit : EqOn (u 0) (v 0) univ) :
    EqOn (Function.uncurry u) (Function.uncurry v) (Icc 0 T ×ˢ univ) := by
  rw [isBounded_iff_bddBelow_bddAbove] at hbdd
  -- The difference `v - u` is bounded above because `u - v` is bounded below.
  have hbdd' : BddAbove (Function.uncurry (v - u) '' Icc 0 T ×ˢ univ) := by
    obtain ⟨m, hm⟩ := hbdd.1
    refine ⟨-m, ?_⟩
    rintro _ ⟨⟨t, x⟩, hp, rfl⟩
    have h1 : m ≤ u t x - v t x := hm ⟨(t, x), hp, rfl⟩
    simp only [Function.uncurry_apply_pair, Pi.sub_apply]
    linarith
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact le_antisymm
    (le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial ha htr hb hc hucont
      hvcont hbdd.2 hucd hvcd hudiff hvdiff (fun s hs y ↦ (hP hs y).le)
      (fun y ↦ (hinit (mem_univ y)).le) ht x)
    (le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial ha htr hb hc hvcont
      hucont hbdd' hvcd hucd hvdiff hudiff (fun s hs y ↦ (hP hs y).ge)
      (fun y ↦ (hinit (mem_univ y)).ge) ht x)

end PDE

end TauCeti
