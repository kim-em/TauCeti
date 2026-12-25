/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Twist.MaTrudingerWang
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Loeper's maximum principle

Let $`c : E \times Y \to \mathbb{R}` be a cost, $`U` a set of source points and $`V` a set of target
points. Seen from a base point $`x_0 \in U`, the $`c`-segment
$`y_t = \operatorname{cSegment}(c, V, x_0, y_0, y_1, t)` interpolates linearly between the momenta
$`-D_x c (x_0, y_0)` and $`-D_x c (x_0, y_1)`. *Loeper's maximum principle*
({forward}`TauCeti.SatisfiesLoeperMaximumPrinciple`) asks that, along every $`c`-segment contained
in $`V` (whose momenta are momenta of points of $`V`) and for every $`x \in U`,

$`c (x, y_t) - c (x_0, y_t) \ge \min (c (x, y_0) - c (x_0, y_0)) (c (x, y_1) - c (x_0, y_1))` for
$`t \in [0, 1]`.

This is condition (4.12) of the De Philippis–Figalli survey, item (iii) of their Theorem 4.6. It
says that the functions $`c (x_0, y_t) - c (\cdot, y_t)` stay below the maximum of
$`c (x_0, y_0) - c (\cdot, y_0)` and $`c (x_0, y_1) - c (\cdot, y_1)`, with equality at $`x_0`, so
that the $`c`-subdifferential of that maximum at $`x_0` contains the whole $`c`-segment. For the
cost $`-\langle x, y \rangle`, $`c`-segments are segments and the principle holds because
$`c (x, \cdot) - c (x_0, \cdot)` is affine.

This file proves that the principle forces the weak Ma–Trudinger–Wang condition: for a cost of class
$`C^4` on $`U \times \operatorname{interior}(V)`, with $`U` open in a Banach space and $`V` a subset
of a Banach space, twisted on $`V` and nondegenerate on $`U \times \operatorname{interior}(V)`,
Loeper's maximum principle implies (A3w), which only involves the interior points of $`V`
({forward}`TauCeti.SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW`). At $`x \in U` and $`y \in V`
with momentum $`p`, take a source direction $`\xi` and a momentum direction $`\eta` with
$`\eta \xi = 0`, and let $`g(s)` be the second derivative of the cost in the direction $`\xi` at the
target point of momentum $`p + s \cdot \eta`, so that the tensor is $`-g''(0)`. The principle along
the $`c`-segments through $`y` with momenta $`p \pm \tau \cdot \eta`, at the source points
$`x + \sigma \cdot \xi + \sigma^2 \cdot \nu`, gives to second order in $`\sigma` that
$`G s = g s - 2 (p + s \cdot \eta) \nu` never has a strict local minimum
$`G 0 < \min (G (-\tau)) (G \tau)`; for $`\nu` with $`2 \eta \nu = g' 0` this forces $`g'' 0 \le 0`.

The converse and Loeper's theorem, the equivalence of the principle with (A3w), are in
{module -checked}`TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper.Sufficiency`.

## Main definitions

* {forward}`TauCeti.SatisfiesLoeperMaximumPrinciple` applied to $`c`, $`U` and $`V` — Loeper's
  maximum principle on $`U \times V`.

## Main statements

* {forward}`TauCeti.SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW` — Loeper's maximum principle
  implies the weak Ma–Trudinger–Wang condition.

## References

* G. Loeper, _On the regularity of solutions of optimal transportation problems_, Acta Math. 202
  (2009), 241–283.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  Theorem 4.6 and (4.12)–(4.13) (arXiv pp. 38–40).
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology

namespace TauCeti

section Definition

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty Y]

/-- *Loeper's maximum principle* for a cost {lean}`c` on $`U \times V`: for every base point
$`x_0 \in U` and every {lean}`c`-segment $`t \mapsto` {name}`cSegment` $`(c, V, x_0, y_0, y_1, t)`
contained in {lean}`V`, that is, whose momenta at $`x_0` are momenta of points of {lean}`V`, the
function $`t \mapsto c (x, y_t) - c (x_0, y_t)` stays above the smaller of its values at the
endpoints, for every $`x \in U` and $`t \in [0, 1]`. -/
def SatisfiesLoeperMaximumPrinciple (c : E × Y → ℝ) (U : Set E) (V : Set Y) : Prop :=
  ∀ x₀ ∈ U, ∀ y₀ ∈ V, ∀ y₁ ∈ V,
    segment ℝ (-fderiv ℝ (fun x' ↦ c (x', y₀)) x₀) (-fderiv ℝ (fun x' ↦ c (x', y₁)) x₀) ⊆
      (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V →
    ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) ≤
        c (x, cSegment c V x₀ y₀ y₁ t) - c (x₀, cSegment c V x₀ y₀ y₁ t)

/-- Unfolding {name}`TauCeti.SatisfiesLoeperMaximumPrinciple`. -/
theorem satisfiesLoeperMaximumPrinciple_iff {c : E × Y → ℝ} {U : Set E} {V : Set Y} :
    SatisfiesLoeperMaximumPrinciple c U V ↔ ∀ x₀ ∈ U, ∀ y₀ ∈ V, ∀ y₁ ∈ V,
      segment ℝ (-fderiv ℝ (fun x' ↦ c (x', y₀)) x₀) (-fderiv ℝ (fun x' ↦ c (x', y₁)) x₀) ⊆
        (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V →
      ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) ≤
          c (x, cSegment c V x₀ y₀ y₁ t) - c (x₀, cSegment c V x₀ y₀ y₁ t) :=
  Iff.rfl

end Definition

/-! ### Loeper's principle implies the weak Ma–Trudinger–Wang condition -/

section Necessity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {c : E × F → ℝ} {U : Set E}
  {V : Set F}

/-- Along the momentum line $`s \mapsto p + s \cdot \eta` through the momentum $`p` at $`x \in U` of
an interior point {lean}`y` of {lean}`V`, the points
$`\operatorname{cExp}(c, V, x, p + s \cdot \eta)` lie in the interior of {lean}`V` with momentum
$`p + s \cdot \eta` for small $`s`, the cost is $`C^4` there, and the second derivative of the cost
in the source direction {lean}`ξ` is a $`C^2` function of $`s`. -/
private theorem exists_pos_cExp_line (hU : IsOpen U) (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ interior V) (ξ : E) (η : StrongDual ℝ E) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ s : ℝ, |s| < δ →
      cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + s • η) ∈ interior V ∧
      -fderiv ℝ (fun x' ↦ c (x', cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + s • η))) x =
        -fderiv ℝ (fun x' ↦ c (x', y)) x + s • η ∧
      ContDiffAt ℝ 4 c (x, cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + s • η))) ∧
      ContDiffAt ℝ 2 (fun s : ℝ ↦ deriv (deriv fun t : ℝ ↦
        c (x + t • ξ, cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + s • η))) 0) 0 := by
  obtain ⟨hT, hTev⟩ := contDiffAt_cExp_of_contDiffOn (n := 3) (by norm_num) hU isOpen_interior
    interior_subset (hc.of_le (by norm_num)) htw hnd hx hy
  set p := -fderiv ℝ (fun x' ↦ c (x', y)) x
  have hl : ContDiff ℝ 2 fun s : ℝ ↦ (x, p + s • η) := by fun_prop
  have hlt : Tendsto (fun s : ℝ ↦ (x, p + s • η)) (𝓝 0) (𝓝 (x, p)) := by
    simpa using hl.continuous.tendsto 0
  have hT0 : ContDiffAt ℝ 2 (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x, p + (0 : ℝ) • η) :=
    by rw [zero_smul, add_zero]; exact hT.of_le (by norm_num)
  obtain ⟨δ, hδ, hZ⟩ := Metric.eventually_nhds_iff.1 (hlt.eventually hTev)
  have hZ' (s : ℝ) (hs : |s| < δ) := hZ (by rwa [Real.dist_eq, sub_zero])
  have hcz (s : ℝ) (hs : |s| < δ) : ContDiffAt ℝ 4 c (x, cExp c V x (p + s • η)) :=
    hc.contDiffAt ((hU.prod isOpen_interior).mem_nhds ⟨hx, (hZ' s hs).1⟩)
  refine ⟨δ, hδ, fun s hs ↦ ⟨(hZ' s hs).1, (hZ' s hs).2, hcz s hs⟩, ?_⟩
  have hZc : ContDiffAt ℝ 2 (fun s : ℝ ↦ (x, cExp c V x (p + s • η))) 0 :=
    contDiffAt_const.prodMk
      (hT0.comp (g := fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) 0 hl.contDiffAt)
  have hd2 := (((hcz 0 (by simpa using hδ)).fderiv_right (m := 3) (by norm_num)).fderiv_right
    (m := 2) (by norm_num)).comp 0 hZc
  refine ((hd2.clm_apply (contDiffAt_const (c := ((ξ, 0) : E × F)))).clm_apply
    (contDiffAt_const (c := ((ξ, 0) : E × F)))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  simpa [← Prod.zero_eq_mk] using
    (((hcz s hs).of_le (by norm_num)).deriv_and_deriv_deriv_comp_quadratic_prod ξ 0).2

omit [CompleteSpace E] [CompleteSpace F] in
/-- *Loeper's principle to second order.* Let $`x \in U`, and let the momenta $`p + s \cdot \eta` at
{lean}`x`, $`|s| \le \tau`, be the momenta of the points
$`Z(s) = \operatorname{cExp}(c, V, x, p + s \cdot \eta)` of {lean}`interior V` at which {lean}`c` is
$`C^2`. The {lean}`c`-segment from $`Z (-\tau)` to $`Z \tau` passes through $`Z(0)` at time
$`1 / 2`, so Loeper's principle at the source points $`x + \sigma \cdot \xi + \sigma^2 \cdot \nu`
compares, to second order in $`\sigma`, the costs to $`Z (-\tau)`, $`Z \tau` and $`Z(0)`. -/
private theorem SatisfiesLoeperMaximumPrinciple.min_deriv_deriv_le (hU : IsOpen U)
    (h : SatisfiesLoeperMaximumPrinciple c U V)
    {x : E} (hx : x ∈ U) {p η : StrongDual ℝ E} {ξ : E} (hηξ : η ξ = 0) (ν : E) {τ : ℝ}
    (hτ : 0 ≤ τ) (hZ : ∀ s ∈ Icc (-τ) τ, cExp c V x (p + s • η) ∈ interior V ∧
      -fderiv ℝ (fun x' ↦ c (x', cExp c V x (p + s • η))) x = p + s • η ∧
      ContDiffAt ℝ 2 c (x, cExp c V x (p + s • η))) :
    min (deriv (deriv fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + (-τ) • η))) 0)
      (deriv (deriv fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + τ • η))) 0) ≤
    deriv (deriv fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + (0 : ℝ) • η))) 0 := by
  have hm : -τ ∈ Icc (-τ) τ ∧ τ ∈ Icc (-τ) τ ∧ (0 : ℝ) ∈ Icc (-τ) τ :=
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, ⟨by linarith, hτ⟩⟩
  have hcurve (s : ℝ) (hs : s ∈ Icc (-τ) τ) :
      ContDiffAt ℝ 2 (fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + s • η))) 0 := by
    have h0 : ContDiffAt ℝ 2 c (x + (0 : ℝ) • ξ + (0 : ℝ) ^ 2 • ν, cExp c V x (p + s • η)) := by
      simpa using (hZ s hs).2.2
    exact h0.comp (g := c) 0 (by fun_prop)
  have hd1 (s : ℝ) (hs : s ∈ Icc (-τ) τ) :
      deriv (fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + s • η))) 0 = -p ξ := by
    rw [((hZ s hs).2.2.deriv_and_deriv_deriv_comp_quadratic_prod ξ ν).1,
      ((hZ s hs).2.2.differentiableAt two_ne_zero).fderiv_apply_mk_zero ξ,
      neg_eq_iff_eq_neg.1 (hZ s hs).2.1]
    simp [hηξ]
  have hseg : segment ℝ (-fderiv ℝ (fun x' ↦ c (x', cExp c V x (p + (-τ) • η))) x)
      (-fderiv ℝ (fun x' ↦ c (x', cExp c V x (p + τ • η))) x) ⊆
      (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x) '' V := by
    rw [(hZ _ hm.1).2.1, (hZ _ hm.2.1).2.1, segment_eq_image]
    rintro _ ⟨θ, hθ, rfl⟩
    have hs : (2 * θ - 1) * τ ∈ Icc (-τ) τ := ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
    exact ⟨_, interior_subset (hZ _ hs).1, (hZ _ hs).2.1.trans (by module)⟩
  have hmid : cSegment c V x (cExp c V x (p + (-τ) • η)) (cExp c V x (p + τ • η)) (1 / 2) =
      cExp c V x (p + (0 : ℝ) • η) := by
    rw [cSegment_def, (hZ _ hm.1).2.1, (hZ _ hm.2.1).2.1]
    congr 1
    module
  have hcont : Continuous fun σ : ℝ ↦ x + σ • ξ + σ ^ 2 • ν := by fun_prop
  have hxσ : ∀ᶠ σ : ℝ in 𝓝 0, x + σ • ξ + σ ^ 2 • ν ∈ U :=
    hcont.continuousAt.eventually_mem (by simpa using hU.mem_nhds hx)
  refine (hcurve _ hm.1).min_deriv_deriv_le_of_eventually (hcurve _ hm.2.1) (hcurve _ hm.2.2) ?_
    ((hd1 _ hm.1).trans (hd1 _ hm.2.2).symm) ((hd1 _ hm.2.1).trans (hd1 _ hm.2.2).symm)
  filter_upwards [hxσ] with σ hσ
  have := h x hx _ (interior_subset (hZ _ hm.1).1) _ (interior_subset (hZ _ hm.2.1).1) hseg _ hσ
    (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hmid] at this
  simpa using this

/-- *Loeper's maximum principle implies the weak Ma–Trudinger–Wang condition* (Loeper; De
Philippis–Figalli survey, Theorem 4.6, (iii) ⇒ (iv)). Let {lean}`E` and {lean}`F` be Banach spaces,
$`U \subseteq E` an open set, $`V \subseteq F`, and {lean}`c` a cost of class $`C^4` on
{lean}`U × interior V`, twisted on {lean}`V` at every point of {lean}`U` and nondegenerate on
{lean}`U × interior V`. If {lean}`c` satisfies Loeper's maximum principle on $`U \times V`, then it
satisfies the weak Ma–Trudinger–Wang condition (A3w) there, which only involves the interior points
of {lean}`V`. -/
theorem SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW (hU : IsOpen U)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (h : SatisfiesLoeperMaximumPrinciple c U V) : SatisfiesWeakMTW c U V := by
  rw [satisfiesWeakMTW_iff]
  intro x hx y hy ξ η hηξ
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  obtain ⟨w, hw⟩ : ∃ w, η w ≠ 0 := by
    by_contra! h0
    exact hη (ContinuousLinearMap.ext h0)
  obtain ⟨δ, hδ, hZ, hgc⟩ := exists_pos_cExp_line hU hc htw hnd hx hy ξ η
  rw [mtwTensor_def, neg_nonneg]
  set p := -fderiv ℝ (fun x' ↦ c (x', y)) x
  set g : ℝ → ℝ := fun s ↦ deriv (deriv fun t : ℝ ↦ c (x + t • ξ, cExp c V x (p + s • η))) 0
  set ν : E := (deriv g 0 / (2 * η w)) • w
  have hην : 2 * η ν = deriv g 0 := by
    simp only [ν, map_smul, smul_eq_mul]
    field_simp
  have hG (s : ℝ) (hs : |s| < δ) : deriv (deriv fun σ : ℝ ↦
      c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + s • η))) 0 = g s - (2 * p ν + s * deriv g 0) := by
    have hcz : ContDiffAt ℝ 2 c (x, cExp c V x (p + s • η)) := (hZ s hs).2.2.of_le (by norm_num)
    have e1 : g s = fderiv ℝ (fderiv ℝ c) (x, cExp c V x (p + s • η)) (ξ, 0) (ξ, 0) := by
      simpa [← Prod.zero_eq_mk] using (hcz.deriv_and_deriv_deriv_comp_quadratic_prod ξ 0).2
    have e2 : fderiv ℝ c (x, cExp c V x (p + s • η)) (ν, 0) = -(p ν + s * η ν) := by
      rw [(hcz.differentiableAt two_ne_zero).fderiv_apply_mk_zero ν,
        neg_eq_iff_eq_neg.1 (hZ s hs).2.1]
      simp
    have h2ν : ((2 : ℝ) • ν, (0 : F)) = (2 : ℝ) • (ν, (0 : F)) := by simp
    rw [(hcz.deriv_and_deriv_deriv_comp_quadratic_prod ξ ν).2, e1, h2ν, map_smul, smul_eq_mul]
    linear_combination 2 * e2 - s * hην
  refine hgc.deriv_deriv_nonpos_of_forall_min_le hδ fun τ hτ hτδ ↦ ?_
  have := h.min_deriv_deriv_le hU hx hηξ ν hτ fun s hs ↦
    let hs' := hZ s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    ⟨hs'.1, hs'.2.1, hs'.2.2.of_le (by norm_num)⟩
  rw [hG _ (by rwa [abs_neg, abs_of_nonneg hτ]), hG _ (by rwa [abs_of_nonneg hτ]),
    hG _ (by simpa using hδ)] at this
  simp only [zero_sub, zero_add, zero_mul, add_zero] at this ⊢
  rcases min_le_iff.1 this with h' | h'
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

end Necessity

end TauCeti
