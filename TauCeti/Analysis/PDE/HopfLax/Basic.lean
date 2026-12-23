/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.Perspective
import TauCeti.Analysis.Convex.StrictConvexSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf–Lax formula and its subsolution inequality

For a Lagrangian $`L : E \to \mathbb{R}` and an initial datum $`\varphi : E \to \mathbb{R}` on a
real vector space, the _Hopf–Lax formula_

$`u (t, x) = \inf_y (\varphi y + t L ((x - y) / t))`

defines, for $`t > 0`, the value function of the control problem with running cost $`L` and initial
cost $`\varphi`. For convex $`L` it is the candidate solution of the Hamilton–Jacobi equation
$`\partial_t u + H(\nabla_x u) = 0` with $`H` the convex conjugate of $`L`. This file proves the
inequality that makes $`u` a subsolution of that equation without any differentiability:

$`u(t + h, x + h w) \le u(t, x) + h L(w)` for $`t > 0`, $`h \ge 0` and every velocity $`w`.

It is the statement that moving at velocity $`w` for time $`h` costs at most $`h L(w)`. At a point
where $`u` is differentiable it gives $`\partial_t u + \langle \nabla_x u, w \rangle \le L(w)` for
every $`w`, that is $`\partial_t u + H(\nabla_x u) \le 0`, and the inequality survives averaging
$`u` against a probability kernel in space-time. This is the form in which Hopf–Lax functions are
tested against solutions of the continuity equation to bound transport costs by the kinetic action,
as in the lower bound of the Benamou–Brenier formula for the cost $`L w = \|w\|^p`.

The infimum is taken in $`\mathbb{R}`, so the results assume the penalized values
$`\varphi y + t L (t^{-1} (x - y))` bounded below. This holds for $`t \ge 0` when $`\varphi` and
$`L` are bounded below, which most results assume. At $`t = 0` the formula degenerates to the
infimum of $`\varphi`; the Hopf–Lax function recovers $`\varphi` as a limit $`t \to 0^+` only under
additional hypotheses. That limit, and times $`t \le 0`, are not studied here. Lipschitz initial
data, which need not be bounded below, are treated in
{module -checked}`TauCeti.Analysis.PDE.HopfLax.Lipschitz`.

## Main definitions

* $`\operatorname{hopfLax}(L, \varphi, t, x)`: the Hopf–Lax value
  $`\inf_y (\varphi y + t L (t^{-1} (x - y)))`.

## Main results

* {forward}`TauCeti.bddBelow_range_hopfLax_penalty`: for $`\varphi` and $`L` bounded below and
  $`t \ge 0`, the penalized values are bounded below. The next three items,
  {forward}`TauCeti.hopfLax_le_add_mul` and {forward}`TauCeti.hopfLax_add_add_smul_le`, assume only
  this bound, so that they also apply to Lipschitz data.
* {forward}`TauCeti.hopfLax_le` and {forward}`TauCeti.le_hopfLax_iff`: the Hopf–Lax value is the
  greatest lower bound of the penalized values.
* {forward}`TauCeti.hopfLax_mono`: the Hopf–Lax value is monotone in the Lagrangian and initial
  datum.
* {forward}`TauCeti.hopfLax_add_const` and {forward}`TauCeti.abs_hopfLax_sub_hopfLax_le`: adding a
  constant to the datum adds it to the Hopf–Lax value, and the formula is a contraction for the
  supremum distance of data.
* {forward}`TauCeti.hopfLax_le_add_mul` and {forward}`TauCeti.add_mul_le_hopfLax`: the bounds
  $`m + t l \le u (t, x) \le \varphi x + t L 0` for lower bounds $`m` of $`\varphi` and $`l` of
  $`L`.
* {forward}`TauCeti.hopfLax_add_add_smul_le`: the subsolution inequality
  $`u(t + h, x + h w) \le u(t, x) + h L(w)` for convex $`L`.
* {forward}`TauCeti.antitoneOn_hopfLax`: for convex $`L` with $`L 0 \le 0`, $`u(t, x)` decreases in
  $`t > 0`.
* {forward}`TauCeti.upperSemicontinuousOn_hopfLax`: for continuous $`L`, $`u` is jointly upper
  semicontinuous on the open half-space $`t > 0`.
* {forward}`TauCeti.hopfLax_norm_rpow` and {forward}`TauCeti.hopfLax_norm_rpow_add_add_smul_le`: for
  the cost $`L w = \|w\|^p`, the formula reads
  $`u (t, x) = \inf_y (\varphi y + \|x - y\|^p / t^{p - 1})`, and the subsolution inequality holds
  in real seminormed spaces for $`1 \le p`.
* {forward}`TauCeti.le_hopfLax_norm_rpow_neg_div`: for this cost, a feasible pair
  $`\varphi \oplus \psi` gives $`\psi / \kappa \le u` for the Hopf–Lax value $`u` of
  $`-\varphi / \kappa`.
* {forward}`TauCeti.hopfLax_norm_rpow_le_self`: for this cost, $`u` at a time $`t \ge 0` lies below
  $`\varphi`.
* {forward}`TauCeti.abs_hopfLax_norm_rpow_le`: for this cost, $`u` stays within the bounds of
  $`\varphi`.
* {forward}`TauCeti.lowerSemicontinuousOn_hopfLax_norm_rpow` and
  {forward}`TauCeti.continuousOn_hopfLax_norm_rpow`: in a proper space, for $`1 \le p`, $`u` is
  lower semicontinuous on $`t > 0` when $`\varphi` is lower semicontinuous and bounded below, and
  continuous there when $`\varphi` is continuous and bounded below.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society 2010, §3.3.2, on the Hopf–Lax formula.
* C. Villani, _Optimal Transport: Old and New_, Grundlehren 338, Springer 2009, Chapter 7.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L φ : E → ℝ} {t h : ℝ}

/-- The _Hopf–Lax value_ $`\inf_y (\varphi y + t L (t^{-1} (x - y)))` of the initial datum {lean}`φ`
for the Lagrangian {lean}`L` at time {lean}`t` and position {lean}`x`. The infimum is taken in
$`\mathbb{R}`; it is the honest infimum when {lean}`φ` and {lean}`L` are bounded below and
$`t \ge 0`. -/
def hopfLax (L φ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ⨅ y, φ y + t * L (t⁻¹ • (x - y))

/-- The defining formula of the Hopf–Lax value. -/
theorem hopfLax_def (L φ : E → ℝ) (t : ℝ) (x : E) :
    hopfLax L φ t x = ⨅ y, φ y + t * L (t⁻¹ • (x - y)) :=
  (rfl)

/-- At time $`1` the Hopf–Lax value is the infimal convolution $`\inf_y (\varphi y + L (x - y))`. -/
@[simp]
theorem hopfLax_one (L φ : E → ℝ) (x : E) : hopfLax L φ 1 x = ⨅ y, φ y + L (x - y) := by
  simp [hopfLax_def]

/-- For $`t \ge 0` and {lean}`φ`, {lean}`L` bounded below, the penalized values are bounded below.
-/
theorem bddBelow_range_hopfLax_penalty (hφ : BddBelow (range φ)) (hL : BddBelow (range L))
    (ht : 0 ≤ t) (x : E) : BddBelow (range fun y ↦ φ y + t * L (t⁻¹ • (x - y))) := by
  obtain ⟨m, hm⟩ := hφ
  obtain ⟨l, hl⟩ := hL
  exact ⟨m + t * l, forall_mem_range.2 fun y ↦
    add_le_add (hm (mem_range_self y)) (mul_le_mul_of_nonneg_left (hl (mem_range_self _)) ht)⟩

/-- When the penalized values are bounded below, the Hopf–Lax value is at most the penalized value
at any point {lean}`y`. -/
theorem hopfLax_le {x : E} (hb : BddBelow (range fun y ↦ φ y + t * L (t⁻¹ • (x - y)))) (y : E) :
    hopfLax L φ t x ≤ φ y + t * L (t⁻¹ • (x - y)) :=
  ciInf_le hb y

/-- A lower bound for every penalized value is a lower bound for the Hopf–Lax value. -/
theorem le_hopfLax {c : ℝ} {x : E} (h : ∀ y, c ≤ φ y + t * L (t⁻¹ • (x - y))) :
    c ≤ hopfLax L φ t x :=
  le_ciInf h

/-- When the penalized values are bounded below, the Hopf–Lax value is their greatest lower
bound. -/
theorem le_hopfLax_iff {c : ℝ} {x : E}
    (hb : BddBelow (range fun y ↦ φ y + t * L (t⁻¹ • (x - y)))) :
    c ≤ hopfLax L φ t x ↔ ∀ y, c ≤ φ y + t * L (t⁻¹ • (x - y)) :=
  ⟨fun hc y ↦ hc.trans (hopfLax_le hb y), le_hopfLax⟩

/-- When the penalized values are bounded below, the Hopf–Lax value lies below the initial datum
plus the cost {lean}`t * L 0` of staying put. -/
theorem hopfLax_le_add_mul {x : E} (hb : BddBelow (range fun y ↦ φ y + t * L (t⁻¹ • (x - y)))) :
    hopfLax L φ t x ≤ φ x + t * L 0 := by
  simpa using hopfLax_le hb x

/-- When the penalized values of {lean}`L` and {lean}`φ` are bounded below, the Hopf–Lax value at a
time $`t \ge 0` is monotone in the Lagrangian and initial datum. -/
theorem hopfLax_mono {K ψ : E → ℝ} {x : E}
    (hb : BddBelow (range fun y ↦ φ y + t * L (t⁻¹ • (x - y)))) (ht : 0 ≤ t) (hLK : L ≤ K)
    (hφψ : φ ≤ ψ) : hopfLax L φ t x ≤ hopfLax K ψ t x :=
  ciInf_mono hb fun y ↦
    add_le_add (hφψ y) (mul_le_mul_of_nonneg_left (hLK _) ht)

/-- When the penalized values are bounded below, adding a constant to the initial datum adds it to
the Hopf–Lax value. -/
theorem hopfLax_add_const {x : E} (hb : BddBelow (range fun y ↦ φ y + t * L (t⁻¹ • (x - y))))
    (c : ℝ) : hopfLax L (fun y ↦ φ y + c) t x = hopfLax L φ t x + c := by
  have hbc : BddBelow (range fun y ↦ φ y + c + t * L (t⁻¹ • (x - y))) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m + c, forall_mem_range.2 fun y ↦ by linarith [hm (mem_range_self y)]⟩
  refine le_antisymm ?_ (le_hopfLax fun y ↦ by linarith [hopfLax_le hb y])
  rw [← sub_le_iff_le_add]
  exact le_hopfLax fun y ↦ by linarith [hopfLax_le (φ := fun y ↦ φ y + c) hbc y]

/-- *Contraction.* If the initial data {lean}`φ` and {lean}`ψ` are within uniform distance {lean}`c`
of each other and the penalized values of {lean}`φ` are bounded below, the Hopf–Lax values are
within {lean}`c` of each other. -/
theorem abs_hopfLax_sub_hopfLax_le {ψ : E → ℝ} {c : ℝ} {x : E}
    (hb : BddBelow (range fun y ↦ φ y + t * L (t⁻¹ • (x - y)))) (hc : ∀ y, |φ y - ψ y| ≤ c) :
    |hopfLax L φ t x - hopfLax L ψ t x| ≤ c := by
  -- The penalized values of `ψ` are at least those of `φ` minus `c`, so they are bounded below.
  have hbψ : BddBelow (range fun y ↦ ψ y + t * L (t⁻¹ • (x - y))) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m - c, forall_mem_range.2 fun y ↦ by
      linarith [hm (mem_range_self y), (abs_sub_le_iff.1 (hc y)).1]⟩
  refine abs_sub_le_iff.2
    ⟨sub_le_comm.1 (le_hopfLax fun y ↦ ?_), sub_le_comm.1 (le_hopfLax fun y ↦ ?_)⟩
  · linarith [hopfLax_le hb y, (abs_sub_le_iff.1 (hc y)).1]
  · linarith [hopfLax_le hbψ y, (abs_sub_le_iff.1 (hc y)).2]

/-- For lower bounds {lean}`m` of {lean}`φ` and {lean}`l` of {lean}`L`, the Hopf–Lax value at time
$`t \ge 0` is at least {lean}`m + t * l`. -/
theorem add_mul_le_hopfLax {m l : ℝ} (hm : ∀ y, m ≤ φ y) (hl : ∀ w, l ≤ L w) (ht : 0 ≤ t)
    (x : E) : m + t * l ≤ hopfLax L φ t x :=
  le_hopfLax fun y ↦ add_le_add (hm y) (mul_le_mul_of_nonneg_left (hl _) ht)

/-- *The Hopf–Lax subsolution inequality.* For a convex Lagrangian {lean}`L`, moving from $`(t, x)`
at velocity {lean}`w` for time $`h \ge 0` raises the Hopf–Lax value by at most $`h L(w)`:
$`u(t + h, x + h w) \le u(t, x) + h L(w)` for $`t > 0`, provided the penalized values at
$`(t + h, x + h w)` are bounded below. -/
theorem hopfLax_add_add_smul_le {x w : E}
    (hb : BddBelow (range fun y ↦ φ y + (t + h) * L ((t + h)⁻¹ • (x + h • w - y))))
    (hLc : ConvexOn ℝ univ L) (ht : 0 < t) (hh : 0 ≤ h) :
    hopfLax L φ (t + h) (x + h • w) ≤ hopfLax L φ t x + h * L w := by
  rw [← sub_le_iff_le_add]
  refine le_hopfLax fun y ↦ ?_
  have hconv := hLc.add_mul_inv_smul_add_smul_le ht hh (x - y) w
  rw [sub_add_eq_add_sub] at hconv
  linarith [hopfLax_le hb y]

/-- For a convex Lagrangian, the Hopf–Lax value grows by at most {lean}`h * L 0` from time $`t > 0`
to time $`t + h`. -/
theorem hopfLax_add_le (hφ : BddBelow (range φ)) (hL : BddBelow (range L))
    (hLc : ConvexOn ℝ univ L) (ht : 0 < t) (hh : 0 ≤ h) (x : E) :
    hopfLax L φ (t + h) x ≤ hopfLax L φ t x + h * L 0 := by
  simpa using hopfLax_add_add_smul_le (w := 0)
    (bddBelow_range_hopfLax_penalty hφ hL (add_pos_of_pos_of_nonneg ht hh).le _) hLc ht hh

/-- For a convex Lagrangian with {lean}`L 0 ≤ 0`, the Hopf–Lax value at a fixed point decreases in
time $`t > 0`. -/
theorem antitoneOn_hopfLax (hφ : BddBelow (range φ)) (hL : BddBelow (range L))
    (hLc : ConvexOn ℝ univ L) (hL0 : L 0 ≤ 0) (x : E) :
    AntitoneOn (hopfLax L φ · x) (Ioi 0) := by
  intro s hs t _ hst
  have h := hopfLax_add_le hφ hL hLc hs (sub_nonneg.2 hst) x
  rw [add_sub_cancel] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hst) hL0))

/-- For a continuous Lagrangian, the Hopf–Lax value is jointly upper semicontinuous in time and
space on the open half-space $`t > 0`, as an infimum of continuous functions. No regularity of
{lean}`φ` is needed. -/
theorem upperSemicontinuousOn_hopfLax [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (hφ : BddBelow (range φ)) (hL : BddBelow (range L))
    (hLc : Continuous L) :
    UpperSemicontinuousOn (fun q : ℝ × E ↦ hopfLax L φ q.1 q.2) {q | 0 < q.1} :=
  upperSemicontinuousOn_ciInf (fun q hq ↦ bddBelow_range_hopfLax_penalty hφ hL (le_of_lt hq) q.2)
    fun _ ↦ (continuousOn_const.add (continuousOn_fst.mul (hLc.comp_continuousOn
      ((continuousOn_fst.inv₀ fun _ hq ↦ ne_of_gt hq).smul
        (continuousOn_snd.sub continuousOn_const))))).upperSemicontinuousOn

end Module

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {t h p : ℝ}

/-- For the cost $`L w = \|w\|^p`, the Hopf–Lax value at time $`t > 0` is
$`\inf_y (\varphi y + \|x - y\|^p / t^{p - 1})`. -/
theorem hopfLax_norm_rpow (φ : E → ℝ) (ht : 0 < t) (x : E) :
    hopfLax (‖·‖ ^ p) φ t x = ⨅ y, φ y + ‖x - y‖ ^ p / t ^ (p - 1) := by
  refine iInf_congr fun y ↦ ?_
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
    Real.mul_rpow (inv_nonneg.2 ht.le) (norm_nonneg _), Real.inv_rpow ht.le,
    Real.rpow_sub_one ht.ne']
  field_simp

/-- For the cost $`L w = \|w\|^p`, if $`\varphi x + \psi y \le \|x - y\|^p` for all $`x, y`, then at
a time $`t > 0` the Hopf–Lax value of $`-\varphi / \kappa`, with $`\kappa = t^{p - 1}`, lies above
$`\psi / \kappa`. -/
theorem le_hopfLax_norm_rpow_neg_div {ψ : E → ℝ} (ht : 0 < t)
    (hφψ : ∀ x y, φ x + ψ y ≤ ‖x - y‖ ^ p) (y : E) :
    ψ y / t ^ (p - 1) ≤ hopfLax (‖·‖ ^ p) (fun x ↦ -φ x / t ^ (p - 1)) t y := by
  rw [hopfLax_norm_rpow _ ht]
  refine le_ciInf fun x ↦ ?_
  calc ψ y / t ^ (p - 1) = (-φ x + (φ x + ψ y)) / t ^ (p - 1) := by ring
    _ ≤ (-φ x + ‖y - x‖ ^ p) / t ^ (p - 1) := by
        gcongr
        rw [norm_sub_rev]
        exact hφψ x y
    _ = -φ x / t ^ (p - 1) + ‖y - x‖ ^ p / t ^ (p - 1) := by ring

/-- *The Hopf–Lax subsolution inequality for the {lean}`p`-th power cost.* In a real seminormed
space, for $`1 \le p` and {lean}`φ` bounded below, $`u (t + h, x + h w) \le u (t, x) + h \|w\|^p`
for $`t > 0` and $`h \ge 0`. -/
theorem hopfLax_norm_rpow_add_add_smul_le (hp : 1 ≤ p) (hφ : BddBelow (range φ)) (ht : 0 < t)
    (hh : 0 ≤ h) (x w : E) :
    hopfLax (‖·‖ ^ p) φ (t + h) (x + h • w) ≤ hopfLax (‖·‖ ^ p) φ t x + h * ‖w‖ ^ p :=
  hopfLax_add_add_smul_le (bddBelow_range_hopfLax_penalty (L := fun w : E ↦ ‖w‖ ^ p) hφ
    ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩ (add_pos_of_pos_of_nonneg ht hh).le _)
    (convexOn_norm_rpow (E := E) hp) ht hh

/-- For the cost $`L w = \|w\|^p` with $`p \ne 0`, the Hopf–Lax value at a time $`t \ge 0` lies
below the initial datum {lean}`φ`. -/
theorem hopfLax_norm_rpow_le_self (hp : p ≠ 0) (hφ : BddBelow (range φ)) (ht : 0 ≤ t) (x : E) :
    hopfLax (‖·‖ ^ p) φ t x ≤ φ x := by
  simpa [Real.zero_rpow hp] using hopfLax_le_add_mul (L := fun w : E ↦ ‖w‖ ^ p)
    (bddBelow_range_hopfLax_penalty hφ
      ⟨0, forall_mem_range.2 fun w ↦ Real.rpow_nonneg (norm_nonneg w) p⟩ ht x)

/-- For the cost $`L w = \|w\|^p` with $`p \ne 0`, the Hopf–Lax value at a time $`t \ge 0` stays
within any bound {lean}`C` of the initial datum: $`|\varphi| \le C` gives $`|u (t, x)| \le C`. -/
theorem abs_hopfLax_norm_rpow_le (hp : p ≠ 0) {C : ℝ} (hφC : ∀ y, |φ y| ≤ C) (ht : 0 ≤ t)
    (x : E) : |hopfLax (‖·‖ ^ p) φ t x| ≤ C := by
  refine abs_le.2 ⟨?_, ?_⟩
  · simpa using add_mul_le_hopfLax (l := 0) (fun y ↦ (abs_le.1 (hφC y)).1)
      (fun w ↦ Real.rpow_nonneg (norm_nonneg w) p) ht x
  · exact (hopfLax_norm_rpow_le_self hp ⟨-C, forall_mem_range.2 fun y ↦ (abs_le.1 (hφC y)).1⟩
      ht x).trans (abs_le.1 (hφC x)).2

omit [NormedSpace ℝ E] in
/-- Far-field bound for the Hopf–Lax functional with the {lean}`p`-th power cost: if the time
{lean}`t` lies in $`(0, 2 \cdot t_0]`, the point {lean}`x` is within $`1` of {lean}`x₀`, and
{lean}`y` is farther than $`2 + |c - m| \cdot (2 \cdot t_0)^{p - 1}` from {lean}`x₀`, then the
penalty $`\|x - y\|^p / t^{p - 1}` alone makes {lean}`φ y + ‖x - y‖ ^ p / t ^ (p - 1)` at least
{lean}`c`, provided {lean}`m` is a lower bound of {lean}`φ`. -/
private lemma le_add_norm_rpow_div_of_far {t₀ t m c : ℝ} {x₀ x y : E} (hp : 1 ≤ p)
    (hm' : ∀ y, m ≤ φ y) (ht : 0 < t) (hS : t ≤ 2 * t₀) (hx : ‖x - x₀‖ < 1)
    (hy : 2 + |c - m| * (2 * t₀) ^ (p - 1) < ‖y - x₀‖) :
    c ≤ φ y + ‖x - y‖ ^ p / t ^ (p - 1) := by
  have hD : 0 < (2 * t₀) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
  set D := (2 * t₀) ^ (p - 1)
  have hfar : 1 + |c - m| * D ≤ ‖x - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub y x x₀
    rw [norm_sub_rev y x] at this
    linarith
  have h1 : 1 ≤ ‖x - y‖ := le_trans (by nlinarith [abs_nonneg (c - m)]) hfar
  have hmax : t ^ (p - 1) ≤ D := Real.rpow_le_rpow ht.le hS (by linarith)
  calc c ≤ m + (1 + |c - m| * D) / D := by
        have h : (1 + |c - m| * D) / D = 1 / D + |c - m| := by field_simp
        rw [h]
        linarith [le_abs_self (c - m), one_div_pos.2 hD]
    _ ≤ m + ‖x - y‖ ^ p / D := by
        gcongr
        exact hfar.trans (Real.self_le_rpow_of_one_le h1 hp)
    _ ≤ m + ‖x - y‖ ^ p / t ^ (p - 1) := by gcongr
    _ ≤ φ y + ‖x - y‖ ^ p / t ^ (p - 1) := by linarith [hm' y]

/-- *Lower semicontinuity of the Hopf–Lax value for the {lean}`p`-th power cost.* In a proper real
seminormed space, for $`1 \le p` and a lower semicontinuous initial datum {lean}`φ` bounded below,
the Hopf–Lax value $`u (t, x) = \inf_y (\varphi y + \|x - y\|^p / t^{p - 1})` is jointly lower
semicontinuous on the open half-space $`t > 0`. -/
theorem lowerSemicontinuousOn_hopfLax_norm_rpow [ProperSpace E] (hp : 1 ≤ p)
    (hφ : LowerSemicontinuous φ) (hφb : BddBelow (range φ)) :
    LowerSemicontinuousOn (fun q : ℝ × E ↦ hopfLax (‖·‖ ^ p) φ q.1 q.2) {q | 0 < q.1} := by
  -- Near a point `(t₀, x₀)` with `t₀ > 0`, the penalty `‖x - y‖ ^ p / t ^ (p - 1)` makes every `y`
  -- outside a fixed closed ball around `x₀` irrelevant to the infimum, and an infimum over a
  -- compact set of a jointly lower semicontinuous function is lower semicontinuous.
  obtain ⟨m, hm⟩ := hφb
  have hm' (y : E) : m ≤ φ y := hm (mem_range_self y)
  rintro ⟨t₀, x₀⟩ (ht₀ : 0 < t₀) c hc
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  -- Freezing the time below `t₀ / 2` turns the penalized value into a lower semicontinuous
  -- function of `(t, x, y)` everywhere.
  set τ := t₀ / 2
  set D := (2 * t₀) ^ (p - 1)
  set R := 2 + |c' - m| * D
  set F : ℝ × E → E → ℝ := fun q y ↦ φ y + ‖q.2 - y‖ ^ p / max q.1 τ ^ (p - 1)
  have hτ : 0 < τ := half_pos ht₀
  have hu (q : ℝ × E) (hq : τ < q.1) : hopfLax (‖·‖ ^ p) φ q.1 q.2 = ⨅ y, F q y := by
    rw [hopfLax_norm_rpow φ (hτ.trans hq)]
    simp only [F, max_eq_left hq.le]
  have hFb (q : ℝ × E) : BddBelow (range (F q)) :=
    ⟨m, forall_mem_range.2 fun y ↦ le_add_of_le_of_nonneg (hm' y) (by positivity)⟩
  have hF₀ (y : E) : c' < F (t₀, x₀) y := by
    have h : c' < hopfLax (‖·‖ ^ p) φ t₀ x₀ := hc'
    rw [hu (t₀, x₀) (half_lt_self ht₀)] at h
    exact h.trans_le (ciInf_le (hFb _) y)
  have hFlsc (y : E) : LowerSemicontinuousAt (fun z : (ℝ × E) × E ↦ F z.1 z.2) ((t₀, x₀), y) := by
    refine ((hφ.comp continuous_snd).lowerSemicontinuousAt _).add
      (ContinuousAt.lowerSemicontinuousAt ?_)
    refine ContinuousAt.div (by fun_prop) ?_ (Real.rpow_pos_of_pos (lt_max_of_lt_right hτ) _).ne'
    exact ((continuous_fst.comp continuous_fst).max continuous_const).continuousAt.rpow_const
      (Or.inl (lt_max_of_lt_right hτ).ne')
  -- Uniformly over the compact ball `closedBall x₀ R`, the penalized values stay above `c'`.
  have hK : ∀ᶠ q in 𝓝 (t₀, x₀), ∀ y ∈ Metric.closedBall x₀ R, c' < F q y :=
    (isCompact_closedBall x₀ R).eventually_forall_of_forall_eventually fun y _ ↦
      hFlsc y c' (hF₀ y)
  have hnear : ∀ᶠ q : ℝ × E in 𝓝 (t₀, x₀), (τ < q.1 ∧ q.1 < 2 * t₀) ∧ ‖q.2 - x₀‖ < 1 := by
    refine ((continuous_fst.tendsto (t₀, x₀)).eventually
      (Ioo_mem_nhds (half_lt_self ht₀ : t₀ / 2 < t₀) (by linarith : t₀ < 2 * t₀))).and ?_
    simpa [← dist_eq_norm] using (continuous_snd.tendsto (t₀, x₀)).eventually
      (Metric.ball_mem_nhds x₀ one_pos)
  filter_upwards [nhdsWithin_le_nhds (hK.and hnear)] with q ⟨hqK, ⟨hτ', hS⟩, hx⟩
  rw [hu q hτ']
  refine hcc'.trans_le (le_ciInf fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall x₀ R
  · exact (hqK y hy).le
  -- Far from `x₀`, the penalty alone exceeds `c' - m`.
  rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hy
  simp only [F, max_eq_left hτ'.le]
  exact le_add_norm_rpow_div_of_far hp hm' (hτ.trans hτ') hS.le hx hy

/-- *Continuity of the Hopf–Lax value for the {lean}`p`-th power cost.* In a proper real seminormed
space, for $`1 \le p` and a continuous initial datum {lean}`φ` bounded below, the Hopf–Lax value
$`u (t, x) = \inf_y (\varphi y + \|x - y\|^p / t^{p - 1})` is jointly continuous on the open
half-space $`t > 0`. -/
theorem continuousOn_hopfLax_norm_rpow [ProperSpace E] (hp : 1 ≤ p) (hφ : Continuous φ)
    (hφb : BddBelow (range φ)) :
    ContinuousOn (fun q : ℝ × E ↦ hopfLax (‖·‖ ^ p) φ q.1 q.2) {q | 0 < q.1} :=
  continuousOn_iff_lower_upperSemicontinuousOn.2
    ⟨lowerSemicontinuousOn_hopfLax_norm_rpow hp hφ.lowerSemicontinuous hφb,
      upperSemicontinuousOn_hopfLax hφb ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩
        (continuous_norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp))⟩

end Seminormed

end TauCeti
