/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hungerbühler–Wasem crossing angle and regularity conditions (A′) and (B)

For a curve $`\gamma : \mathbb{R} \to \mathbb{C}` on $`[a, b]` and an integrand
$`f : \mathbb{C} \to \mathbb{C}`, this file defines the *crossing angle* and the *flatness* of
$`\gamma` at a time, and the two Hungerbühler–Wasem regularity conditions at its on-curve
singularities: the geometric flatness condition *(A′)* and the analytic sector-cancellation
condition *(B)*, the two regularity hypotheses of the generalized residue theorem (HW Thm 3.3),
evaluating the Cauchy principal value $`\operatorname{PV}\oint_\gamma f`. Condition (A′) asks that
at each prescribed singularity $`s \in S` the curve $`\gamma` be *flat of order equal to the order
of $`f`'s pole there* — with a one-sided tangent line at a simple pole, hugged ever tighter at a
higher-order pole — and that it meet each $`s` only finitely often. Condition (B) governs poles of
order $`> 1`, coupling the Laurent principal part of $`f` at each such pole with the entry/exit
tangents of $`\gamma` there, via a sector-cancellation identity; simple poles need no sector
condition.

## Main definitions

* {forward_lean (ns := TauCeti.Contour.ConditionB)}`crossingAngle γ t₀` — the model-sector opening
  angle in $`[0, 2\pi)`, from the exit tangent $`L_+` to the reversed entry tangent $`-L_-`
  ($`\bmod 2\pi`), where $`L_-`, $`L_+` are the one-sided limits of $`\operatorname{deriv}(\gamma)`
  from the left and right at $`t_0`. Junk when a one-sided tangent fails to exist; a smooth crossing
  gives $`\pi` ({forward (full := TauCeti.Contour.crossingAngle_eq_pi)}`crossingAngle_eq_pi`).
  Meaningful at the corners/crossings of a piecewise-$`C^1` curve.
* {forward_lean (ns := TauCeti.Contour.ConditionB)}`basepointAngle γ a b` — the analogous opening
  angle at the join $`\gamma a = \gamma b` of a closed curve, from the outgoing tangent at $`a` to
  the reversed incoming tangent at $`b`.
* {forward_lean (ns := TauCeti.Contour.ConditionB)}`FlatOfOrder γ t₀ n` — $`\gamma` is *flat of
  order $`n`* at $`t_0` (HW Def. 3.2): from each side the perpendicular distance from $`\gamma t` to
  a one-sided tangent line at $`\gamma t_0` is $`o(\|\gamma(t) - \gamma(t_0)\|^n)`. Order $`1` gives
  a one-sided tangent line; larger $`n` hugs the line more tightly.
* {forward_lean (ns := TauCeti.Contour.ConditionB)}`FlatOfOrderBasepoint γ a b n` — the analogue at
  the join $`\gamma a = \gamma b` of a closed curve, for the outgoing branch at $`a` (from the
  right) and the incoming branch at $`b` (from the left).
* {forward (full := TauCeti.Contour.flatOfOrder_of_eventually_collinear)}`flatOfOrder_of_eventually_collinear`
  — a curve whose one-sided branches at $`t_0` eventually stay on a line through $`\gamma t_0` is
  flat there to *every* order; the two one-sided directions may differ, so a corner at $`t_0` is
  allowed.
* {forward_lean (ns := TauCeti.Contour.ConditionB)}`ConditionAprime γ a b f S` — HW condition (A′),
  a structure requiring $`\gamma` to meet each $`s \in S` finitely often
  ({forward (full := TauCeti.Contour.ConditionAprime.finite_crossings)}`finite_crossings`) and be
  flat of order $`n` wherever $`f` has a pole of order $`n` there ({name}`interior`,
  {forward_lean (ns := TauCeti.Contour.ConditionB)}`basepoint`). Pole orders come from $`f` via
  {name}`meromorphicOrderAt`; $`S` selects the singularities.
* {forward_lean (ns := TauCeti.Contour.ConditionB)}`SectorCompatible f z₀ θ` — the one-crossing
  Hungerbühler–Wasem sector condition, a structure with fields
  {forward (full := TauCeti.Contour.SectorCompatible.angle_rational)}`angle_rational` ($`\theta` is
  a rational multiple of $`\pi`) and
  {forward (full := TauCeti.Contour.SectorCompatible.laurent_compatible)}`laurent_compatible` (the
  Laurent principal part of $`f` at $`z_0` resonates with $`\theta`).
* {forward_lean (ns := TauCeti.Contour.ConditionB)}`ConditionB γ a b f` — HW condition (B), a
  structure imposing {forward (full := TauCeti.Contour.SectorCompatible)}`SectorCompatible` at every
  higher-order (order $`> 1`) on-curve pole of $`f`: at each interior crossing
  ({forward (full := TauCeti.Contour.ConditionB.interior)}`ConditionB.interior`) and at the
  basepoint ({forward (full := TauCeti.Contour.ConditionB.basepoint)}`ConditionB.basepoint`).
* {forward (full := TauCeti.Contour.FlatOfOrder.of_le)}`FlatOfOrder.of_le` /
  {forward (full := TauCeti.Contour.FlatOfOrderBasepoint.of_le)}`FlatOfOrderBasepoint.of_le` and
  {forward (full := TauCeti.Contour.pow_unit_tangent_eq_of_resonance)}`pow_unit_tangent_eq_of_resonance`
  /
  {forward (full := TauCeti.Contour.pow_unit_tangent_eq_of_basepoint_resonance)}`pow_unit_tangent_eq_of_basepoint_resonance`
  — the consuming bridges, at interior crossings and at the join: flatness restricts downward in the
  order, and the sector resonance $`k \cdot \theta \in 2\pi \cdot \mathbb{Z}` at the crossing angle
  is the power equation of the unit tangent directions.
* {forward (full := TauCeti.Contour.ConditionAprime.sub_analyticAt)}`ConditionAprime.sub_analyticAt`,
  {forward (full := TauCeti.Contour.ConditionB.sub_analyticAt)}`ConditionB.sub_analyticAt`,
  {forward (full := TauCeti.Contour.SectorCompatible.sub_analyticAt)}`SectorCompatible.sub_analyticAt`
  — the conditions survive subtracting a function analytic at the points of the curve, which leaves
  the negative orders and the principal parts there unchanged.
* {forward (full := TauCeti.Contour.crossingAngle_eq_of_tendsto)}`crossingAngle_eq_of_tendsto` /
  {forward (full := TauCeti.Contour.basepointAngle_eq_of_tendsto)}`basepointAngle_eq_of_tendsto` —
  the characteristic equations, evaluating each angle from one-sided
  {name (full := Filter.Tendsto)}`Tendsto` hypotheses on $`\operatorname{deriv}(\gamma)`. Downstream
  files cannot unfold the definitions (their bodies are not exposed), so these are the intended
  entry points.
* {forward (full := TauCeti.Contour.coe_crossingAngle_eq_arg_neg_div_add_arg_div_sub_arg_div)}`coe_crossingAngle_eq_arg_neg_div_add_arg_div_sub_arg_div`
  — the crossing angle, read in {name}`Real.Angle`, is exactly what the two boundary arguments of a
  crossing window carry beyond the argument swept between the window endpoints. This is the
  geometric identification the per-window principal value
  ({name (scope := "TauCeti.Analysis.Contour.PerWindow.CPV")}`TauCeti.Contour.perWindow_truncated_integral_tendsto`)
  needs, and the {name}`Real.Angle` form is the exact one: {name}`Complex.arg` is additive only mod
  $`2\pi`.

Both conditions read the on-curve pole orders of $`f` from {name}`meromorphicOrderAt`. Condition (B)
needs no explicit singular set — it fires *intrinsically* at the times $`t_0` where
$`\operatorname{meromorphicOrderAt}(f, \gamma(t_0)) < -1` (a pole of order $`> 1`), so it is
$`S`-free. Condition (A′) is imposed at the prescribed set $`S` (selecting the singularities), with
the required flatness order taken from $`f`. Both match the way the residue theorem consumes them.

## Provenance

Migrated and adapted from the AINTLIB LeanModularForms project (its crossing-angle definition,
{forward (full := TauCeti.Contour.FlatOfOrder)}`FlatOfOrder`, and its condition-(B) predicate),
specialised to curves given as raw functions $`\gamma : \mathbb{R} \to \mathbb{C}` on $`[a, b]`.
{forward (full := TauCeti.Contour.FlatOfOrder)}`FlatOfOrder` here uses HW Def. 3.2's tangent-_line_
(orthogonal projection) distance, so it is speed-independent at every order. Condition (A′) matches
the flatness order to $`f`'s pole order at each $`s \in S`; condition (B) detects the higher-order
poles of $`f` intrinsically via {name}`meromorphicOrderAt`.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.Contour

/-- *Crossing angle* of $`\gamma : \mathbb{R} \to \mathbb{C}` at a time {lean}`t₀`, valued in
$`[0, 2\pi)`: the opening angle of the model sector, from the exit tangent $`L_+` to the reversed
entry tangent $`-L_-`, taken $`\bmod 2\pi`. Here $`L_- = \lim_{t \to t_0^-} \gamma'(t)`,
$`L_+ = \lim_{t \to t_0^+} \gamma'(t)` are the one-sided limits of {lean}`deriv γ`. This is the
orientation of Hungerbühler–Wasem's model sector-curve, whose arc of opening angle $`\alpha` runs
counterclockwise from the exit ray to the reversed entry ray and contributes $`\alpha / 2\pi`
({name (scope := "TauCeti.Analysis.Contour.Winding.Number.Circle.Basic")}`TauCeti.Contour.indexIntegral_arc`).
The normalization keeps it nonnegative: a *smooth* crossing ($`L_+ = L_-`) gives $`\pi`, as in HW
§3, and a cusp ($`L_- = -L_+`) gives $`0`, the tangents alone not distinguishing a degenerate sector
from a full turn. As a {name}`limUnder`-based value it is junk when a one-sided tangent fails to
exist; it is meaningful at the corners/crossings of a piecewise-$`C^1` curve. -/
def crossingAngle (γ : ℝ → ℂ) (t₀ : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0
    (Complex.arg (-limUnder (𝓝[<] t₀) (deriv γ)) - Complex.arg (limUnder (𝓝[>] t₀) (deriv γ)))

/-- *Basepoint crossing angle* of a closed curve {lean}`γ` on $`[a, b]`, valued in $`[0, 2\pi)`: the
opening angle at the join {lean}`γ a = γ b`, from the outgoing tangent $`L_+` to the reversed
incoming tangent $`-L_-`, where $`L_- = \lim_{t \to b^-} \gamma'(t)` and
$`L_+ = \lim_{t \to a^+} \gamma'(t)`. This is {name}`crossingAngle`'s analogue at the basepoint,
where the two tangents come from opposite ends of $`[a, b]`; a smooth join ($`L_+ = L_-`) gives
$`\pi`. -/
def basepointAngle (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0
    (Complex.arg (-limUnder (𝓝[<] b) (deriv γ)) - Complex.arg (limUnder (𝓝[>] a) (deriv γ)))

/-- For a nonzero $`L : \mathbb{C}`, the normalized angle from {lean}`L` to $`-L` is $`\pi`. This is
the engine behind the smooth-crossing values of {name}`crossingAngle` and {name}`basepointAngle`. -/
private theorem toIcoMod_arg_neg_sub_arg {L : ℂ} (hL : L ≠ 0) :
    toIcoMod Real.two_pi_pos 0 (Complex.arg (-L) - Complex.arg L) = Real.pi := by
  have hangle : ((Complex.arg (-L) - Complex.arg L : ℝ) : Real.Angle) = (Real.pi : ℝ) := by
    rw [Real.Angle.coe_sub, Complex.arg_neg_coe_angle hL]
    abel
  rw [Real.Angle.toIcoMod_eq_toIcoMod_iff_coe_eq.mpr hangle]
  exact (toIcoMod_eq_self Real.two_pi_pos).mpr
    (Set.mem_Ico.mpr ⟨Real.pi_nonneg, by rw [zero_add]; linarith [Real.pi_pos]⟩)

/-- *Characteristic equation for {name}`crossingAngle`.* When {lean}`deriv γ` tends to {lean}`L_L`
from the left and to {lean}`L_R` from the right at {lean}`t₀`, the crossing angle is the normalized
angle from the exit tangent {lean}`L_R` to the reversed entry tangent $`-L_L`. This is the form
consumers should rewrite with: the body of {name}`crossingAngle` is not exposed across module
boundaries, so it cannot be unfolded downstream. -/
theorem crossingAngle_eq_of_tendsto {γ : ℝ → ℂ} {t₀ : ℝ} {L_R L_L : ℂ}
    (h_R : Filter.Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 L_R))
    (h_L : Filter.Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 L_L)) :
    crossingAngle γ t₀ =
      toIcoMod Real.two_pi_pos 0 (Complex.arg (-L_L) - Complex.arg L_R) := by
  rw [crossingAngle, h_R.limUnder_eq, h_L.limUnder_eq]

/-- *Characteristic equation for {name}`basepointAngle`.* The join analogue of
{name}`crossingAngle_eq_of_tendsto`, with the outgoing tangent limit at {lean}`a` and the incoming
one at {lean}`b`. -/
theorem basepointAngle_eq_of_tendsto {γ : ℝ → ℂ} {a b : ℝ} {L_R L_L : ℂ}
    (h_R : Filter.Tendsto (deriv γ) (𝓝[>] a) (𝓝 L_R))
    (h_L : Filter.Tendsto (deriv γ) (𝓝[<] b) (𝓝 L_L)) :
    basepointAngle γ a b =
      toIcoMod Real.two_pi_pos 0 (Complex.arg (-L_L) - Complex.arg L_R) := by
  rw [basepointAngle, h_R.limUnder_eq, h_L.limUnder_eq]

/-- {lean}`crossingAngle γ t₀` lies in $`[0, 2\pi)`, the range of the model-sector normalization.
Its two projections {forward}`crossingAngle_nonneg`/{forward}`crossingAngle_lt_two_pi` are the
{attr}`@[simp]` normal forms. -/
theorem crossingAngle_mem_Ico (γ : ℝ → ℂ) (t₀ : ℝ) :
    crossingAngle γ t₀ ∈ Set.Ico 0 (2 * Real.pi) := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0
    (Complex.arg (-limUnder (𝓝[<] t₀) (deriv γ)) - Complex.arg (limUnder (𝓝[>] t₀) (deriv γ)))
  rw [zero_add] at h
  rw [crossingAngle]
  exact h

@[simp] theorem crossingAngle_nonneg (γ : ℝ → ℂ) (t₀ : ℝ) : 0 ≤ crossingAngle γ t₀ :=
  (Set.mem_Ico.mp (crossingAngle_mem_Ico γ t₀)).1

@[simp] theorem crossingAngle_lt_two_pi (γ : ℝ → ℂ) (t₀ : ℝ) :
    crossingAngle γ t₀ < 2 * Real.pi :=
  (Set.mem_Ico.mp (crossingAngle_mem_Ico γ t₀)).2

/-- *Smooth-crossing value.* If the one-sided tangents of {lean}`γ` at {lean}`t₀` agree and are
nonzero, the crossing angle is $`\pi`: there is no genuine corner. -/
theorem crossingAngle_eq_pi {γ : ℝ → ℂ} {t₀ : ℝ}
    (h : limUnder (𝓝[<] t₀) (deriv γ) = limUnder (𝓝[>] t₀) (deriv γ))
    (hL : limUnder (𝓝[>] t₀) (deriv γ) ≠ 0) :
    crossingAngle γ t₀ = Real.pi := by
  rw [crossingAngle, h]
  exact toIcoMod_arg_neg_sub_arg hL

/-- *The crossing angle is what the boundary arguments carry beyond the endpoint sweep.* Fix
non-zero one-sided tangent limits {lean}`L_L`, {lean}`L_R` at {lean}`t₀` and non-zero {lean}`w_L`,
{lean}`w_R`. Then the two sum $`\arg (-L_L / w_L) + \arg (w_R / L_R)` is the argument
$`\arg (w_R / w_L)` swept from {lean}`w_L` to {lean}`w_R`, plus exactly the crossing angle.

The intended reading takes $`w_L = \gamma (t_0 - r) - s` and $`w_R = \gamma (t_0 + r) - s` at the
ends of a crossing window, where the first two arguments on the right are precisely the boundary
arguments of the per-window principal value
({name (scope := "TauCeti.Analysis.Contour.PerWindow.CPV")}`TauCeti.Contour.perWindow_truncated_integral_tendsto`):
the identity says that limit sees the crossing angle plus a term depending only on the window
endpoints. Nothing in the proof uses that reading, so {lean}`w_L` and {lean}`w_R` are left free.

The equation is between {name}`Real.Angle`s. That is not a weakening for convenience but the exact
statement: {name}`Complex.arg` is additive only mod $`2\pi`, and {name}`crossingAngle` is itself a
{name}`toIcoMod` normalization, so no $`\mathbb{R}`-valued form is available without pinning a
branch. -/
theorem coe_crossingAngle_eq_arg_neg_div_add_arg_div_sub_arg_div {γ : ℝ → ℂ} {t₀ : ℝ}
    {L_R L_L w_L w_R : ℂ} (hL_L : L_L ≠ 0) (hL_R : L_R ≠ 0) (hw_L : w_L ≠ 0) (hw_R : w_R ≠ 0)
    (h_R : Filter.Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 L_R))
    (h_L : Filter.Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 L_L)) : (crossingAngle γ t₀ : Real.Angle)
      = ((((-L_L) / w_L).arg : ℝ) : Real.Angle) + (((w_R / L_R).arg : ℝ) : Real.Angle)
        - (((w_R / w_L).arg : ℝ) : Real.Angle) := by
  rw [crossingAngle_eq_of_tendsto h_R h_L, Real.Angle.coe_toIcoMod,
    Complex.arg_div_coe_angle (neg_ne_zero.mpr hL_L) hw_L, Complex.arg_div_coe_angle hw_R hL_R,
    Complex.arg_div_coe_angle hw_R hw_L, Real.Angle.coe_sub]
  abel

/-- {lean}`basepointAngle γ a b` lies in $`[0, 2\pi)`, the range of the model-sector normalization.
Its two projections {forward}`basepointAngle_nonneg`/{forward}`basepointAngle_lt_two_pi` are the
{attr}`@[simp]` normal forms. -/
theorem basepointAngle_mem_Ico (γ : ℝ → ℂ) (a b : ℝ) :
    basepointAngle γ a b ∈ Set.Ico 0 (2 * Real.pi) := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0
    (Complex.arg (-limUnder (𝓝[<] b) (deriv γ)) - Complex.arg (limUnder (𝓝[>] a) (deriv γ)))
  rw [zero_add] at h
  rw [basepointAngle]
  exact h

@[simp] theorem basepointAngle_nonneg (γ : ℝ → ℂ) (a b : ℝ) : 0 ≤ basepointAngle γ a b :=
  (Set.mem_Ico.mp (basepointAngle_mem_Ico γ a b)).1

@[simp] theorem basepointAngle_lt_two_pi (γ : ℝ → ℂ) (a b : ℝ) :
    basepointAngle γ a b < 2 * Real.pi :=
  (Set.mem_Ico.mp (basepointAngle_mem_Ico γ a b)).2

/-- *Smooth-join value.* If the incoming tangent at {lean}`b` and the outgoing tangent at {lean}`a`
agree and are nonzero, the basepoint angle is $`\pi`: the closed curve joins smoothly. -/
theorem basepointAngle_eq_pi {γ : ℝ → ℂ} {a b : ℝ}
    (h : limUnder (𝓝[<] b) (deriv γ) = limUnder (𝓝[>] a) (deriv γ))
    (hL : limUnder (𝓝[>] a) (deriv γ) ≠ 0) :
    basepointAngle γ a b = Real.pi := by
  rw [basepointAngle, h]
  exact toIcoMod_arg_neg_sub_arg hL

/-- *Flatness of order {lean}`n`* of $`\gamma : \mathbb{R} \to \mathbb{C}` at {lean}`t₀` (HW Def.
3.2): from each side, {lean}`γ` hugs a one-sided *tangent line* through {lean}`γ t₀`, its
perpendicular distance to that line vanishing faster than $`\|\gamma(t) - \gamma(t_0)\|^n`. There
are nonzero one-sided directions $`v_{\mathrm{plus}}` (right) and $`v_{\mathrm{minus}}` (left) for
which the component of $`\gamma t - \gamma t_0` orthogonal to $`v` — of length
$`|\operatorname{Im}((\gamma(t) - \gamma(t_0)) \cdot \overline{v})| / \|v\|`, the distance from
$`\gamma t` to the line $`\gamma t_0 + \mathbb{R} \cdot v` — is $`o(\|\gamma(t) - \gamma(t_0)\|^n)`
as $`t \to t_0^+`, symmetrically as $`t \to t_0^-`. Order $`1` is first-order tangency to a line;
larger {lean}`n` forces it to hug the line ever more tightly. Distance is measured to the tangent
_line_, not to a moving point on it, so flatness ignores the along-tangent speed, as in HW. -/
def FlatOfOrder (γ : ℝ → ℂ) (t₀ : ℝ) (n : ℕ) : Prop :=
  ∃ v_plus v_minus : ℂ, v_plus ≠ 0 ∧ v_minus ≠ 0 ∧
    (fun t => |((γ t - γ t₀) * star v_plus).im| / ‖v_plus‖)
        =o[𝓝[>] t₀] (fun t => ‖γ t - γ t₀‖ ^ n) ∧
    (fun t => |((γ t - γ t₀) * star v_minus).im| / ‖v_minus‖)
        =o[𝓝[<] t₀] (fun t => ‖γ t - γ t₀‖ ^ n)

/-- *Flatness of order {lean}`n` at the basepoint* of a closed curve {lean}`γ` on $`[a, b]`, at the
join {lean}`γ a = γ b`: the outgoing branch at {lean}`a` (from the right) and the incoming branch at
{lean}`b` (from the left) each hug their one-sided tangent line in the perpendicular sense of
{name}`FlatOfOrder`, to order {lean}`n`. The two branches come from opposite ends of $`[a, b]`. -/
def FlatOfOrderBasepoint (γ : ℝ → ℂ) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ v_plus v_minus : ℂ, v_plus ≠ 0 ∧ v_minus ≠ 0 ∧
    (fun t => |((γ t - γ a) * star v_plus).im| / ‖v_plus‖) =o[𝓝[>] a] (fun t => ‖γ t - γ a‖ ^ n) ∧
    (fun t => |((γ t - γ b) * star v_minus).im| / ‖v_minus‖) =o[𝓝[<] b] (fun t => ‖γ t - γ b‖ ^ n)

/-- {name}`FlatOfOrder` unfolded: the one-sided little-o clauses that build the flatness hypothesis,
so downstream code can construct or destruct it without unfolding the definition. -/
theorem flatOfOrder_iff {γ : ℝ → ℂ} {t₀ : ℝ} {n : ℕ} :
    FlatOfOrder γ t₀ n ↔
      ∃ v_plus v_minus : ℂ, v_plus ≠ 0 ∧ v_minus ≠ 0 ∧
        (fun t => |((γ t - γ t₀) * star v_plus).im| / ‖v_plus‖)
            =o[𝓝[>] t₀] (fun t => ‖γ t - γ t₀‖ ^ n) ∧
        (fun t => |((γ t - γ t₀) * star v_minus).im| / ‖v_minus‖)
            =o[𝓝[<] t₀] (fun t => ‖γ t - γ t₀‖ ^ n) :=
  Iff.rfl

/-- *A curve with straight one-sided branches at {lean}`t₀` is flat there to every order.* If, on
each side of {lean}`t₀`, the curve eventually stays on the line through {lean}`γ t₀` with direction
$`v` — which for complex numbers is exactly the vanishing of
$`\operatorname{Im}((\gamma(t) - \gamma(t_0)) \cdot \operatorname{conj}(v))` — then the
perpendicular deviation is identically $`0` near {lean}`t₀`, hence $`o` of anything. The two
directions are allowed to differ, so a curve with a _corner_ at {lean}`t₀` still qualifies. This
supplies the *flatness* clause of Hungerbühler–Wasem condition (A′) for indented and polygonal
contours; the finite-crossing and basepoint clauses are separate and must be established
independently. -/
theorem flatOfOrder_of_eventually_collinear {γ : ℝ → ℂ} {t₀ : ℝ} {v_plus v_minus : ℂ}
    (hv_plus : v_plus ≠ 0) (hv_minus : v_minus ≠ 0) (n : ℕ)
    (hplus : ∀ᶠ t in 𝓝[>] t₀, ((γ t - γ t₀) * star v_plus).im = 0)
    (hminus : ∀ᶠ t in 𝓝[<] t₀, ((γ t - γ t₀) * star v_minus).im = 0) :
    FlatOfOrder γ t₀ n := by
  rw [flatOfOrder_iff]
  refine ⟨v_plus, v_minus, hv_plus, hv_minus, ?_, ?_⟩ <;>
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ Filter.EventuallyEq.rfl
  · filter_upwards [hplus] with t ht
    rw [ht]
    simp
  · filter_upwards [hminus] with t ht
    rw [ht]
    simp

/-- {name}`FlatOfOrderBasepoint` unfolded: the two one-sided little-o clauses (outgoing at
{lean}`a`, incoming at {lean}`b`) that build the basepoint flatness hypothesis, exposed without
unfolding the definition. -/
theorem flatOfOrderBasepoint_iff {γ : ℝ → ℂ} {a b : ℝ} {n : ℕ} :
    FlatOfOrderBasepoint γ a b n ↔
      ∃ v_plus v_minus : ℂ, v_plus ≠ 0 ∧ v_minus ≠ 0 ∧
        (fun t => |((γ t - γ a) * star v_plus).im| / ‖v_plus‖)
            =o[𝓝[>] a] (fun t => ‖γ t - γ a‖ ^ n) ∧
        (fun t => |((γ t - γ b) * star v_minus).im| / ‖v_minus‖)
            =o[𝓝[<] b] (fun t => ‖γ t - γ b‖ ^ n) :=
  Iff.rfl

/-- *Hungerbühler–Wasem condition (A′)* for {lean}`γ` along $`[a, b]`, at the prescribed singular
set {lean}`S` of the integrand {lean}`f`: {lean}`γ` meets each singularity only *finitely often* and
is *flat* to the order of {lean}`f`'s pole there. Wherever {lean}`γ` meets a point of {lean}`S` at
which {lean}`f` has a pole of order $`n`, the curve is flat of order $`n` — tangent to a line at a
simple pole, flatter at a higher pole — and each such $`s` is met only finitely often. Together with
condition (B) it is a regularity hypothesis of the generalized residue theorem (HW Thm 3.3). It is
imposed at each _interior_ crossing $`t_0` strictly between the endpoints and at the _basepoint_
{lean}`γ (min a b)` ($`= \gamma(\max(a, b))` for a closed curve), so a join singularity is not left
free. The clauses are stated over {name}`min`/{name}`max`, so the condition is invariant under
swapping the endpoints ({forward}`conditionAprime_comm`), like the curve predicates it accompanies.
Pole orders are read from {lean}`f` via {name}`meromorphicOrderAt`; {lean}`S` selects the
singularities to constrain. -/
structure ConditionAprime (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) (S : Finset ℂ) : Prop where
  /-- Each prescribed singularity $`s \in S` is met only *finitely often* on $`[[a, b]]`: the
  crossing set $`[[a, b]] \cap \gamma^{-1}(\{s\})` is finite. -/
  finite_crossings : ∀ s ∈ S, (Set.uIcc a b ∩ γ ⁻¹' {s}).Finite
  /-- At each interior crossing of a prescribed singularity where {lean}`f` has a pole of order
  {lean}`n`, the curve {lean}`γ` is flat of order {lean}`n`. -/
  interior : ∀ t₀ ∈ Set.Ioo (min a b) (max a b), γ t₀ ∈ S → ∀ n : ℕ, 1 ≤ n →
    meromorphicOrderAt f (γ t₀) = (-(n : ℤ) : WithTop ℤ) → FlatOfOrder γ t₀ n
  /-- If the basepoint {lean}`γ (min a b)` ($`= \gamma(\max(a, b))` for a closed curve) is a
  prescribed singularity where {lean}`f` has a pole of order {lean}`n`, then {lean}`γ` is flat of
  order {lean}`n` across the join. -/
  basepoint : γ (min a b) ∈ S → ∀ n : ℕ, 1 ≤ n →
    meromorphicOrderAt f (γ (min a b)) = (-(n : ℤ) : WithTop ℤ) →
      FlatOfOrderBasepoint γ (min a b) (max a b) n

/-- Characterization of {name}`ConditionAprime` by its three clauses, for rewriting the hypothesis
into the {name (full := TauCeti.Contour.ConditionAprime.finite_crossings)}`finite_crossings` ∧
{name (full := TauCeti.Contour.ConditionAprime.interior)}`interior` ∧
{name (full := TauCeti.Contour.ConditionAprime.basepoint)}`basepoint` conjunction (and back via the
anonymous constructor).
-/
theorem conditionAprime_iff {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {S : Finset ℂ} :
    ConditionAprime γ a b f S ↔
      (∀ s ∈ S, (Set.uIcc a b ∩ γ ⁻¹' {s}).Finite) ∧
      (∀ t₀ ∈ Set.Ioo (min a b) (max a b), γ t₀ ∈ S → ∀ n : ℕ, 1 ≤ n →
          meromorphicOrderAt f (γ t₀) = (-(n : ℤ) : WithTop ℤ) → FlatOfOrder γ t₀ n) ∧
        (γ (min a b) ∈ S → ∀ n : ℕ, 1 ≤ n →
          meromorphicOrderAt f (γ (min a b)) = (-(n : ℤ) : WithTop ℤ) →
          FlatOfOrderBasepoint γ (min a b) (max a b) n) :=
  ⟨fun h => ⟨h.finite_crossings, h.interior, h.basepoint⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Condition (A′) restricts to any subset of the prescribed singularities. -/
theorem ConditionAprime.mono {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {S T : Finset ℂ}
    (hA : ConditionAprime γ a b f S) (hTS : T ⊆ S) : ConditionAprime γ a b f T :=
  ⟨fun s hs ↦ hA.finite_crossings s (hTS hs), fun t ht hmem ↦ hA.interior t ht (hTS hmem),
    fun hmem ↦ hA.basepoint (hTS hmem)⟩

/-- Condition (A′) is invariant under swapping the endpoints: all its clauses are stated over
{name}`min`/{name}`max`. -/
theorem conditionAprime_comm {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {S : Finset ℂ} :
    ConditionAprime γ a b f S ↔ ConditionAprime γ b a f S := by
  rw [conditionAprime_iff, conditionAprime_iff, Set.uIcc_comm, min_comm a b, max_comm a b]

/-- *Sector compatibility* of {lean}`f` at an on-curve singularity {lean}`z₀` whose sector opens at
angle {lean}`θ` (the Hungerbühler–Wasem condition at one crossing): the angle is a rational multiple
of $`\pi` and the finite Laurent principal part of {lean}`f` at {lean}`z₀` resonates with {lean}`θ`
under the sector-cancellation identity $`k \cdot \theta \in 2\pi \cdot \mathbb{Z}`. -/
structure SectorCompatible (f : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) : Prop where
  /-- The opening angle {lean}`θ` is a rational multiple $`p\cdot\pi/q` of $`\pi` ($`q \ne 0`, $`p`,
  $`q` coprime). -/
  angle_rational : ∃ p q : ℕ, q ≠ 0 ∧ Nat.Coprime p q ∧ θ = (p : ℝ) * Real.pi / (q : ℝ)
  /-- Near {lean}`z₀`, {lean}`f` is an analytic remainder plus a finite Laurent principal part whose
  surviving higher-order coefficients ($`\operatorname{coeff}(k) \ne 0`, $`k \ge 1`) resonate with
  {lean}`θ` as $`k \cdot \theta \in 2\pi \cdot \mathbb{Z}`. -/
  laurent_compatible : ∃ (N : ℕ) (coeff : Fin N → ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g z₀ ∧
    (∀ᶠ z in 𝓝[≠] z₀, f z = g z + ∑ k : Fin N, coeff k / (z - z₀) ^ (k.val + 1)) ∧
      ∀ k : Fin N, coeff k ≠ 0 → 1 ≤ k.val → ∃ m : ℤ, (k.val : ℝ) * θ = (m : ℝ) * (2 * Real.pi)

/-- Characterization of {name}`SectorCompatible` by its two fields, for rewriting the hypothesis
into the {name (full := TauCeti.Contour.SectorCompatible.angle_rational)}`angle_rational` ∧
{name (full := TauCeti.Contour.SectorCompatible.laurent_compatible)}`laurent_compatible` conjunction
(and back via the anonymous constructor).
-/
theorem sectorCompatible_iff {f : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    SectorCompatible f z₀ θ ↔
      (∃ p q : ℕ,
        q ≠ 0 ∧ Nat.Coprime p q ∧ θ = (p : ℝ) * Real.pi / (q : ℝ)) ∧
      ∃ (N : ℕ) (coeff : Fin N → ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g z₀ ∧
        (∀ᶠ z in 𝓝[≠] z₀, f z = g z + ∑ k : Fin N, coeff k / (z - z₀) ^ (k.val + 1)) ∧
        ∀ k : Fin N, coeff k ≠ 0 → 1 ≤ k.val →
          ∃ m : ℤ, (k.val : ℝ) * θ = (m : ℝ) * (2 * Real.pi) :=
  ⟨fun h => ⟨h.angle_rational, h.laurent_compatible⟩, fun h => ⟨h.1, h.2⟩⟩

/-- *Hungerbühler–Wasem condition (B)* for {lean}`f` along {lean}`γ` on $`[a, b]`: at each
higher-order on-curve pole of {lean}`f` the crossing sector is {name}`SectorCompatible`. Together
with condition (A′) it is a hypothesis of the generalized residue theorem (HW Thm 3.3), where it
forces the order-$`> 1` principal parts to cancel, so that the $`\operatorname{PV}\oint_\gamma f`
the theorem evaluates is well-defined. Imposed at each _interior_ crossing $`t_0` strictly between
the endpoints and at the _basepoint_ {lean}`γ (min a b)` (via {name}`basepointAngle`), so a join
singularity is not left free; stated over {name}`min`/{name}`max`, the condition is invariant under
swapping the endpoints ({forward}`conditionB_comm`). Higher-order poles are found intrinsically via
$`\operatorname{meromorphicOrderAt}(f, \gamma(t_0)) < -1`; simple poles need no sector condition, so
the predicate is $`S`-free. -/
structure ConditionB (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : Prop where
  /-- At each interior higher-order (order $`> 1`) on-curve pole of {lean}`f`, the crossing sector
  at {lean}`γ t₀` is compatible. -/
  interior : ∀ t₀ ∈ Set.Ioo (min a b) (max a b), meromorphicOrderAt f (γ t₀) < (-1 : ℤ) →
    SectorCompatible f (γ t₀) (crossingAngle γ t₀)
  /-- If the basepoint {lean}`γ (min a b)` ($`= \gamma(\max(a, b))` for a closed curve) is a
  higher-order on-curve pole of {lean}`f`, its join sector is compatible — the endpoint case the
  {name}`interior` clause cannot reach. -/
  basepoint : meromorphicOrderAt f (γ (min a b)) < (-1 : ℤ) →
    SectorCompatible f (γ (min a b)) (basepointAngle γ (min a b) (max a b))

/-- Characterization of {name}`ConditionB` by its two clauses, for rewriting the hypothesis into the
{name (full := TauCeti.Contour.ConditionB.interior)}`interior` ∧
{name (full := TauCeti.Contour.ConditionB.basepoint)}`basepoint` conjunction (and back via the
anonymous constructor). -/
theorem conditionB_iff {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} :
    ConditionB γ a b f ↔
      (∀ t₀ ∈ Set.Ioo (min a b) (max a b), meromorphicOrderAt f (γ t₀) < (-1 : ℤ) →
          SectorCompatible f (γ t₀) (crossingAngle γ t₀)) ∧
        (meromorphicOrderAt f (γ (min a b)) < (-1 : ℤ) →
          SectorCompatible f (γ (min a b)) (basepointAngle γ (min a b) (max a b))) :=
  ⟨fun h => ⟨h.interior, h.basepoint⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Condition (B) is invariant under swapping the endpoints: both its clauses are stated over
{name}`min`/{name}`max`. -/
theorem conditionB_comm {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} :
    ConditionB γ a b f ↔ ConditionB γ b a f := by
  rw [conditionB_iff, conditionB_iff, min_comm a b, max_comm a b]

/-! ### Consuming the conditions

The two bridges from the conditions' data to the raw hypotheses the principal-value theorems take:
flatness restricts downward in the order, and the sector resonance
$`k \cdot \theta \in 2\pi \cdot \mathbb{Z}` at the crossing angle is the power equation of the unit
tangent directions. -/

/-- One-sided core of the downward restrictions: near {lean}`c` the chord is small, so on any filter
within {lean}`𝓝 c` an $`o(\|\gamma \cdot - \gamma c\|^n)` bound is an
$`o(\|\gamma \cdot - \gamma c\|^m)` bound for $`m \le n`. -/
private theorem isLittleO_chord_pow_of_le {γ : ℝ → ℂ} {c : ℝ} {u : ℝ → ℝ} {m n : ℕ}
    {l : Filter ℝ} (hmn : m ≤ n) (h_le : l ≤ 𝓝 c) (h_cont : ContinuousAt γ c)
    (h : u =o[l] fun t => ‖γ t - γ c‖ ^ n) : u =o[l] fun t => ‖γ t - γ c‖ ^ m := by
  refine h.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
  have h_ev : ∀ᶠ t in 𝓝 c, ‖γ t - γ c‖ ≤ 1 := by
    have h1 : Filter.Tendsto (fun t => γ t - γ c) (𝓝 c) (𝓝 (γ c - γ c)) :=
      (h_cont.sub continuousAt_const).tendsto
    rw [sub_self] at h1
    have h0 : Filter.Tendsto (fun t => ‖γ t - γ c‖) (𝓝 c) (𝓝 0) := by
      simpa using h1.norm
    exact h0.eventually_le_const one_pos
  filter_upwards [h_le h_ev] with t ht
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_of_le_one (norm_nonneg _) ht hmn

/-- *Flatness restricts downward*: a curve flat of order {lean}`n` at {lean}`t₀` is flat of every
order $`m \le n` — near the crossing the chord is small, so a higher power of it is the stronger
bound. -/
theorem FlatOfOrder.of_le {γ : ℝ → ℂ} {t₀ : ℝ} {m n : ℕ} (h : FlatOfOrder γ t₀ n)
    (hmn : m ≤ n) (h_cont : ContinuousAt γ t₀) : FlatOfOrder γ t₀ m := by
  obtain ⟨v_p, v_m, hv_p, hv_m, h_right, h_left⟩ := h
  exact ⟨v_p, v_m, hv_p, hv_m,
    isLittleO_chord_pow_of_le hmn nhdsWithin_le_nhds h_cont h_right,
    isLittleO_chord_pow_of_le hmn nhdsWithin_le_nhds h_cont h_left⟩

/-- *Basepoint flatness restricts downward*: a closed curve flat of order {lean}`n` across the
join is flat of every order $`m \le n` there. -/
theorem FlatOfOrderBasepoint.of_le {γ : ℝ → ℂ} {a b : ℝ} {m n : ℕ}
    (h : FlatOfOrderBasepoint γ a b n) (hmn : m ≤ n)
    (h_cont_a : ContinuousAt γ a) (h_cont_b : ContinuousAt γ b) :
    FlatOfOrderBasepoint γ a b m := by
  obtain ⟨v_p, v_m, hv_p, hv_m, h_right, h_left⟩ := h
  exact ⟨v_p, v_m, hv_p, hv_m,
    isLittleO_chord_pow_of_le hmn nhdsWithin_le_nhds h_cont_a h_right,
    isLittleO_chord_pow_of_le hmn nhdsWithin_le_nhds h_cont_b h_left⟩

/-- The $`[0, 2\pi)` representative differs from its argument by an integer multiple of $`2\pi`. -/
private theorem toIcoMod_two_pi_sub_witness (θ : ℝ) :
    ∃ j : ℤ, toIcoMod Real.two_pi_pos 0 θ = θ - (j : ℝ) * (2 * Real.pi) := by
  refine ⟨toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
  have h_sub := self_sub_toIcoMod Real.two_pi_pos 0 θ
  rw [zsmul_eq_mul] at h_sub
  linarith

/-- Angle core of the resonance bridges: if {lean}`θ` is the angle from {lean}`L_R` to $`-L_L` up to
$`2\pi\mathbb{Z}` and $`k \cdot \theta \in 2\pi \cdot \mathbb{Z}`, the {lean}`k`-th powers of the
unit directions agree. -/
private theorem pow_unit_eq_of_angle_resonance {L_R L_L : ℂ} {θ : ℝ} {k : ℕ}
    (hL_R : L_R ≠ 0) (hL_L : L_L ≠ 0)
    (hθ : ∃ j : ℤ, θ = (Complex.arg (-L_L) - Complex.arg L_R) - (j : ℝ) * (2 * Real.pi))
    (h_res : ∃ m : ℤ, (k : ℝ) * θ = (m : ℝ) * (2 * Real.pi)) :
    (L_R / (‖L_R‖ : ℂ)) ^ k = ((-L_L) / (‖L_L‖ : ℂ)) ^ k := by
  obtain ⟨j, hj⟩ := hθ
  obtain ⟨m, hm⟩ := h_res
  rw [hj] at hm
  have h_real : (k : ℝ) * Complex.arg L_R
      = (k : ℝ) * Complex.arg (-L_L) + (-((m : ℝ) + (k : ℝ) * (j : ℝ))) * (2 * Real.pi) := by
    linear_combination -hm
  have hnorm : (‖L_L‖ : ℂ) = (‖-L_L‖ : ℂ) := by rw [norm_neg]
  rw [← Complex.exp_arg_mul_I hL_R, hnorm,
    ← Complex.exp_arg_mul_I (neg_ne_zero.mpr hL_L), ← Complex.exp_natCast_mul,
    ← Complex.exp_natCast_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(m + (k : ℤ) * j), ?_⟩
  have hC := congrArg (fun x : ℝ => (x : ℂ) * Complex.I) h_real
  push_cast at hC ⊢
  linear_combination hC

/-- *Resonance to tangent powers*: if $`k \cdot \operatorname{crossingAngle}(\gamma, t_0)` is a
multiple of $`2\pi` and the one-sided derivative limits at {lean}`t₀` are {lean}`L_R` and
{lean}`L_L`, both non-zero, then the {lean}`k`-th powers of the unit tangent directions agree — the
raw sector equation the higher-order principal-value theorems consume. -/
theorem pow_unit_tangent_eq_of_resonance {γ : ℝ → ℂ} {t₀ : ℝ} {L_R L_L : ℂ} {k : ℕ}
    (hL_R : L_R ≠ 0) (hL_L : L_L ≠ 0) (h_R : Filter.Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 L_R))
    (h_L : Filter.Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 L_L))
    (h_res : ∃ m : ℤ, (k : ℝ) * crossingAngle γ t₀ = (m : ℝ) * (2 * Real.pi)) :
    (L_R / (‖L_R‖ : ℂ)) ^ k = ((-L_L) / (‖L_L‖ : ℂ)) ^ k := by
  obtain ⟨j, hj⟩ := toIcoMod_two_pi_sub_witness (Complex.arg (-L_L) - Complex.arg L_R)
  refine pow_unit_eq_of_angle_resonance hL_R hL_L ⟨j, ?_⟩ h_res
  rw [crossingAngle_eq_of_tendsto h_R h_L]
  exact hj

/-- *Basepoint resonance to tangent powers*: the join analogue of
{name}`pow_unit_tangent_eq_of_resonance`, with the outgoing tangent limit at {lean}`a` and the
incoming tangent limit at {lean}`b` — the raw sector equation at the basepoint of a closed curve. -/
theorem pow_unit_tangent_eq_of_basepoint_resonance {γ : ℝ → ℂ} {a b : ℝ} {L_R L_L : ℂ}
    {k : ℕ} (hL_R : L_R ≠ 0) (hL_L : L_L ≠ 0) (h_R : Filter.Tendsto (deriv γ) (𝓝[>] a) (𝓝 L_R))
    (h_L : Filter.Tendsto (deriv γ) (𝓝[<] b) (𝓝 L_L))
    (h_res : ∃ m : ℤ, (k : ℝ) * basepointAngle γ a b = (m : ℝ) * (2 * Real.pi)) :
    (L_R / (‖L_R‖ : ℂ)) ^ k = ((-L_L) / (‖L_L‖ : ℂ)) ^ k := by
  obtain ⟨j, hj⟩ := toIcoMod_two_pi_sub_witness (Complex.arg (-L_L) - Complex.arg L_R)
  refine pow_unit_eq_of_angle_resonance hL_R hL_L ⟨j, ?_⟩ h_res
  rw [basepointAngle_eq_of_tendsto h_R h_L]
  exact hj

/-- The sector condition at {lean}`z₀` survives subtracting a function analytic at {lean}`z₀`. -/
theorem SectorCompatible.sub_analyticAt {f h : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hS : SectorCompatible f z₀ θ) (hh : AnalyticAt ℂ h z₀) :
    SectorCompatible (fun z ↦ f z - h z) z₀ θ := by
  -- Only the analytic remainder changes.
  obtain ⟨hθ, N, coeff, g, hg, hfg, hres⟩ := hS
  exact ⟨hθ, N, coeff, fun z ↦ g z - h z, hg.sub hh,
    hfg.mono fun z hz ↦ by rw [hz]; ring, hres⟩

/-- Condition (A′) survives subtracting a function analytic at the points of {lean}`S` on the curve.
-/
theorem ConditionAprime.sub_analyticAt {γ : ℝ → ℂ} {a b : ℝ} {f h : ℂ → ℂ} {S : Finset ℂ}
    (hA : ConditionAprime γ a b f S) (hh : ∀ t ∈ Set.uIcc a b, γ t ∈ S → AnalyticAt ℂ h (γ t)) :
    ConditionAprime γ a b (fun z ↦ f z - h z) S := by
  -- Condition (A′) only sees the poles of the integrand on the curve, which stay in place.
  have hord (t : ℝ) (ht : t ∈ Set.uIcc a b) (hS : γ t ∈ S) (n : ℕ) (hn : 1 ≤ n)
      (hn' : meromorphicOrderAt (fun z ↦ f z - h z) (γ t) = (-(n : ℤ) : WithTop ℤ)) :
      meromorphicOrderAt f (γ t) = (-(n : ℤ) : WithTop ℤ) := by
    rw [(hh t ht hS).meromorphicOrderAt_eq_sub_of_neg
      (by rw [hn']; exact_mod_cast (by omega : -(n : ℤ) < 0)), hn']
  exact ⟨hA.finite_crossings, fun t₀ ht₀ hS n hn hn' ↦
    hA.interior t₀ ht₀ hS n hn (hord t₀ (Set.Ioo_subset_Icc_self ht₀) hS n hn hn'),
    fun hS n hn hn' ↦ hA.basepoint hS n hn (hord _ ⟨le_rfl, min_le_max⟩ hS n hn hn')⟩

/-- Condition (B) survives subtracting a function analytic at every point of the curve. -/
theorem ConditionB.sub_analyticAt {γ : ℝ → ℂ} {a b : ℝ} {f h : ℂ → ℂ}
    (hB : ConditionB γ a b f) (hh : ∀ t ∈ Set.uIcc a b, AnalyticAt ℂ h (γ t)) :
    ConditionB γ a b (fun z ↦ f z - h z) := by
  -- A pole of order greater than `1` of the integrand on the curve stays in place.
  have hord (t : ℝ) (ht : t ∈ Set.uIcc a b)
      (hlt : meromorphicOrderAt (fun z ↦ f z - h z) (γ t) < (-1 : ℤ)) :
      meromorphicOrderAt f (γ t) < (-1 : ℤ) := by
    rwa [(hh t ht).meromorphicOrderAt_eq_sub_of_neg (hlt.trans (by decide))]
  refine ⟨fun t₀ ht₀ hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have ht := Set.Ioo_subset_Icc_self ht₀
    exact (hB.interior t₀ ht₀ (hord t₀ ht hlt)).sub_analyticAt (hh t₀ ht)
  · have ht : min a b ∈ Set.uIcc a b := ⟨le_rfl, min_le_max⟩
    exact (hB.basepoint (hord _ ht hlt)).sub_analyticAt (hh _ ht)

end TauCeti.Contour
