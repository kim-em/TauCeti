/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`C^{1,1}` crossing-regularity hypothesis

This file defines
{forward (full := TauCeti.Contour.HasLipschitzDerivOnEachSideAt)}`HasLipschitzDerivOnEachSideAt`,
the one-sided-Lipschitz-derivative regularity condition a crossing needs for the real winding
integrand to stay bounded there (the real-integral on-curve winding file), and its
introduction/elimination API. The predicate itself is integrand-independent -- purely a statement
about $`\operatorname{derivWithin}(\gamma)` on each side of $`t` -- so it is kept separate from the
integrand-specific boundedness result it feeds.

## Main results

* {forward (full := TauCeti.Contour.HasLipschitzDerivOnEachSideAt)}`Contour.HasLipschitzDerivOnEachSideAt`
  -- $`\operatorname{derivWithin}(\gamma)` is Lipschitz on a one-sided closed window ending or
  starting at $`t`, on each side (a $`K_R`/$`\varepsilon_R`-window to the right, a
  $`K_L`/$`\varepsilon_L`- window to the left) -- the two sides need not agree, so $`t` may coincide
  with a breakpoint of the immersion.
* {forward (full := TauCeti.Contour.hasLipschitzDerivOnEachSideAt_iff)}`Contour.hasLipschitzDerivOnEachSideAt_iff`
  -- its characteristic elimination/introduction iff.
* {forward (full := TauCeti.Contour.hasLipschitzDerivOnEachSideAt_of_lipschitzOnWith)}`Contour.hasLipschitzDerivOnEachSideAt_of_lipschitzOnWith`
  -- introduces it from one-sided $`C^{1,1}` data on arbitrary pieces.
* {forward (full := TauCeti.Contour.hasLipschitzDerivOnEachSideAt_of_contDiffOn)}`Contour.hasLipschitzDerivOnEachSideAt_of_contDiffOn`
  -- introduces it from one-sided $`C^n` data, $`2 \le n`.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 — Proposition 2.3 and its proof's one-sided treatment of a corner
  crossing, p. 9.
-/

public section

namespace TauCeti.Contour

open Set

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *The $`C^{1,1}` crossing-regularity hypothesis*: {lean}`derivWithin γ` is Lipschitz on a
one-sided closed window ending or starting at {lean}`t`, on each side (a
$`K_R`/$`\varepsilon_R`-window to the right, a $`K_L`/$`\varepsilon_L`-window to the left) — the two
sides need not agree, so {lean}`t` may coincide with a breakpoint of the immersion. Packages the
hypotheses of the Lipschitz-bounded-integrand winding file's
{name (scope := "TauCeti.Analysis.Contour.Winding.LipschitzBoundedIntegrand")}`TauCeti.Contour.exists_isBounded_image_realWindingIntegrand_of_lipschitzOnWith_derivWithin_corner`
other than differentiability and each side's non-vanishing velocity, which a caller who already has
a piecewise-$`C^1` immersion in hand gets for free from
{name (scope := "TauCeti.Analysis.Contour.PwC1ImmersionOn")}`TauCeti.Contour.IsPwC1ImmersionOn.exists_lipschitzOnWith_derivWithin_shrink_right`
or its left-hand analogue (differentiability) and
{name (scope := "TauCeti.Analysis.Contour.PwC1ImmersionOn")}`TauCeti.Contour.IsPwC1ImmersionOn.derivWithin_ne_zero_right`
or its left-hand analogue (non-vanishing velocity), so should not need to separately supply
either. An opaque {lit}`def`, not an {kw}`abbrev`: consumers destructure it via
{forward}`hasLipschitzDerivOnEachSideAt_iff` below rather than unfolding it
directly. -/
def HasLipschitzDerivOnEachSideAt (γ : ℝ → E) (t : ℝ) : Prop :=
  ∃ εR > 0, ∃ KR : ℝ≥0, LipschitzOnWith KR (derivWithin γ (Icc t (t + εR))) (Icc t (t + εR)) ∧
    ∃ εL > 0, ∃ KL : ℝ≥0,
    LipschitzOnWith KL (derivWithin γ (Icc (t - εL) t)) (Icc (t - εL) t)

/-- *The characteristic iff for {name}`HasLipschitzDerivOnEachSideAt`.* Equates the opaque
{lit}`def` above with its displayed one-sided witness proposition, exposing the
$`\varepsilon_R`/$`K_R`-window to the right and the $`\varepsilon_L`/$`K_L`-window to the left as
a plain nested existential -- the introduction/elimination interface a caller (e.g. via
{kw (of := Mathlib.Tactic.Choose.tacticChoose!___Using_)}`choose!`) uses to name the witnesses, or
to build the predicate from them directly, rather than unfolding the {lit}`def`. -/
theorem hasLipschitzDerivOnEachSideAt_iff {γ : ℝ → E} {t : ℝ} :
    HasLipschitzDerivOnEachSideAt γ t ↔
    ∃ εR > 0, ∃ KR : ℝ≥0, LipschitzOnWith KR (derivWithin γ (Icc t (t + εR))) (Icc t (t + εR)) ∧
      ∃ εL > 0, ∃ KL : ℝ≥0,
      LipschitzOnWith KL (derivWithin γ (Icc (t - εL) t)) (Icc (t - εL) t) :=
  Iff.rfl

/-- *Introducing {name}`HasLipschitzDerivOnEachSideAt` from one-sided $`C^{1,1}` data on arbitrary
pieces.* If {lean}`derivWithin γ` is Lipschitz on $`[c, t]` and on $`[t, d]`, {lean}`t` itself has a
Lipschitz derivative on each side -- the defining $`\varepsilon_R`/$`\varepsilon_L`-windows are just
these same pieces, $`\varepsilon_R := d - t` and $`\varepsilon_L := t - c`. A caller whose one-sided
pieces are wider than it ultimately needs must transfer {name}`derivWithin` to the narrower piece
first (e.g. via
{name (scope := "TauCeti.Analysis.Contour.PwC1ImmersionOn")}`TauCeti.Contour.IsPwC1ImmersionOn.exists_lipschitzOnWith_derivWithin_shrink_right`
or its left-hand analogue): {name}`LipschitzOnWith.mono` alone does not suffice, since
{name}`derivWithin` itself depends on the underlying set. -/
theorem hasLipschitzDerivOnEachSideAt_of_lipschitzOnWith {γ : ℝ → E} {c t d : ℝ} {KR KL : ℝ≥0}
    (hct : c < t) (htd : t < d)
    (hlipR : LipschitzOnWith KR (derivWithin γ (Icc t d)) (Icc t d))
    (hlipL : LipschitzOnWith KL (derivWithin γ (Icc c t)) (Icc c t)) :
    HasLipschitzDerivOnEachSideAt γ t := by
  refine ⟨d - t, sub_pos.2 htd, KR, ?_, t - c, sub_pos.2 hct, KL, ?_⟩ <;>
    simpa only [add_sub_cancel, sub_sub_cancel]

/-- *Introducing {name}`HasLipschitzDerivOnEachSideAt` from one-sided $`C^2` data.* A {lean}`γ` that
is $`C^n`, $`2 \le n`, on $`[c, t]` and on $`[t, d]` -- independently, so {lean}`t` may be a corner
where the two sides disagree -- has, on each half, a $`C^1` (hence locally Lipschitz, and Lipschitz
on the compact half itself) {name}`derivWithin`: the natural route to
{name}`HasLipschitzDerivOnEachSideAt` for a curve with an honest second derivative on each side of a
crossing, as opposed to the merely $`C^{1,1}` case this predicate was built to also cover. The
two-sided case is {name}`ContDiffOn.mono` applied to the two-sided hypothesis hγ on each half at the
call site. -/
theorem hasLipschitzDerivOnEachSideAt_of_contDiffOn {γ : ℝ → E} {c t d : ℝ} {n : WithTop ℕ∞}
    (hn : 2 ≤ n) (hct : c < t) (htd : t < d) (hγL : ContDiffOn ℝ n γ (Icc c t))
    (hγR : ContDiffOn ℝ n γ (Icc t d)) :
    HasLipschitzDerivOnEachSideAt γ t := by
  have key {x y : ℝ} (hxy : x < y) (hγ : ContDiffOn ℝ n γ (Icc x y)) :
      ∃ K, LipschitzOnWith K (derivWithin γ (Icc x y)) (Icc x y) :=
    (hγ.derivWithin (uniqueDiffOn_Icc hxy) (m := 1)
      (one_add_one_eq_two.trans_le hn)).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
      isCompact_Icc
  obtain ⟨KR, hKR⟩ := key htd hγR
  obtain ⟨KL, hKL⟩ := key hct hγL
  exact hasLipschitzDerivOnEachSideAt_of_lipschitzOnWith hct htd hKR hKL

end TauCeti.Contour
