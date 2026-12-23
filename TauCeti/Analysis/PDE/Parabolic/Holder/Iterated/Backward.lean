/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Operator
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.TimeReversal
import Mathlib.Analysis.Normed.Operator.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The backward parabolic operator at every order

For $`0 \le \alpha \le 1` and coefficient fields $`A`, $`B`, $`C` in the bounded parabolic Hölder
space $`C_{par,b}^{k+\alpha}` on the slab $`E \times [a, b]`, $`a < b`, this file defines the
backward operator
$`P_{\mathrm{back}}(u) = \partial_t u + A \cdot D_x^2 u + B \cdot D_x u + C \cdot u` as a bounded
linear map $`C_{par,b}^{k+2+\alpha} \to C_{par,b}^{k+\alpha}`, and the terminal-data operator
$`u \mapsto (P_{\mathrm{back}}(u), u(\cdot, b))` into
$`C_{par,b}^{k+\alpha} \times C_b^{k+2,\alpha}`.

The time reversal $`R(x, s) = (x, T - s)` turns the backward operator into a forward one:
$`P_R(u \circ R) = -(P_{\mathrm{back}}(u)) \circ R`, where $`P_R` has the reversed coefficients
({forward}`TauCeti.ParabolicCkHolderSpace.parabolicOperatorL_timeReverseLIE`). So the initial data
of $`u \circ R` are the terminal data $`(f, g)` of $`u` transported to $`(-f \circ R, g)`, and the
terminal-data operator is bijective exactly when the initial-data operator of the reversed forward
problem is. This reduces terminal-value problems to Cauchy problems.

These are the order-$`k` forms of the order-two declarations
{name (scope := "TauCeti.Analysis.PDE.Parabolic.Holder.Backward")}`TauCeti.ParabolicC2HolderSpace.backwardParabolicOperatorL`,
{name (scope := "TauCeti.Analysis.PDE.Parabolic.Holder.Backward")}`TauCeti.ParabolicC2HolderSpace.parabolicOperatorL_timeReverseLIE`
and
{name (scope := "TauCeti.Analysis.PDE.Parabolic.Holder.Backward")}`TauCeti.ParabolicC2HolderSpace.bijective_backwardParabolicOperatorL_prod_spatialTraceL_iff`,
and follow their proofs.

## Main declarations

* {forward}`TauCeti.ParabolicCkHolderSpace.backwardParabolicOperatorL`: the backward operator.
* {forward}`TauCeti.ParabolicCkHolderSpace.terminalDataL`: the operator
  $`u \mapsto (P_{\mathrm{back}}(u), u(\cdot, b))`.
* {forward}`TauCeti.ParabolicCkHolderSpace.backwardParabolicOperatorL_restrictL`: the backward
  operator commutes with restriction to a smaller slab.
* {forward}`TauCeti.ParabolicCkHolderSpace.backwardParabolicOperatorL_sub_backwardParabolicOperatorL`,
  {forward (full := TauCeti.ParabolicCkHolderSpace.terminalDataL_sub_terminalDataL)}`terminalDataL_sub_terminalDataL`
  and
  {forward (full := TauCeti.ParabolicCkHolderSpace.norm_terminalDataL_sub)}`norm_terminalDataL_sub`:
  differences of backward and terminal-data operators in terms of the differences of the
  coefficients.
* {forward}`TauCeti.ParabolicCkHolderSpace.norm_backwardParabolicOperatorL_sub_le` and
  {forward (full := TauCeti.ParabolicCkHolderSpace.norm_terminalDataL_sub_le)}`norm_terminalDataL_sub_le`:
  their Lipschitz dependence on the coefficients.
* {forward}`TauCeti.ParabolicCkHolderSpace.continuous_terminalDataL` and
  {forward}`TauCeti.ParabolicCkHolderSpace.continuousAt_inverse_terminalDataL`: continuity of the
  terminal-data operator, and of the inverse of an invertible one, in the coefficients.
* {forward}`TauCeti.ParabolicCkHolderSpace.parabolicOperatorL_timeReverseLIE`: its time reversal.
* {forward}`TauCeti.ParabolicCkHolderSpace.initialDataL_timeReverseLIE`: the initial data of
  $`u \circ R` are the reversed terminal data of $`u`.
* {forward}`TauCeti.ParabolicCkHolderSpace.bijective_terminalDataL_iff`: the terminal-data operator
  is bijective iff the reversed initial-data operator is.
* {forward}`TauCeti.ParabolicCkHolderSpace.inclusionOfLEL_backwardParabolicOperatorL`: the backward
  operator commutes with the inclusions between orders, and so do the terminal data
  ({forward}`TauCeti.ParabolicCkHolderSpace.terminalDataL_inclusionOfLEL_fst` and
  {forward}`TauCeti.ParabolicCkHolderSpace.coe_terminalDataL_inclusionOfLEL_snd`).
* {forward}`TauCeti.ParabolicCkHolderSpace.timeReverseLIE_euclideanSecondOrderCoeff` and its first-
  and zeroth-order companions: time reversal of the coordinate coefficient fields on
  $`\mathbb{R}^n`.

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2, Section 4
  (backward equations and time reversal).
-/

public section

noncomputable section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal

namespace ParabolicCkHolderSpace

attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId

variable {k : ℕ} {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}

/-- *The backward parabolic operator*
$`P_{\mathrm{back}}(u) = \partial_t u + A \cdot D_x^2 u + B \cdot D_x u + C \cdot u` with
coefficient fields in $`C_{par,b}^{k+\alpha}`, $`\alpha \le 1`, as a continuous linear map from
$`C_{par,b}^{(k+2)+\alpha}` to $`C_{par,b}^{k+\alpha}`. The time derivative is taken within
$`[a, b]`, so one-sided at the endpoints.
-/
def backwardParabolicOperatorL (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab) :
    ParabolicCkHolderSpace (k + 2) α E F hab →L[ℝ] ParabolicCkHolderSpace k α E F hab :=
  timeDerivL k α E F hab + spatialOperatorL hα A B C

theorem backwardParabolicOperatorL_def (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab) :
    backwardParabolicOperatorL hα A B C = timeDerivL k α E F hab + spatialOperatorL hα A B C :=
  (rfl)

/-- The values of the backward operator, in terms of the fields of {lean}`u`. -/
@[simp]
theorem backwardParabolicOperatorL_apply (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) (p : slab (E := E) a b) :
    backwardParabolicOperatorL hα A B C u p =
      mixedDerivL 1 0 u p 0 + (A p (continuousMultilinearCurryFin2 ℝ E F (mixedDerivL 0 2 u p)) +
        B p (spatialFDerivBCF u p) + C p (u p)) := by
  simp [backwardParabolicOperatorL]

/-- The values of the backward operator at $`(x, t)`, in terms of the time derivative within
$`[a, b]` and the spatial Fréchet derivatives of {lean}`u`: the equation
$`\partial_t u + A \cdot D_x^2 u + B \cdot D_x u + C \cdot u` read classically. -/
theorem backwardParabolicOperatorL_slabMk (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) (x : E) (t : Icc a b) :
    backwardParabolicOperatorL hα A B C u (slabMk x t) =
      derivWithin (ParabolicC2HolderSpace.timeExtension hab.le u x) (Icc a b) t +
        (A (slabMk x t) (fderiv ℝ (fderiv ℝ fun y ↦ u (slabMk y t)) x) +
          B (slabMk x t) (fderiv ℝ (fun y ↦ u (slabMk y t)) x) +
          C (slabMk x t) (u (slabMk x t))) := by
  simp only [backwardParabolicOperatorL_def, _root_.add_apply, coe_add, Pi.add_apply,
    timeDerivL_slabMk, spatialOperatorL_slabMk]

/-- *The operator bound for the backward operator.*
$`\|P_{\mathrm{back}}\| \le 1 + 21 (k + 1)^2 2^k (\|A\| + 8 (k + 1)^2 \|B\| + 64 (k + 1)^2 (k + 2)^2 \|C\|)`,
uniformly over the spaces and the slab. -/
theorem norm_backwardParabolicOperatorL_le (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab) :
    ‖backwardParabolicOperatorL hα A B C‖ ≤ 1 + 21 * (k + 1) ^ 2 * 2 ^ k *
      (‖A‖ + 8 * (k + 1) ^ 2 * ‖B‖ + 64 * (k + 1) ^ 2 * (k + 2) ^ 2 * ‖C‖) :=
  (norm_add_le _ _).trans (add_le_add norm_timeDerivL_le_one (norm_spatialOperatorL_le hα A B C))

/-- The backward operator commutes with restriction to a smaller slab: restricting {lean}`u` and the
coefficient fields {lean}`A`, {lean}`B`, {lean}`C` to $`E \times [a', b']` restricts
$`P_{\mathrm{back}}(u)`. -/
theorem backwardParabolicOperatorL_restrictL (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (hab' : a' < b') (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    backwardParabolicOperatorL hα (restrictL ha hb hab' A) (restrictL ha hb hab' B)
        (restrictL ha hb hab' C) (restrictL ha hb hab' u) =
      restrictL ha hb hab' (backwardParabolicOperatorL hα A B C u) :=
  ext fun p ↦ by simp

/-- The terminal-data operator $`u \mapsto (P_{\mathrm{back}}(u), u(\cdot, b))` from
$`C_{par,b}^{(k+2)+\alpha}` to $`C_{par,b}^{k+\alpha} \times C_b^{k+2,\alpha}`, for $`\alpha \le 1`:
the forcing and the terminal spatial trace of $`u`. -/
def terminalDataL (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab) :
    ParabolicCkHolderSpace (k + 2) α E F hab →L[ℝ]
      ParabolicCkHolderSpace k α E F hab × CkHolderSpace (k + 2) α E F :=
  (backwardParabolicOperatorL hα A B C).prod (spatialTraceL ⟨b, right_mem_Icc.2 hab.le⟩)

theorem terminalDataL_def (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab) :
    terminalDataL hα A B C =
      (backwardParabolicOperatorL hα A B C).prod (spatialTraceL ⟨b, right_mem_Icc.2 hab.le⟩) :=
  (rfl)

/-- The first data component is the backward operator. -/
@[simp]
theorem terminalDataL_fst (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    (terminalDataL hα A B C u).1 = backwardParabolicOperatorL hα A B C u := by
  simp [terminalDataL]

/-- The second data component is the terminal spatial trace. -/
@[simp]
theorem terminalDataL_snd (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    (terminalDataL hα A B C u).2 = spatialTraceL ⟨b, right_mem_Icc.2 hab.le⟩ u := by
  simp [terminalDataL]

section Coefficients

variable (hα : α ≤ 1)
  (A A' : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
  (B B' : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
  (C C' : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)

/-- The difference of two backward operators is the spatial operator of the difference of their
coefficients. This is the backward form of
{name}`TauCeti.ParabolicCkHolderSpace.parabolicOperatorL_sub_parabolicOperatorL`. -/
theorem backwardParabolicOperatorL_sub_backwardParabolicOperatorL :
    backwardParabolicOperatorL hα A B C - backwardParabolicOperatorL hα A' B' C' =
      spatialOperatorL hα (A - A') (B - B') (C - C') := by
  rw [spatialOperatorL_sub, backwardParabolicOperatorL_def, backwardParabolicOperatorL_def]
  abel

/-- *Lipschitz dependence on the coefficients.* In operator norm,
$`\|P_{\mathrm{back}} - P_{\mathrm{back}}'\| \le 21 (k + 1)^2 2^k (\|A - A'\| + 8 (k + 1)^2 \|B - B'\| + 64 (k + 1)^2 (k + 2)^2 \|C - C'\|)`.
This is the backward form of {name}`TauCeti.ParabolicCkHolderSpace.norm_parabolicOperatorL_sub_le`.
-/
theorem norm_backwardParabolicOperatorL_sub_le :
    ‖backwardParabolicOperatorL hα A B C - backwardParabolicOperatorL hα A' B' C'‖ ≤
      21 * (k + 1) ^ 2 * 2 ^ k *
        (‖A - A'‖ + 8 * (k + 1) ^ 2 * ‖B - B'‖ + 64 * (k + 1) ^ 2 * (k + 2) ^ 2 * ‖C - C'‖) := by
  rw [backwardParabolicOperatorL_sub_backwardParabolicOperatorL]
  exact norm_spatialOperatorL_le hα _ _ _

/-- Terminal traces cancel in the difference of two terminal-data operators. -/
theorem terminalDataL_sub_terminalDataL :
    terminalDataL hα A B C - terminalDataL hα A' B' C' =
      (backwardParabolicOperatorL hα A B C - backwardParabolicOperatorL hα A' B' C').prod 0 := by
  ext u <;> simp

/-- Terminal traces cancel in a difference of terminal-data operators, so the perturbation norm
is that of the backward operators. -/
theorem norm_terminalDataL_sub :
    ‖terminalDataL hα A B C - terminalDataL hα A' B' C'‖ =
      ‖backwardParabolicOperatorL hα A B C - backwardParabolicOperatorL hα A' B' C'‖ := by
  rw [terminalDataL_sub_terminalDataL, ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero,
    max_eq_left (norm_nonneg _)]

/-- A coefficient perturbation has the same explicit bound for the full terminal-data operator as
for its backward component:
$`\|(P_{\mathrm{back}}, \cdot(b)) - (P_{\mathrm{back}}', \cdot(b))\| \le 21 (k + 1)^2 2^k (\|A - A'\| + 8 (k + 1)^2 \|B - B'\| + 64 (k + 1)^2 (k + 2)^2 \|C - C'\|)`.
This is the terminal-data form of {name}`TauCeti.ParabolicCkHolderSpace.norm_initialDataL_sub_le`.
-/
theorem norm_terminalDataL_sub_le :
    ‖terminalDataL hα A B C - terminalDataL hα A' B' C'‖ ≤
      21 * (k + 1) ^ 2 * 2 ^ k *
        (‖A - A'‖ + 8 * (k + 1) ^ 2 * ‖B - B'‖ + 64 * (k + 1) ^ 2 * (k + 2) ^ 2 * ‖C - C'‖) := by
  rw [norm_terminalDataL_sub]
  exact norm_backwardParabolicOperatorL_sub_le hα A A' B B' C C'

/-- The terminal-data operator depends continuously on the coefficients, in operator norm. This is
the terminal-data form of {name}`TauCeti.ParabolicCkHolderSpace.continuous_initialDataL`. -/
theorem continuous_terminalDataL :
    Continuous fun abc : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab ×
        ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab ×
        ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab ↦
      terminalDataL hα abc.1 abc.2.1 abc.2.2 := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_terminalDataL_sub_le hα _ _ _ _ _ _)
    (Continuous.tendsto' (by fun_prop) x 0 (by simp))

end Coefficients

/-- *The terminal solution operator depends continuously on the coefficients.* If the terminal-data
operator with coefficients $`(A, B, C)` is invertible, its inverse $`(f, g) \mapsto u`, the solution
operator of $`P_{\mathrm{back}}(u) = f`, $`u(\cdot, b) = g`, is continuous in operator norm as a
function of the coefficients at $`(A, B, C)`. This is the terminal-data form of
{name}`TauCeti.ParabolicCkHolderSpace.continuousAt_inverse_initialDataL`. -/
theorem continuousAt_inverse_terminalDataL [CompleteSpace F] (hα : α ≤ 1)
    {A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab}
    {B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab}
    {C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab}
    (h : (terminalDataL hα A B C).IsInvertible) :
    ContinuousAt (fun abc : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab ×
        ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab ×
        ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab ↦
      (terminalDataL hα abc.1 abc.2.1 abc.2.2).inverse) (A, B, C) :=
  ContinuousAt.comp (g := ContinuousLinearMap.inverse)
    (h.contDiffAt_map_inverse (n := 0)).continuousAt (continuous_terminalDataL hα).continuousAt

/-! ### Time reversal -/

section TimeReversal

variable {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}

/-- *Time reversal of the backward operator.* With $`R(x, s) = (x, T - s)`, the forward operator
with the reversed coefficients satisfies $`P_R(u \circ R) = -(P_{\mathrm{back}}(u)) \circ R`. -/
theorem parabolicOperatorL_timeReverseLIE
    (hα : α ≤ 1) (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    parabolicOperatorL hα (timeReverseLIE T ha hb A) (timeReverseLIE T ha hb B)
        (timeReverseLIE T ha hb C) (timeReverseLIE T ha hb u) =
      -timeReverseLIE T ha hb (backwardParabolicOperatorL hα A B C u) := by
  refine ext fun p ↦ ?_
  simp [parabolicOperatorL_apply]
  abel

/-- *The reversed initial data are the transported terminal data.* With $`R(x, s) = (x, T - s)`,
the initial data of $`u \circ R` for the forward operator with the reversed coefficients are
$`(-f \circ R, g)`, where $`(f, g)` are the terminal data of {lean}`u` for the backward operator. -/
theorem initialDataL_timeReverseLIE
    (hα : α ≤ 1) (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    initialDataL hα (timeReverseLIE T ha hb A) (timeReverseLIE T ha hb B)
        (timeReverseLIE T ha hb C) (timeReverseLIE T ha hb u) =
      (-timeReverseLIE T ha hb (terminalDataL hα A B C u).1, (terminalDataL hα A B C u).2) := by
  rw [initialDataL_apply, terminalDataL_fst, terminalDataL_snd, parabolicOperatorL_timeReverseLIE,
    spatialTraceL_timeReverseLIE_left]

/-- *Solvability of the terminal-value problem by time reversal.* With $`R(x, s) = (x, T - s)`, the
terminal-data operator $`u \mapsto (P_{\mathrm{back}}(u), u(\cdot, b))` on $`E \times [a, b]` is
bijective if and only if the initial-data operator $`v \mapsto (P_R v, v(\cdot, T - b))` on
$`E \times [T - b, T - a]` with the reversed coefficients is. -/
theorem bijective_terminalDataL_iff
    (hα : α ≤ 1) (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab) :
    Function.Bijective (terminalDataL hα A B C) ↔
      Function.Bijective (initialDataL hα (timeReverseLIE T ha hb A) (timeReverseLIE T ha hb B)
        (timeReverseLIE T ha hb C)) := by
  -- The data transport `(f, g) ↦ (-f ∘ R, g)`.
  let Φ := ((timeReverseLIE T ha hb (k := k) (α := α) (E := E) (F := F) (hab := hab)
      ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.neg ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (CkHolderSpace (k + 2) α E F))
  have hcomp : ⇑(initialDataL hα (timeReverseLIE T ha hb A) (timeReverseLIE T ha hb B)
      (timeReverseLIE T ha hb C)) ∘ timeReverseLIE T ha hb = Φ ∘ terminalDataL hα A B C :=
    funext fun u ↦ by simp [Φ, initialDataL_timeReverseLIE]
  rw [← Function.Bijective.of_comp_iff' Φ.bijective, ← hcomp,
    Function.Bijective.of_comp_iff _ (timeReverseLIE T ha hb).bijective]

end TimeReversal

/-! ### Reading the operator at a lower order -/

/-- The backward operator commutes with the inclusions between orders: reading
$`P_{\mathrm{back}}(u)` at a lower order {lean}`m` is applying the operator with the coefficients
and {lean}`u` read at that order. -/
theorem inclusionOfLEL_backwardParabolicOperatorL (hα : α ≤ 1) {m : ℕ} (h : m ≤ k)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    inclusionOfLEL hα h (backwardParabolicOperatorL hα A B C u) =
      backwardParabolicOperatorL hα (inclusionOfLEL hα h A) (inclusionOfLEL hα h B)
        (inclusionOfLEL hα h C) (inclusionOfLEL hα (Nat.add_le_add_right h 2) u) := by
  rw [backwardParabolicOperatorL_def, backwardParabolicOperatorL_def, _root_.add_apply, map_add,
    _root_.add_apply, inclusionOfLEL_timeDerivL, inclusionOfLEL_spatialOperatorL]

/-- Reading {lean}`u` and the coefficients at a lower order {lean}`m` reads the forcing of the
terminal data at that order. -/
theorem terminalDataL_inclusionOfLEL_fst (hα : α ≤ 1) {m : ℕ} (h : m ≤ k)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    (terminalDataL hα (inclusionOfLEL hα h A) (inclusionOfLEL hα h B) (inclusionOfLEL hα h C)
        (inclusionOfLEL hα (Nat.add_le_add_right h 2) u)).1 =
      inclusionOfLEL hα h (terminalDataL hα A B C u).1 := by
  rw [terminalDataL_fst, terminalDataL_fst, inclusionOfLEL_backwardParabolicOperatorL]

/-- Reading {lean}`u` and the coefficients at a lower order keeps the terminal trace. -/
theorem coe_terminalDataL_inclusionOfLEL_snd (hα : α ≤ 1) {m : ℕ} (h : m ≤ k)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
    (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
    (u : ParabolicCkHolderSpace (k + 2) α E F hab) :
    ⇑(terminalDataL hα (inclusionOfLEL hα h A) (inclusionOfLEL hα h B) (inclusionOfLEL hα h C)
        (inclusionOfLEL hα (Nat.add_le_add_right h 2) u)).2 =
      ⇑(terminalDataL hα A B C u).2 := by
  rw [terminalDataL_snd, terminalDataL_snd, coe_spatialTraceL_inclusionOfLEL]

/-! ### Time reversal of the coordinate coefficients on Euclidean space -/

section Euclidean

variable {ι : Type*} [Fintype ι] {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}

attribute [local instance] instNormedAddCommGroupEuclideanCovector
  instNormedSpaceEuclideanCovector instNormedAddCommGroupEuclideanHessian
  instNormedSpaceEuclideanHessian

/-- Reversing the second-order coefficient field in time reverses its scalar coefficients. -/
@[simp]
theorem timeReverseLIE_euclideanSecondOrderCoeff [DecidableEq ι]
    (c : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hab) :
    timeReverseLIE T ha hb (euclideanSecondOrderCoeff c) =
      euclideanSecondOrderCoeff fun i j ↦ timeReverseLIE T ha hb (c i j) :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

/-- Reversing the first-order coefficient field in time reverses its scalar coefficients. -/
@[simp]
theorem timeReverseLIE_euclideanFirstOrderCoeff [DecidableEq ι]
    (c : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hab) :
    timeReverseLIE T ha hb (euclideanFirstOrderCoeff c) =
      euclideanFirstOrderCoeff fun i ↦ timeReverseLIE T ha hb (c i) :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

/-- Reversing the zeroth-order coefficient field in time reverses its scalar coefficient. -/
@[simp]
theorem timeReverseLIE_euclideanZerothOrderCoeff
    (c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hab) :
    timeReverseLIE T ha hb (euclideanZerothOrderCoeff c) =
      euclideanZerothOrderCoeff (timeReverseLIE T ha hb c) :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

/-- Reversing the second-order scalar coefficients in time preserves uniform ellipticity, with the
same constant. -/
theorem ellipticity_timeReverseLIE [DecidableEq ι]
    {c : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hab}
    (hc : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ c i j p).toQuadraticForm' ξ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun i j ↦ timeReverseLIE T ha hb (c i j) p).toQuadraticForm' ξ :=
  hc.imp fun _ h ↦ ⟨h.1, fun p ξ ↦ by
    simpa only [timeReverseLIE_apply] using h.2 (slabTimeReverse T ha hb p) ξ⟩

end Euclidean

end ParabolicCkHolderSpace

end TauCeti
