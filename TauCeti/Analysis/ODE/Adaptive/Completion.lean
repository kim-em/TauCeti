/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Proposal
public import TauCeti.Analysis.ODE.Adaptive.Run
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite completion of the adaptive run

The adaptive run {name}`TauCeti.adaptiveRun` of a one-step method $`\Phi`, with acceptance
indicator $`w`, proposal rule $`P`, reduction factor $`\theta`, step cap $`\mathrm{Hmax}` and
initial state $`s_0`, takes accepted steps until it reaches the final time $`T`. Accepting every
step is not enough for it to get there: positive accepted steps $`2^{-n - 2}` have total length
$`1 / 2`, so they never reach the time $`1` from $`0`. This file proves that the run reaches $`T`
after finitely many accepted steps, each found after finitely many rejected trials, under two
uniform conditions on the states the run reaches:

* _small steps are accepted_: there is $`\delta` such that every admissible trial
  $`0 < h \le \delta` (with $`h \le \mathrm{Hmax}` and $`h` at most the remaining time) passes the
  acceptance test $`w t u h \le 1`;
* _proposals do not collapse_: there is $`m > 0` with $`m` at most the proposal of $`s_0` and
  $`m \le \theta \cdot \delta` such that every accepted step $`h \ge m` proposes a next step
  $`P t u h \ge m`.

Then every accepted step that does not end at $`T` has length at least $`m`, so the run reaches $`T`
after at most $`\lceil (T - t_0) / m \rceil_+` (with $`t_0` the time of $`s_0`) accepted steps. The
argument is an induction on the run: a proposal at least $`m` is clipped at the remaining time and
reduced geometrically, and the first accepted trial is at least
$`\min(p_s, \theta \cdot \delta) \ge m` (with $`p_s` the proposal of $`s`) unless it ends at $`T`.

Two standard proposal rules satisfy the second condition. If $`\kappa \cdot h \le P(t, u, h)` for
some $`\kappa > 0` and $`h \le P t u h` for accepted steps $`h \le \delta_g`, one can take
$`m = \min(p_0, \min(\theta \cdot \delta_a, \kappa \cdot \delta_g))` (with $`p_0` the proposal of
$`s_0`); for a rule that never shrinks the step, such as a fixed growth
$`P(t, u, h) = \gamma \cdot h` with $`\gamma \ge 1`, one can take
$`m = \min(p_0, \theta \cdot \delta_a)`. The clipped I-controller {name}`TauCeti.indicatorProposal`
with a normalised indicator bounded by $`C_w \cdot h^r` satisfies both conditions with explicit
constants.

No monotonicity of the indicator in the step is needed. All bounds are required only at the
states the run actually reaches, but uniformly over them: a bound proved only along the exact
solution does not suffice.

## Main results

* {forward}`TauCeti.le_adaptiveRun_proposal`: every proposal before the final time is at least $`m`.
* {forward}`TauCeti.exists_firstAccepted_adaptiveRun`: before the final time, the rejection loop of
  every accepted step terminates at a first accepted trial.
* {forward}`TauCeti.le_adaptiveStepSeq`: every accepted step that does not end at $`T` is at least
  $`m`.
* {forward}`TauCeti.min_le_adaptiveRun_time`: after $`n` accepted steps the time is at least
  $`\min(T, t_0 + n \cdot m)` (with $`t_0` the time of $`s_0`).
* {forward}`TauCeti.adaptiveRun_time_eq_of_ceil_le`: after $`\lceil (T - t_0) / m \rceil_+` (with
  $`t_0` the time of $`s_0`) accepted steps the run is at the final time.
* {forward}`TauCeti.adaptiveRun_completion`: completion for proposals with
  $`\kappa \cdot h \le P(t, u, h)` and $`h \le P t u h` for $`h \le \delta_g`, with
  $`m = \min(p_0, \min(\theta \cdot \delta_a, \kappa \cdot \delta_g))` (with $`p_0` the proposal of
  $`s_0`).
* {forward}`TauCeti.adaptiveRun_completion_of_le_proposal`: completion for proposals that never
  shrink the step, with $`m = \min(p_0, \theta \cdot \delta_a)` (with $`p_0` the proposal of
  $`s_0`).
* {forward}`TauCeti.indicatorRun_completion`: completion of the run with the clipped I-controller
  {name}`TauCeti.indicatorProposal` when $`0 \le w(t, u, h) \le C_w \cdot h^r` with $`C_w > 0`,
  using $`\delta_a = (1 / C_w)^{1 / r}`, $`\delta_g = (\sigma^r / C_w)^{1 / r}` and
  $`\kappa = \mathrm{gmin}`.
* {forward}`TauCeti.indicatorRun_completion_of_eq_zero`: the case of a vanishing indicator, where
  every trial is accepted and the run reaches $`T` after $`\lceil (T - t_0) / p_0 \rceil_+` (with
  $`t_0` the time and $`p_0` the proposal of $`s_0`) accepted steps.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, _Solving Ordinary Differential Equations I_,
  2nd edition, Springer, 1993, Section II.4: automatic step size control.
* E. Süli, _B6.1 Numerical Solution of Differential Equations I: Initial-value problems_,
  lecture notes, University of Oxford, 25 February 2022, Section 5: embedded error estimates and
  local step-size selection. {url}`https://people.maths.ox.ac.uk/suli/nsde.pdf`
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Φ : ℝ → E → ℝ → E} {w P : ℝ → E → ℝ → ℝ}
  {θ T Hmax δ m : ℝ} {s₀ : AdaptiveState E} {n : ℕ}

/-! # A lower bound on the proposals -/

/-- The small-step hypothesis on the run, restated at the trials
$`0 < h \le \operatorname{firstTrial}(s, T)` of a state $`s` of the run, which are at most
{lean}`Hmax` and at most the remaining time. -/
private theorem adaptiveRun_small (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (n : ℕ) (h : ℝ) (hh : 0 < h) (hhF : h ≤ (adaptiveRun Φ w P θ T Hmax s₀ n).firstTrial T)
    (hhδ : h ≤ δ) :
    w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 :=
  ha n h hh ((hhF.trans (AdaptiveState.firstTrial_le_proposal _ _)).trans
    (adaptiveRun_proposal_le hH₀ n)) (hhF.trans (AdaptiveState.firstTrial_le_sub _ _)) hhδ

/-- At a state of the run before {lean}`T` with positive proposal, the rejection loop terminates at
a first accepted trial, which is the accepted step. -/
private theorem acceptedStep_spec_adaptiveRun (hθ : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ)
    (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hs : (adaptiveRun Φ w P θ T Hmax s₀ n).time < T)
    (hp : 0 < (adaptiveRun Φ w P θ T Hmax s₀ n).proposal) :
    ∃ k, FirstAccepted (w (adaptiveRun Φ w P θ T Hmax s₀ n).time
        (adaptiveRun Φ w P θ T Hmax s₀ n).value) 1 θ
        ((adaptiveRun Φ w P θ T Hmax s₀ n).firstTrial T) k ∧
      acceptedStep w θ T (adaptiveRun Φ w P θ T Hmax s₀ n) =
        θ ^ k * (adaptiveRun Φ w P θ T Hmax s₀ n).firstTrial T :=
  acceptedStep_spec_of_small hθ hθ1 hs hp hδ (adaptiveRun_small hH₀ ha n)

/-- One step of the induction on the run: if the {lean}`n`-th state is before {lean}`T` with
proposal at least {lean}`m` and the next state is still before {lean}`T`, then the accepted step is
at least {lean}`m`. -/
private theorem le_acceptedStep_adaptiveRun (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m)
    (hmδ : m ≤ θ * δ) (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hs : (adaptiveRun Φ w P θ T Hmax s₀ n).time < T)
    (hn : m ≤ (adaptiveRun Φ w P θ T Hmax s₀ n).proposal)
    (hlt : (adaptiveRun Φ w P θ T Hmax s₀ (n + 1)).time < T) :
    m ≤ acceptedStep w θ T (adaptiveRun Φ w P θ T Hmax s₀ n) := by
  rw [adaptiveRun_succ, time_adaptiveTransition_of_lt hs] at hlt
  have hδ : 0 < δ := pos_of_mul_pos_right (hm.trans_le hmδ) hθ.le
  exact (le_min hn hmδ).trans <| min_le_acceptedStep_of_lt_sub hθ hθ1 hs (hm.trans_le hn) hδ
    (adaptiveRun_small hH₀ ha n) (by linarith)

/-- The proposals of the run stay at least {lean}`m` before the final time. Here every admissible
trial $`0 < h \le \delta` at a state of the run is accepted,
{lean}`0 < m ∧ m ≤ s₀.proposal ∧ s₀.proposal ≤ Hmax`, $`m \le \theta \cdot \delta` with
$`0 < \theta < 1`, and every accepted step $`h \ge m` at a state of the run proposes
$`P t u h \ge m`. -/
theorem le_adaptiveRun_proposal (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m)
    (hm₀ : m ≤ s₀.proposal) (hmδ : m ≤ θ * δ) (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hP : ∀ n h, m ≤ h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      m ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (n : ℕ) (hn : (adaptiveRun Φ w P θ T Hmax s₀ n).time < T) :
    m ≤ (adaptiveRun Φ w P θ T Hmax s₀ n).proposal := by
  induction n with
  | zero => rwa [adaptiveRun_zero]
  | succ n ih =>
    -- The `n`-th state is before `T`, its proposal is at least `m` by induction, and so is its
    -- accepted step `h`; the next proposal is `min Hmax (P t u h)`.
    have hs := adaptiveRun_time_lt_of_succ hn
    have hpn := ih hs
    have hδ : 0 < δ := pos_of_mul_pos_right (hm.trans_le hmδ) hθ.le
    obtain ⟨k, hk, hstep⟩ := acceptedStep_spec_adaptiveRun hθ hθ1 hδ hH₀ ha hs (hm.trans_le hpn)
    rw [adaptiveRun_succ, proposal_adaptiveTransition_of_lt hs]
    refine le_min (hm₀.trans hH₀) (hP n _ (le_acceptedStep_adaptiveRun hθ hθ1 hm hmδ hH₀ ha hs hpn
      hn) ?_ (acceptedStep_le_sub hθ.le hθ1.le hs.le) (hstep ▸ hk.indicator_le))
    exact (acceptedStep_le_firstTrial hθ.le hθ1.le
      (AdaptiveState.firstTrial_nonneg (hm.le.trans hpn) hs.le)).trans
      ((AdaptiveState.firstTrial_le_proposal _ _).trans (adaptiveRun_proposal_le hH₀ n))

/-- Under the hypotheses of {name}`TauCeti.le_adaptiveRun_proposal`, at every state of the run
before the final time the geometric rejection loop terminates: the accepted step is the first
accepted trial $`\theta^k \cdot \operatorname{firstTrial}(s, T)`, every earlier trial being
rejected. -/
theorem exists_firstAccepted_adaptiveRun (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m)
    (hm₀ : m ≤ s₀.proposal) (hmδ : m ≤ θ * δ) (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hP : ∀ n h, m ≤ h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      m ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (n : ℕ) (hn : (adaptiveRun Φ w P θ T Hmax s₀ n).time < T) :
    ∃ k, FirstAccepted (w (adaptiveRun Φ w P θ T Hmax s₀ n).time
        (adaptiveRun Φ w P θ T Hmax s₀ n).value) 1 θ
        ((adaptiveRun Φ w P θ T Hmax s₀ n).firstTrial T) k ∧
      acceptedStep w θ T (adaptiveRun Φ w P θ T Hmax s₀ n) =
        θ ^ k * (adaptiveRun Φ w P θ T Hmax s₀ n).firstTrial T :=
  acceptedStep_spec_adaptiveRun hθ hθ1 (pos_of_mul_pos_right (hm.trans_le hmδ) hθ.le) hH₀ ha hn
    (hm.trans_le (le_adaptiveRun_proposal hθ hθ1 hm hm₀ hmδ hH₀ ha hP n hn))

/-! # Finite progress -/

/-- Under the hypotheses of {name}`TauCeti.le_adaptiveRun_proposal`, every accepted step of the run
that does not end at the final time is at least {lean}`m`. -/
theorem le_adaptiveStepSeq (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m)
    (hm₀ : m ≤ s₀.proposal) (hmδ : m ≤ θ * δ) (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hP : ∀ n h, m ≤ h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      m ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (n : ℕ) (hn : (adaptiveRun Φ w P θ T Hmax s₀ (n + 1)).time < T) :
    m ≤ adaptiveStepSeq Φ w P θ T Hmax s₀ n := by
  have hs := adaptiveRun_time_lt_of_succ hn
  rw [adaptiveStepSeq_of_lt hs]
  exact le_acceptedStep_adaptiveRun hθ hθ1 hm hmδ hH₀ ha hs
    (le_adaptiveRun_proposal hθ hθ1 hm hm₀ hmδ hH₀ ha hP n hs) hn

/-- Under the hypotheses of {name}`TauCeti.le_adaptiveRun_proposal`, after {lean}`n` accepted steps
the run has reached at least the time {lean}`min T (s₀.time + n * m)`. -/
theorem min_le_adaptiveRun_time (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m)
    (hm₀ : m ≤ s₀.proposal) (hmδ : m ≤ θ * δ) (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hP : ∀ n h, m ≤ h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      m ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (n : ℕ) : min T (s₀.time + n * m) ≤ (adaptiveRun Φ w P θ T Hmax s₀ n).time := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases lt_or_ge (adaptiveRun Φ w P θ T Hmax s₀ (n + 1)).time T with hlt | hge
    · -- Before `T`, the `n`-th state is at least `s₀.time + n * m` and the step is at least `m`.
      have hs := adaptiveRun_time_lt_of_succ hlt
      have hstep := le_adaptiveStepSeq hθ hθ1 hm hm₀ hmδ hH₀ ha hP n hlt
      have hn := (min_le_iff.mp ih).resolve_left hs.not_ge
      rw [adaptiveStepSeq_def] at hstep
      exact min_le_of_right_le (by push_cast; linarith)
    · exact min_le_of_left_le hge

/-- Finite completion of the adaptive run: under the hypotheses of
{name}`TauCeti.le_adaptiveRun_proposal` and for an initial time {lean}`s₀.time ≤ T`, the run is at
the final time {lean}`T` after {lean}`⌈(T - s₀.time) / m⌉₊` accepted steps, and stays there. -/
theorem adaptiveRun_time_eq_of_ceil_le (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m)
    (hm₀ : m ≤ s₀.proposal) (hmδ : m ≤ θ * δ) (hH₀ : s₀.proposal ≤ Hmax) (h₀ : s₀.time ≤ T)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δ →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hP : ∀ n h, m ≤ h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      m ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (hn : ⌈(T - s₀.time) / m⌉₊ ≤ n) : (adaptiveRun Φ w P θ T Hmax s₀ n).time = T := by
  refine (adaptiveRun_time_le hθ.le hθ1.le h₀ n).antisymm ?_
  have hT : T ≤ s₀.time + n * m := by
    have := (Nat.le_ceil ((T - s₀.time) / m)).trans (Nat.cast_le.mpr hn)
    rw [div_le_iff₀ hm] at this
    linarith
  simpa [min_eq_left hT] using min_le_adaptiveRun_time hθ hθ1 hm hm₀ hmδ hH₀ ha hP n

/-! # Proposal rules -/

/-- Finite completion of the adaptive run for a proposal rule bounded below linearly. Suppose
$`0 < \theta < 1`, the initial time is at most {lean}`T`,
{lean}`0 < s₀.proposal ∧ s₀.proposal ≤ Hmax`, and at every state the run reaches:

* every admissible trial $`0 < h \le \delta_a` is accepted, where {lean}`δa > 0`;
* every accepted step $`h` proposes $`P(t, u, h) \ge \kappa \cdot h`, where $`\kappa > 0`;
* every accepted step $`h \le \delta_g` proposes $`P t u h \ge h`, where {lean}`δg > 0`.

Then every accepted step that does not end at {lean}`T` is at least $`m` equal to
{lean}`min s₀.proposal (min (θ * δa) (κ * δg))` ({name}`TauCeti.le_adaptiveStepSeq`), and the run
reaches {lean}`T` after $`\lceil (T - t_0) / m \rceil_+` (with $`t_0` the time of $`s_0`) accepted
steps. -/
theorem adaptiveRun_completion {κ δa δg : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hκ : 0 < κ)
    (hδa : 0 < δa) (hδg : 0 < δg) (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal)
    (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δa →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hκP : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      κ * h ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (hgP : ∀ n h, 0 < h → h ≤ δg → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      h ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (hn : ⌈(T - s₀.time) / min s₀.proposal (min (θ * δa) (κ * δg))⌉₊ ≤ n) :
    (adaptiveRun Φ w P θ T Hmax s₀ n).time = T := by
  have hm : 0 < min s₀.proposal (min (θ * δa) (κ * δg)) := by positivity
  refine adaptiveRun_time_eq_of_ceil_le hθ hθ1 hm (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) hH₀ h₀ ha (fun n h hmh hhH hhT hw ↦ ?_) hn
  -- A step `h ≤ δg` does not shrink; a longer step proposes at least `κ * h > κ * δg ≥ m`.
  have hh : 0 < h := hm.trans_le hmh
  rcases le_or_gt h δg with hg | hg
  · exact hmh.trans (hgP n h hh hg hhH hhT hw)
  · calc min s₀.proposal (min (θ * δa) (κ * δg)) ≤ κ * δg :=
          (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ κ * h := by gcongr
      _ ≤ _ := hκP n h hh hhH hhT hw

/-- Finite completion of the adaptive run for a proposal rule that never shrinks the step, such as
the fixed growth $`P(t, u, h) = \gamma \cdot h` with $`\gamma \ge 1`. Suppose $`0 < \theta < 1`, the
initial time is at most {lean}`T`, {lean}`0 < s₀.proposal ∧ s₀.proposal ≤ Hmax`, every admissible
trial $`0 < h \le \delta_a` at a state of the run is accepted, where {lean}`δa > 0`, and every
accepted step $`h` at a state of the run proposes $`P t u h \ge h`. Then every accepted step that
does not end at {lean}`T` is at least $`m` equal to {lean}`min s₀.proposal (θ * δa)`
({name}`TauCeti.le_adaptiveStepSeq`), and the run reaches {lean}`T` after
$`\lceil (T - t_0) / m \rceil_+` (with $`t_0` the time of $`s_0`) accepted steps. -/
theorem adaptiveRun_completion_of_le_proposal {δa : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hδa : 0 < δa) (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (ha : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time → h ≤ δa →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1)
    (hP : ∀ n h, 0 < h → h ≤ Hmax → h ≤ T - (adaptiveRun Φ w P θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h ≤ 1 →
      h ≤ P (adaptiveRun Φ w P θ T Hmax s₀ n).time (adaptiveRun Φ w P θ T Hmax s₀ n).value h)
    (hn : ⌈(T - s₀.time) / min s₀.proposal (θ * δa)⌉₊ ≤ n) :
    (adaptiveRun Φ w P θ T Hmax s₀ n).time = T := by
  have hm : 0 < min s₀.proposal (θ * δa) := by positivity
  exact adaptiveRun_time_eq_of_ceil_le hθ hθ1 hm (min_le_left _ _) (min_le_right _ _) hH₀ h₀ ha
    (fun n h hmh hhH hhT hw ↦ hmh.trans (hP n h (hm.trans_le hmh) hhH hhT hw)) hn

/-! # The clipped I-controller -/

/-- Finite completion of the adaptive run with the clipped I-controller
{lean}`TauCeti.indicatorProposal w σ gmin gmax r`, which proposes $`h \cdot G(w(t, u, h))` after an
accepted step $`h`, for $`\sigma > 0`, {lean}`0 < gmin ∧ gmin ≤ gmax` and {lean}`gmax ≥ 1`. Suppose
$`0 < \theta < 1`, the initial time is at most {lean}`T`,
{lean}`0 < s₀.proposal ∧ s₀.proposal ≤ Hmax`, and at every state the run reaches, every admissible
trial $`0 < h \le \mathrm{Hmax}` satisfies the power bound $`0 \le w(t, u, h) \le C_w \cdot h^r`
with {lean}`Cw > 0` and $`r \ne 0`. Then the run reaches {lean}`T` after
$`\lceil (T - t_0) / m \rceil_+` (with $`t_0` the time of $`s_0`) accepted steps, where
$`m` is the minimum of {lean}`s₀.proposal` and
$`\min(\theta \cdot \delta_a, \mathrm{gmin} \cdot \delta_g)` with $`\delta_a = (1 / C_w)^{1 / r}`,
below which every trial is accepted, and $`\delta_g = (\sigma^r / C_w)^{1 / r}`, below which the
proposal does not shrink the step. -/
theorem indicatorRun_completion {σ gmin gmax Cw : ℝ} {r : ℕ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hσ : 0 < σ) (hgmin : 0 < gmin) (hg : gmin ≤ gmax) (hgmax : 1 ≤ gmax) (hr : r ≠ 0)
    (hCw : 0 < Cw) (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (hw₀ : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time →
      0 ≤ w (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time
        (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).value h)
    (hwC : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time
        (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).value h ≤
        Cw * h ^ r)
    (hn : ⌈(T - s₀.time) / min s₀.proposal
      (min (θ * (1 / Cw) ^ (r : ℝ)⁻¹) (gmin * (σ ^ r / Cw) ^ (r : ℝ)⁻¹))⌉₊ ≤ n) :
    (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time = T :=
  adaptiveRun_completion hθ hθ1 hgmin (by positivity) (by positivity) h₀ hp₀ hH₀
    (fun n h hh hhH hhT hhδ ↦ (hwC n h hh hhH hhT).trans <| (le_div_iff₀' hCw).mp <|
      (pow_le_pow_left₀ hh.le hhδ r).trans_eq (Real.rpow_inv_natCast_pow (by positivity) hr))
    (fun _ h hh _ _ _ ↦ mul_le_indicatorProposal w σ r _ _ hh.le hg)
    (fun n h hh hhδ hhH hhT _ ↦ le_indicatorProposal gmin hh.le hσ hgmax hr (hw₀ n h hh hhH hhT)
      ((hwC n h hh hhH hhT).trans <| (le_div_iff₀' hCw).mp <|
        (pow_le_pow_left₀ hh.le hhδ r).trans_eq (Real.rpow_inv_natCast_pow (by positivity) hr)))
    hn

/-- Finite completion of the adaptive run with the clipped I-controller
{lean}`TauCeti.indicatorProposal w σ gmin gmax r` for a vanishing indicator. Suppose
$`0 < \theta < 1`, {lean}`gmax ≥ 1`, the initial time is at most {lean}`T`,
{lean}`0 < s₀.proposal ∧ s₀.proposal ≤ Hmax`, and $`w(t, u, h) = 0` for every admissible trial
$`0 < h \le \mathrm{Hmax}` at every state the run reaches. Then every trial is accepted and proposes
the maximal growth $`\mathrm{gmax} \cdot h`, and the run reaches {lean}`T` after
{lean}`⌈(T - s₀.time) / s₀.proposal⌉₊` accepted steps. -/
theorem indicatorRun_completion_of_eq_zero {σ gmin gmax : ℝ} {r : ℕ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hgmax : 1 ≤ gmax) (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (hw : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time
        (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).value h = 0)
    (hn : ⌈(T - s₀.time) / s₀.proposal⌉₊ ≤ n) :
    (adaptiveRun Φ w (indicatorProposal w σ gmin gmax r) θ T Hmax s₀ n).time = T := by
  refine adaptiveRun_time_eq_of_ceil_le (δ := s₀.proposal / θ) hθ hθ1 hp₀ le_rfl
    (mul_div_cancel₀ _ hθ.ne').ge hH₀ h₀
    (fun n h hh hhH hhT _ ↦ (hw n h hh hhH hhT).trans_le zero_le_one)
    (fun n h hmh hhH hhT _ ↦ ?_) hn
  rw [indicatorProposal_def, hw n h (hp₀.trans_le hmh) hhH hhT, proposalFactor_zero]
  exact hmh.trans (le_mul_of_one_le_right (hp₀.le.trans hmh) hgmax)

end TauCeti
