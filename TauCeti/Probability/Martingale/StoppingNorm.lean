/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Martingale.OptionalStopping
public import TauCeti.Probability.Martingale.OnCover.Stopping
public import TauCeti.Probability.Process.TwoSidedStopping
import TauCeti.Probability.Martingale.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm bounds for bounded optional sampling

For a Banach-valued martingale on a σ-finite filtration indexed by a first-countable linear order,
optional sampling at a countable-range stopping time between two constants contracts every $`L^p`
seminorm, $`1 \le p \le \infty`. The deterministic lower bound makes the stopping σ-algebra
σ-finite, so the stopped value is a conditional expectation of the terminal value.

For $`\mathbb{N}`-indexed time, stopping a Banach-valued martingale at any stopping time capped at
$`n` does not increase its $`L^1` norm at time $`n`
({forward}`MeasureTheory.Martingale.integral_norm_stoppedValue_min_le`); here the stopping time need
not have countable range or a lower bound, and the filtration need only be σ-finite.

On a countable time order no lower bound is needed: sampling a martingale on a cover at any
stopping time bounded above contracts $`L^p`, and stopping or starting costs at most a factor two
({name}`TauCeti.MartingaleOnCover.eLpNorm_stoppedValue_le` and the lemmas after it).

The same holds for martingales on a cover and two-sided stopping times, which may also equal
$`-\infty` ({name}`TauCeti.IsTwoSidedStoppingTime`), and the stopped path
$`\operatorname{stoppedPath}(\tau, u, f)`, provided the value $`u` used on $`\{\tau = \bot\}` is the
a.e. limit of the martingale at $`-\infty` there
({forward}`TauCeti.MartingaleOnCover.eLpNorm_stoppedPath_le`): clamp $`\tau` below at a
deterministic time $`a` and let $`a \to -\infty`, by Fatou. The difference of two stopped paths
costs at most twice the terminal seminorm
({forward}`TauCeti.MartingaleOnCover.eLpNorm_stoppedPath_sub_stoppedPath_le`); this covers starting
a martingale, or a stopped martingale, at a stopping time
({forward}`TauCeti.MartingaleOnCover.eLpNorm_sub_stoppedPath_le`,
{forward}`TauCeti.MartingaleOnCover.eLpNorm_stoppedPath_sub_stoppedPath_stoppedPath_le`), and the
two times need not be ordered. For integrable martingales use
{name}`MeasureTheory.Martingale.martingaleOnCover`. A stopping time $`\sigma` with values in
{forward_lean}`WithTop ι` is the two-sided stopping time $`\omega \mapsto \sigma(\omega)`, read in
$`\operatorname{WithBot}(\operatorname{WithTop}(\iota))`
({name}`TauCeti.isTwoSidedStoppingTime_coe_iff`), whose stopped path is
$`\operatorname{stoppedProcess}(f, \sigma)` ({name}`TauCeti.stoppedPath_coe`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_,
  Volume I, §3.1, in particular Proposition 3.1.14.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace MeasureTheory

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] [Nonempty ι] {ℱ : Filtration ι m}
  [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → E} {τ : Ω → WithTop ι}

/-- For a stopping time with countable range between constants $`a \le \tau \le b` on a linearly
ordered time set, the stopped value has $`L^p` seminorm at most that of {lean}`f b`, for
$`1 \le p \le \infty`. The deterministic lower bound ensures σ-finiteness of the stopping σ-algebra.
-/
theorem Martingale.eLpNorm_stoppedValue_le_of_bounds (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {a b : ι}
    (ha : ∀ ω, (a : WithTop ι) ≤ τ ω) (hb : ∀ ω, τ ω ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (stoppedValue f τ) p μ ≤ eLpNorm (f b) p μ := by
  have : SigmaFinite (μ.trim (hτ.measurableSpace_le_of_le hb)) :=
    sigmaFiniteTrim_mono (hτ.measurableSpace_le_of_le hb)
      (hτ.le_measurableSpace_of_const_le ha)
  rw [eLpNorm_congr_ae
    (hf.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hb hc)]
  exact eLpNorm_condExp_le_eLpNorm _ hp

end MeasureTheory

namespace TauCeti.MartingaleOnCover

variable {ι : Type*} [LinearOrder ι] [Countable ι] {ℱ : Filtration ι m}
  [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → E} {u : Ω → E} {τ σ : Ω → WithBot (WithTop ι)}
  {s t : ι} {p : ℝ≥0∞}

/-- On a countable linear order, stopping a martingale on a cover at a two-sided stopping time
contracts every $`L^p` seminorm, $`1 \le p \le \infty`, provided the value {lean}`u` used on
$`\{\tau = \bot\}` is the a.e. limit of the martingale at $`-\infty` there. The measure may be
infinite. -/
theorem eLpNorm_stoppedPath_le (hf : MartingaleOnCover f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (hst : s ≤ t)
    (hp : 1 ≤ p) : eLpNorm (stoppedPath τ u f s) p μ ≤ eLpNorm (f t) p μ := by
  have : Nonempty ι := ⟨s⟩
  exact Lp.eLpNorm_le_of_ae_tendsto (u := atBot)
    (.of_forall fun a ↦ hf.eLpNorm_stoppedProcess_le
      (hτ.isStoppingTime_max_unbotD a) hst hp)
    (fun a ↦ ((hf.stronglyAdapted.stoppedProcess_max_unbotD hτ (to_countable _) a s).mono
      (ℱ.le s)).aestronglyMeasurable)
    (hf.stronglyAdapted.aestronglyMeasurable_stoppedPath hτ (to_countable _) hu s)
    (hu.mono fun _ hω ↦ tendsto_stoppedProcess_max_unbotD s hω)

/-- A terminal $`L^p` bound gives $`L^p` membership of the path stopped at a two-sided stopping time
at every earlier time, $`1 \le p \le \infty`, provided the value {lean}`u` used on
$`\{\tau = \bot\}` is the a.e. limit of the martingale at $`-\infty` there. -/
theorem memLp_stoppedPath (hf : MartingaleOnCover f ℱ μ) (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (hst : s ≤ t)
    (hp : 1 ≤ p) (hft : MemLp (f t) p μ) : MemLp (stoppedPath τ u f s) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    ((hf.eLpNorm_stoppedPath_le hτ hu hst hp).trans_lt hft.eLpNorm_lt_top)

/-- The difference of two stopped paths of a martingale on a cover, indexed by a countable linear
order, has $`L^p` seminorm at most twice the terminal seminorm, $`1 \le p \le \infty`, provided the
value {lean}`u` used on $`\{\tau = \bot\} \cup \{\sigma = \bot\}` is the a.e. limit of the
martingale at $`-\infty` there. The two times need not be ordered. -/
theorem eLpNorm_stoppedPath_sub_stoppedPath_le (hf : MartingaleOnCover f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ ∨ σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω)))
    (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedPath τ u f s - stoppedPath σ u f s) p μ ≤ 2 * eLpNorm (f t) p μ :=
  calc
    eLpNorm (stoppedPath τ u f s - stoppedPath σ u f s) p μ
        ≤ eLpNorm (stoppedPath τ u f s) p μ + eLpNorm (stoppedPath σ u f s) p μ :=
      eLpNorm_sub_le hp
    _ ≤ eLpNorm (f t) p μ + eLpNorm (f t) p μ :=
      add_le_add (hf.eLpNorm_stoppedPath_le hτ (hu.mono fun _ h h' ↦ h (.inl h')) hst hp)
        (hf.eLpNorm_stoppedPath_le hσ (hu.mono fun _ h h' ↦ h (.inr h')) hst hp)
    _ = 2 * eLpNorm (f t) p μ := (two_mul _).symm

/-- On a countable linear order, starting a martingale on a cover at a two-sided stopping time costs
at most twice its terminal $`L^p` seminorm, $`1 \le p \le \infty`, provided the value {lean}`u` used
on $`\{\sigma = \bot\}` is the a.e. limit of the martingale at $`-\infty` there. -/
theorem eLpNorm_sub_stoppedPath_le (hf : MartingaleOnCover f ℱ μ)
    (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (hst : s ≤ t)
    (hp : 1 ≤ p) : eLpNorm (f s - stoppedPath σ u f s) p μ ≤ 2 * eLpNorm (f t) p μ := by
  -- Stopping at the constant time `s` leaves the value at time `s` unchanged.
  have hs : stoppedPath (fun _ ↦ ((s : WithTop ι) : WithBot (WithTop ι))) u f s = f s :=
    funext fun _ ↦ stoppedPath_of_le le_rfl
  simpa only [hs] using hf.eLpNorm_stoppedPath_sub_stoppedPath_le
    (isTwoSidedStoppingTime_const ℱ ((s : WithTop ι) : WithBot (WithTop ι))) hσ
    (hu.mono fun _ h h' ↦ h (h'.resolve_left WithBot.coe_ne_bot)) hst hp

/-- Starting a stopped path of a martingale indexed by a countable linear order at a second
two-sided stopping time costs at most twice the original terminal $`L^p` seminorm,
$`1 \le p \le \infty`, provided the value {lean}`u` used on
$`\{\tau = \bot\} \cup \{\sigma = \bot\}` is the a.e. limit of the martingale at $`-\infty` there.
The two times need not be ordered. -/
theorem eLpNorm_stoppedPath_sub_stoppedPath_stoppedPath_le (hf : MartingaleOnCover f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ ∨ σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω)))
    (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedPath τ u f s - stoppedPath σ u (stoppedPath τ u f) s) p μ ≤
      2 * eLpNorm (f t) p μ := by
  rw [stoppedPath_stoppedPath]
  exact hf.eLpNorm_stoppedPath_sub_stoppedPath_le hτ (hσ.min hτ)
    (hu.mono fun _ h h' ↦ h (h'.elim .inl fun h'' ↦ (min_eq_bot.1 h'').symm)) hst hp

end TauCeti.MartingaleOnCover

namespace MeasureTheory

variable {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → E} {τ : Ω → WithTop ℕ}

/-- For a σ-finite filtration, stopping a Banach-valued martingale {lean}`f` at a stopping time
{lean}`τ` capped at {lean}`n` does not increase the $`L^1` norm at time {lean}`n`:
$`\int \|f_{\tau \wedge n}\| \le \int \|f_n\|`. -/
theorem Martingale.integral_norm_stoppedValue_min_le (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω, ‖stoppedValue f (fun ω ↦ min (τ ω) n) ω‖ ∂μ ≤ ∫ ω, ‖f n ω‖ ∂μ := by
  have key := hf.norm.expected_stoppedValue_mono (hτ.min_const n) (isStoppingTime_const ℱ n)
    (fun ω ↦ min_le_right _ _) (N := n) fun _ ↦ le_rfl
  rwa [stoppedValue_const, stoppedValue_norm] at key

end MeasureTheory
