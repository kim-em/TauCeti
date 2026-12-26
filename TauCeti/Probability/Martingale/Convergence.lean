/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Convergence
-- Non-public: `AntitoneLimit` supplies the a.e.-limit-existence lemma, and the generic
-- `AEStronglyMeasurable` / `ConditionalExpectation` helpers the `⨅`-measurability and L¹-continuity
-- steps, `DominatedConvergence` the cut-off step on a σ-finite tail, and `AtTopBot.Group` the
-- passage from `ℤ` to `ℕ` time — all used only in proofs, so they are not re-exported through the
-- flagship path.
import TauCeti.Probability.Martingale.AntitoneLimit
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import scripts.DocRoles

set_option doc.verso true

/-!
# Martingale convergence theorems

Lévy's downward theorem for conditional expectations along a decreasing filtration, the $`L^p`
forms of Lévy's upward and downward theorems for functions with values in a real Banach space, and
the almost everywhere form of Lévy's upward theorem for such functions on filtrations on whose
levels the measure is σ-finite.

This is the flagship of the reverse-martingale infrastructure: the finite-horizon reversal
({module}`TauCeti.Probability.Martingale.Reverse`), the pathwise crossing adapters
({module}`TauCeti.Probability.Martingale.Crossings.Pathwise` and
{module}`TauCeti.Probability.Martingale.Crossings.TimeReversal`), the reverse-martingale upcrossing
bound ({module}`TauCeti.Probability.Martingale.Crossings.Bounds`), and the antitone-limit
existence result ({module}`TauCeti.Probability.Martingale.AntitoneLimit`) all feed into
{forward (full := MeasureTheory.tendsto_ae_condExp_iInf)}`tendsto_ae_condExp_iInf`.

## Main results

- {forward (full := MeasureTheory.tendsto_ae_condExp_iInf)}`tendsto_ae_condExp_iInf`: Lévy's
  downward theorem — for antitone $`\mathbb{F}` such that $`\mu` is σ-finite on the tail σ-algebra
  $`\inf_n \mathbb{F} n`, the sequence $`\mu[f | \mathbb{F} n]` converges a.e. to
  $`\mu[f | \inf_n \mathbb{F} n]` (the reverse-martingale limit), spelled in the Mathlib
  convergence-API grammar (conclusion-first). The measure itself may be infinite.
- {forward (full := MeasureTheory.tendsto_eLpNorm_condExp_iInf)}`tendsto_eLpNorm_condExp_iInf`: the
  L¹ form of the same theorem — the convergence also holds in $`L^1`, i.e.
  $`\operatorname{eLpNorm}(\mu[f | \mathbb{F} n] - \mu[f | \inf_n \mathbb{F} n], 1, \mu) \to 0`, the
  form most downstream analytic uses want; it mirrors Mathlib's upward
  {name}`MeasureTheory.tendsto_eLpNorm_condExp`.
- {forward (full := MeasureTheory.MemLp.tendsto_eLpNorm_condExp_iInf)}`MemLp.tendsto_eLpNorm_condExp_iInf`:
  the $`L^p` form — for $`f \in L^p` with values in a real Banach space and $`1 \le p < \infty`, the
  convergence holds in $`L^p`, again under σ-finiteness of the tail σ-algebra only.
- {forward (full := MeasureTheory.Martingale.ae_tendsto_condExp_iInf)}`Martingale.ae_tendsto_condExp_iInf`
  and
  {forward (full := MeasureTheory.Martingale.tendsto_eLpNorm_sub_condExp_iInf)}`Martingale.tendsto_eLpNorm_sub_condExp_iInf`:
  the backward convergence of a martingale indexed by $`\mathbb{Z}` as time tends to $`-\infty`,
  almost everywhere for real martingales and in $`L^p`, $`1 \le p < \infty`, for martingales with
  values in a real Banach space. The limit is the conditional expectation of any level on the tail
  σ-algebra $`\inf_j F j`.
- {forward (full := MeasureTheory.MemLp.tendsto_eLpNorm_condExp)}`MemLp.tendsto_eLpNorm_condExp`:
  Lévy's upward theorem in $`L^p` — for a filtration $`\mathcal{F}` and $`f \in L^p` with values in
  a real Banach space and $`p < \infty`, $`\mu[f | \mathcal{F} n]` converges in $`L^p` to
  $`\mu[f | \sup_n \mathcal{F} n]`, upgrading Mathlib's real $`L^1` form
  {name}`MeasureTheory.tendsto_eLpNorm_condExp`. Both $`L^p` forms reduce to the real $`L^1` forms
  by approximating $`f` with simple functions.
- {forward (full := MeasureTheory.tendsto_ae_condExp_iSup)}`tendsto_ae_condExp_iSup`: Lévy's upward
  theorem almost everywhere — for a filtration $`\mathcal{F}` on whose levels $`\mu` is σ-finite and
  every $`f` with values in a real Banach space, $`\mu[f | \mathcal{F} n]` converges almost
  everywhere to $`\mu[f | \sup_n \mathcal{F} n]`, upgrading Mathlib's real, finite-measure
  {name}`MeasureTheory.tendsto_ae_condExp`.
- {forward (full := MeasureTheory.tendsto_ae_condExp_of_tendsto)}`tendsto_ae_condExp_of_tendsto`:
  the almost everywhere analogue of the reduction below — if $`\mu[g | \mathbb{F} n] \to \mu[g | m]`
  almost everywhere for every real $`g`, then the same holds for every $`f` with values in a real
  Banach space. Conditional Jensen bounds the error of a simple approximation $`g` by
  $`\mu[\|f - g\| | \mathbb{F} n]`, to which the real hypothesis applies.
- {forward (full := MeasureTheory.MemLp.tendsto_eLpNorm_condExp_of_tendsto)}`MemLp.tendsto_eLpNorm_condExp_of_tendsto`:
  this common reduction, for any sequence of sub-σ-algebras $`\mathbb{F} n` and limit $`m` — if
  $`\mu[g | \mathbb{F} n] \to \mu[g | m]` in $`L^1` for every real $`g`, then
  $`\mu[f | \mathbb{F} n] \to \mu[f | m]` in $`L^p` for every $`f \in L^p` with values in a real
  Banach space and $`p < \infty`. An indicator $`𝟙_s c` reduces to the real indicator of $`s`, and
  its bounded step
  {forward (full := MeasureTheory.tendsto_eLpNorm_condExp_of_ae_bdd)}`tendsto_eLpNorm_condExp_of_ae_bdd`
  upgrades $`L^1` convergence to $`L^p` convergence, for $`p < \infty`, for an essentially bounded
  real function.
- {forward (full := MeasureTheory.tendsto_ae_condExp_iSup_int)}`tendsto_ae_condExp_iSup_int` and
  {forward (full := MeasureTheory.MemLp.tendsto_eLpNorm_condExp_int)}`MemLp.tendsto_eLpNorm_condExp_int`:
  the almost everywhere and $`L^p` forms of Lévy's upward theorem for a filtration $`\mathcal{F}`
  indexed by $`\mathbb{Z}`, as $`j \to +\infty`.
- {forward (full := MeasureTheory.exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf)}`exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf`:
  asymptotic independence along a decreasing filtration with $`\mu`-trivial intersection — for a
  measurable $`A` and $`\varepsilon > 0`, some $`n` has
  $`|\mu(A \cap B) - \mu(A) \mu(B)| \le \varepsilon` for every $`\mathbb{F} n`-measurable $`B`.
- {forward (full := MeasureTheory.measure_inter_eq_mul_of_forall_zero_or_one_iInf)}`measure_inter_eq_mul_of_forall_zero_or_one_iInf`:
  factorization along a decreasing filtration with $`\mu`-trivial intersection — if $`B' n` is
  $`\mathbb{F} n`-measurable with $`\mu (B' n)` and $`\mu (A \cap B' n)` independent of $`n`, then
  $`\mu(A \cap B) = \mu(A) \cdot \mu(B)`.
- {forward (full := MeasureTheory.condExp_inter_ae_eq_mul_iInf)}`condExp_inter_ae_eq_mul_iInf`: the
  conditional form of this factorization, for an arbitrary tail — if the tail-conditional
  expectations of the indicators of $`B' n` and $`A \cap B' n` do not depend on $`n`, then the
  corresponding conditional expectations for $`A` and $`B` factorize.

## References

* Kallenberg, _Probabilistic Symmetries and Invariance Principles_ (2005), Section 1
* Durrett, _Probability: Theory and Examples_ (2019), Section 5.5
* Williams, _Probability with Martingales_ (1991), Theorem 12.12
* Hytönen, van Neerven, Veraar, Weis, _Analysis in Banach Spaces, Volume I_ (2016), Section 3.3

The downward theorems are adapted from
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability)
({module}`Mathlib.Probability.Martingale.Convergence`, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22)).
The filtration factorization adapts the private Lévy-downward factorization step of
[Graphon/RelRestrictionIndependence.lean](https://github.com/cameronfreer/graphon/blob/175911f9d2e053f2a33d966658dfce0e4ae2811d/Graphon/RelRestrictionIndependence.lean)
in [cameronfreer/graphon](https://github.com/cameronfreer/graphon) (Apache 2.0) at commit
[175911f9d2e053f2a33d966658dfce0e4ae2811d](https://github.com/cameronfreer/graphon/commit/175911f9d2e053f2a33d966658dfce0e4ae2811d).
-/

public section

noncomputable section

open MeasureTheory Filter

open scoped Topology ENNReal ProbabilityTheory

open TauCeti.MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- *Identification of the reverse-martingale limit.* If $`\mu[f | \mathbb{F} n]` converges to
{lean}`Xlim` both almost everywhere and in $`L^1`, along an antitone filtration, then {lean}`Xlim`
is the conditional expectation of {lean}`f` on the tail σ-algebra {lean}`⨅ n, 𝔽 n`.

The proof uses the a.e. convergence to make {lean}`Xlim` measurable for {lean}`⨅ n, 𝔽 n`, and the
$`L^1` convergence to transport the tower property
{lean}`∀ n, μ[μ[f | 𝔽 n] | ⨅ n, 𝔽 n] =ᵐ[μ] μ[f | ⨅ n, 𝔽 n]` to the limit. -/
private lemma condExp_iInf_ae_eq_of_tendsto_ae_of_tendsto_eLpNorm
    [IsFiniteMeasure μ] {𝔽 : ℕ → MeasurableSpace Ω} {f Xlim : Ω → ℝ} (h_filtration : Antitone 𝔽)
    (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω)) (hXlimint : Integrable Xlim μ)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (Xlim ω)))
    (hL1_conv : Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - Xlim) 1 μ) atTop (𝓝 0)) :
    μ[f | ⨅ n, 𝔽 n] =ᵐ[μ] Xlim := by
  -- Antitonicity upgrades measurability at index `0` to every index.
  have h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω) :=
    fun n => (h_filtration (Nat.zero_le n)).trans h_le0
  -- `Xlim` is `AEStronglyMeasurable[⨅ n, 𝔽 n]` (a.e. limit of `𝔽 n`-strongly-measurable functions).
  have hXlim_iInf_meas : AEStronglyMeasurable[⨅ n, 𝔽 n] Xlim μ :=
    aestronglyMeasurable_iInf_of_tendsto_ae_antitone h_filtration
      (fun n => stronglyMeasurable_condExp.aestronglyMeasurable) h_tendsto
  -- We work with the raw `⨅ n, 𝔽 n` rather than a `set` alias: a local of type
  -- `MeasurableSpace Ω` shadows the ambient σ-algebra during the instance synthesis triggered by
  -- the L¹-continuity call below.
  have h_tower : ∀ n, μ[μ[f | 𝔽 n] | ⨅ n, 𝔽 n] =ᵐ[μ] μ[f | ⨅ n, 𝔽 n] :=
    fun n => condExp_condExp_of_le (iInf_le 𝔽 n) (h_le n)
  have hiInf_le : (⨅ n, 𝔽 n) ≤ (inferInstance : MeasurableSpace Ω) :=
    le_trans (iInf_le 𝔽 0) (h_le 0)
  have hL1_conv' : Tendsto (fun n => eLpNorm (Xlim - μ[f | 𝔽 n]) 1 μ) atTop (𝓝 0) := by
    simpa [eLpNorm_sub_comm] using hL1_conv
  -- L¹-continuity of conditional expectation carries the tower property to the limit.
  have hCE_eqY : μ[Xlim | ⨅ n, 𝔽 n] =ᵐ[μ] μ[f | ⨅ n, 𝔽 n] :=
    condExp_ae_eq_of_forall_condExp_ae_eq_of_tendsto_eLpNorm hXlimint
      (fun _ => integrable_condExp) h_tower hL1_conv'
  have hXlim_condExp_self : μ[Xlim | ⨅ n, 𝔽 n] =ᵐ[μ] Xlim :=
    condExp_of_aestronglyMeasurable' hiInf_le hXlim_iInf_meas hXlimint
  exact hCE_eqY.symm.trans hXlim_condExp_self

/-- Lévy's downward theorem, proving the almost-everywhere and $`L^1` forms together.

The $`L^1` convergence is not an afterthought of the a.e. convergence: the Vitali step that upgrades
a.e. convergence of the uniformly integrable family $`\mu[f | \mathbb{F}_n]` to $`L^1` convergence
is what identifies the a.e. limit as $`\mu[f | \inf_n \mathbb{F}_n]` in the first place. Proving the
two conclusions in one pass avoids running that step twice. This is the finite-measure case; the
public {forward}`tendsto_ae_condExp_iInf` and {forward}`tendsto_eLpNorm_condExp_iInf` extend its two
conclusions to a measure that is σ-finite on the tail σ-algebra by restricting to tail sets of
finite measure. -/
private theorem tendsto_ae_and_eLpNorm_condExp_iInf [IsFiniteMeasure μ] {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω)) (f : Ω → ℝ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω)
        atTop
        (𝓝 (μ[f | ⨅ n, 𝔽 n] ω))) ∧
      Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ) atTop (𝓝 0) := by
  classical
  -- No integrability hypothesis is needed: `condExp` vanishes on non-integrable arguments, so
  -- every term of both sequences is `0` and both conclusions are trivial there.
  by_cases h_f_int : Integrable f μ
  swap
  · simp [condExp_of_not_integrable h_f_int]
  -- Only `𝔽 0 ≤ m₀` is assumed; antitonicity upgrades it to `𝔽 n ≤ m₀` for every `n`.
  have h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω) :=
    fun n => (h_filtration (Nat.zero_le n)).trans h_le0
  -- We follow the upcrossing-inequality route rather than reindexing by `ℕᵒᵈ`: for antitone `𝔽`,
  -- `⨆ i : ℕᵒᵈ, 𝔽 i.ofDual = 𝔽 0`, so dualising and applying Lévy's *upward* theorem would converge
  -- to the wrong limit `μ[f | 𝔽 0]` instead of `μ[f | ⨅ n, 𝔽 n]`.
  -- 1) A.s. limit `Xlim` exists (upcrossing bounds on the time-reversed martingales).
  obtain ⟨Xlim, hXlimint, h_tendsto⟩ :=
    exists_integrable_tendsto_ae_condExp_of_antitone (μ := μ) h_filtration h_le f h_f_int
  -- 2) Uniform integrability upgrades a.e. convergence to `L¹` convergence (Vitali).
  have hUI : UniformIntegrable (fun n => μ[f | 𝔽 n]) 1 μ := h_f_int.uniformIntegrable_condExp h_le
  have hL1_conv : Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - Xlim) 1 μ) atTop (𝓝 0) := by
    apply tendsto_Lp_finite_of_tendsto_ae (hp := le_refl 1) (hp' := ENNReal.one_ne_top)
    · intro n; exact integrable_condExp.aestronglyMeasurable
    · exact memLp_one_iff_integrable.2 hXlimint
    · exact hUI.unifIntegrable
    · exact h_tendsto
  -- 3) Identify the a.e. limit as the conditional expectation on the tail σ-algebra.
  have hXlim_eq : μ[f | ⨅ n, 𝔽 n] =ᵐ[μ] Xlim :=
    condExp_iInf_ae_eq_of_tendsto_ae_of_tendsto_eLpNorm h_filtration h_le0 hXlimint
      h_tendsto hL1_conv
  refine ⟨?_, ?_⟩
  · -- Combine `h_tendsto : μ[f | 𝔽 n] → Xlim` with `hXlim_eq : μ[f | ⨅ n, 𝔽 n] =ᵐ Xlim`.
    filter_upwards [h_tendsto, hXlim_eq] with ω h_tend h_eq
    rw [h_eq]
    exact h_tend
  · -- Transport the L¹ convergence `μ[f | 𝔽 n] → Xlim` along `hXlim_eq`.
    have h_eLp : ∀ n, eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ
        = eLpNorm (μ[f | 𝔽 n] - Xlim) 1 μ := fun n =>
      eLpNorm_congr_ae (by filter_upwards [hXlim_eq] with ω h_eq using by simp [h_eq])
    simpa only [h_eLp] using hL1_conv

/-- *Localization to a tail set.* On a set {lean}`s` of the tail σ-algebra $`\inf_n \mathbb{F}_n` of
a decreasing filtration on which {lean}`μ` is σ-finite, the conditional expectations for {lean}`μ`
on every level $`\mathbb{F}_n` and on the tail agree almost everywhere on {lean}`s` with those for
the restriction {lean}`μ.restrict s`. -/
private lemma condExp_restrict_ae_eq_restrict_of_antitone {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E}
    (hfi : Integrable f μ) {s : Set Ω} (hs : MeasurableSet[⨅ n, 𝔽 n] s) :
    (∀ n, (μ.restrict s)[f | 𝔽 n] =ᵐ[μ.restrict s] μ[f | 𝔽 n]) ∧
      (μ.restrict s)[f | ⨅ n, 𝔽 n] =ᵐ[μ.restrict s] μ[f | ⨅ n, 𝔽 n] := by
  have h_le (n : ℕ) : 𝔽 n ≤ mΩ := (h_filtration (Nat.zero_le n)).trans h_le0
  have (n : ℕ) : SigmaFinite (μ.trim (h_le n)) := sigmaFiniteTrim_mono (h_le n) (iInf_le 𝔽 n)
  exact ⟨fun n => condExp_restrict_ae_eq_restrict (h_le n) (iInf_le 𝔽 n _ hs) hfi,
    condExp_restrict_ae_eq_restrict _ hs hfi⟩

/-- *Conditional expectation converges along a decreasing filtration (Lévy's downward theorem).*

For a decreasing filtration $`\mathbb{F}_n` such that {lean}`μ` is σ-finite on the tail σ-algebra
$`\inf_n \mathbb{F}_n`, the sequence $`\mu[f | \mathbb{F}_n]` converges almost everywhere to
$`\mu[f | \inf_n \mathbb{F}_n]` — the reverse-martingale (Lévy downward) limit. The measure
{lean}`μ` itself may be infinite; a finite measure is σ-finite on every sub-σ-algebra. As in
Mathlib's upward {name}`MeasureTheory.tendsto_ae_condExp`, no integrability hypothesis is needed:
{name}`condExp` vanishes on non-integrable arguments, so the statement is trivial there. -/
theorem tendsto_ae_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω} (h_filtration : Antitone 𝔽)
    (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))] (f : Ω → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => μ[f | 𝔽 n] ω)
      atTop
      (𝓝 (μ[f | ⨅ n, 𝔽 n] ω)) := by
  by_cases hfi : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hfi]
    exact ae_of_all _ fun _ => tendsto_const_nhds
  have hle : ⨅ n, 𝔽 n ≤ mΩ := (iInf_le 𝔽 0).trans h_le0
  -- Cover the space by tail sets of finite measure. On each of them, the conditional expectations
  -- for `μ` are those for the finite restriction of `μ`, to which the finite case applies.
  set S := spanningSets (μ.trim hle)
  have hS (i : ℕ) : MeasurableSet[⨅ n, 𝔽 n] (S i) := measurableSet_spanningSets _ i
  suffices h : ∀ᵐ ω ∂μ.restrict (⋃ i, S i),
      Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (μ[f | ⨅ n, 𝔽 n] ω)) by
    rwa [iUnion_spanningSets, Measure.restrict_univ] at h
  refine (ae_restrict_iUnion_iff _ _).2 fun i => ?_
  obtain ⟨hn, hlim⟩ := condExp_restrict_ae_eq_restrict_of_antitone h_filtration h_le0 hfi (hS i)
  filter_upwards [(tendsto_ae_and_eLpNorm_condExp_iInf (μ := μ.restrict (S i)) h_filtration
      h_le0 f).1, ae_all_iff.2 hn, hlim] with ω hω hn hlim
  simpa only [← hn, ← hlim] using hω

/-- $`L^p` convergence of the conditional expectations of an essentially bounded function, for
$`p < \infty`, given their convergence in $`L^1`. -/
theorem tendsto_eLpNorm_condExp_of_ae_bdd [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω} {p : ℝ≥0∞} (hp' : p ≠ ∞)
    {g : Ω → ℝ} {R : ℝ} (hR : ∀ᵐ ω ∂μ, |g ω| ≤ R)
    (h_L1 : Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) p μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  rcases le_total p 1 with hp1 | hp
  · exact tendsto_eLpNorm_of_tendsto_eLpNorm_one hp1 h_L1
  -- The conditional expectations of `g` inherit its essential bound, so they are uniformly
  -- integrable in `Lᵖ`, and Vitali's theorem upgrades the convergence in measure, which follows
  -- from the `L¹` convergence, to `Lᵖ` convergence.
  refine tendsto_Lp_finite_of_tendstoInMeasure hp hp'
    (fun _ => integrable_condExp.aestronglyMeasurable)
    (MemLp.of_bound integrable_condExp.aestronglyMeasurable R ?_) ?_
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h_L1)
  · simpa only [Real.norm_eq_abs] using ae_bdd_abs_condExp_of_ae_bdd_abs hR
  -- Above the level `R + 1` every `μ[g | 𝔽 n]` vanishes a.e., which is uniform integrability.
  refine unifIntegrable_of hp hp' (fun _ => integrable_condExp.aestronglyMeasurable)
    fun ε _ => ⟨R.toNNReal + 1, fun n => ?_⟩
  have h_zero : {ω | R.toNNReal + 1 ≤ ‖(μ[g | 𝔽 n]) ω‖₊}.indicator (μ[g | 𝔽 n]) =ᵐ[μ] 0 := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝔽 n) hR] with ω hω
    refine Set.indicator_of_notMem (fun h => ?_) _
    have h' : (R.toNNReal : ℝ) + 1 ≤ |(μ[g | 𝔽 n]) ω| := by
      simpa [← NNReal.coe_le_coe, Real.norm_eq_abs] using h
    linarith [Real.le_coe_toNNReal R]
  simp [eLpNorm_congr_ae h_zero]

/-- $`L^p` convergence of the conditional expectations of a simple function with values in a real
Banach space, for $`1 \le p < \infty`, given the $`L^1` convergence of those of every real function.
-/
private theorem tendsto_eLpNorm_condExp_simpleFunc_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (g : @SimpleFunc Ω mΩ E) :
    Tendsto (fun n => eLpNorm (μ[⇑g | 𝔽 n] - μ[⇑g | m]) p μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    -- The indicator of `s` with value `c` is the real indicator of `s` times `c`, and conditional
    -- expectation commutes with the bounded linear map `a ↦ a • c`. The real indicator is
    -- bounded, so its conditional expectations converge in `Lᵖ`.
    set φ : Ω → ℝ := s.indicator fun _ => 1
    set T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ c
    have hφ : Integrable φ μ := (integrable_const 1).indicator hs
    have hφ_bdd : ∀ᵐ ω ∂μ, |φ ω| ≤ 1 := ae_of_all _ fun ω => by
      by_cases hω : ω ∈ s <;> simp [φ, hω]
    have hTφ : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) =
        T ∘ φ := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [φ, T, hω]
    have hlim := ENNReal.Tendsto.const_mul (a := (‖c‖₊ : ℝ≥0∞))
      (tendsto_eLpNorm_condExp_of_ae_bdd hp hφ_bdd (h_L1 φ)) (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [hTφ]
    refine (eLpNorm_congr_ae ((T.comp_condExp_comm (m := 𝔽 n) hφ).symm.sub
      (T.comp_condExp_comm (m := m) hφ).symm)).le.trans ?_
    have hm : AEStronglyMeasurable (T ∘ μ[φ | 𝔽 n] - T ∘ μ[φ | m]) μ :=
      (T.continuous.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable).sub
        (T.continuous.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun ω => ?_) p).trans_eq
      (ENNReal.smul_def _ _)
    simp [T, ← sub_smul, nnNorm_smul, mul_comm]
  | @add f g _ hf hg =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hf.add hg) (fun _ => zero_le) fun n => ?_
    have hfi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) f
    have hgi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) g
    have h_split : μ[⇑(f + g) | 𝔽 n] - μ[⇑(f + g) | m] =ᵐ[μ]
        (μ[⇑f | 𝔽 n] - μ[⇑f | m]) + (μ[⇑g | 𝔽 n] - μ[⇑g | m]) := by
      rw [FunLike.coe_add]
      filter_upwards [condExp_add hfi hgi (𝔽 n), condExp_add hfi hgi m] with ω h₁ h₂
      simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
      abel
    rw [eLpNorm_congr_ae h_split]
    exact eLpNorm_add_le hp1

/-- The case $`1 \le p` of {forward}`MemLp.tendsto_eLpNorm_condExp_of_tendsto`. -/
private theorem tendsto_eLpNorm_condExp_of_tendsto_of_one_le [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- Approximate `f` by a simple function `g` up to `ε / 3`. The simple case handles `g`, and
  -- `μ[· | m]` contracts the `Lᵖ` seminorm, so `f - g` contributes at most `ε / 3` at each of the
  -- two levels.
  have hfi : Integrable f μ := hf.integrable hp1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hfg, -⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp hε3.ne'
  have hgi : Integrable g μ := SimpleFunc.integrable_of_isFiniteMeasure g
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_condExp_simpleFunc_of_tendsto h_L1 hp1 hp g) (ε / 3) hε3] with n hn
  have h_split : μ[f | 𝔽 n] - μ[f | m] =ᵐ[μ]
      (μ[⇑g | 𝔽 n] - μ[⇑g | m]) + (μ[f - ⇑g | 𝔽 n] - μ[f - ⇑g | m]) := by
    filter_upwards [condExp_sub hfi hgi (𝔽 n), condExp_sub hfi hgi m] with ω h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
    abel
  have h_fg : ∀ m' : MeasurableSpace Ω, eLpNorm (μ[f - ⇑g | m']) p μ ≤ ε / 3 := fun m' =>
    (eLpNorm_condExp_le_eLpNorm _ hp1).trans hfg.le
  calc eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ
      ≤ eLpNorm (μ[⇑g | 𝔽 n] - μ[⇑g | m]) p μ
          + (eLpNorm (μ[f - ⇑g | 𝔽 n]) p μ + eLpNorm (μ[f - ⇑g | m]) p μ) := by
        rw [eLpNorm_congr_ae h_split]
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_sub_le hp1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr <;> apply h_fg
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- $`L^p` convergence of conditional expectations from their convergence in $`L^1`: if, for every
real function $`g`, $`\mu[g | \mathbb{F} n]` converges to $`\mu[g | m]` in $`L^1`, then for a finite
exponent {lean}`p` and every $`f \in L^p` with values in a real Banach space the convergence holds
in $`L^p`. This is the common step of Lévy's upward and downward theorems in $`L^p`. -/
theorem MemLp.tendsto_eLpNorm_condExp_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ) atTop (𝓝 0) := by
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp [condExp_of_not_integrable hfi]
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- For `p ≤ 1` the `L¹` convergence suffices.
  rcases le_total p 1 with hp1 | hp1
  · exact tendsto_eLpNorm_of_tendsto_eLpNorm_one hp1
      (tendsto_eLpNorm_condExp_of_tendsto_of_one_le h_L1 le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 hfi))
  · exact tendsto_eLpNorm_condExp_of_tendsto_of_one_le h_L1 hp1 hp hf

/-- The $`L^p` form of Lévy's downward theorem on a tail set {lean}`s` of finite measure: there the
conditional expectations for {lean}`μ` agree with those for the finite measure {lean}`μ.restrict s`.
-/
private theorem tendsto_eLpNorm_indicator_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) (hfi : Integrable f μ) {s : Set Ω}
    (hs : MeasurableSet[⨅ n, 𝔽 n] s) (hμs : μ s ≠ ∞) :
    Tendsto (fun n => eLpNorm (s.indicator (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n])) p μ) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  obtain ⟨hn, hlim⟩ := condExp_restrict_ae_eq_restrict_of_antitone h_filtration h_le0 hfi hs
  refine ((hf.restrict s).tendsto_eLpNorm_condExp_of_tendsto (fun g =>
    (tendsto_ae_and_eLpNorm_condExp_iInf (μ := μ.restrict s) h_filtration h_le0 g).2)
    hp).congr fun n => ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict
    (((iInf_le 𝔽 0).trans h_le0) _ hs).nullMeasurableSet]
  exact eLpNorm_congr_ae ((hn n).sub hlim)

/-- *Conditional expectation converges in $`L^p` along a decreasing filtration (Lévy's downward
theorem, $`L^p` form).*

For a decreasing filtration $`\mathbb{F}_n` such that {lean}`μ` is σ-finite on the tail σ-algebra
$`\inf_n \mathbb{F}_n`, an exponent $`1 \le p < \infty` and $`f \in L^p` with values in a real
Banach space, the sequence $`\mu[f | \mathbb{F}_n]` converges in $`L^p` to
$`\mu[f | \inf_n \mathbb{F}_n]`. The measure {lean}`μ` itself may be infinite. For a real {lean}`f`
and $`p = 1` the integrability hypothesis is superfluous; see
{forward}`tendsto_eLpNorm_condExp_iInf`. For a finite measure and $`p < 1`, the $`L^1` convergence
gives the $`L^p` convergence through
{name}`TauCeti.MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_one`. -/
theorem MemLp.tendsto_eLpNorm_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) p μ) atTop (𝓝 0) := by
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp [condExp_of_not_integrable hfi]
  have hle : ⨅ n, 𝔽 n ≤ mΩ := (iInf_le 𝔽 0).trans h_le0
  -- Cover the space by an increasing sequence of tail sets `S i` of finite measure.
  set S := spanningSets (μ.trim hle)
  have hS (i : ℕ) : MeasurableSet[⨅ n, 𝔽 n] (S i) := measurableSet_spanningSets _ i
  have hSn (i n : ℕ) : MeasurableSet[𝔽 n] (S i) := iInf_le 𝔽 n _ (hS i)
  -- Off `S i`, conditional expectation commutes with the cut-off to the tail set `(S i)ᶜ` and
  -- contracts the `Lᵖ` seminorm, and the cut-offs of `f` tend to zero by dominated convergence.
  have htail : Tendsto (fun i => eLpNorm ((S i)ᶜ.indicator f) p μ) atTop (𝓝 0) :=
    (TauCeti.tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp hf (s := fun i => (S i)ᶜ)
      (.of_forall fun i => (hle _ (hS i)).compl.nullMeasurableSet)
      (ae_of_all _ fun ω => (eventually_mem_spanningSets (μ.trim hle) ω).mono
        fun _ h => not_not.2 h)).congr
      fun i => (eLpNorm_indicator_eq_eLpNorm_restrict (hle _ (hS i)).compl.nullMeasurableSet).symm
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨i, hi⟩ := (ENNReal.tendsto_nhds_zero.1 htail (ε / 3) hε3).exists
  -- On `S i` the finite-measure theorem applies.
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_indicator_condExp_iInf h_filtration
    h_le0 hp hf hfi (hS i) (measure_spanningSets_trim_lt_top hle μ i).ne) (ε / 3) hε3] with n hn
  have h_split : μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n] =ᵐ[μ]
      (S i).indicator (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) +
        (μ[(S i)ᶜ.indicator f | 𝔽 n] - μ[(S i)ᶜ.indicator f | ⨅ n, 𝔽 n]) := by
    filter_upwards [condExp_indicator hfi (hSn i n).compl,
      condExp_indicator hfi (hS i).compl] with ω h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
    by_cases hω : ω ∈ S i <;> simp [hω]
  have h_compl (m' : MeasurableSpace Ω) : eLpNorm (μ[(S i)ᶜ.indicator f | m']) p μ ≤ ε / 3 :=
    (eLpNorm_condExp_le_eLpNorm _ hp1).trans hi
  calc eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) p μ
      ≤ eLpNorm ((S i).indicator (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n])) p μ
          + (eLpNorm (μ[(S i)ᶜ.indicator f | 𝔽 n]) p μ
            + eLpNorm (μ[(S i)ᶜ.indicator f | ⨅ n, 𝔽 n]) p μ) := by
        rw [eLpNorm_congr_ae h_split]
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_sub_le hp1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr <;> apply h_compl
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- *Conditional expectation converges in $`L^1` along a decreasing filtration (Lévy's downward
theorem, $`L^1` form).*

For a decreasing filtration $`\mathbb{F}_n` such that {lean}`μ` is σ-finite on the tail σ-algebra
$`\inf_n \mathbb{F}_n`, the sequence $`\mu[f | \mathbb{F}_n]` converges in $`L^1` to
$`\mu[f | \inf_n \mathbb{F}_n]`. This upgrades the almost-everywhere statement
{name}`tendsto_ae_condExp_iInf`. As in Mathlib's upward
{name}`MeasureTheory.tendsto_eLpNorm_condExp`, which this is the downward analogue of, no
integrability hypothesis is needed: {name}`condExp` vanishes on non-integrable arguments, so the
statement is trivial there. -/
theorem tendsto_eLpNorm_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω} (h_filtration : Antitone 𝔽)
    (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))] (f : Ω → ℝ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ) atTop (𝓝 0) := by
  by_cases hfi : Integrable f μ
  · exact (memLp_one_iff_integrable.2 hfi).tendsto_eLpNorm_condExp_iInf h_filtration h_le0
      le_rfl ENNReal.one_ne_top
  · simp [condExp_of_not_integrable hfi]

/-- Running the time of a filtration {lean}`F` indexed by $`\mathbb{Z}` backwards from {lean}`n`,
the levels $`F(n - i)` decrease in $`i : \mathbb{N}` to the same tail {lean}`⨅ j, F j`, so {lean}`μ`
stays σ-finite on their tail. -/
lemma Filtration.antitone_sub_natCast_iInf (F : Filtration ℤ mΩ)
    [SigmaFinite (μ.trim (iInf_le_of_le 0 (F.le 0)))] (n : ℤ) :
    Antitone (fun i : ℕ => F (n - i)) ∧ ⨅ i : ℕ, F (n - i) = ⨅ j, F j ∧
      SigmaFinite (μ.trim ((iInf_le (fun i : ℕ => F (n - i)) 0).trans (F.le _))) := by
  have h_iInf : ⨅ i : ℕ, F (n - i) = ⨅ j, F j :=
    Monotone.iInf_comp_tendsto_atBot (fun _ _ h => F.mono h)
      (TauCeti.map_sub_natCast_atTop_eq n).le
  exact ⟨fun _ _ h => F.mono (by omega), h_iInf,
    sigmaFiniteTrim_mono ((iInf_le (fun i : ℕ => F (n - i)) 0).trans (F.le _)) h_iInf.ge⟩

/-- *Backward convergence of a martingale, almost everywhere.* A real martingale {lean}`f` indexed
by $`\mathbb{Z}`, for a filtration {lean}`F` such that {lean}`μ` is σ-finite on the tail σ-algebra
{lean}`⨅ j, F j`, converges almost everywhere as $`j \to -\infty`. The limit is the tail conditional
expectation {lean}`μ[f n | ⨅ j, F j]` of any level {lean}`f n`. -/
theorem Martingale.ae_tendsto_condExp_iInf {F : Filtration ℤ mΩ}
    [SigmaFinite (μ.trim (iInf_le_of_le 0 (F.le 0)))] {f : ℤ → Ω → ℝ} (hf : Martingale f F μ)
    (n : ℤ) : ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atBot (𝓝 (μ[f n | ⨅ j, F j] ω)) := by
  -- Run time backwards from `n`: the levels `F (n - i)` decrease in `i : ℕ` to the same tail.
  obtain ⟨h_anti, h_iInf, _⟩ := F.antitone_sub_natCast_iInf (μ := μ) n
  have h := tendsto_ae_condExp_iInf (μ := μ) h_anti (F.le _) (f n)
  rw [h_iInf] at h
  filter_upwards [h, ae_all_iff.2 fun i : ℕ =>
    hf.condExp_ae_eq (sub_le_self n (Nat.cast_nonneg i))] with ω hω hi
  rw [← TauCeti.map_sub_natCast_atTop_eq n, tendsto_map'_iff]
  exact hω.congr hi

/-- *Backward convergence of a martingale in $`L^p`.* A martingale {lean}`f` indexed by
$`\mathbb{Z}` with values in a real Banach space, for a filtration {lean}`F` such that {lean}`μ` is
σ-finite on the tail σ-algebra {lean}`⨅ j, F j`, converges in $`L^p`, $`1 \le p < \infty`, as
$`j \to -\infty`, as soon as one level {lean}`f n` lies in $`L^p`. The limit is the tail conditional
expectation {lean}`μ[f n | ⨅ j, F j]`. -/
theorem Martingale.tendsto_eLpNorm_sub_condExp_iInf {F : Filtration ℤ mΩ}
    [SigmaFinite (μ.trim (iInf_le_of_le 0 (F.le 0)))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℤ → Ω → E}
    (hf : Martingale f F μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {n : ℤ}
    (hfn : MemLp (f n) p μ) :
    Tendsto (fun j => eLpNorm (f j - μ[f n | ⨅ j, F j]) p μ) atBot (𝓝 0) := by
  -- Run time backwards from `n`: the levels `F (n - i)` decrease in `i : ℕ` to the same tail.
  obtain ⟨h_anti, h_iInf, _⟩ := F.antitone_sub_natCast_iInf (μ := μ) n
  have h := hfn.tendsto_eLpNorm_condExp_iInf h_anti (F.le _) hp1 hp
  rw [h_iInf] at h
  rw [← TauCeti.map_sub_natCast_atTop_eq n, tendsto_map'_iff]
  exact h.congr fun i => eLpNorm_congr_ae
    ((hf.condExp_ae_eq (sub_le_self n (Nat.cast_nonneg i))).sub EventuallyEq.rfl)

/-- *Conditional expectation converges in $`L^p` along a filtration (Lévy's upward theorem, $`L^p`
form).*

For a filtration {lean}`ℱ`, a finite exponent {lean}`p` and $`f \in L^p` with values in a real
Banach space, the sequence $`\mu[f | \mathcal{F} n]` converges in $`L^p` to {lean}`μ[f | ⨆ n, ℱ n]`.
This upgrades Mathlib's real $`L^1` form {name}`MeasureTheory.tendsto_eLpNorm_condExp`, where no
integrability hypothesis is needed. -/
theorem MemLp.tendsto_eLpNorm_condExp [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | ℱ n] - μ[f | ⨆ n, ℱ n]) p μ) atTop (𝓝 0) :=
  hf.tendsto_eLpNorm_condExp_of_tendsto
    (fun g => MeasureTheory.tendsto_eLpNorm_condExp g) hp

/-- Almost everywhere convergence of the conditional expectations of a simple function with values
in a real Banach space, given that of the conditional expectations of every real function. -/
private theorem tendsto_ae_condExp_simpleFunc_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_ae : ∀ g : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | 𝔽 n] ω) atTop (𝓝 (μ[g | m] ω)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : @SimpleFunc Ω mΩ E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[⇑g | 𝔽 n] ω) atTop (𝓝 (μ[⇑g | m] ω)) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    -- The indicator of `s` with value `c` is the real indicator of `s` followed by the bounded
    -- linear map `a ↦ a • c`, which commutes with conditional expectation.
    set φ : Ω → ℝ := s.indicator fun _ => 1
    set T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ c
    have hφ : Integrable φ μ := (integrable_const 1).indicator hs
    have hTφ : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) =
        T ∘ φ := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [φ, T, hω]
    rw [hTφ]
    filter_upwards [h_ae φ, ae_all_iff.2 fun n => T.comp_condExp_comm (m := 𝔽 n) hφ,
      T.comp_condExp_comm (m := m) hφ] with ω hω hn hm
    simp only [Function.comp_apply] at hn hm
    simp only [← hn, ← hm]
    exact (T.continuous.tendsto _).comp hω
  | @add f g _ hf hg =>
    have hfi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) f
    have hgi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) g
    rw [FunLike.coe_add]
    filter_upwards [hf, hg, ae_all_iff.2 fun n => condExp_add hfi hgi (𝔽 n),
      condExp_add hfi hgi m] with ω hfω hgω hn hm
    simp only [hn, hm, Pi.add_apply]
    exact hfω.add hgω

/-- *Almost everywhere convergence of conditional expectations from the real case.* If, for every
real function $`g`, $`\mu[g | \mathbb{F} n]` converges almost everywhere to $`\mu[g | m]`, then the
same holds for every function {lean}`f` with values in a real Banach space. This is the almost
everywhere counterpart of {name}`MeasureTheory.MemLp.tendsto_eLpNorm_condExp_of_tendsto`. -/
theorem tendsto_ae_condExp_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_ae : ∀ g : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | 𝔽 n] ω) atTop (𝓝 (μ[g | m] ω)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (μ[f | m] ω)) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hfi]
    exact ae_of_all _ fun _ => tendsto_const_nhds
  have hg (k : ℕ) : ∃ g : @SimpleFunc Ω mΩ E, eLpNorm (f - ⇑g) 1 μ < (k : ℝ≥0∞)⁻¹ :=
    have ⟨g, hg, _⟩ := (memLp_one_iff_integrable.2 hfi).exists_simpleFunc_eLpNorm_sub_lt
      ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
    ⟨g, hg⟩
  -- Approximate `f` in `L¹` by simple functions `g k`. Conditional Jensen bounds
  -- `‖μ[f | 𝔽 n] - μ[g k | 𝔽 n]‖` by `μ[‖f - g k‖ | 𝔽 n]`, which converges almost everywhere to
  -- `μ[‖f - g k‖ | m]`; the latter tends to zero in `L¹`, hence almost everywhere along a
  -- subsequence of the approximations.
  choose g hg using hg
  have hgi (k : ℕ) : Integrable (g k) μ := SimpleFunc.integrable_of_isFiniteMeasure _
  set d : ℕ → Ω → ℝ := fun k ω => ‖f ω - g k ω‖
  have hd : Tendsto (fun k => eLpNorm (μ[d k | m] - 0) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) fun k => ?_
    rw [sub_zero]
    refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
    exact (eLpNorm_norm (f - ⇑(g k))
      (hfi.aestronglyMeasurable.sub (hgi k).aestronglyMeasurable)).le.trans (hg k).le
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hd).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun k => tendsto_ae_condExp_simpleFunc_of_tendsto h_ae (g k),
    ae_all_iff.2 fun k => h_ae (d k),
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => condExp_sub hfi (hgi k) (𝔽 n),
    ae_all_iff.2 fun k => condExp_sub hfi (hgi k) m,
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => norm_condExp_le (μ := μ) (m := 𝔽 n) (f - ⇑(g k)),
    ae_all_iff.2 fun k => norm_condExp_le (μ := μ) (m := m) (f - ⇑(g k))]
    with ω h0 hgk hdk hsubn hsub hnormn hnorm
  simp only [Pi.zero_apply] at h0
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hgk (ns j)) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hdk (ns j)) (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h₁ := hN₁ n (le_of_max_le_left hn)
  have h₂ := abs_lt.1 (Real.dist_eq _ _ ▸ hN₂ n (le_of_max_le_right hn))
  -- Conditional Jensen bounds the distances to the conditional expectations of `g (ns j)`.
  have h₃ : dist (μ[f | 𝔽 n] ω) (μ[⇑(g (ns j)) | 𝔽 n] ω) ≤ μ[d (ns j) | 𝔽 n] ω := by
    rw [dist_eq_norm, ← Pi.sub_apply, ← hsubn]
    exact hnormn (ns j) n
  have h₄ : dist (μ[⇑(g (ns j)) | m] ω) (μ[f | m] ω) ≤ μ[d (ns j) | m] ω := by
    rw [dist_comm, dist_eq_norm, ← Pi.sub_apply, ← hsub]
    exact hnorm (ns j)
  calc dist (μ[f | 𝔽 n] ω) (μ[f | m] ω)
      ≤ dist (μ[f | 𝔽 n] ω) (μ[⇑(g (ns j)) | 𝔽 n] ω)
        + dist (μ[⇑(g (ns j)) | 𝔽 n] ω) (μ[⇑(g (ns j)) | m] ω)
        + dist (μ[⇑(g (ns j)) | m] ω) (μ[f | m] ω) := dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- *Lévy's upward theorem for Banach-valued functions, almost everywhere.* For a filtration
{lean}`ℱ` on whose levels the measure is σ-finite and every function {lean}`f` with values in a real
Banach space, $`\mu[f | \mathcal{F} n]` converges almost everywhere to {lean}`μ[f | ⨆ n, ℱ n]`. This
upgrades Mathlib's {name}`MeasureTheory.tendsto_ae_condExp` for real functions and finite measures.
-/
theorem tendsto_ae_condExp_iSup {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | ℱ n] ω) atTop (𝓝 (μ[f | ⨆ n, ℱ n] ω)) := by
  by_cases hfi : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hfi]
    exact ae_of_all _ fun _ => tendsto_const_nhds
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le ℱ.le
  have : SigmaFinite (μ.trim hle) := sigmaFiniteTrim_mono hle (le_iSup ℱ 0)
  -- Cover the space by `ℱ 0`-measurable sets of finite measure. On each of them, the conditional
  -- expectations for `μ` are those for the finite restriction of `μ`.
  set S := spanningSets (μ.trim (ℱ.le 0))
  have hS (i : ℕ) : MeasurableSet[ℱ 0] (S i) := measurableSet_spanningSets _ i
  suffices h : ∀ᵐ ω ∂μ.restrict (⋃ i, S i),
      Tendsto (fun n => μ[f | ℱ n] ω) atTop (𝓝 (μ[f | ⨆ n, ℱ n] ω)) by
    rwa [iUnion_spanningSets, Measure.restrict_univ] at h
  refine (ae_restrict_iUnion_iff _ _).2 fun i => ?_
  have : IsFiniteMeasure (μ.restrict (S i)) := by
    rw [isFiniteMeasure_restrict, ← trim_measurableSet_eq (ℱ.le 0) (hS i)]
    exact (measure_spanningSets_lt_top _ i).ne
  filter_upwards [tendsto_ae_condExp_of_tendsto
      (fun g => MeasureTheory.tendsto_ae_condExp (μ := μ.restrict (S i)) (ℱ := ℱ) g) f,
    ae_all_iff.2 fun n =>
      condExp_restrict_ae_eq_restrict (ℱ.le n) (ℱ.mono (Nat.zero_le n) _ (hS i)) hfi,
    condExp_restrict_ae_eq_restrict hle (le_iSup ℱ 0 _ (hS i)) hfi] with ω hω hn hlim
  simpa only [← hn, ← hlim] using hω

/-! ### Filtrations indexed by $`\mathbb{Z}`

Along a filtration $`\mathcal{F}` indexed by $`\mathbb{Z}`, the conditional expectations
$`\mu[f | \mathcal{F} j]` converge to $`\mu[f | \sup_j \mathcal{F} j]` as $`j \to +\infty` (Lévy's
upward theorem); this follows from the theorems for filtrations indexed by $`\mathbb{N}`, applied to
a sampled filtration $`k \mapsto \mathcal{F} (k + n)`. The almost everywhere form only needs $`\mu`
to be σ-finite on one level $`\mathcal{F} n`; the $`L^p` form is stated on a finite measure space.
-/

/-- *Lévy's upward theorem along a filtration indexed by $`\mathbb{Z}`.* For a filtration {lean}`ℱ`
indexed by $`\mathbb{Z}` such that {lean}`μ` is σ-finite on some level {lean}`ℱ n`, and a function
{lean}`f` with values in a real Banach space, $`\mu[f | \mathcal{F} j]` converges almost everywhere
to {lean}`μ[f | ⨆ j, ℱ j]` as $`j \to +\infty`. No integrability hypothesis is needed. -/
theorem tendsto_ae_condExp_iSup_int {ℱ : Filtration ℤ mΩ} (n : ℤ) [SigmaFinite (μ.trim (ℱ.le n))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => μ[f | ℱ j] ω) atTop (𝓝 (μ[f | ⨆ j, ℱ j] ω)) := by
  -- Sample `ℱ` at the times `k + n` for `k : ℕ`, which are cofinal in `ℤ` and lie above `n`.
  have hτ : Monotone (fun k : ℕ => (k : ℤ) + n) := Nat.mono_cast.add_const n
  have := ℱ.sigmaFiniteFiltration_comp_of_le (μ := μ) hτ
    fun k => le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hlim := tendsto_ae_condExp_iSup (ℱ := ℱ.comp hτ) (μ := μ) f
  rw [ℱ.iSup_comp_of_tendsto_atTop hτ
    (tendsto_atTop_add_const_right _ n tendsto_natCast_atTop_atTop)] at hlim
  filter_upwards [hlim] with ω hω
  simp only [Filtration.comp_apply] at hω
  exact (TauCeti.tendsto_natCast_add_atTop_iff n).1 hω

/-- *Lévy's upward theorem in $`L^p` along a filtration indexed by $`\mathbb{Z}`.* On a finite
measure space, for a filtration {lean}`ℱ` indexed by $`\mathbb{Z}`, a finite exponent {lean}`p` and
$`f \in L^p` with values in a real Banach space, $`\mu[f | \mathcal{F} j]` converges in $`L^p` to
{lean}`μ[f | ⨆ j, ℱ j]` as $`j \to +\infty`. -/
theorem MemLp.tendsto_eLpNorm_condExp_int [IsFiniteMeasure μ] {ℱ : Filtration ℤ mΩ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun j => eLpNorm (μ[f | ℱ j] - μ[f | ⨆ j, ℱ j]) p μ) atTop (𝓝 0) := by
  -- Sample `ℱ` at the natural numbers, which are cofinal in `ℤ`.
  have hlim := hf.tendsto_eLpNorm_condExp (ℱ := ℱ.comp Nat.mono_cast) hp
  rw [ℱ.iSup_comp_of_tendsto_atTop Nat.mono_cast tendsto_natCast_atTop_atTop] at hlim
  rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
  simpa only [Function.comp_def, Filtration.comp_apply] using hlim

/-- *Asymptotic independence along a decreasing filtration with trivial tail.* If the intersection
of an antitone sequence of sub-σ-algebras $`\mathbb{F} n` is {lean}`μ`-trivial, then every
measurable event {lean}`A` is asymptotically independent of the $`\mathbb{F} n`: for every
$`\varepsilon > 0` some $`n` has $`|\mu(A \cap B) - \mu(A) \mu(B)| \le \varepsilon` for every
$`\mathbb{F} n`-measurable $`B`. -/
theorem exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽 : 𝔽 0 ≤ ‹MeasurableSpace Ω›)
    (htriv : ∀ s, MeasurableSet[⨅ n, 𝔽 n] s → μ s = 0 ∨ μ s = 1)
    {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ B, MeasurableSet[𝔽 n] B → |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ ε := by
  have : IsZeroOrProbabilityMeasure μ := ⟨htriv Set.univ MeasurableSet.univ⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact ⟨0, fun B _ => by simpa using hε.le⟩
  have h𝔽' : ∀ n, 𝔽 n ≤ ‹MeasurableSpace Ω› := fun n => (hanti (Nat.zero_le n)).trans h𝔽
  have hinf : (⨅ n, 𝔽 n) ≤ ‹MeasurableSpace Ω› := (iInf_le 𝔽 0).trans h𝔽
  set f₀ : Ω → ℝ := A.indicator fun _ => 1 with hf₀def
  have hf₀ : Integrable f₀ μ := (integrable_const 1).indicator hA
  -- Given the trivial intersection, the conditional expectation of `1_A` is the constant `μ A`.
  have hconst : μ[f₀|⨅ n, 𝔽 n] =ᵐ[μ] fun _ => μ.real A := by
    refine (condExp_ae_eq_integral_of_forall_zero_or_one hinf htriv f₀).trans ?_
    rw [hf₀def, integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  -- By Lévy's downward theorem, `μ[1_A | 𝔽 n]` is eventually `ε`-close to it in `L¹`.
  obtain ⟨n, hn⟩ := ((tendsto_eLpNorm_condExp_iInf (μ := μ) hanti h𝔽 f₀).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨n, fun B hB => ?_⟩
  have hBm : MeasurableSet B := h𝔽' n _ hB
  have hg : Integrable (μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) μ :=
    integrable_condExp.sub integrable_condExp
  have h1 : ∫ x in B, (μ[f₀|𝔽 n]) x ∂μ = μ.real (A ∩ B) := by
    rw [setIntegral_condExp (h𝔽' n) hf₀ hB, hf₀def, setIntegral_indicator hA,
      setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have h2 : ∫ x in B, (μ[f₀|⨅ m, 𝔽 m]) x ∂μ = μ.real A * μ.real B := by
    rw [setIntegral_congr_ae hBm (hconst.mono fun x hx _ => hx), setIntegral_const,
      smul_eq_mul, mul_comm]
  calc |μ.real (A ∩ B) - μ.real A * μ.real B|
      = ‖∫ x in B, (μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) x ∂μ‖ := by
        rw [Real.norm_eq_abs, ← h1, ← h2, ← integral_sub integrable_condExp.integrableOn
          integrable_condExp.integrableOn]
        simp only [Pi.sub_apply]
    _ ≤ ∫ x in B, ‖(μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖(μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) x‖ ∂μ :=
        setIntegral_le_integral hg.norm (Eventually.of_forall fun x => norm_nonneg _)
    _ = (eLpNorm (μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    _ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hn.le

/-- *Factorization along a decreasing filtration with trivial tail.* If $`B' n` is
$`\mathbb{F} n`-measurable along an antitone sequence of sub-σ-algebras whose intersection is
{lean}`μ`-trivial, and neither $`\mu (B' n)` nor $`\mu (A \cap B' n)` depends on $`n`, then
{lean}`μ (A ∩ B) = μ A * μ B`. This is the step that turns tail triviality into independence of
events readable far apart. -/
theorem measure_inter_eq_mul_of_forall_zero_or_one_iInf
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽 : 𝔽 0 ≤ ‹MeasurableSpace Ω›)
    (htriv : ∀ s, MeasurableSet[⨅ n, 𝔽 n] s → μ s = 0 ∨ μ s = 1)
    {A B : Set Ω} {B' : ℕ → Set Ω}
    (hB' : ∀ n, MeasurableSet[𝔽 n] (B' n)) (hBmass : ∀ n, μ (B' n) = μ B)
    (hjoint : ∀ n, μ (A ∩ B' n) = μ (A ∩ B)) :
    μ (A ∩ B) = μ A * μ B := by
  have : IsZeroOrProbabilityMeasure μ := ⟨htriv Set.univ MeasurableSet.univ⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have h𝔽' : ∀ n, 𝔽 n ≤ ‹MeasurableSpace Ω› := fun n => (hanti (Nat.zero_le n)).trans h𝔽
  -- Work with a measurable hull of `A`, which has the same mass against every `B' n`.
  have hA : MeasurableSet (toMeasurable μ A) := measurableSet_toMeasurable μ A
  have hAmass : μ.real (toMeasurable μ A) = μ.real A := by
    rw [measureReal_def, measure_toMeasurable, measureReal_def]
  have hjoint' (n : ℕ) : μ.real (toMeasurable μ A ∩ B' n) = μ.real (A ∩ B) := by
    rw [measureReal_def, Measure.measure_toMeasurable_inter (h𝔽' n _ (hB' n)) (measure_ne_top μ A),
      hjoint n, measureReal_def]
  -- The defect `μ (A ∩ B) - μ A * μ B` is at most every `ε > 0`.
  have hdefect : |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ :=
      exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf hanti h𝔽 htriv hA hε
    simpa [hjoint' n, hAmass, measureReal_def, hBmass n] using hn (B' n) (hB' n)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp ?_
  rw [ENNReal.toReal_mul]
  have := abs_nonpos_iff.mp hdefect
  simp only [measureReal_def] at this
  linarith

/-- *Conditional factorization along a decreasing filtration.* If $`B' n` is
$`\mathbb{F} n`-measurable and the tail-conditional expectations of the indicators of $`B' n` and
$`A \cap B' n` agree with those of {lean}`B` and $`A \cap B`, respectively, then the following
factorization identity holds almost everywhere:
{lean}`μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ = μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧`.

This is the conditional form of {name}`measure_inter_eq_mul_of_forall_zero_or_one_iInf`, and needs
no triviality of the tail. -/
theorem condExp_inter_ae_eq_mul_iInf [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽 : 𝔽 0 ≤ ‹MeasurableSpace Ω›)
    {A B : Set Ω} (hA : MeasurableSet A) {B' : ℕ → Set Ω}
    (hB' : ∀ n, MeasurableSet[𝔽 n] (B' n))
    (hBmass : ∀ n, μ⟦B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ⟦B | ⨅ n, 𝔽 n⟧)
    (hjoint : ∀ n, μ⟦A ∩ B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ⟦A ∩ B | ⨅ n, 𝔽 n⟧) :
    μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧ := by
  have h𝔽' : ∀ n, 𝔽 n ≤ ‹MeasurableSpace Ω› := fun n => (hanti (Nat.zero_le n)).trans h𝔽
  have h𝒢𝔽 : ∀ n, (⨅ n, 𝔽 n) ≤ 𝔽 n := iInf_le 𝔽
  have hfA : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hA
  -- at every level `n`, the defect is the conditional expectation, given the tail, of the Lévy
  -- increment of `A` restricted to `B' n`
  have hDn : ∀ n, μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧ =ᵐ[μ]
      μ[(B' n).indicator (μ⟦A | 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
    intro n
    have hBn : MeasurableSet (B' n) := h𝔽' n _ (hB' n)
    have h1 : μ⟦A ∩ B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ[(B' n).indicator (μ⟦A | 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
      rw [Set.inter_comm, ← Set.indicator_indicator]
      exact (condExp_condExp_of_le (h𝒢𝔽 n) (h𝔽' n)).symm.trans
        (condExp_congr_ae (condExp_indicator hfA (hB' n)))
    have h2 : μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ]
        μ[(B' n).indicator (μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
      have : (B' n).indicator (μ⟦A | ⨅ n, 𝔽 n⟧) =
          μ⟦A | ⨅ n, 𝔽 n⟧ * (B' n).indicator (fun _ => (1 : ℝ)) := by
        ext ω; by_cases h : ω ∈ B' n <;> simp [h]
      rw [this]
      refine (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp ?_
        ((integrable_const 1).indicator hBn)).symm
      rw [← this]
      exact integrable_condExp.indicator hBn
    have h3 : μ[(B' n).indicator (μ⟦A | 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] =ᵐ[μ]
        μ[(B' n).indicator (μ⟦A | 𝔽 n⟧) | ⨅ n, 𝔽 n] -
          μ[(B' n).indicator (μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
      rw [Set.indicator_sub']
      exact condExp_sub (integrable_condExp.indicator hBn) (integrable_condExp.indicator hBn) _
    filter_upwards [h1, h2, h3, hBmass n, hjoint n] with ω h1 h2 h3 hB hj
    simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 ⊢
    rw [h3, ← h1, ← h2, hj, hB]
  -- so its `L¹` norm is bounded by that of the Lévy increment, which tends to zero
  have hbound : ∀ n, eLpNorm (μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧) 1 μ ≤
      eLpNorm (μ⟦A | 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧) 1 μ := fun n =>
    (eLpNorm_congr_ae (hDn n)).le.trans
      ((eLpNorm_condExp_le_eLpNorm _ le_rfl).trans
        (eLpNorm_indicator_le _ (h𝔽' n _ (hB' n)).nullMeasurableSet))
  have hzero : eLpNorm (μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧) 1 μ = 0 :=
    le_antisymm (ge_of_tendsto' (tendsto_eLpNorm_condExp_iInf hanti h𝔽 _) hbound) bot_le
  rw [eLpNorm_eq_zero_iff one_ne_zero] at hzero
  filter_upwards [hzero] with ω hω
  exact sub_eq_zero.1 hω

end MeasureTheory
