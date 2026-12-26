/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Process.Filtration.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Lévy's upward theorem for relative conditional expectations

Let $`\mathcal{F}` be a filtration indexed by $`\mathbb{N}` on a measure space whose measure is
σ-finite on every level ({name}`MeasureTheory.SigmaFiniteFiltration`); the measure itself may be
infinite. For a function $`u` with values in a real Banach space, let $`f(n)` be a relative
conditional expectation of $`u` with respect to $`\mathcal{F} n` and $`g` one with respect to
$`\bigsqcup_{n} \mathcal{F}(n)` ({name}`TauCeti.IsRelativeCondExp`). These exist whenever $`u` is
σ-integrable with respect to $`\mathcal{F} 0`, for instance whenever $`u \in L^p`,
$`1 \le p \le \infty`, and $`u` need not be integrable.

* {forward}`TauCeti.SigmaIntegrable.tendsto_ae_of_isRelativeCondExp`: if $`u` is σ-integrable with
  respect to some level $`\mathcal{F} k`, then $`f(n)` converges to $`g` almost everywhere.
* {forward}`MeasureTheory.MemLp.tendsto_eLpNorm_of_isRelativeCondExp`: if $`u \in L^p` with
  $`1 \le p < \infty`, then $`f(n)` converges to $`g` in $`L^p`.
* {forward}`MeasureTheory.MemLp.tendsto_eLpNorm_condExp_of_sigmaFiniteFiltration`: in particular,
  for $`u \in L^p` with $`1 \le p < \infty`, Mathlib's conditional expectations
  $`\mu[u | \mathcal{F} n]` converge to $`\mu[u \mid \bigsqcup_{n} \mathcal{F}(n)]` in $`L^p`.
* {forward}`MeasureTheory.MemLp.exists_stronglyMeasurable_isRelativeCondExp_tendsto_eLpNorm`: for a
  terminal-measurable $`u \in L^p`, choose strongly measurable relative conditional expectations
  at every level that converge to $`u` in $`L^p`.
* {forward}`MeasureTheory.MemLp.exists_stronglyMeasurable_filtration_eLpNorm_sub_lt`: consequently,
  the functions in $`L^p` that are strongly measurable for a single level $`\mathcal{F} n` are dense
  among the functions in $`L^p` that are almost everywhere strongly measurable for
  $`\bigsqcup_{n} \mathcal{F}(n)`.
* {forward}`TauCeti.SigmaIntegrable.tendsto_ae_of_isRelativeCondExp_int` and
  {forward}`MeasureTheory.MemLp.tendsto_eLpNorm_of_isRelativeCondExp_int`: the first two statements
  for filtrations indexed by $`\mathbb{Z}`, as the index tends to $`+\infty`.

On each $`\mathcal{F} k`-measurable set $`A` on which $`u` is integrable, the restrictions to $`A`
of the relative conditional expectations at the levels $`n \ge k` are Mathlib's conditional
expectations of the integrable function {name}`Set.indicator` of $`u` on $`A`, to which the
Banach-valued Lévy upward theorem {name}`MeasureTheory.tendsto_ae_condExp_iSup` applies. The $`L^p`
convergence then follows from Vitali's convergence theorem
{name}`MeasureTheory.tendsto_Lp_of_tendsto_ae`, since relative conditional expectations of one
function in $`L^p` are uniformly integrable and uniformly tight
({name}`TauCeti.uniformIntegrable_of_isRelativeCondExp`,
{name}`TauCeti.unifTight_of_isRelativeCondExp`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Theorem 3.3.2 and Corollary 3.3.3 (pp. 200–202).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {u g : Ω → E} {f : ℕ → Ω → E}

namespace TauCeti

/-- *Lévy's upward theorem for relative conditional expectations, almost everywhere.* Let the
measure be σ-finite on every level of the filtration {lean}`ℱ`, and let {lean}`u` be σ-integrable
with respect to the level {lean}`ℱ k`. If $`f(n)` is a relative conditional expectation of {lean}`u`
with respect to $`\mathcal{F} n` for every $`n \ge k`, and {lean}`g` is one with respect to
{lean}`⨆ n, ℱ n`, then $`f(n)` converges to {lean}`g` almost everywhere. Neither the measure nor
{lean}`u` need be finite or integrable. -/
theorem SigmaIntegrable.tendsto_ae_of_isRelativeCondExp [SigmaFiniteFiltration μ ℱ] {k : ℕ}
    (hu : SigmaIntegrable (ℱ k) u μ) (hf : ∀ n, k ≤ n → IsRelativeCondExp (ℱ.le n) μ u (f n))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  obtain ⟨A, hA, hAU, huA⟩ := sigmaIntegrable_def.1 hu
  suffices h : ∀ᵐ ω ∂μ.restrict (⋃ j, A j), Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) by
    rwa [hAU, Measure.restrict_univ] at h
  refine (ae_restrict_iUnion_iff _ _).2 fun j => ?_
  -- From level `k` on, the restrictions to `A j` are Mathlib's conditional expectations of the
  -- integrable function `(A j).indicator u`.
  have hfA : ∀ᵐ ω ∂μ, ∀ n, k ≤ n →
      (A j).indicator (f n) ω = μ[(A j).indicator u | ℱ n] ω := ae_all_iff.2 fun n => by
    by_cases hn : k ≤ n
    · filter_upwards [(hf n hn).indicator_ae_eq_condExp (ℱ.mono hn _ (hA j)) (huA j)]
        with ω hω _ using hω
    · exact ae_of_all _ fun _ h => absurd h hn
  filter_upwards [ae_restrict_mem (ℱ.le k _ (hA j)),
    ae_restrict_of_ae (tendsto_ae_condExp_iSup (μ := μ) (ℱ := ℱ) ((A j).indicator u)),
    ae_restrict_of_ae hfA,
    ae_restrict_of_ae (hg.indicator_ae_eq_condExp (le_iSup ℱ k _ (hA j)) (huA j))]
    with ω hωA hlim hfω hgω
  rw [← hgω, indicator_of_mem hωA] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← hfω n hn, indicator_of_mem hωA]

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

/-- *Lévy's upward theorem for relative conditional expectations in $`L^p`.* Let the measure be
σ-finite on every level of the filtration {lean}`ℱ`, let $`1 \le p < \infty` and let $`u \in L^p`.
If $`f(n)` is a relative conditional expectation of {lean}`u` with respect to $`\mathcal{F} n` for
every $`n` and {lean}`g` is one with respect to {lean}`⨆ n, ℱ n`, then $`f(n)` converges to
{lean}`g` in $`L^p`. Neither the measure nor {lean}`u` need be finite or integrable. -/
theorem tendsto_eLpNorm_of_isRelativeCondExp [SigmaFiniteFiltration μ ℱ] {p : ℝ≥0∞}
    (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : ∀ n, IsRelativeCondExp (ℱ.le n) μ u (f n))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  exact tendsto_Lp_of_tendsto_ae hp hp_top (fun n => (hf n).aestronglyMeasurable.mono (ℱ.le n))
    (hg.memLp hp hu) (uniformIntegrable_of_isRelativeCondExp ℱ.le hf hu hp hp_top).unifIntegrable
    (unifTight_of_isRelativeCondExp (ℱ.le 0) ℱ.le (fun n => ℱ.mono (Nat.zero_le n)) hf hu hp hp_top)
    ((hu.sigmaIntegrable (ℱ.le 0) hp).tendsto_ae_of_isRelativeCondExp (fun n _ => hf n) hg)

/-- *Lévy's upward theorem in $`L^p` for σ-finite filtrations.* Let the measure be σ-finite on every
level of the filtration {lean}`ℱ`, let $`1 \le p < \infty` and let $`u \in L^p`. Then the
conditional expectations $`\mu[u | \mathcal{F} n]` converge in $`L^p` to {lean}`μ[u | ⨆ n, ℱ n]`.
The measure need not be finite.
-/
theorem tendsto_eLpNorm_condExp_of_sigmaFiniteFiltration [SigmaFiniteFiltration μ ℱ]
    {p : ℝ≥0∞} (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun n => eLpNorm (μ[u | ℱ n] - μ[u | ⨆ n, ℱ n]) p μ) atTop (𝓝 0) := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  by_cases hui : Integrable u μ
  · exact hu.tendsto_eLpNorm_of_isRelativeCondExp hp hp_top
      (fun _ => hui.isRelativeCondExp_condExp) hui.isRelativeCondExp_condExp
  · simp only [condExp_of_not_integrable hui, sub_self, eLpNorm_zero, tendsto_const_nhds]

/-- A terminal-measurable $`L^p` function admits relative conditional expectations at all
levels of a σ-finite filtration, strongly measurable at their respective levels and converging
to the function in $`L^p`, for $`1 \le p < \infty`. The measure itself may be infinite. -/
theorem exists_stronglyMeasurable_isRelativeCondExp_tendsto_eLpNorm [SigmaFiniteFiltration μ ℱ]
    {p : ℝ≥0∞} (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hum : AEStronglyMeasurable[⨆ n, ℱ n] u μ) :
    ∃ v : ℕ → Ω → E, (∀ n, StronglyMeasurable[ℱ n] (v n)) ∧
      (∀ n, IsRelativeCondExp (ℱ.le n) μ u (v n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) p μ) atTop (𝓝 0) := by
  have hf (n : ℕ) : ∃ v : Ω → E,
      StronglyMeasurable[ℱ n] v ∧ IsRelativeCondExp (ℱ.le n) μ u v := by
    obtain ⟨v, hv⟩ := (hu.sigmaIntegrable (ℱ.le n) hp).exists_isRelativeCondExp (ℱ.le n)
    exact ⟨_, hv.aestronglyMeasurable.stronglyMeasurable_mk,
      hv.congr_right hv.aestronglyMeasurable.ae_eq_mk⟩
  choose v hvm hv using hf
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le ℱ.le
  have : SigmaFinite (μ.trim hle) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  -- `u` is its own relative conditional expectation with respect to `⨆ n, ℱ n`.
  have hu' : IsRelativeCondExp hle μ u u := (hu.sigmaIntegrable hle hp).isRelativeCondExp_self hum
  exact ⟨v, hvm, hv, hu.tendsto_eLpNorm_of_isRelativeCondExp hp hp_top hv hu'⟩

/-- *Density of the levels of a filtration in $`L^p`.* Let the measure be σ-finite on every level of
the filtration {lean}`ℱ` and let $`1 \le p < \infty`. Every function in $`L^p` that is almost
everywhere strongly measurable for {lean}`⨆ n, ℱ n` is the $`L^p` limit of functions in $`L^p` that
are strongly measurable for a single level $`\mathcal{F} n`. -/
theorem exists_stronglyMeasurable_filtration_eLpNorm_sub_lt [SigmaFiniteFiltration μ ℱ]
    {p : ℝ≥0∞} (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hum : AEStronglyMeasurable[⨆ n, ℱ n] u μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n, ∃ v : Ω → E, StronglyMeasurable[ℱ n] v ∧ MemLp v p μ ∧ eLpNorm (u - v) p μ < ε := by
  obtain ⟨v, hvm, hv, hlim⟩ :=
    hu.exists_stronglyMeasurable_isRelativeCondExp_tendsto_eLpNorm hp hp_top hum
  obtain ⟨n, hn⟩ :=
    (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨n, v n, hvm n, (hv n).memLp hp hu, by rwa [eLpNorm_sub_comm]⟩

end MeasureTheory.MemLp

/-! ### Filtrations indexed by $`\mathbb{Z}`

Along a filtration $`\mathcal{F}` indexed by $`\mathbb{Z}`, the two upward theorems follow from
those for filtrations indexed by $`\mathbb{N}`, applied to the sampled filtration
$`n \mapsto \mathcal{F} (n + k)`, whose times are cofinal in $`\mathbb{Z}` and whose supremum is
$`\bigsqcup_{j} \mathcal{F}(j)`. -/

namespace TauCeti

/-- *Lévy's upward theorem for relative conditional expectations along $`\mathbb{Z}`, almost
everywhere.* Let {lean}`ℱ` be a filtration indexed by $`\mathbb{Z}` such that the measure is
σ-finite on the level {lean}`ℱ k`, and let {lean}`u` be σ-integrable with respect to {lean}`ℱ k`. If
$`f(j)` is a relative conditional expectation of {lean}`u` with respect to $`\mathcal{F} j` for
every $`j \ge k`, and {lean}`g` is one with respect to {lean}`⨆ j, ℱ j`, then $`f(j)` converges to
{lean}`g` almost everywhere as $`j \to +\infty`. -/
theorem SigmaIntegrable.tendsto_ae_of_isRelativeCondExp_int {ℱ : Filtration ℤ mΩ}
    {f : ℤ → Ω → E} {k : ℤ} [SigmaFinite (μ.trim (ℱ.le k))] (hu : SigmaIntegrable (ℱ k) u μ)
    (hf : ∀ j, k ≤ j → IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atTop (𝓝 (g ω)) := by
  -- Sample `ℱ` at the times `n + k` for `n : ℕ`, which are cofinal in `ℤ` and lie above `k`.
  have hτ : Monotone (fun n : ℕ => (n : ℤ) + k) := Nat.mono_cast.add_const k
  have := ℱ.sigmaFiniteFiltration_comp_of_le (μ := μ) hτ
    fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)
  -- Both filtrations have the same supremum; `convert` uses this to transport `hg`.
  have h := ℱ.iSup_comp_of_tendsto_atTop hτ
    (tendsto_atTop_add_const_right _ k tendsto_natCast_atTop_atTop)
  have hlim := SigmaIntegrable.tendsto_ae_of_isRelativeCondExp (ℱ := ℱ.comp hτ) (k := 0)
    (f := fun n => f (n + k)) (by simpa only [Filtration.comp_apply, Nat.cast_zero, zero_add])
    (fun n _ => by
      convert hf _ (le_add_of_nonneg_left n.cast_nonneg) using 1
      exact ℱ.comp_apply hτ n)
    (by convert hg using 1)
  filter_upwards [hlim] with ω hω
  exact (tendsto_natCast_add_atTop_iff k).1 hω

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

/-- *Lévy's upward theorem for relative conditional expectations along $`\mathbb{Z}`, in $`L^p`.*
Let {lean}`ℱ` be a filtration indexed by $`\mathbb{Z}` such that the measure is σ-finite on the
level {lean}`ℱ k`, let $`1 \le p < \infty` and let $`u \in L^p`. If $`f(j)` is a relative
conditional expectation of {lean}`u` with respect to $`\mathcal{F} j` for every $`j \ge k`, and
{lean}`g` is one with respect to {lean}`⨆ j, ℱ j`, then $`f(j)` converges to {lean}`g` in $`L^p` as
$`j \to +\infty`.
-/
theorem tendsto_eLpNorm_of_isRelativeCondExp_int {ℱ : Filtration ℤ mΩ}
    {f : ℤ → Ω → E} {k : ℤ} [SigmaFinite (μ.trim (ℱ.le k))] {p : ℝ≥0∞} (hu : MemLp u p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : ∀ j, k ≤ j → IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    Tendsto (fun j => eLpNorm (f j - g) p μ) atTop (𝓝 0) := by
  -- Sample `ℱ` at the times `n + k` for `n : ℕ`, which are cofinal in `ℤ` and lie above `k`.
  have hτ : Monotone (fun n : ℕ => (n : ℤ) + k) := Nat.mono_cast.add_const k
  have := ℱ.sigmaFiniteFiltration_comp_of_le (μ := μ) hτ
    fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)
  -- Both filtrations have the same supremum; `convert` uses this to transport `hg`.
  have h := ℱ.iSup_comp_of_tendsto_atTop hτ
    (tendsto_atTop_add_const_right _ k tendsto_natCast_atTop_atTop)
  have hlim := hu.tendsto_eLpNorm_of_isRelativeCondExp (ℱ := ℱ.comp hτ)
    (f := fun n => f (n + k)) hp hp_top
    (fun n => by
      convert hf _ (le_add_of_nonneg_left n.cast_nonneg) using 1
      exact ℱ.comp_apply hτ n) (by convert hg using 1)
  exact (tendsto_natCast_add_atTop_iff (x := fun j => eLpNorm (f j - g) p μ) k).1 hlim

end MeasureTheory.MemLp
