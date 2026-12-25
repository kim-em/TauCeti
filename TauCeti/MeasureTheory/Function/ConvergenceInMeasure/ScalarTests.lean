/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Local
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of scalar tests in measure: measurability and norm bounds

Let $`f_i` be functions into a real Banach space $`E`, each agreeing almost everywhere with a
function that is strongly measurable for a σ-algebra $`m`, for instance a sub-σ-algebra of the
ambient one. Suppose a candidate limit $`g` is almost everywhere strongly measurable for the ambient
σ-algebra, and that for every continuous linear functional $`l` the scalar functions $`l \circ f_i`
converge to $`l \circ g` in measure on every set of finite measure. On a σ-finite measure space,
$`g` then agrees almost everywhere with an $`m`-strongly measurable function
({forward}`TauCeti.aestronglyMeasurable_of_tendstoInMeasure_restrict_strongDual`). The exceptional
null set of a scalar test may depend on the functional, and the functions need not be integrable or
form a martingale.

Here the scalar convergence is along a nontrivial countably generated filter, such as
{name (full := Filter.atTop)}`atTop` on $`\mathbb{N}`. Under the same scalar convergence, now for
functionals over any {name}`RCLike` field $`\mathbb{k}`, an almost everywhere bound $`\|f_i\| \le b`
holding eventually along the filter passes to the limit: $`\|g\| \le b` almost everywhere
({forward}`MeasureTheory.AEStronglyMeasurable.ae_norm_le_of_tendstoInMeasure_restrict_strongDual`).
Each test converges almost everywhere along a sequence, and countably many tests recover the norm of
the essentially separably valued function $`g`. In particular $`g` is integrable when $`b` is
({forward}`MeasureTheory.AEStronglyMeasurable.integrable_of_tendstoInMeasure_restrict_strongDual`).

For a sequence adapted to a filtration $`F`, take $`m = \sup_n F(n)`: a candidate limit identified
only through scalar convergence has a version measurable for the terminal σ-algebra. This is the
measurability step in Itô–Nisio type theorems for Banach-valued martingales, where convergence
of the scalar martingales $`l \circ f_n` is upgraded to almost everywhere convergence in norm.

Ambient a.e. strong measurability of $`g` cannot be omitted. In a nonseparable Hilbert space with an
uncountable orthonormal family $`(e_t)` indexed by $`t \in [0, 1]`, take $`f_n = 0` and
$`g t = e_t`. Each functional is nonzero on at most countably many $`e_t`, so every scalar test of
$`g` vanishes almost everywhere, while $`g` is not essentially separably valued.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Theorem 1.1.20 (Pettis measurability theorem) and §3.3, pp. 207–211 (the
  Itô–Nisio theorem for martingales).
-/

public section

open Filter MeasureTheory

namespace TauCeti

/-- *Scalar convergence in measure determines measurability for a smaller σ-algebra.* On a σ-finite
measure space, let each $`f(i)` agree a.e. with an {lean}`m`-strongly measurable function, and let
{lean}`g` be a.e. strongly measurable. If, for every continuous linear functional $`l`, the scalar
functions $`l \circ f i` converge to $`l \circ g` in measure along a countably generated filter on
every measurable set of finite measure, then {lean}`g` agrees a.e. with an {lean}`m`-strongly
measurable function. The σ-algebra {lean}`m` need not be related to the ambient σ-algebra. -/
theorem aestronglyMeasurable_of_tendstoInMeasure_restrict_strongDual
    {Ω E ι : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [SigmaFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Filter ι} [u.NeBot] [u.IsCountablyGenerated] {f : ι → Ω → E} {g : Ω → E}
    (hf : ∀ i, AEStronglyMeasurable[m] (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hlim : ∀ l : StrongDual ℝ E, ∀ A, MeasurableSet A → μ A < ⊤ →
      TendstoInMeasure (μ.restrict A) (fun i ω ↦ l (f i ω)) u fun ω ↦ l (g ω)) :
    AEStronglyMeasurable[m] g μ := by
  refine aestronglyMeasurable_iff_aestronglyMeasurable_scalar_tests.2
    ⟨((aestronglyMeasurable_iff_scalar_tests (𝕜 := ℝ)).1 hg).1, fun l ↦ ?_⟩
  obtain ⟨ns, -, hns⟩ := exists_seq_tendsto_ae_of_forall_restrict (hlim l)
  exact MeasureTheory.aestronglyMeasurable_of_tendsto_ae'
    (fun n ↦ l.continuous.comp_aestronglyMeasurable (hf (ns n))) hns

end TauCeti

namespace MeasureTheory.AEStronglyMeasurable

variable {Ω 𝕜 E ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [SigmaFinite μ] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {u : Filter ι} [u.NeBot] [u.IsCountablyGenerated]
  {f : ι → Ω → E} {g : Ω → E} {b : Ω → ℝ}

/-- *Scalar convergence in measure preserves a.e. norm bounds.* On a σ-finite measure space, let
{lean}`g` be a.e. strongly measurable and, for every continuous {lean}`𝕜`-linear functional $`l`,
let the scalar functions $`l \circ f i` converge to $`l \circ g` in measure along a nontrivial
countably generated filter on every measurable set of finite measure. If eventually along the filter
$`\|f i\|` is bounded by {lean}`b` almost everywhere, then so is $`\|g\|`. -/
theorem ae_norm_le_of_tendstoInMeasure_restrict_strongDual (hg : AEStronglyMeasurable g μ)
    (hfb : ∀ᶠ i in u, ∀ᵐ ω ∂μ, ‖f i ω‖ ≤ b ω)
    (hlim : ∀ l : StrongDual 𝕜 E, ∀ A, MeasurableSet A → μ A < ⊤ →
      TendstoInMeasure (μ.restrict A) (fun i ω ↦ l (f i ω)) u fun ω ↦ l (g ω)) :
    ∀ᵐ ω ∂μ, ‖g ω‖ ≤ b ω := by
  refine hg.ae_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜) fun l hl ↦ ?_
  obtain ⟨ns, hns, hae⟩ := exists_seq_tendsto_ae_of_forall_restrict (hlim l)
  -- Along `ns` the bound holds from some index `N` on; shift the sequence past `N`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hfb)
  filter_upwards [hae, ae_all_iff.2 fun n ↦ hN (n + N) (Nat.le_add_left N n)] with ω hω hb
  refine le_of_tendsto' ((RCLike.continuous_re.tendsto _).comp
    ((tendsto_add_atTop_iff_nat N).2 hω)).abs fun n ↦ ?_
  simpa only [Function.comp_apply, one_mul] using
    (RCLike.abs_re_le_norm _).trans (l.le_of_opNorm_le_of_le hl (hb n))

/-- *Integrability of a dominated scalar limit in measure.* On a σ-finite measure space, let
{lean}`g` be a.e. strongly measurable and, for every continuous {lean}`𝕜`-linear functional $`l`,
let $`l \circ f i` converge to $`l \circ g` in measure along a nontrivial countably generated filter
on every measurable set of finite measure. If eventually along the filter $`\|f i\|` is bounded
almost everywhere by an integrable function {lean}`b`, then {lean}`g` is integrable. -/
theorem integrable_of_tendstoInMeasure_restrict_strongDual (hg : AEStronglyMeasurable g μ)
    (hb : Integrable b μ) (hfb : ∀ᶠ i in u, ∀ᵐ ω ∂μ, ‖f i ω‖ ≤ b ω)
    (hlim : ∀ l : StrongDual 𝕜 E, ∀ A, MeasurableSet A → μ A < ⊤ →
      TendstoInMeasure (μ.restrict A) (fun i ω ↦ l (f i ω)) u fun ω ↦ l (g ω)) :
    Integrable g μ :=
  hb.mono' hg (hg.ae_norm_le_of_tendstoInMeasure_restrict_strongDual hfb hlim)

end MeasureTheory.AEStronglyMeasurable
