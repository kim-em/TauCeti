/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Convex.Integral
import TauCeti.Topology.LimUnder
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The precise representative of a function

For a function $`f` on a metric measure space, the _precise representative_ is the limit of the
averages of $`f` over the closed balls $`\operatorname{closedBall}(x, r)` as $`r \to 0^+`, taken at
every point where this limit exists (and a junk value elsewhere). It depends only on the
almost-everywhere class of $`f`, and by the Lebesgue differentiation theorem it agrees almost
everywhere with $`f` when $`f` is locally integrable and the measure is doubling, or is any locally
finite measure on a finite-dimensional real normed space. It is therefore a canonical pointwise
choice of representative of an $`L^1_{\mathrm{loc}}` class, and the natural candidate for a
continuous representative.

The second half of the file turns bounds on the essential oscillation of $`f` on small balls into
continuity and Hölder estimates for the precise representative. If $`f` takes values almost
everywhere on $`\operatorname{ball}(x, r)` in a closed convex set $`S`, then the averages over the
closed balls around $`x` lie in $`S` once their radius is below $`r`, and so does their limit. This
gives:

* if the essential oscillation of $`f` on $`\operatorname{ball}(x, r)` tends to $`0` with $`r`, the
  averages converge at $`x`, and the precise representative is their limit there;
* if the essential oscillation of $`f` on $`\operatorname{ball}(x, r)` is at most $`C r^{\alpha}`
  for the points $`x` of a set $`s` and all radii $`r \le \rho`, and $`f` is essentially bounded
  near $`s`, then the precise representative is Hölder continuous on $`s` with exponent $`\alpha`;
* if $`f` is bounded, decays like $`(r / R)^{\alpha}` on the balls $`\operatorname{ball}(z, r)`
  centred outside a set $`U`, and satisfies an interior oscillation estimate on the balls inside
  $`U`, then the precise representative is Hölder continuous on the whole space with exponent
  $`\alpha`.

The second statement is how an a-priori estimate on the decay of the oscillation, such as the one
for solutions of elliptic equations in De Giorgi's theorem, becomes Hölder continuity of a
representative.

## Main declarations

* {forward}`TauCeti.MeasureTheory.preciseRepresentative`: the limit of the averages over shrinking
  closed balls.
* {forward}`TauCeti.MeasureTheory.preciseRepresentative_restrict_of_mem_nhds`: restricting the
  measure to a neighbourhood of a point does not change the precise representative there.
* {forward}`TauCeti.MeasureTheory.preciseRepresentative_congr_ae`: the precise representative
  depends only on the almost-everywhere class.
* {forward}`TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative`: a function locally
  integrable on an open set agrees almost everywhere there with its precise representative.
* {forward}`TauCeti.MeasureTheory.ae_eq_preciseRepresentative_of_hasBesicovitchCovering`: for any
  locally finite measure on a space with the Besicovitch covering property, a locally integrable
  function agrees almost everywhere with its precise representative.
* {forward}`TauCeti.MeasureTheory.ae_eq_restrict_inter_preciseRepresentative_restrict`: the same on
  $`s \cap t`, $`s` open, for the precise representative with respect to the restriction to $`t`.
* {forward}`TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt`: the precise
  representative at $`x` of a function equal almost everywhere near $`x` to a function $`g`
  continuous at $`x` is $`g(x)`;
  {forward}`TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt_of_measure_closedBall_ne_zero`
  asks only that the closed balls around $`x` have positive measure, as at a boundary point of an
  open set $`\Omega` for the restricted measure $`\mu|_{\Omega}`.
* {forward}`TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative`: the averages
  converge at points where the essential oscillation vanishes.
* {forward}`TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative_of_rpow`: the
  averages converge at points where the essential oscillation decays like a power of the radius.
* {forward}`TauCeti.MeasureTheory.dist_preciseRepresentative_le`: two points of a ball on which $`f`
  takes values in a closed ball of radius $`L` have precise representatives at distance at most
  $`2 L`.
* {forward}`TauCeti.MeasureTheory.holderOnWith_preciseRepresentative`: oscillation decaying like
  $`r^{\alpha}` makes the precise representative Hölder continuous.
* {forward}`TauCeti.MeasureTheory.holderWith_preciseRepresentative_of_forall_notMem`: interior
  oscillation estimates in $`U` and decay at the points outside $`U` combine into a global Hölder
  bound.

## References

* L. C. Evans, R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, §1.7 and §4.8
  (Lebesgue points and the precise representative).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_, proof
  of Theorem 8.29 (combining interior and boundary estimates into a global Hölder estimate).
-/

public section

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped NNReal

namespace TauCeti

namespace MeasureTheory

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E} {x : X}

variable (μ f) in
/-- The precise representative of {lean}`f` with respect to {lean}`μ`: at each point {lean}`x`, the
limit of the averages of {lean}`f` over $`\operatorname{closedBall}(x, r)` as $`r \to 0^+`. Where
this limit does not exist, the value is the junk value of {name}`limUnder`. -/
def preciseRepresentative (x : X) : E :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => ⨍ y in closedBall x r, f y ∂μ

/-- The precise representative is the limit of the averages over shrinking closed balls, whenever
this limit exists. -/
theorem preciseRepresentative_eq_of_tendsto {v : E}
    (h : Tendsto (fun r => ⨍ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 v)) :
    preciseRepresentative μ f x = v :=
  h.limUnder_eq

/-- Two precise representatives agree at {lean}`x` when the averages over
$`\operatorname{closedBall}(x, r)` agree for all small $`r > 0`. -/
theorem preciseRepresentative_eq_of_eventuallyEq {ν : Measure X}
    (h : (fun r => ⨍ y in closedBall x r, f y ∂μ) =ᶠ[𝓝[>] 0]
      fun r => ⨍ y in closedBall x r, g y ∂ν) :
    preciseRepresentative μ f x = preciseRepresentative ν g x :=
  Filter.limUnder_congr h

/-- The precise representative at {lean}`x` only depends on the almost-everywhere class of {lean}`f`
on a neighbourhood of {lean}`x`. -/
theorem preciseRepresentative_congr_ae_nhds {V : Set X} (hV : V ∈ 𝓝 x)
    (h : f =ᵐ[μ.restrict V] g) : preciseRepresentative μ f x = preciseRepresentative μ g x := by
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hV
  refine preciseRepresentative_eq_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact average_congr (ae_restrict_of_ae_restrict_of_subset
    ((closedBall_subset_closedBall hr.2.le).trans hsub) h)

/-- At a point {lean}`x`, the precise representative of {lean}`f` for the restriction of {lean}`μ`
to a neighbourhood of {lean}`x` is its precise representative for {lean}`μ`: small closed balls
about {lean}`x` lie in the neighbourhood. -/
theorem preciseRepresentative_restrict_of_mem_nhds {s : Set X} (hs : s ∈ 𝓝 x) :
    preciseRepresentative (μ.restrict s) f x = preciseRepresentative μ f x := by
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hs
  refine preciseRepresentative_eq_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [Measure.restrict_restrict_of_subset ((closedBall_subset_closedBall hr.2.le).trans hsub)]

/-- The precise representative only depends on the almost-everywhere class of {lean}`f`. -/
theorem preciseRepresentative_congr_ae (h : f =ᵐ[μ] g) :
    preciseRepresentative μ f = preciseRepresentative μ g :=
  funext fun _ => preciseRepresentative_congr_ae_nhds univ_mem (by rwa [Measure.restrict_univ])

/-- *Lebesgue differentiation for the precise representative.* For a uniformly locally doubling
measure, a function which is locally integrable on an open set {lean}`U` agrees almost everywhere on
{lean}`U` with its precise representative. -/
theorem ae_eq_restrict_preciseRepresentative [SecondCountableTopology X] [BorelSpace X]
    [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] [CompleteSpace E] {U : Set X}
    (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ) :
    f =ᵐ[μ.restrict U] preciseRepresentative μ f := by
  obtain ⟨u, hu, hUu, hint⟩ := hf.exists_nat_integrableOn
  -- On each piece `u n ∩ U`, apply the Lebesgue differentiation theorem to the integrable
  -- function `f` cut off outside the piece, which has the same precise representative there.
  have key : ∀ n, ∀ᵐ x ∂μ, x ∈ u n ∩ U → f x = preciseRepresentative μ f x := by
    intro n
    have hV : IsOpen (u n ∩ U) := (hu n).inter hU
    have hli : LocallyIntegrable ((u n ∩ U).indicator f) μ :=
      ((integrable_indicator_iff hV.measurableSet).2 (hint n)).locallyIntegrable
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hli 1] with x hx hxV
    have hlim := hx (fun _ => x) id tendsto_id
      (by filter_upwards [self_mem_nhdsWithin] with r hr using by simpa using (le_of_lt hr))
    rw [indicator_of_mem hxV] at hlim
    rw [preciseRepresentative_congr_ae_nhds (hV.mem_nhds hxV)
      (g := (u n ∩ U).indicator f) ?_, preciseRepresentative_eq_of_tendsto hlim]
    filter_upwards [self_mem_ae_restrict hV.measurableSet] with y hy
    rw [indicator_of_mem hy]
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [ae_all_iff.2 key] with x hx hxU
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hUu hxU)
  exact hx n ⟨hn, hxU⟩

/-- *Lebesgue differentiation for the precise representative.* For a uniformly locally doubling
measure, a locally integrable function agrees almost everywhere with its precise
representative. -/
theorem ae_eq_preciseRepresentative [SecondCountableTopology X] [BorelSpace X]
    [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] [CompleteSpace E]
    (hf : LocallyIntegrable f μ) : f =ᵐ[μ] preciseRepresentative μ f := by
  simpa using ae_eq_restrict_preciseRepresentative isOpen_univ (hf.locallyIntegrableOn univ)

/-- *Lebesgue differentiation for the precise representative*, for a locally finite measure on
a space with the Besicovitch covering property, such as a finite-dimensional real normed space: a
locally integrable function agrees almost everywhere with its precise representative. No doubling
property of the measure is needed, so this applies to the restriction of Lebesgue measure to an
arbitrary set. -/
theorem ae_eq_preciseRepresentative_of_hasBesicovitchCovering {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    {ν : Measure Y} [IsLocallyFiniteMeasure ν] [CompleteSpace E] {f : Y → E}
    (hf : LocallyIntegrable f ν) : f =ᵐ[ν] preciseRepresentative ν f := by
  filter_upwards [Besicovitch.ae_tendsto_average_closedBall ν hf] with x hx
  exact (preciseRepresentative_eq_of_tendsto hx).symm

/-- *Lebesgue differentiation for the precise representative of a restricted measure.* On a space
with the Besicovitch covering property, a function locally integrable for the restriction of a
locally finite measure {lean}`ν` to $`s \cap t`, with {lean}`s` open, agrees almost everywhere on
$`s \cap t` with its precise representative for {lean}`ν.restrict t`. -/
theorem ae_eq_restrict_inter_preciseRepresentative_restrict {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    {ν : Measure Y} [IsLocallyFiniteMeasure ν] [CompleteSpace E] {f : Y → E} {s t : Set Y}
    (hs : IsOpen s) (hf : LocallyIntegrable f (ν.restrict (s ∩ t))) :
    f =ᵐ[ν.restrict (s ∩ t)] preciseRepresentative (ν.restrict t) f := by
  filter_upwards [ae_eq_preciseRepresentative_of_hasBesicovitchCovering hf,
    ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae_restrict_mem hs.measurableSet)]
    with x hx hxs
  rw [hx, ← Measure.restrict_restrict hs.measurableSet,
    preciseRepresentative_restrict_of_mem_nhds (hs.mem_nhds hxs)]

section PositiveBalls

variable [CompleteSpace E]

/-- If {lean}`f` takes values almost everywhere on {lean}`ball x r` in a closed convex set
{lean}`S`, and the closed balls around {lean}`x` have positive measure, then the averages of
{lean}`f` over the closed balls around {lean}`x` of small radius lie in {lean}`S`. The positivity
holds at every point for a measure positive on open sets, and at the points of the closure of an
open set $`\Omega` for the restriction $`\mu|_{\Omega}` of such a measure when $`\Omega` is not too
thin there. -/
theorem eventually_setAverage_closedBall_mem_of_measure_closedBall_ne_zero
    (hμ : ∀ ε > 0, μ (closedBall x ε) ≠ 0) {S : Set E} (hSc : Convex ℝ S) (hS : IsClosed S)
    {r : ℝ} (hr : 0 < r) (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hfS : ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⨍ y in closedBall x ε, f y ∂μ ∈ S := by
  obtain ⟨t, ht, hint⟩ := hf
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem ht (ball_mem_nhds x hr))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hε' : closedBall x ε ⊆ t ∩ ball x r :=
    (closedBall_subset_closedBall hε.2.le).trans hsub
  have hfS' : ∀ᵐ y ∂μ.restrict (closedBall x ε), f y ∈ S :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hy => (hε' hy).2) hfS
  have hint' : IntegrableOn f (closedBall x ε) μ := hint.mono_set fun _ hy => (hε' hy).1
  by_cases hfin : μ (closedBall x ε) = ⊤
  · -- A ball of infinite measure has average `0`, and `0 ∈ S`, for otherwise `f` is bounded below
    -- in norm on a set of infinite measure and is not integrable.
    rw [setAverage_eq, Measure.real, hfin]
    simp only [ENNReal.toReal_top, inv_zero, zero_smul]
    by_contra h0S
    obtain ⟨d, hd, hdS⟩ := Metric.isOpen_iff.1 hS.isOpen_compl 0 h0S
    have hlow : ∀ᵐ y ∂μ.restrict (closedBall x ε), ENNReal.ofReal d ≤ ‖f y‖ₑ :=
      hfS'.mono fun y hy => by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (not_lt.1 fun h => hdS ?_ hy)
        simpa using h
    have h1 := lintegral_mono_ae hlow
    rw [lintegral_const, Measure.restrict_apply_univ, hfin,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hd).ne'] at h1
    exact hint'.2.ne (top_le_iff.1 h1)
  · exact hSc.set_average_mem hS (hμ ε hε.1) hfin hfS' hint'

/-- *The precise representative reproduces continuous representatives, at a point whose closed balls
have positive measure.* If {lean}`f` agrees almost everywhere near {lean}`x` with a function
{lean}`g` which is continuous at {lean}`x`, and every closed ball around {lean}`x` has positive
measure, then the precise representative of {lean}`f` at {lean}`x` is {lean}`g x`. -/
theorem preciseRepresentative_eq_of_continuousAt_of_measure_closedBall_ne_zero
    [OpensMeasurableSpace X] (hμ : ∀ ε > 0, μ (closedBall x ε) ≠ 0) {V : Set X}
    (hV : V ∈ 𝓝 x) (hf : IntegrableAtFilter f (𝓝 x) μ) (h : f =ᵐ[μ.restrict V] g)
    (hg : ContinuousAt g x) : preciseRepresentative μ f x = g x := by
  refine preciseRepresentative_eq_of_tendsto (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem hV (hg.preimage_mem_nhds (closedBall_mem_nhds (g x) (half_pos hε))))
  have hfg : ∀ᵐ y ∂μ.restrict (ball x δ), f y ∈ closedBall (g x) (ε / 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hy => (hsub hy).1) h,
      self_mem_ae_restrict measurableSet_ball] with y hy hyδ
    exact hy ▸ (hsub hyδ).2
  filter_upwards [eventually_setAverage_closedBall_mem_of_measure_closedBall_ne_zero hμ
    (convex_closedBall _ _) isClosed_closedBall hδ hf hfg] with r hr
  exact (mem_closedBall.1 hr).trans_lt (half_lt_self hε)

end PositiveBalls

section Oscillation

variable [CompleteSpace E] [μ.IsOpenPosMeasure]

/-- If {lean}`f` takes values almost everywhere on {lean}`ball x r` in a closed convex set
{lean}`S`, then so do its averages over the closed balls around {lean}`x` of small radius. -/
theorem eventually_setAverage_closedBall_mem {S : Set E} (hSc : Convex ℝ S) (hS : IsClosed S)
    {r : ℝ} (hr : 0 < r) (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hfS : ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⨍ y in closedBall x ε, f y ∂μ ∈ S :=
  eventually_setAverage_closedBall_mem_of_measure_closedBall_ne_zero
    (fun _ hε => (measure_closedBall_pos μ x hε).ne') hSc hS hr hf hfS

/-- If {lean}`f` takes values almost everywhere on {lean}`ball x r` in a closed convex set
{lean}`S`, and the averages of {lean}`f` over the closed balls around {lean}`x` converge, then the
precise representative of {lean}`f` at {lean}`x` lies in {lean}`S`. -/
theorem preciseRepresentative_mem {S : Set E} (hSc : Convex ℝ S) (hS : IsClosed S) {r : ℝ}
    (hr : 0 < r) (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hfS : ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ S)
    (hlim : Tendsto (fun ε => ⨍ y in closedBall x ε, f y ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f x))) :
    preciseRepresentative μ f x ∈ S :=
  hS.mem_of_tendsto hlim (eventually_setAverage_closedBall_mem hSc hS hr hf hfS)

/-- *The precise representative reproduces continuous representatives.* If {lean}`f` agrees almost
everywhere near {lean}`x` with a function {lean}`g` which is continuous at {lean}`x`, then the
precise representative of {lean}`f` at {lean}`x` is {lean}`g x`. -/
theorem preciseRepresentative_eq_of_continuousAt [OpensMeasurableSpace X] {V : Set X}
    (hV : V ∈ 𝓝 x) (hf : IntegrableAtFilter f (𝓝 x) μ) (h : f =ᵐ[μ.restrict V] g)
    (hg : ContinuousAt g x) : preciseRepresentative μ f x = g x :=
  preciseRepresentative_eq_of_continuousAt_of_measure_closedBall_ne_zero
    (fun _ hε => (measure_closedBall_pos μ x hε).ne') hV hf h hg

/-- The precise representative of a function agrees on an open set {lean}`U` with any function
{lean}`g` continuous on {lean}`U` which equals it almost everywhere on {lean}`U`. -/
theorem eqOn_preciseRepresentative_of_continuousOn [OpensMeasurableSpace X] {U : Set X}
    (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ) (h : f =ᵐ[μ.restrict U] g)
    (hg : ContinuousOn g U) :
    EqOn (preciseRepresentative μ f) g U := fun x hx =>
  preciseRepresentative_eq_of_continuousAt (hU.mem_nhds hx)
    (by simpa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] using hf x hx) h (hg.continuousAt
      (hU.mem_nhds hx))

/-- The precise representative of a locally integrable continuous function is the function
itself. -/
theorem preciseRepresentative_eq_self_of_continuous [OpensMeasurableSpace X]
    (hf : LocallyIntegrable f μ) (hcont : Continuous f) : preciseRepresentative μ f = f :=
  funext fun x => preciseRepresentative_eq_of_continuousAt univ_mem (hf x)
    (ae_of_all _ fun _ => rfl) hcont.continuousAt

/-- *Vanishing oscillation gives convergence of the averages.* If the essential oscillation of
{lean}`f` on $`\operatorname{ball}(x, r)` tends to $`0` with $`r`, in the sense that for every
$`\varepsilon > 0` the function takes values almost everywhere on some ball around {lean}`x` in a
closed ball of radius $`\varepsilon`, then the averages of {lean}`f` over the closed balls around
{lean}`x` converge to the precise representative of {lean}`f` at {lean}`x`. -/
theorem tendsto_setAverage_closedBall_preciseRepresentative
    (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hosc : ∀ ε > 0, ∃ r > 0, ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ closedBall c ε) :
    Tendsto (fun ε => ⨍ y in closedBall x ε, f y ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f x)) := by
  -- The averages form a Cauchy filter: eventually they all lie in a ball of radius `ε / 3`.
  have hcauchy : Cauchy (map (fun ε => ⨍ y in closedBall x ε, f y ∂μ) (𝓝[>] (0 : ℝ))) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨r, hr, c, hc⟩ := hosc (ε / 3) (by positivity)
    refine ⟨closedBall c (ε / 3),
      eventually_setAverage_closedBall_mem (convex_closedBall c _) isClosed_closedBall hr hf hc,
      fun a ha b hb => ?_⟩
    calc dist a b ≤ dist a c + dist b c := dist_triangle_right a b c
      _ ≤ ε / 3 + ε / 3 := add_le_add ha hb
      _ < ε := by linarith
  obtain ⟨v, hv⟩ := CompleteSpace.complete hcauchy
  exact tendsto_nhds_limUnder ⟨v, hv⟩

/-- If {lean}`f` takes values almost everywhere on {lean}`ball x r` in the closed ball
{lean}`closedBall c L`, then the precise representatives of {lean}`f` at {lean}`x` and at any
{lean}`y ∈ ball x r` are at distance at most $`2 L`, provided the averages of {lean}`f` over the
closed balls around {lean}`x` and around {lean}`y` converge. -/
theorem dist_preciseRepresentative_le {y : X} {c : E} {r L : ℝ} (hxy : dist x y < r)
    (hfx : IntegrableAtFilter f (𝓝 x) μ) (hfy : IntegrableAtFilter f (𝓝 y) μ)
    (hc : ∀ᵐ z ∂μ.restrict (ball x r), f z ∈ closedBall c L)
    (hlimx : Tendsto (fun ε => ⨍ z in closedBall x ε, f z ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f x)))
    (hlimy : Tendsto (fun ε => ⨍ z in closedBall y ε, f z ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f y))) :
    dist (preciseRepresentative μ f x) (preciseRepresentative μ f y) ≤ 2 * L := by
  have hxc := preciseRepresentative_mem (convex_closedBall c L) isClosed_closedBall
    (dist_nonneg.trans_lt hxy) hfx hc hlimx
  -- `ball y (r - dist x y) ⊆ ball x r`, so the hypothesis also holds on a ball around `y`.
  have hyc := preciseRepresentative_mem (convex_closedBall c L) isClosed_closedBall
    (sub_pos.2 hxy) hfy
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by rw [dist_comm]; linarith)) hc)
    hlimy
  calc _ ≤ dist (preciseRepresentative μ f x) c + dist (preciseRepresentative μ f y) c :=
        dist_triangle_right _ _ _
    _ ≤ L + L := add_le_add hxc hyc
    _ = 2 * L := by ring

/-- If {lean}`f` is essentially bounded by {lean}`M` on {lean}`ball x r` and the averages of
{lean}`f` over the closed balls around {lean}`x` converge, then the precise representative of
{lean}`f` at {lean}`x` has norm at most {lean}`M`. -/
theorem norm_preciseRepresentative_le {r M : ℝ} (hr : 0 < r)
    (hbdd : ∀ᵐ y ∂μ.restrict (ball x r), ‖f y‖ ≤ M)
    (hlim : Tendsto (fun ε => ⨍ y in closedBall x ε, f y ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f x))) :
    ‖preciseRepresentative μ f x‖ ≤ M := by
  by_cases hf : IntegrableAtFilter f (𝓝 x) μ
  · simpa using preciseRepresentative_mem (convex_closedBall (0 : E) M) isClosed_closedBall hr hf
      (by simpa using hbdd) hlim
  · -- Without integrability near `x` every average vanishes, so the precise representative is `0`.
    have hzero : (fun ε => ⨍ y in closedBall x ε, f y ∂μ) =ᶠ[𝓝[>] 0] fun _ => (0 : E) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hni : ¬ IntegrableOn f (closedBall x ε) μ := fun h =>
        hf ⟨closedBall x ε, closedBall_mem_nhds x hε, h⟩
      rw [setAverage_eq, integral_undef hni, smul_zero]
    have h0 : preciseRepresentative μ f x = 0 :=
      preciseRepresentative_eq_of_tendsto (tendsto_const_nhds.congr' hzero.symm)
    have hne : μ.restrict (ball x r) ≠ 0 := fun h =>
      (measure_ball_pos μ x hr).ne' (by simpa using congrArg (fun m : Measure X => m univ) h)
    have : NeBot (ae (μ.restrict (ball x r))) := ae_neBot.2 hne
    obtain ⟨y, hy⟩ := hbdd.exists
    rw [h0, norm_zero]
    exact (norm_nonneg _).trans hy

/-- *Power-law oscillation decay gives convergence of the averages.* Let $`\alpha > 0` and
$`\rho > 0`. If for every $`0 < r \le \rho` the function {lean}`f` takes values almost everywhere on
$`\operatorname{ball}(x, r)` in a closed ball of radius $`C r^{\alpha}`, then the averages of
{lean}`f` over the closed balls around {lean}`x` converge to the precise representative of {lean}`f`
at {lean}`x`. -/
theorem tendsto_setAverage_closedBall_preciseRepresentative_of_rpow {C α ρ : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hosc : ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ closedBall c (C * r ^ α)) :
    Tendsto (fun ε => ⨍ y in closedBall x ε, f y ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f x)) := by
  refine tendsto_setAverage_closedBall_preciseRepresentative hf fun ε hε => ?_
  have hcont : Continuous fun r : ℝ => C * r ^ α :=
    continuous_const.mul (Real.continuous_rpow_const hα.le)
  have h0 : Tendsto (fun r : ℝ => C * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using hcont.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
  obtain ⟨r, hrε, hr⟩ := ((h0.eventually (gt_mem_nhds hε)).and (Ioc_mem_nhdsGT hρ)).exists
  obtain ⟨c, hc⟩ := hosc r hr.1 hr.2
  exact ⟨r, hr.1, c, by filter_upwards [hc] with y hy using closedBall_subset_closedBall hrε.le hy⟩

/-- *Hölder continuity from oscillation decay.* Let {lean}`s` be a set, $`\rho > 0` and
$`\alpha > 0`. Suppose {lean}`f` is integrable near every point of {lean}`s`, essentially bounded by
{lean}`M` on the balls {lean}`ball x ρ`, $`x \in s`, and that its essential oscillation decays like
a power of the radius: for every $`x \in s` and $`0 < r \le \rho`, almost everywhere on
$`\operatorname{ball}(x, r)` the function takes values in a closed ball of radius $`C r^{\alpha}`.
Then the precise representative of {lean}`f` is Hölder continuous on {lean}`s` with exponent
{lean}`α`, with a constant depending only on {lean}`C`, {lean}`M`, {lean}`ρ` and {lean}`α`. -/
theorem holderOnWith_preciseRepresentative {s : Set X} {C M α ρ : ℝ≥0}
    (hα : 0 < α) (hρ : 0 < ρ) (hf : ∀ x ∈ s, IntegrableAtFilter f (𝓝 x) μ)
    (hosc : ∀ x ∈ s, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ closedBall c (C * r ^ (α : ℝ)))
    (hbdd : ∀ x ∈ s, ∀ᵐ y ∂μ.restrict (ball x ρ), ‖f y‖ ≤ M) :
    HolderOnWith (max (2 * C) (2 * M / ρ ^ (α : ℝ))) α (preciseRepresentative μ f) s := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have hρ' : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hlim : ∀ x ∈ s, Tendsto (fun ε => ⨍ y in closedBall x ε, f y ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f x)) := fun x hx =>
    tendsto_setAverage_closedBall_preciseRepresentative_of_rpow hα' hρ' (hf x hx) (hosc x hx)
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  push_cast
  rcases lt_or_ge (dist x y) ρ with hd | hd
  · -- Nearby points: both values lie in the closed ball of radius `C r^α` supplied by the
    -- oscillation bound on `ball x r`, for every `r ∈ (dist x y, ρ]`; let `r → dist x y`.
    have key : ∀ r, dist x y < r → r ≤ ρ →
        dist (preciseRepresentative μ f x) (preciseRepresentative μ f y) ≤
          2 * (C * r ^ (α : ℝ)) := fun r hdr hrρ => by
      obtain ⟨c, hc⟩ := hosc x hx r (dist_nonneg.trans_lt hdr) hrρ
      exact dist_preciseRepresentative_le hdr (hf x hx) (hf y hy) hc (hlim x hx) (hlim y hy)
    have hle : dist (preciseRepresentative μ f x) (preciseRepresentative μ f y) ≤
        2 * C * dist x y ^ (α : ℝ) := by
      have hcont : Continuous fun r : ℝ => (C : ℝ) * r ^ (α : ℝ) :=
        continuous_const.mul (Real.continuous_rpow_const hα'.le)
      have ht : Tendsto (fun r : ℝ => 2 * ((C : ℝ) * r ^ (α : ℝ))) (𝓝[>] (dist x y))
          (𝓝 (2 * (C * dist x y ^ (α : ℝ)))) :=
        (hcont.tendsto _).mono_left nhdsWithin_le_nhds |>.const_mul 2
      rw [mul_assoc]
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioc_mem_nhdsGT hd] with r hr
      exact key r hr.1 hr.2
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · -- Distant points: both values have norm at most `M`, and `2M ≤ (2M / ρ^α) dist^α`.
    have hbound : ∀ z ∈ s, ‖preciseRepresentative μ f z‖ ≤ M := fun z hz =>
      norm_preciseRepresentative_le hρ' (hbdd z hz) (hlim z hz)
    have _ : (0 : ℝ) < (ρ : ℝ) ^ (α : ℝ) := Real.rpow_pos_of_pos hρ' _
    calc dist (preciseRepresentative μ f x) (preciseRepresentative μ f y)
        ≤ ‖preciseRepresentative μ f x‖ + ‖preciseRepresentative μ f y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * M := by linarith [hbound x hx, hbound y hy]
      _ = 2 * M / ρ ^ (α : ℝ) * ρ ^ (α : ℝ) := by field_simp
      _ ≤ 2 * M / ρ ^ (α : ℝ) * dist x y ^ (α : ℝ) := by gcongr
      _ ≤ max (2 * C) (2 * M / ρ ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
        gcongr
        exact le_max_right _ _

end Oscillation

/-! ### Hölder continuity up to the boundary -/

section BoundaryDecay

omit [NormedSpace ℝ E] in
/-- The interior step of
{forward}`TauCeti.MeasureTheory.holderWith_preciseRepresentative_of_forall_notMem` at a point
{lean}`x` whose distance $`d` to the complement of {lean}`U` lies in $`[4 s, R / 4)`: the interior
estimate on $`\operatorname{ball}(x, d) \subseteq U`, where the decay at a point of the complement
within $`2 d` of {lean}`x` bounds {lean}`f`. -/
private theorem exists_ae_mem_closedBall_of_le_infDist_compl {U : Set X} {C₀ K N α R : ℝ≥0}
    (hbdry : ∀ z ∉ U, ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ᵐ y ∂μ.restrict (ball z r), ‖f y‖ ≤ N * (r / R) ^ (α : ℝ))
    (hint : ∀ x, ∀ r : ℝ, 0 < r → r ≤ R → ball x r ⊆ U → ∀ L : ℝ,
      (∀ᵐ y ∂μ.restrict (ball x r), ‖f y‖ ≤ L) → ∀ s : ℝ, 0 < s → s ≤ r / 2 →
      ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x s), f y ∈
        closedBall c (C₀ * (s / r) ^ (α : ℝ) * L + K * (s / R) ^ (α : ℝ)))
    {x : X} {s : ℝ} (hs : 0 < s) (hne : (Uᶜ).Nonempty) (hd4 : 4 * s ≤ infDist x Uᶜ)
    (hdR : infDist x Uᶜ < R / 4) :
    ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x s), f y ∈
      closedBall c ((3 ^ (α : ℝ) * C₀ * N + K) * (s / R) ^ (α : ℝ)) := by
  set d := infDist x Uᶜ
  have hd0 : 0 < d := by linarith
  obtain ⟨z, hz, hxz⟩ := (infDist_lt_iff hne).1 (by linarith : d < 2 * d)
  have hsub : ball x d ⊆ ball z (3 * d) := fun y hy => by
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x z]
  obtain ⟨c, hc⟩ := hint x d hd0 (by linarith) ball_infDist_compl_subset _
    (ae_restrict_of_ae_restrict_of_subset hsub (hbdry z hz (3 * d) (by positivity) (by linarith)))
    s hs (by linarith)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with y hy
  refine closedBall_subset_closedBall (le_of_eq ?_) hy
  have hprod : (s / d) ^ (α : ℝ) * (3 * d / R) ^ (α : ℝ) = 3 ^ (α : ℝ) * (s / R) ^ (α : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    field_simp
  linear_combination (C₀ * N : ℝ) * hprod

omit [NormedSpace ℝ E] in
/-- The oscillation bound behind
{forward}`TauCeti.MeasureTheory.holderWith_preciseRepresentative_of_forall_notMem`: at every point
{lean}`x` and scale $`0 < s \le R / 8`, the values of {lean}`f` on {lean}`ball x s` lie almost
everywhere in a closed ball of radius $`(5^{\alpha} (N + C_0 (N + M)) + K) (s / R)^{\alpha}`. -/
private theorem exists_ae_mem_closedBall_of_forall_notMem {U : Set X} {C₀ K M N α R : ℝ≥0}
    (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M)
    (hbdry : ∀ z ∉ U, ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ᵐ y ∂μ.restrict (ball z r), ‖f y‖ ≤ N * (r / R) ^ (α : ℝ))
    (hint : ∀ x, ∀ r : ℝ, 0 < r → r ≤ R → ball x r ⊆ U → ∀ L : ℝ,
      (∀ᵐ y ∂μ.restrict (ball x r), ‖f y‖ ≤ L) → ∀ s : ℝ, 0 < s → s ≤ r / 2 →
      ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x s), f y ∈
        closedBall c (C₀ * (s / r) ^ (α : ℝ) * L + K * (s / R) ^ (α : ℝ)))
    (x : X) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R / 8) :
    ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x s), f y ∈
      closedBall c ((5 ^ (α : ℝ) * (N + C₀ * (N + M)) + K) * (s / R) ^ (α : ℝ)) := by
  have hα' : (0 : ℝ) ≤ α := α.coe_nonneg
  have hR : (0 : ℝ) < R := by linarith
  have h3 : (3 : ℝ) ^ (α : ℝ) ≤ 5 ^ (α : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) hα'
  have h4 : (4 : ℝ) ^ (α : ℝ) ≤ 5 ^ (α : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) hα'
  have hsR0 : 0 ≤ (s / R) ^ (α : ℝ) := by positivity
  have hC₀ : (0 : ℝ) ≤ C₀ := C₀.coe_nonneg
  have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
  have hN : (0 : ℝ) ≤ N := N.coe_nonneg
  have hB : 0 ≤ 5 ^ (α : ℝ) * (C₀ * (N + M)) * (s / R) ^ (α : ℝ) + K * (s / R) ^ (α : ℝ) := by
    positivity
  by_cases hA : ∃ z ∉ U, dist x z < 4 * s
  · -- Near the complement of `U`: the decay on `ball z (5 s) ⊇ ball x s`.
    obtain ⟨z, hz, hxz⟩ := hA
    have hsub : ball x s ⊆ ball z (5 * s) := fun y hy => by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle y x z]
    refine ⟨0, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (hbdry z hz (5 * s) (by positivity) (by linarith))] with y hy
    rw [mem_closedBall, dist_zero_right]
    refine hy.trans ?_
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    linarith
  push Not at hA
  by_cases hfar : ball x (R / 4) ⊆ U
  · -- Far from the complement of `U`: the interior estimate on `ball x (R / 4)`.
    obtain ⟨c, hc⟩ := hint x (R / 4) (by linarith) (by linarith) hfar M
      (ae_restrict_of_ae hM) s hs (by linarith)
    refine ⟨c, ?_⟩
    filter_upwards [hc] with y hy
    refine closedBall_subset_closedBall ?_ hy
    rw [show s / (R / 4) = 4 * (s / R) by field_simp, Real.mul_rpow (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg (mul_nonneg hC₀ hM0) hsR0),
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 ^ (α : ℝ)) hN) hsR0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 ^ (α : ℝ)) (mul_nonneg hC₀ hN)) hsR0]
  · -- In between: the interior estimate on the largest ball around `x` inside `U`.
    obtain ⟨z, hzR, hz⟩ := not_subset.1 hfar
    have hne : (Uᶜ).Nonempty := ⟨z, hz⟩
    obtain ⟨c, hc⟩ := exists_ae_mem_closedBall_of_le_infDist_compl hbdry hint hs hne
      (by
        by_contra! hlt
        obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).1 hlt
        exact (hA y hy).not_gt hxy)
      ((infDist_le_dist_of_mem hz).trans_lt (mem_ball'.1 hzR))
    refine ⟨c, ?_⟩
    filter_upwards [hc] with y hy
    refine closedBall_subset_closedBall ?_ hy
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg hC₀ hN) hsR0),
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 ^ (α : ℝ)) hN) hsR0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 ^ (α : ℝ)) (mul_nonneg hC₀ hM0)) hsR0]

/-- *Hölder continuity from interior and boundary decay.* Let {lean}`U` be a set, $`R > 0` and
$`\alpha > 0`, and let {lean}`f` be locally integrable and essentially bounded by {lean}`M`. Suppose
that

* {lean}`f` decays at the points outside {lean}`U`: for $`z \notin U` and $`0 < r \le R`,
  $`\|f\| \le N (r / R)^{\alpha}` almost everywhere on $`\operatorname{ball}(z, r)`;
* {lean}`f` satisfies an interior oscillation estimate in {lean}`U`: whenever
  $`\operatorname{ball}(x, r) \subseteq U` with $`0 < r \le R` and $`\|f\| \le L` almost everywhere
  on $`\operatorname{ball}(x, r)`, then for $`0 < s \le r / 2` the values of {lean}`f` on
  $`\operatorname{ball}(x, s)` lie almost everywhere in a closed ball of radius
  $`C_0 (s / r)^{\alpha} L + K (s / R)^{\alpha}`.

Then the precise representative of {lean}`f` is Hölder continuous on the whole space with exponent
{lean}`α` and constant $`2 (5^{\alpha} (N + C_0 (N + M)) + K + 8^{\alpha} M) / R^{\alpha}`.

This is how an interior regularity estimate and a decay estimate at the points of the boundary
combine into a global Hölder estimate for the Dirichlet problem, with {lean}`U` the domain and
{lean}`f` the extension of the solution by zero. -/
theorem holderWith_preciseRepresentative_of_forall_notMem [CompleteSpace E]
    [μ.IsOpenPosMeasure] {U : Set X} {C₀ K M N α R : ℝ≥0} (hα : 0 < α) (hR : 0 < R)
    (hf : LocallyIntegrable f μ) (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M)
    (hbdry : ∀ z ∉ U, ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ᵐ y ∂μ.restrict (ball z r), ‖f y‖ ≤ N * (r / R) ^ (α : ℝ))
    (hint : ∀ x, ∀ r : ℝ, 0 < r → r ≤ R → ball x r ⊆ U → ∀ L : ℝ,
      (∀ᵐ y ∂μ.restrict (ball x r), ‖f y‖ ≤ L) → ∀ s : ℝ, 0 < s → s ≤ r / 2 →
      ∃ c : E, ∀ᵐ y ∂μ.restrict (ball x s), f y ∈
        closedBall c (C₀ * (s / r) ^ (α : ℝ) * L + K * (s / R) ^ (α : ℝ))) :
    HolderWith (2 * (5 ^ (α : ℝ) * (N + C₀ * (N + M)) + K + 8 ^ (α : ℝ) * M) / R ^ (α : ℝ)) α
      (preciseRepresentative μ f) := by
  have hR' : (0 : ℝ) < R := hR
  set B : ℝ≥0 := 5 ^ (α : ℝ) * (N + C₀ * (N + M)) + K with hB
  have hρ : ((R / 8 : ℝ≥0) : ℝ) = R / 8 := by rw [NNReal.coe_div, NNReal.coe_ofNat]
  -- The oscillation bound `B (s / R)^α = (B / R^α) s^α` on the balls of radius `s ≤ R / 8`.
  have key := holderOnWith_preciseRepresentative (μ := μ) (f := f) (s := univ)
    (C := B / R ^ (α : ℝ)) (M := M) (ρ := R / 8) hα (by positivity) (fun x _ => hf x)
    (fun x _ s hs hsR => by
      obtain ⟨c, hc⟩ := exists_ae_mem_closedBall_of_forall_notMem hM hbdry hint x hs
        (hρ ▸ hsR)
      refine ⟨c, ?_⟩
      convert hc using 4
      rw [NNReal.coe_div, NNReal.coe_rpow, Real.div_rpow hs.le hR'.le, hB]
      push_cast
      ring)
    (fun x _ => ae_restrict_of_ae hM)
  rw [← holderOnWith_univ]
  have h8 : (0 : ℝ) ≤ 8 ^ (α : ℝ) * M := by positivity
  refine key.mono_const (max_le ?_ ?_) <;> rw [← NNReal.coe_le_coe] <;> push_cast
  · rw [mul_div_assoc]
    gcongr
    linarith
  · rw [Real.div_rpow hR'.le (by norm_num), div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [B.coe_nonneg]

end BoundaryDecay

end MeasureTheory

end TauCeti
