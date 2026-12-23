/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import TauCeti.Analysis.Complex.HolomorphicSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic continuation as a lift to the étalé space of holomorphic germs

{module}`TauCeti.Analysis.Complex.Conformal.Continuation.Basic` defines
{name}`TauCeti.IsAnalyticContinuationAlong` — a family $`f` of functions carrying, at each parameter
time $`t`, a germ at $`\gamma t`, locally represented by a single holomorphic function — and its
docstring records, without proof, that

> reading the germs as points of the étale space of holomorphic germs over $`\mathbb{C}`, the
condition says > precisely that $`t \mapsto (\text{germ of } f(t) \text{ at } \gamma(t))` is a
continuous lift of $`\gamma`.

{module}`TauCeti.Analysis.Complex.HolomorphicSheaf` builds that space. This file proves the sentence
({forward}`TauCeti.isAnalyticContinuationAlong_iff_continuousOn_germPoint`). The étalé projection is
a separated local homeomorphism, which is exactly what Mathlib's abstract monodromy theorem
{name (scope := "Mathlib.Topology.Homotopy.Lifting")}`IsLocalHomeomorph.monodromy_theorem` asks of a
map, so that theorem applies verbatim to holomorphic germs.

## The dictionary

Given that each $`f(t)` is analytic at $`\gamma t`, the two remaining clauses of a continuation —
that the path is continuous and that nearby parameter times carry the same germ — and continuity of
$`t \mapsto \operatorname{germPoint}(f(t), \gamma(t))` say the same thing, and the proof is a
translation in both directions of the same fact about the étalé topology, namely that the germs of
one section over one open set form a neighbourhood of each of them:

* forwards, $`f(t)` and $`f(t_0)` agreeing on a neighbourhood of $`\gamma(t)` for $`t` near $`t_0`
  says the germ map agrees near $`t_0` with $`\operatorname{germPoint}(f(t_0)) \circ \gamma`, and
  the germ map of a _single_ holomorphic function is continuous
  ({name}`TauCeti.HolomorphicPresheaf.continuousOn_germPoint`), being the section of the étalé space
  that function sweeps out;
* backwards, continuity puts the lifted point, for $`t` near $`t_0`, in the set of germs of one
  section representing $`f t_0`, and reading that membership back through
  {name}`TauCeti.HolomorphicPresheaf.germAt_eq_iff` — the identity of two germs is the eventual
  identity of two analytic functions — is the locality clause.

The base point of the lift is $`\gamma t` by construction
({name}`TauCeti.HolomorphicPresheaf.base_germPoint`), so no separate lifting condition has to be
stated, and continuity of $`\gamma` itself need not be assumed: it is continuity of the lift
composed with the continuous étalé projection. In the other direction a continuous map into the
étalé space is a continuation of its own representatives
({forward}`TauCeti.isAnalyticContinuationAlong_repFun`), so the two notions are interchangeable
rather than merely comparable.

## Monodromy, and what this does not replace

{module -checked}`TauCeti.Analysis.Complex.Conformal.Monodromy` proves the monodromy theorem for
germ families directly, by a metric stability argument. Mathlib's abstract theorem now applies
directly to the separated local homeomorphism built here: it is stated about continuous lifts of the
rows of a homotopy rel endpoints, not about germ families. It does not replace
{name (scope := "TauCeti.Analysis.Complex.Conformal.Monodromy")}`TauCeti.monodromy_theorem_of_free_homotopy`,
whose homotopy is allowed to move the endpoints and whose conclusion is a continuation along the
path the far endpoint sweeps out; Mathlib's abstract theorem is rel endpoints and gives an equality
of points, so the free-homotopy form remains the business of the metric engine in
{module -checked}`TauCeti.Analysis.Complex.Conformal.Monodromy`. What is gained here is the
interface: monodromy for holomorphic germs is now an instance of covering-space-style path lifting,
the vocabulary in which deck groups and uniformization are phrased.

## Main results

* {forward}`TauCeti.isAnalyticContinuationAlong_iff_continuousOn_germPoint` — *a continuation along
  a path is exactly a continuous lift of that path to the étalé space of holomorphic germs*.
* {forward}`TauCeti.isAnalyticContinuationAlong_repFun` — the converse reading: a continuous map
  into the étalé space continues the germs it carries along its own base path.

## Generality

The germs are germs of maps $`\mathbb{C} \to E` into a complex Banach space $`E`, the generality of
both {name}`TauCeti.IsAnalyticContinuationAlong` and the sheaf built in
{module}`TauCeti.Analysis.Complex.HolomorphicSheaf`. The two restrictions on $`E` are the ones that
file records: {lean}`Type` rather than {lean}`Type*`, for a universe reason of Mathlib's étalé
space, and completeness, which {name}`AnalyticAt.exists_ball_analyticOnNhd` asks for. The parameter
space $`X` and the parameter set $`s` are arbitrary, as in
{module}`TauCeti.Analysis.Complex.Conformal.Continuation.Basic`: nothing below needs the parameter
set to be an interval.

## References

* L. Ahlfors, _Complex Analysis_, Ch. 8 §1.
* O. Forster, _Lectures on Riemann Surfaces_ (GTM 81), §§6--7.
-/

public section

namespace TauCeti

open CategoryTheory Metric Opposite Set TopologicalSpace Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {X : Type*} [TopologicalSpace X] {f : X → ℂ → E} {γ : X → ℂ} {s : Set X}

/-! ### A continuation along a path is a continuous lift -/

/-- *Analytic continuation along a path is a continuous lift to the étalé space of holomorphic
germs.* Assume each $`f(t)` is analytic at $`\gamma t`. Then {lean}`f` is an analytic continuation
along {lean}`γ` exactly when the germ it carries, read as a point of the étalé space of holomorphic
germs, depends continuously on the parameter.

Neither remaining clause of a continuation has to be assumed. The lifting condition is automatic,
the germ point of $`f(t)` at $`\gamma t` sitting over $`\gamma t` by construction, and continuity of
{lean}`γ` is continuity of the lift composed with the étalé projection. So the content of the
equivalence is that the locality clause of a continuation — nearby parameter times carry the same
germ — is continuity in the étalé topology. -/
theorem isAnalyticContinuationAlong_iff_continuousOn_germPoint
    (hf : ∀ t ∈ s, AnalyticAt ℂ (f t) (γ t)) :
    IsAnalyticContinuationAlong f γ s ↔
      ContinuousOn (fun t => HolomorphicPresheaf.germPoint (f t) (γ t)) s := by
  constructor
  · intro hcont t₀ ht₀
    obtain ⟨r, hr, hball⟩ := (hf t₀ ht₀).exists_ball_analyticOnNhd
    have hat : ContinuousAt (HolomorphicPresheaf.germPoint (f t₀)) (γ t₀) :=
      (HolomorphicPresheaf.continuousOn_germPoint
        (U := ⟨ball (γ t₀) r, isOpen_ball⟩) hball).continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self hr))
    refine (hat.comp_continuousWithinAt (hcont.continuousOn t₀ ht₀)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [hcont.locallyEq t₀ ht₀] with t ht using HolomorphicPresheaf.germPoint_congr ht
  · intro hcont
    have hγ : ContinuousOn γ s := by
      have hbase := (TopCat.Presheaf.EtaleSpace.continuous_base
        (holomorphicPresheaf E)).comp_continuousOn hcont
      simpa only [Function.comp_def, HolomorphicPresheaf.base_germPoint] using hbase
    refine ⟨hγ, hf, fun t ht => ?_⟩
    obtain ⟨r, hr, hball⟩ := (hf t ht).exists_ball_analyticOnNhd
    set B : Opens (TopCat.of ℂ) := ⟨ball (γ t) r, isOpen_ball⟩
    have hbB : γ t ∈ B := mem_ball_self hr
    set sec := HolomorphicPresheaf.toSection B (f t) hball
    have hsec : HolomorphicPresheaf.sectionFun sec =ᶠ[𝓝 (γ t)] f t :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hbB)
        (HolomorphicPresheaf.sectionFun_toSection hball)
    have hgerm : (holomorphicPresheaf E).germ B (γ t) hbB sec =
        (HolomorphicPresheaf.germPoint (f t) (γ t)).germ :=
      (HolomorphicPresheaf.germAt_eq_germ_of_eventuallyEq hbB sec hsec).symm
    have hnbhd := TopCat.Presheaf.EtaleSpace.eventually_nhds
      (HolomorphicPresheaf.germPoint (f t) (γ t)) hbB sec hgerm
    filter_upwards [(hcont t ht).eventually hnbhd, self_mem_nhdsWithin] with u hu hus
    obtain ⟨hbu, hgu⟩ := hu
    have h₁ : HolomorphicPresheaf.germAt (f u) (γ u) =
        HolomorphicPresheaf.germAt (HolomorphicPresheaf.sectionFun sec) (γ u) :=
      hgu.trans (HolomorphicPresheaf.germAt_eq_germ hbu sec).symm
    have h₂ : f u =ᶠ[𝓝 (γ u)] HolomorphicPresheaf.sectionFun sec :=
      (HolomorphicPresheaf.germAt_eq_iff (hf u hus)
        (HolomorphicPresheaf.analyticOnNhd_sectionFun sec _ hbu)).mp h₁
    exact h₂.trans (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hbu)
      (HolomorphicPresheaf.sectionFun_toSection hball))

/-- *A continuous map into the étalé space continues its own representatives.* Choosing at each
parameter time a holomorphic representative of the germ carried there gives an analytic
continuation along the base path of the lift.

Together with {name}`TauCeti.isAnalyticContinuationAlong_iff_continuousOn_germPoint` this says that
continuations along a path and continuous lifts of it are the same data, up to the choice of a
representative for a germ. -/
theorem isAnalyticContinuationAlong_repFun {Γ : X → (holomorphicPresheaf E).EtaleSpace}
    (hΓ : ContinuousOn Γ s) :
    IsAnalyticContinuationAlong (fun t => HolomorphicPresheaf.repFun (Γ t))
      (fun t => (Γ t).base) s := by
  refine (isAnalyticContinuationAlong_iff_continuousOn_germPoint
    (fun t _ => HolomorphicPresheaf.analyticAt_repFun (Γ t))).mpr ?_
  simpa only [HolomorphicPresheaf.germPoint_repFun] using hΓ

end TauCeti
