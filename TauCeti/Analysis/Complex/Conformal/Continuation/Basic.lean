/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.LocallyConstant.Preconnected
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.LocallyConstant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic continuation along a path

An *analytic continuation along a path* $`\gamma` is the classical device that turns a single
holomorphic germ into a multi-valued function: one carries the germ along $`\gamma`, re-expanding it
at each parameter time. This file introduces that notion and proves its fundamental property, that a
continuation is *determined by its initial germ*.

A continuation is recorded as a family $`f : X \to \mathbb{C} \to E` of functions indexed by the
path parameter, subject to the requirement that $`f(t)` be analytic at $`\gamma t` and that the germ
of $`f(u)` at $`\gamma u` agree with the germ of $`f(t)` at $`\gamma u` for all $`u` near $`t`.
Equivalently — and this is the way to read the definition — the assignment
$`t \mapsto (\text{germ of } f(t) \text{ at } \gamma t)` is a _continuous lift_ of $`\gamma` to the
étale space of holomorphic germs — literally so, by
{name (scope := "TauCeti.Analysis.Complex.Conformal.Continuation.Etale")}`TauCeti.isAnalyticContinuationAlong_iff_continuousOn_germPoint`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.Continuation.Etale`. The classical "chain of
overlapping discs" definition is the same condition written with explicit discs; the germ
formulation avoids carrying the discs around.

The parameter space $`X` is an arbitrary topological space, and the parameter set
{forward_lean}`(s : Set X)` is constrained only by {name}`IsPreconnected` where the mathematics
needs it. Nothing here uses the order or the field structure of the reals, so the usual
$`X = \mathbb{R}` with {forward_lean}`s = Set.Icc 0 1` and Mathlib's {name}`Path`, whose parameter
space is {name}`unitInterval`, are both directly available.

## Generality

The germs carried are germs of maps $`\mathbb{C} \to E` into a complex normed space $`E`. The
generality is free rather than speculative: every analytic fact this file consumes is one Mathlib
already states for maps into an arbitrary normed space, so the scalar case is not one line shorter.
The uniqueness theorem rests on Mathlib's identity principle
{name}`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` and on the openness of the analyticity
locus {name}`AnalyticAt.exists_ball_analyticOnNhd`; {name}`DifferentiableOn.analyticOnNhd` produces
continuations from holomorphy; and the closure lemmas below consume {name}`AnalyticAt.deriv`,
{name}`AnalyticAt.add` and {name}`AnalyticAt.neg`, and {name}`AnalyticAt.mul` and
{name}`AnalyticAt.pow` for the two that multiply germs. These are inputs consumed from Mathlib at
whatever generality Mathlib provides; the conformal-mapping theorems that consume this file — the
monodromy theorem ({module -checked}`TauCeti.Analysis.Complex.Conformal.Monodromy`) and global
branches ({module -checked}`TauCeti.Analysis.Complex.Conformal.GlobalBranch`) — are scalar and stay
scalar, instantiating $`E = \mathbb{C}`.

Completeness of $`E` is asked for only where the Mathlib inputs ask for it: the derivative closure
{forward}`TauCeti.IsAnalyticContinuationAlong.deriv`, the construction from holomorphy
{forward}`TauCeti.IsAnalyticContinuationAlong.of_differentiableOn` (with their
{forward (full := TauCeti.ContinuesAlong)}`ContinuesAlong` and
{forward (full := TauCeti.ContinuesInside)}`ContinuesInside` counterparts), and the comparison lemma
{forward}`TauCeti.IsAnalyticContinuationAlong.eventuallyEq_of_mapsTo`. The definition itself, the
gluing and reparametrisation lemmas, the closure under sums and products, and the whole uniqueness
theorem {forward}`TauCeti.IsAnalyticContinuationAlong.eventuallyEq` with its consequences hold for
every complex normed space $`E`: the uniqueness argument passes to {name}`UniformSpace.Completion`
of $`E`, which is complete and into which $`E` embeds injectively, so that
{name}`AnalyticAt.exists_ball_analyticOnNhd` applies to the composites with the embedding.

The _domain_ stays $`\mathbb{C}`: a path in a higher-dimensional domain is not the object the
monodromy theorem and its consumers are about, and {name}`deriv` — under which continuations are
closed below — is one-dimensional. The two closure lemmas that multiply germs,
{forward}`TauCeti.IsAnalyticContinuationAlong.mul` and
{forward}`TauCeti.IsAnalyticContinuationAlong.pow`, ask for a complex normed algebra $`A` in place
of $`E`, again the generality at which Mathlib states {name}`AnalyticAt.mul`.

## The uniqueness theorem

{forward}`TauCeti.IsAnalyticContinuationAlong.eventuallyEq`: two continuations along the same path
over a preconnected parameter set whose germs agree at one parameter time agree at every parameter
time.

The proof is the standard connectedness argument. Germ agreement is a _locally constant_ property of
the parameter: at a time $`t`, both $`f(t)` and $`g(t)`, composed with the embedding into the
completion of $`E`, are analytic on a common disc $`D` about $`\gamma t`, so by the identity
principle ({name}`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) their germs agree at one
point of $`D` exactly when they agree at every point of $`D` (the embedding is injective, so
agreement of the composites is agreement of the germs) — and for $`u` near $`t` the point
$`\gamma u` lies in $`D` while the germs of $`f(u), g(u)` at $`\gamma u` are those of $`f(t), g(t)`.
A locally constant property on a preconnected parameter set is constant
({name}`IsLocallyConstant.apply_eq_of_preconnectedSpace`).

## Continuability as a property of the initial germ

A continuation is determined by its initial germ, so _being continuable_ is a property of that germ
alone. {forward}`TauCeti.ContinuesAlong` records it for a single path of the unit interval, and
{forward}`TauCeti.ContinuesInside` for every path inside a domain issuing from a base point; both
transport across eventual equality of the initial function ({forward}`TauCeti.continuesAlong_congr`,
{forward}`TauCeti.continuesInside_congr`). {forward}`TauCeti.ContinuesInside` is the hypothesis of
the monodromy theorem for a simply connected domain
({module -checked}`TauCeti.Analysis.Complex.Conformal.GlobalBranch`).

Both predicates are closed under the additive and the ring operations and under differentiation,
because a continuation of a combination of germs is the corresponding combination of continuations
of the parts: the closure lemmas of {forward}`TauCeti.IsAnalyticContinuationAlong` transport to them
verbatim, with no choice of continuation to reconcile. A function analytic at every point of a
continuous path continues along it via the constant family
({forward}`TauCeti.ContinuesAlong.of_analyticAt`), so continuability is a condition one may check on
the pieces of a germ built from simpler ones. They are also closed under concatenating paths, which
{module -checked}`TauCeti.Analysis.Complex.Conformal.Continuation.Trans` proves.

## Relation to the monodromy theorem

This is the prerequisite that the monodromy theorem needs: uniqueness of the continuation along a
_fixed_ path. The monodromy theorem itself compares continuations along _homotopic_ paths, and in
the étale-space picture is an instance of Mathlib's abstract
{name (scope := "Mathlib.Topology.Homotopy.Lifting")}`IsLocalHomeomorph.monodromy_theorem`
({module -checked}`Mathlib.Topology.Homotopy.Lifting`), whose docstring describes exactly this
application; the uniqueness proved here is the concrete form of the separatedness hypothesis that
abstract theorem consumes. That étale space is built in
{module -checked}`TauCeti.Analysis.Complex.HolomorphicSheaf`, and
{module -checked}`TauCeti.Analysis.Complex.Conformal.Continuation.Etale` supplies the
continuation/lift correspondence needed to apply the abstract theorem to it.

## Main definitions and results

* {forward}`TauCeti.IsAnalyticContinuationAlong` — $`f` is an analytic continuation along $`\gamma`
  over the parameter set $`s`.
* {forward}`TauCeti.IsAnalyticContinuationAlong.const`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.of_differentiableOn` — a holomorphic function
  continues itself along any path in its domain.
* {forward}`TauCeti.IsAnalyticContinuationAlong.congr`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.congr_path` — only the carried germs matter, and
  only the values of the path on the parameter set.
* {forward}`TauCeti.IsAnalyticContinuationAlong.union`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.extend_Iic` — continuations glue over two *closed*
  parameter sets, and an initial-segment continuation extends across $`[t_1, t_2]` by any
  continuation over $`[t_1, t_2]` matching its terminal germ.
* {forward}`TauCeti.IsAnalyticContinuationAlong.deriv`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.add`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.mul`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.neg`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.sub`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.pow`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.analyticAt_comp`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.comp_analyticAt`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.eval`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.pi`,
  {forward}`TauCeti.IsAnalyticContinuationAlong.castLE` — continuations are closed under the
  germ-wise operations, analytic post- and pre-composition, and finite-product projection, assembly,
  and truncation.
* {forward}`TauCeti.IsAnalyticContinuationAlong.reparam` — a continuation transports along any
  reparametrisation of the path by a continuous map into its parameter set, of which restriction to
  a smaller parameter set ({forward}`TauCeti.IsAnalyticContinuationAlong.mono`) is the identity
  case.
* {forward}`TauCeti.IsAnalyticContinuationAlong.eventuallyEq` — *uniqueness*: a continuation over a
  preconnected parameter set is determined by its germ at a single time.
* {forward}`TauCeti.IsAnalyticContinuationAlong.eventuallyEq_of_mapsTo` — continuing a holomorphic
  function along a path that stays inside its domain gives that function back.
* {forward}`TauCeti.ContinuesAlong`, {forward}`TauCeti.ContinuesInside` — continuability of a germ
  along one path, and along every path inside a domain. Neither body is exposed; downstream files
  use them through {forward}`TauCeti.continuesAlong_iff_exists`,
  {forward}`TauCeti.ContinuesInside.continuesAlong` and
  {forward}`TauCeti.ContinuesInside.of_forall`.
* {forward}`TauCeti.ContinuesAlong.add`, {forward}`TauCeti.ContinuesAlong.mul`,
  {forward}`TauCeti.ContinuesAlong.neg`, {forward}`TauCeti.ContinuesAlong.sub`,
  {forward}`TauCeti.ContinuesAlong.pow`, {forward}`TauCeti.ContinuesAlong.deriv`,
  {forward}`TauCeti.ContinuesAlong.analyticOnNhd_univ_comp`,
  {forward}`TauCeti.ContinuesAlong.comp_analyticAt`, {forward}`TauCeti.ContinuesAlong.eval`,
  {forward}`TauCeti.ContinuesAlong.pi`, {forward}`TauCeti.ContinuesAlong.castLE` and their
  {forward}`TauCeti.ContinuesInside` counterparts (with
  {forward}`TauCeti.ContinuesInside.comp_analyticOnNhd`) — continuability of a germ is inherited by
  sums, products, differences, powers, derivatives, analytic post- and pre-composition, and
  finite-product projection, assembly, and truncation.

## References

* L. Ahlfors, _Complex Analysis_, Ch. 8 §1.
* J. B. Conway, _Functions of One Complex Variable I_ (GTM 11), Ch. IX §2–3.
* W. Rudin, _Real and Complex Analysis_, Ch. 16.
-/

public section

namespace TauCeti

open Filter Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] {f g : X → ℂ → E} {γ : X → ℂ} {s : Set X}

/-! ### Germ agreement is a locally constant property -/

/-- Two functions analytic on a ball whose germs agree at one point of the ball have equal germs
at every point of the ball. This is the identity principle in germ form: the ball is preconnected,
so agreement near one of its points propagates to all of it, and the ball is open, so agreement on
it is agreement near each of its points. -/
theorem eventuallyEq_nhds_of_analyticOnNhd_ball {F G : ℂ → E} {c : ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball c r)) (hG : AnalyticOnNhd ℂ G (ball c r)) {z w : ℂ}
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) (h : F =ᶠ[𝓝 z] G) :
    F =ᶠ[𝓝 w] G :=
  eventually_of_mem (isOpen_ball.mem_nhds hw)
    (hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball c r).isPreconnected hz h)

/-- *Germ agreement is locally constant.* If {lean}`F` and {lean}`G` are both analytic at {lean}`z`,
then for all $`w` near {lean}`z` the germs of {lean}`F` and {lean}`G` agree at $`w` exactly when
they agree at {lean}`z`. -/
theorem eventually_eventuallyEq_iff_of_analyticAt {F G : ℂ → E} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z) :
    ∀ᶠ w in 𝓝 z, ((F =ᶠ[𝓝 w] G) ↔ (F =ᶠ[𝓝 z] G)) := by
  -- pass to the completion, which is complete, and use that the embedding is injective
  let e : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hiff : ∀ w, (F =ᶠ[𝓝 w] G) ↔ (e ∘ F =ᶠ[𝓝 w] e ∘ G) := fun w =>
    ⟨fun h => h.mono fun _ hx => congrArg e hx,
      fun h => h.mono fun _ hx => UniformSpace.Completion.coe_injective E hx⟩
  obtain ⟨r₁, hr₁, hF'⟩ := (e.analyticAt (F z) |>.comp hF).exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hG'⟩ := (e.analyticAt (G z) |>.comp hG).exists_ball_analyticOnNhd
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hFr : AnalyticOnNhd ℂ (e ∘ F) (ball z (min r₁ r₂)) :=
    hF'.mono (ball_subset_ball (min_le_left _ _))
  have hGr : AnalyticOnNhd ℂ (e ∘ G) (ball z (min r₁ r₂)) :=
    hG'.mono (ball_subset_ball (min_le_right _ _))
  have hz : z ∈ ball z (min r₁ r₂) := mem_ball_self hr
  filter_upwards [ball_mem_nhds z hr] with w hw
  rw [hiff, hiff]
  exact ⟨fun h => eventuallyEq_nhds_of_analyticOnNhd_ball hFr hGr hw hz h,
    fun h => eventuallyEq_nhds_of_analyticOnNhd_ball hFr hGr hz hw h⟩

/-! ### Analytic continuation along a path -/

/-- {lean}`IsAnalyticContinuationAlong f γ s` says that the family {lean}`f` is an *analytic
continuation along the path {lean}`γ`* over the parameter set {lean}`s`: for each parameter time
$`t \in s` the function $`f(t)` is analytic at the point $`\gamma t`, and the germ carried at time
$`t` is locally constant in $`t`, in the sense that $`f(u)` and $`f(t)` have the same germ at
$`\gamma u` for every $`u \in s` close enough to $`t`.

Only the germ of $`f(t)` at $`\gamma t` matters; the values of $`f(t)` away from $`\gamma t` are
unconstrained. Reading the germs as points of the étale space of holomorphic germs over
$`\mathbb{C}`, the condition says precisely that
$`t \mapsto (\text{germ of } f(t) \text{ at } \gamma t)` is a continuous lift of {lean}`γ`; that is
{name (scope := "TauCeti.Analysis.Complex.Conformal.Continuation.Etale")}`TauCeti.isAnalyticContinuationAlong_iff_continuousOn_germPoint`.
-/
structure IsAnalyticContinuationAlong (f : X → ℂ → E) (γ : X → ℂ) (s : Set X) : Prop where
  /-- The path is continuous on the parameter set. -/
  continuousOn : ContinuousOn γ s
  /-- At each parameter time the carried function is analytic at the corresponding path point. -/
  analyticAt : ∀ t ∈ s, AnalyticAt ℂ (f t) (γ t)
  /-- The carried germ varies continuously: nearby parameter times carry the same germ. -/
  locallyEq : ∀ t ∈ s, ∀ᶠ u in 𝓝[s] t, f u =ᶠ[𝓝 (γ u)] f t

namespace IsAnalyticContinuationAlong

/-- *A continuation transports along a reparametrisation of the path.* Precomposing both the family
and the path with a map {lean}`φ` of parameters that is continuous on {lean}`s'` and sends
{lean}`s'` into {lean}`s` again gives a continuation, over {lean}`s'` and along the reparametrised
path $`\gamma \circ \varphi`.

Nothing further is asked of {lean}`φ` — it need not be injective, monotone, or cover {lean}`s` — so
this covers restriction ({forward}`TauCeti.IsAnalyticContinuationAlong.mono`, the case
$`\varphi = id`), reversal of a path, and the passage between the parameter conventions
$`X = \mathbb{R}` with $`s = \operatorname{Icc}(0, 1)` and {forward_lean}`X = unitInterval` with
{lean}`s = Set.univ` that this file's two layers use. Only this direction is claimed: if
$`\varphi '' s'` fails to cover {lean}`s` then part of the original path is dropped, so continuing
along $`\gamma \circ \varphi` does not in general continue along {lean}`γ`. The germ carried at a
reparametrised time is by construction the germ carried at the original time, so no uniqueness
argument is needed: the conclusion is about the _same_ family, read along {lean}`φ`. -/
theorem reparam {Y : Type*} [TopologicalSpace Y] {φ : Y → X} {s' : Set Y}
    (hf : IsAnalyticContinuationAlong f γ s) (hφ : ContinuousOn φ s')
    (hmaps : Set.MapsTo φ s' s) :
    IsAnalyticContinuationAlong (f ∘ φ) (γ ∘ φ) s' where
  continuousOn := hf.continuousOn.comp hφ hmaps
  analyticAt t ht := hf.analyticAt (φ t) (hmaps ht)
  locallyEq t ht :=
    ((hφ t ht).tendsto_nhdsWithin hmaps).eventually (hf.locallyEq (φ t) (hmaps ht))

/-- A continuation restricts to any smaller parameter set: the case $`\varphi = id` of
{name}`TauCeti.IsAnalyticContinuationAlong.reparam`. -/
theorem mono (hf : IsAnalyticContinuationAlong f γ s) {s' : Set X} (hs' : s' ⊆ s) :
    IsAnalyticContinuationAlong f γ s' :=
  hf.reparam (φ := id) continuousOn_id hs'

/-- *Continuations glue over closed parameter sets.* One family of germs that is a continuation
along {lean}`γ` over each of two closed parameter sets is a continuation over their union.

Closedness is essential rather than cosmetic. At a parameter time outside the closure of {lean}`s`
the locality condition over {lean}`s` is vacuous, so it says nothing about how the germ carried
there relates to the germs carried on {lean}`s`; taking both sets closed makes every parameter time
of the union cling only to the piece it already lies in. -/
theorem union {s' : Set X} (hf : IsAnalyticContinuationAlong f γ s)
    (hf' : IsAnalyticContinuationAlong f γ s') (hs : IsClosed s) (hs' : IsClosed s') :
    IsAnalyticContinuationAlong f γ (s ∪ s') where
  continuousOn := hf.continuousOn.union_of_isClosed hf'.continuousOn hs hs'
  analyticAt u hu := hu.elim (hf.analyticAt u) (hf'.analyticAt u)
  locallyEq u _ := by
    rw [nhdsWithin_union, eventually_sup]
    constructor
    · by_cases hus : u ∈ s
      · exact hf.locallyEq u hus
      · have hcl : u ∉ closure s := by rwa [hs.closure_eq]
        rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hcl]
        exact eventually_bot
    · by_cases hus' : u ∈ s'
      · exact hf'.locallyEq u hus'
      · have hcl : u ∉ closure s' := by rwa [hs'.closure_eq]
        rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hcl]
        exact eventually_bot

/-- The constant family is a continuation: a function analytic at every point of the path
continues itself along it. -/
theorem const {F : ℂ → E} (hγ : ContinuousOn γ s) (hF : ∀ t ∈ s, AnalyticAt ℂ F (γ t)) :
    IsAnalyticContinuationAlong (fun _ => F) γ s where
  continuousOn := hγ
  analyticAt := hF
  locallyEq _ _ := .of_forall fun _ => .rfl

/-- A holomorphic function on an open set continues itself along any path that stays in that
set. This is the source of the continuations that a single-valued function admits. -/
theorem of_differentiableOn [CompleteSpace E] {U : Set ℂ} {F : ℂ → E} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hγ : ContinuousOn γ s) (hmem : ∀ t ∈ s, γ t ∈ U) :
    IsAnalyticContinuationAlong (fun _ => F) γ s :=
  const hγ fun t ht => hF.analyticOnNhd hU _ (hmem t ht)

/-- *A continuation depends only on the germs it carries.* Replacing each $`f(t)` by a function
with the same germ at $`\gamma t` again gives a continuation along {lean}`γ`. -/
protected theorem congr (hf : IsAnalyticContinuationAlong f γ s) {f' : X → ℂ → E}
    (h : ∀ t ∈ s, f' t =ᶠ[𝓝 (γ t)] f t) : IsAnalyticContinuationAlong f' γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).congr (h t ht).symm
  locallyEq t ht := by
    have hball := eventually_eventuallyEq_iff_of_analyticAt
      ((hf.analyticAt t ht).congr (h t ht).symm) (hf.analyticAt t ht)
    filter_upwards [(hf.continuousOn t ht).eventually hball, hf.locallyEq t ht,
      self_mem_nhdsWithin] with u hiff hfu hu
    exact ((h u hu).trans hfu).trans (hiff.mpr (h t ht)).symm

/-- *Extending an initial-segment continuation across $`[t_1, t_2]`.* In a linearly ordered space
with order-closed topology, continuations {lean}`f` over {lean}`Set.Iic t₁` and {lean}`g` over
{lean}`Set.Icc t₁ t₂` matching as germs at {lean}`t₁` glue to a continuation over
{lean}`Set.Iic t₂`. -/
theorem extend_Iic [LinearOrder X] [OrderClosedTopology X] {t₁ t₂ : X}
    (hf : IsAnalyticContinuationAlong f γ (Set.Iic t₁))
    (hg : IsAnalyticContinuationAlong g γ (Set.Icc t₁ t₂)) (hmatch : f t₁ =ᶠ[𝓝 (γ t₁)] g t₁) :
    IsAnalyticContinuationAlong (fun t => if t ≤ t₁ then f t else g t) γ (Set.Iic t₂) := by
  let g' : X → ℂ → E := fun t => if t ≤ t₁ then f t else g t
  rcases le_total t₁ t₂ with ht₁₂ | ht₂₁
  · have hleft : IsAnalyticContinuationAlong g' γ (Set.Iic t₁) :=
      hf.congr fun t ht => by simp [g', Set.mem_Iic.mp ht]
    have hright : IsAnalyticContinuationAlong g' γ (Set.Icc t₁ t₂) :=
      hg.congr fun t ht => by
        if hle : t ≤ t₁ then obtain rfl : t = t₁ := le_antisymm hle ht.1; simpa [g'] using hmatch
        else simp [g', hle]
    exact Set.Iic_union_Icc_eq_Iic ht₁₂ ▸ hleft.union hright isClosed_Iic isClosed_Icc
  · exact (hf.mono (Set.Iic_subset_Iic.mpr ht₂₁)).congr fun t ht => by
      simp [(Set.mem_Iic.mp ht).trans ht₂₁]

/-- *A continuation depends on the path only through its values on the parameter set.* This is the
path-level companion of {name}`TauCeti.IsAnalyticContinuationAlong.congr`, which says the same for
the family of germs. -/
theorem congr_path (hf : IsAnalyticContinuationAlong f γ s) {γ' : X → ℂ} (h : Set.EqOn γ' γ s) :
    IsAnalyticContinuationAlong f γ' s where
  continuousOn := hf.continuousOn.congr h
  analyticAt u hu := by rw [h hu]; exact hf.analyticAt u hu
  locallyEq u hu := by
    filter_upwards [hf.locallyEq u hu, self_mem_nhdsWithin] with v hv hvs
    rwa [h hvs]

/-- Differentiating a continuation term by term gives a continuation of the derivative germ. -/
protected theorem deriv [CompleteSpace E] (hf : IsAnalyticContinuationAlong f γ s) :
    IsAnalyticContinuationAlong (fun t => _root_.deriv (f t)) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).deriv
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.deriv

/-- Continuations add: the pointwise sum family $`f + g` continues along {lean}`γ` as well. -/
protected theorem add (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) :
    IsAnalyticContinuationAlong (f + g) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).add (hg.analyticAt t ht)
  locallyEq t ht := by
    filter_upwards [hf.locallyEq t ht, hg.locallyEq t ht] with u hu hu' using hu.add hu'

/-- Continuations negate: the pointwise negation family $`-f` continues along {lean}`γ` as well. -/
protected theorem neg (hf : IsAnalyticContinuationAlong f γ s) :
    IsAnalyticContinuationAlong (-f) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).neg
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.neg

/-- Continuations subtract: the pointwise difference family $`f - g` continues along {lean}`γ` as
well. -/
protected theorem sub (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) :
    IsAnalyticContinuationAlong (f - g) γ s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {f g : X → ℂ → A}

/-- Continuations multiply: the pointwise product family $`f \cdot g` continues along {lean}`γ` as
well.

The germs are allowed to take values in any complex normed algebra, which is the generality at
which Mathlib's {name}`AnalyticAt.mul` is stated. -/
protected theorem mul (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) :
    IsAnalyticContinuationAlong (f * g) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).mul (hg.analyticAt t ht)
  locallyEq t ht := by
    filter_upwards [hf.locallyEq t ht, hg.locallyEq t ht] with u hu hu' using hu.mul hu'

/-- Continuations take powers: the pointwise power family $`f^n` continues along {lean}`γ` as well.
-/
protected theorem pow (hf : IsAnalyticContinuationAlong f γ s) (n : ℕ) :
    IsAnalyticContinuationAlong (f ^ n) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).pow n
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.pow_const n

end Algebra

/-- *Continuations compose with analytic maps.* Post-composing each carried function $`f(t)` with a
map $`\Phi : E \to F` that is complex analytic at $`f(t)(\gamma t)` produces a continuation of the
composite germ along {lean}`γ`. -/
theorem analyticAt_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hf : IsAnalyticContinuationAlong f γ s) {Φ : E → F}
    (hΦ : ∀ t ∈ s, AnalyticAt ℂ Φ (f t (γ t))) :
    IsAnalyticContinuationAlong (fun t z => Φ (f t z)) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hΦ t ht).comp (hf.analyticAt t ht)
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.fun_comp Φ

/-- *Continuations pull back along analytic argument maps.* Precomposing each carried function
$`f(t)` with a map $`\psi : \mathbb{C} \to \mathbb{C}` analytic at $`\gamma t` turns a continuation
along $`\psi \circ \gamma` into a continuation along {lean}`γ`. -/
theorem comp_analyticAt {ψ : ℂ → ℂ} (hf : IsAnalyticContinuationAlong f (ψ ∘ γ) s)
    (hγ : ContinuousOn γ s) (hψ : ∀ t ∈ s, AnalyticAt ℂ ψ (γ t)) :
    IsAnalyticContinuationAlong (fun t z => f t (ψ z)) γ s where
  continuousOn := hγ
  analyticAt t ht := (hf.analyticAt t ht).comp (f := ψ) (hψ t ht)
  locallyEq t ht := by
    filter_upwards [hf.locallyEq t ht, self_mem_nhdsWithin] with u hu hus
    exact (hψ u hus).continuousAt.eventually hu

/-- Evaluating a finite-product continuation at coordinate {lean}`i` yields a continuation. -/
theorem eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f : X → ℂ → ∀ i, F i} (hf : IsAnalyticContinuationAlong f γ s) (i : ι) :
    IsAnalyticContinuationAlong (fun t z => f t z i) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := analyticAt_pi_iff.1 (hf.analyticAt t ht) i
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu => hu.mono fun _ hz => congrFun hz i

/-- Assembling coordinatewise continuations along {lean}`γ` yields a finite-product continuation. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f : X → ℂ → ∀ i, F i} (hγ : ContinuousOn γ s)
    (hf : ∀ i, IsAnalyticContinuationAlong (fun t z => f t z i) γ s) :
    IsAnalyticContinuationAlong f γ s where
  continuousOn := hγ
  analyticAt t ht := analyticAt_pi_iff.2 fun i => (hf i).analyticAt t ht
  locallyEq t ht := (eventually_all.mpr fun i => (hf i).locallyEq t ht).mono fun _ hu =>
    (eventually_all.mpr hu).mono fun _ => funext

/-- Truncating a {lean}`Fin n`-indexed continuation along {lean}`Fin.castLE h` gives a {lean}`Fin m`
continuation. -/
theorem castLE {m n : ℕ} (h : m ≤ n) {F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f : X → ℂ → ∀ i, F i} (hf : IsAnalyticContinuationAlong f γ s) :
    IsAnalyticContinuationAlong (fun t z (i : Fin m) => f t z (Fin.castLE h i)) γ s :=
  .pi hf.continuousOn fun i => hf.eval (Fin.castLE h i)

/-! ### Uniqueness -/

/-- Agreement of two continuations along the same path is a locally constant property of the
parameter. This is the local step of the uniqueness theorem. -/
theorem eventually_eventuallyEq_iff (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) {t : X} (ht : t ∈ s) :
    ∀ᶠ u in 𝓝[s] t, ((f u =ᶠ[𝓝 (γ u)] g u) ↔ (f t =ᶠ[𝓝 (γ t)] g t)) := by
  have hball := eventually_eventuallyEq_iff_of_analyticAt (hf.analyticAt t ht) (hg.analyticAt t ht)
  filter_upwards [(hf.continuousOn t ht).eventually hball, hf.locallyEq t ht, hg.locallyEq t ht]
    with u hiff hfu hgu
  exact ⟨fun h => hiff.mp (hfu.symm.trans (h.trans hgu)),
    fun h => hfu.trans ((hiff.mpr h).trans hgu.symm)⟩

/-- *Uniqueness of analytic continuation along a path.* Two analytic continuations along the same
path, over a preconnected parameter set, that carry the same germ at one parameter time carry the
same germ at every parameter time.

Preconnectedness of the parameter set cannot be dropped: over a two-point parameter set the
hypotheses put no relation at all between the germs carried at its two points. -/
theorem eventuallyEq (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) (hs : IsPreconnected s) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) (hab : f a =ᶠ[𝓝 (γ a)] g a) :
    f b =ᶠ[𝓝 (γ b)] g b :=
  -- the germ-agreement predicate is locally constant along `s`, hence constant on it
  (hs.apply_eq_of_eventually_eq (f := fun t => f t =ᶠ[𝓝 (γ t)] g t)
    (fun _ ht => ((hf.eventually_eventuallyEq_iff hg ht).mono fun _ h => propext h)) ha hb) ▸ hab

/-- Two continuations along the same path that carry the same germ at one parameter time take the
same value at every parameter time. -/
theorem eq_of_eventuallyEq (hf : IsAnalyticContinuationAlong f γ s)
    (hg : IsAnalyticContinuationAlong g γ s) (hs : IsPreconnected s) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) (hab : f a =ᶠ[𝓝 (γ a)] g a) :
    f b (γ b) = g b (γ b) :=
  (hf.eventuallyEq hg hs ha hb hab).eq_of_nhds

/-- *A single-valued function is its own continuation.* If a path stays inside an open set on which
{lean}`F` is holomorphic, then any continuation along that path which starts at the germ of
{lean}`F` carries the germ of {lean}`F` throughout. So continuing a holomorphic function inside its
domain never produces a new branch: new branches can only appear once the path leaves the domain. -/
theorem eventuallyEq_of_mapsTo [CompleteSpace E] {U : Set ℂ} {F : ℂ → E}
    (hf : IsAnalyticContinuationAlong f γ s) (hs : IsPreconnected s) (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U)
    (hmem : ∀ t ∈ s, γ t ∈ U) {a b : X} (ha : a ∈ s) (hb : b ∈ s) (hab : f a =ᶠ[𝓝 (γ a)] F) :
    f b =ᶠ[𝓝 (γ b)] F :=
  hf.eventuallyEq (of_differentiableOn hU hF hf.continuousOn hmem) hs ha hb hab

end IsAnalyticContinuationAlong

section Germ

open unitInterval

variable {U : Set ℂ} {z₀ : ℂ} {f₀ g₀ : ℂ → E} {c : I → ℂ}

/-! ### Continuation along a path, as a property of the initial germ -/

/-- The germ of {lean}`f₀` at {lean}`c 0` *continues along the path {lean}`c`*: there is an analytic
continuation along {lean}`c` whose germ at the initial time is that of {lean}`f₀`.

Only the germ of {lean}`f₀` at {lean}`c 0` enters, so this is a property of that germ rather than of
{lean}`f₀` ({forward}`TauCeti.continuesAlong_congr`). -/
def ContinuesAlong (f₀ : ℂ → E) (c : I → ℂ) : Prop :=
  ∃ f : I → ℂ → E, IsAnalyticContinuationAlong f c Set.univ ∧ f 0 =ᶠ[𝓝 (c 0)] f₀

/-- *The defining property of {name}`TauCeti.ContinuesAlong`*: a germ continues along {lean}`c`
exactly when some analytic continuation along {lean}`c` starts at it. This is the introduction and
elimination rule for the predicate, whose body is not exposed. -/
theorem continuesAlong_iff_exists :
    ContinuesAlong f₀ c ↔
      ∃ f : I → ℂ → E, IsAnalyticContinuationAlong f c Set.univ ∧ f 0 =ᶠ[𝓝 (c 0)] f₀ :=
  Iff.rfl

namespace ContinuesAlong

/-- A germ that continues along a path is a germ of an analytic function at the initial point. -/
theorem analyticAt (h : ContinuesAlong f₀ c) : AnalyticAt ℂ f₀ (c 0) := by
  obtain ⟨f, hf, h0⟩ := h
  exact (hf.analyticAt 0 (Set.mem_univ 0)).congr h0

/-- *Continuability along a path depends only on the initial germ.* -/
protected theorem congr (h : ContinuesAlong f₀ c) (hfg : f₀ =ᶠ[𝓝 (c 0)] g₀) :
    ContinuesAlong g₀ c :=
  let ⟨f, hf, h0⟩ := h
  ⟨f, hf, h0.trans hfg⟩

/-- A function analytic at every point of a path continues itself along it: the constant family is
the continuation. -/
theorem of_analyticAt (hc : Continuous c) (hf₀ : ∀ x, AnalyticAt ℂ f₀ (c x)) :
    ContinuesAlong f₀ c :=
  ⟨fun _ => f₀, .const hc.continuousOn fun t _ => hf₀ t, .rfl⟩

/-- A function holomorphic on an open set continues along every path that stays in that set. -/
theorem of_differentiableOn [CompleteSpace E] (hUo : IsOpen U) (hf₀ : DifferentiableOn ℂ f₀ U)
    (hc : Continuous c) (hcU : ∀ x, c x ∈ U) : ContinuesAlong f₀ c :=
  of_analyticAt hc fun x => hf₀.analyticOnNhd hUo _ (hcU x)

/-! #### Closure under the germ-wise operations

Continuing two germs along one path and combining the results is the same as combining first and
continuing after: the operations act on the carried germs time by time
({forward}`TauCeti.IsAnalyticContinuationAlong.add` and its companions), so a continuation of the
combination is obtained from continuations of the parts, with no new choices to make. -/

/-- The sum of two germs that continue along a path continues along it. -/
protected theorem add (h : ContinuesAlong f₀ c) (h' : ContinuesAlong g₀ c) :
    ContinuesAlong (f₀ + g₀) c :=
  let ⟨f, hf, hf0⟩ := h
  let ⟨g, hg, hg0⟩ := h'
  ⟨f + g, hf.add hg, hf0.add hg0⟩

/-- The negation of a germ that continues along a path continues along it. -/
protected theorem neg (h : ContinuesAlong f₀ c) : ContinuesAlong (-f₀) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨-f, hf.neg, hf0.neg⟩

/-- The difference of two germs that continue along a path continues along it. -/
protected theorem sub (h : ContinuesAlong f₀ c) (h' : ContinuesAlong g₀ c) :
    ContinuesAlong (f₀ - g₀) c := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- The derivative of a germ that continues along a path continues along it. -/
protected theorem deriv [CompleteSpace E] (h : ContinuesAlong f₀ c) :
    ContinuesAlong (_root_.deriv f₀) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t => _root_.deriv (f t), hf.deriv, hf0.deriv⟩

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {f₀ g₀ : ℂ → A}

/-- The product of two germs that continue along a path continues along it. -/
protected theorem mul (h : ContinuesAlong f₀ c) (h' : ContinuesAlong g₀ c) :
    ContinuesAlong (f₀ * g₀) c :=
  let ⟨f, hf, hf0⟩ := h
  let ⟨g, hg, hg0⟩ := h'
  ⟨f * g, hf.mul hg, hf0.mul hg0⟩

/-- A power of a germ that continues along a path continues along it. -/
protected theorem pow (h : ContinuesAlong f₀ c) (n : ℕ) : ContinuesAlong (f₀ ^ n) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨f ^ n, hf.pow n, hf0.pow_const n⟩

end Algebra

/-- Post-composing a continuable germ with an entire map {lean}`Φ` preserves {name}`ContinuesAlong`.
-/
theorem analyticOnNhd_univ_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : ContinuesAlong f₀ c) {Φ : E → F} (hΦ : AnalyticOnNhd ℂ Φ Set.univ) :
    ContinuesAlong (Φ ∘ f₀) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t z => Φ (f t z), hf.analyticAt_comp fun _ _ => hΦ _ (Set.mem_univ _), hf0.fun_comp Φ⟩

/-- Pulling back a continuable germ along an argument map analytic at the path points preserves
{name}`ContinuesAlong`. -/
theorem comp_analyticAt {ψ : ℂ → ℂ} (h : ContinuesAlong f₀ (ψ ∘ c)) (hc : Continuous c)
    (hψ : ∀ x, AnalyticAt ℂ ψ (c x)) : ContinuesAlong (f₀ ∘ ψ) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t z => f t (ψ z), hf.comp_analyticAt hc.continuousOn fun t _ => hψ t,
    (hψ 0).continuousAt.eventually hf0⟩

/-- Evaluating a finite-product-valued germ at coordinate {lean}`i` preserves continuability along
{lean}`c`. -/
theorem eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (h : ContinuesAlong f₀ c) (i : ι) : ContinuesAlong (fun z => f₀ z i) c :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun t z => f t z i, hf.eval i, hf0.mono fun _ hz => congrFun hz i⟩

/-- Assembling coordinatewise continuable germs along continuous {lean}`c` gives
{name}`ContinuesAlong`. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (hc : Continuous c) (h : ∀ i, ContinuesAlong (fun z => f₀ z i) c) :
    ContinuesAlong f₀ c := by
  choose f hf hf0 using h
  exact ⟨fun t z i => f i t z, .pi hc.continuousOn hf,
    (eventually_all.mpr hf0).mono fun _ hz => funext hz⟩

/-- Truncating a {lean}`Fin n`-indexed continuable germ along {lean}`Fin.castLE h` preserves
{name}`ContinuesAlong`. -/
theorem castLE {m n : ℕ} (h : m ≤ n) {F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (hf₀ : ContinuesAlong f₀ c) :
    ContinuesAlong (fun z (i : Fin m) => f₀ z (Fin.castLE h i)) c :=
  let ⟨f, hf, hf0⟩ := hf₀
  ⟨fun t z i => f t z (Fin.castLE h i), hf.castLE h,
    hf0.mono fun _ hz => funext fun i => congrFun hz (Fin.castLE h i)⟩

end ContinuesAlong

/-- Continuability along a path is a property of the germ of {lean}`f₀` at the initial point. -/
theorem continuesAlong_congr (h : f₀ =ᶠ[𝓝 (c 0)] g₀) : ContinuesAlong f₀ c ↔ ContinuesAlong g₀ c :=
  ⟨fun hf => hf.congr h, fun hg => hg.congr h.symm⟩

/-! ### Continuation inside a domain -/

/-- The germ of {lean}`f₀` at {lean}`z₀` *continues inside {lean}`U`*: it continues along every path
that starts at {lean}`z₀` and stays in {lean}`U`.

This is the hypothesis of the monodromy theorem. It is a condition on the germ
({forward}`TauCeti.continuesInside_congr`) and on the domain jointly: the germ of
{name}`Complex.log` at $`1` continues inside $`\mathbb{C} \setminus \{0\}`, and continues inside the
slit plane, but is single-valued only on the latter. -/
def ContinuesInside (f₀ : ℂ → E) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ c : I → ℂ, Continuous c → (∀ x, c x ∈ U) → c 0 = z₀ → ContinuesAlong f₀ c

namespace ContinuesInside

/-- *Elimination for {name}`TauCeti.ContinuesInside`*: a germ that continues inside {lean}`U`
continues along each individual path that starts at {lean}`z₀` and stays in {lean}`U`. -/
theorem continuesAlong (H : ContinuesInside f₀ U z₀) (hc : Continuous c) (hcU : ∀ x, c x ∈ U)
    (hc0 : c 0 = z₀) : ContinuesAlong f₀ c :=
  H c hc hcU hc0

/-- *Introduction for {name}`TauCeti.ContinuesInside`*: a germ that continues along every path
starting at {lean}`z₀` and staying in {lean}`U` continues inside {lean}`U`. -/
theorem of_forall
    (h : ∀ c : I → ℂ, Continuous c → (∀ x, c x ∈ U) → c 0 = z₀ → ContinuesAlong f₀ c) :
    ContinuesInside f₀ U z₀ :=
  h

/-- A germ that continues inside {lean}`U` is analytic at the base point, as witnessed by the
constant path. -/
theorem analyticAt (H : ContinuesInside f₀ U z₀) (hz₀ : z₀ ∈ U) : AnalyticAt ℂ f₀ z₀ :=
  (H.continuesAlong (c := fun _ => z₀) continuous_const (fun _ => hz₀) rfl).analyticAt

/-- *Continuability inside a domain depends only on the germ at the base point.* -/
protected theorem congr (H : ContinuesInside f₀ U z₀) (hfg : f₀ =ᶠ[𝓝 z₀] g₀) :
    ContinuesInside g₀ U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).congr (hc0 ▸ hfg)

/-- A function holomorphic on an open set continues inside that set from each of its points. -/
theorem of_differentiableOn [CompleteSpace E] (hUo : IsOpen U) (hf₀ : DifferentiableOn ℂ f₀ U) :
    ContinuesInside f₀ U z₀ :=
  of_forall fun _ hc hcU _ => .of_differentiableOn hUo hf₀ hc hcU

/-! #### Closure under the germ-wise operations

Continuability inside $`U` is continuability along each path of $`U` at once, so it inherits the
closure properties of {forward}`TauCeti.ContinuesAlong` path by path. Read through the monodromy
theorem for a simply connected domain
({module -checked}`TauCeti.Analysis.Complex.Conformal.GlobalBranch`), these are the statements that
a germ assembled from germs extending to $`U` extends to $`U` itself. -/

/-- The sum of two germs that continue inside a domain continues inside it. -/
protected theorem add (H : ContinuesInside f₀ U z₀) (H' : ContinuesInside g₀ U z₀) :
    ContinuesInside (f₀ + g₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).add (H'.continuesAlong hc hcU hc0)

/-- The negation of a germ that continues inside a domain continues inside it. -/
protected theorem neg (H : ContinuesInside f₀ U z₀) : ContinuesInside (-f₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).neg

/-- The difference of two germs that continue inside a domain continues inside it. -/
protected theorem sub (H : ContinuesInside f₀ U z₀) (H' : ContinuesInside g₀ U z₀) :
    ContinuesInside (f₀ - g₀) U z₀ := by
  simpa only [sub_eq_add_neg] using H.add H'.neg

/-- *The derivative of a germ that continues inside a domain continues inside it.* If {lean}`U` is
open and simply connected and contains {lean}`z₀`, the derivative therefore has a branch of its own
on {lean}`U`
({name (scope := "TauCeti.Analysis.Complex.Conformal.GlobalBranch")}`TauCeti.ContinuesInside.exists_analyticOnNhd`).
-/
protected theorem deriv [CompleteSpace E] (H : ContinuesInside f₀ U z₀) :
    ContinuesInside (_root_.deriv f₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).deriv

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {f₀ g₀ : ℂ → A}

/-- The product of two germs that continue inside a domain continues inside it. -/
protected theorem mul (H : ContinuesInside f₀ U z₀) (H' : ContinuesInside g₀ U z₀) :
    ContinuesInside (f₀ * g₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).mul (H'.continuesAlong hc hcU hc0)

/-- A power of a germ that continues inside a domain continues inside it. -/
protected theorem pow (H : ContinuesInside f₀ U z₀) (n : ℕ) : ContinuesInside (f₀ ^ n) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).pow n

end Algebra

/-- Post-composing a germ continuing in {lean}`U` with an entire map {lean}`Φ` preserves
{name}`ContinuesInside`. -/
theorem analyticOnNhd_univ_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (H : ContinuesInside f₀ U z₀) {Φ : E → F} (hΦ : AnalyticOnNhd ℂ Φ Set.univ) :
    ContinuesInside (Φ ∘ f₀) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).analyticOnNhd_univ_comp hΦ

/-- Pulling back a germ continuing in {lean}`V` along a map $`\psi : \mathbb{C} \to \mathbb{C}`
analytic on {lean}`U` and mapping {lean}`U` into {lean}`V` preserves {name}`ContinuesInside`. -/
theorem comp_analyticOnNhd {V : Set ℂ} {ψ : ℂ → ℂ} (H : ContinuesInside f₀ V (ψ z₀))
    (hψ : AnalyticOnNhd ℂ ψ U) (hmaps : Set.MapsTo ψ U V) :
    ContinuesInside (f₀ ∘ ψ) U z₀ :=
  of_forall fun _ hc hcU hc0 =>
    (H.continuesAlong (hψ.continuousOn.comp_continuous hc hcU) (fun x => hmaps (hcU x))
      (hc0 ▸ rfl)).comp_analyticAt hc fun x => hψ _ (hcU x)

/-- Evaluating a finite-product-valued germ at coordinate {lean}`i` preserves
{name}`ContinuesInside`. -/
theorem eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (H : ContinuesInside f₀ U z₀) (i : ι) :
    ContinuesInside (fun z => f₀ z i) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).eval i

/-- Assembling coordinatewise continuable germs inside {lean}`U` gives {name}`ContinuesInside`. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (H : ∀ i, ContinuesInside (fun z => f₀ z i) U z₀) :
    ContinuesInside f₀ U z₀ :=
  of_forall fun _ hc hcU hc0 => .pi hc fun i => (H i).continuesAlong hc hcU hc0

/-- Truncating a {lean}`Fin n`-indexed continuable germ along {lean}`Fin.castLE h` preserves
{name}`ContinuesInside`. -/
theorem castLE {m n : ℕ} (h : m ≤ n) {F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    {f₀ : ℂ → ∀ i, F i} (H : ContinuesInside f₀ U z₀) :
    ContinuesInside (fun z (i : Fin m) => f₀ z (Fin.castLE h i)) U z₀ :=
  of_forall fun _ hc hcU hc0 => (H.continuesAlong hc hcU hc0).castLE h

end ContinuesInside

/-- Continuability inside {lean}`U` is a property of the germ of {lean}`f₀` at the base point. -/
theorem continuesInside_congr (h : f₀ =ᶠ[𝓝 z₀] g₀) :
    ContinuesInside f₀ U z₀ ↔ ContinuesInside g₀ U z₀ :=
  ⟨fun hf => hf.congr h, fun hg => hg.congr h.symm⟩

end Germ

end TauCeti
