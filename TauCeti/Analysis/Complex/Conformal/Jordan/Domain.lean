/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic
public import TauCeti.Topology.UniformlyLocallyConnected
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Field.Inversion
import scripts.DocRoles

set_option doc.verso true

/-!
# Jordan domains, and the domains a conformal map takes onto a disc

A *Jordan domain* is a bounded domain of $`\mathbb{C}` whose boundary is a Jordan curve. This file
introduces {forward}`TauCeti.IsJordanDomain`, exhibits the discs as the basic example, and proves
the _converse_ half of the Carathéodory boundary correspondence: a bounded domain that a conformal
map carries onto a disc, the map extending continuously and injectively to the closure, is a Jordan
domain.

## Why the converse is the accessible half

Carathéodory's theorem says that *the Riemann map of a Jordan domain extends to a homeomorphism of
the closures*. Both directions of that correspondence pass through the same object, the boundary
homeomorphism {name}`TauCeti.closureHomeomorph`, but they are not of the same difficulty. Producing
the extension is the hard direction — it needs the boundary geometry to control the cluster sets of
the map, which is where {module -checked}`TauCeti.Analysis.Complex.Conformal.ClusterSet` and the
local connectivity of the boundary enter, and it is _not_ proved here. Reading the boundary geometry
_off_ an extension that is already given is the direction this file supplies, and it is short,
because the boundary correspondence has already been established:
{name}`TauCeti.image_frontier_eq_frontier_image` says that an injective continuous extension carries
$`\operatorname{frontier}(U)` onto $`\operatorname{frontier}(f '' U)`, and
$`\operatorname{frontier}(U)` is compact whenever $`U` is bounded, so
{name}`TauCeti.IsJordanCurve.of_image` transports the circle backwards along the extension.

The result is exactly the statement that Carathéodory's hypothesis is not merely sufficient but
necessary: among bounded domains, "conformally a disc, with the map extending to a homeomorphism of
the closures" implies "Jordan". It is what makes Carathéodory's theorem a _correspondence_ rather
than a one-way sufficient condition, and it is the form in which the boundary hypothesis is checked
in practice, since a Riemann map is rarely available in closed form while its boundary values often
are.

## Main definitions

* {forward}`TauCeti.IsJordanDomain` — a bounded domain of $`\mathbb{C}` whose frontier is a Jordan
  curve.

## Main results

* {forward}`TauCeti.isJordanDomain_of_convex` — a bounded convex domain of $`\mathbb{C}` is a Jordan
  domain, on the frontier statement {name}`TauCeti.isJordanCurve_frontier_of_convex` that
  generalises the circle.
* {forward}`TauCeti.isJordanDomain_ball` — its special case at a disc of positive radius, the basic
  example and the one Carathéodory's theorem compares every other Jordan domain to.
* {forward}`TauCeti.IsJordanCurve.isJordanDomain_filledHull_sdiff` — the inside of a Jordan curve is
  a Jordan domain.
* {forward}`TauCeti.IsJordanCurve.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull` — the
  outside of a Jordan curve, inverted about a point of the inside and completed by $`0`, is a Jordan
  domain.
* {forward}`TauCeti.IsJordanDomain.isSimplyConnected` — a Jordan domain is simply connected, its
  frontier being connected; so it satisfies the hypotheses of the Riemann mapping theorem.
* {forward}`TauCeti.IsJordanDomain.locallyConnectedSpace_frontier` — the boundary of a Jordan domain
  is locally connected, which is the hypothesis the _hard_ direction of Carathéodory's theorem runs
  on: Carathéodory's continuity theorem produces a continuous extension of the Riemann map exactly
  for a locally connected boundary.
* {forward}`TauCeti.IsJordanDomain.isUniformlyLocallyConnected_frontier` — the same hypothesis in
  the uniform $`\varepsilon`–$`\delta` form that proof actually consumes, available because the
  boundary is compact.
* {forward}`TauCeti.isJordanCurve_frontier_of_isJordanCurve_frontier_image`,
  {forward}`TauCeti.isJordanDomain_of_isJordanCurve_frontier_image` and
  {forward}`TauCeti.isJordanDomain_of_image_eq_ball` — *the converse half of the Carathéodory
  correspondence*: if a conformal map on a bounded open $`U` extends continuously and injectively to
  $`\operatorname{closure}(U)` and carries $`U` onto a connected set with Jordan frontier — a disc,
  in the last of the three — then $`U` is itself a Jordan domain.

## Generality

The results below are stated for maps of $`\mathbb{C}`, as in
{module}`TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence`; the Jordan-curve vocabulary
they are phrased in, together with the circle that models it, is in
{module}`TauCeti.Topology.JordanCurve.Basic`, where the predicate and its transfer lemmas are stated
for an arbitrary topological space.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* J. B. Conway, _Functions of One Complex Variable I_ (GTM 11), Ch. IX.
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, Ch. 2.
-/

public section

namespace TauCeti

open Metric Set Topology

variable {U : Set ℂ} {f F : ℂ → ℂ} {c : ℂ} {r : ℝ}

/-! ## Jordan domains, and the convex domains among them -/

/-- A *Jordan domain*: a bounded domain of $`\mathbb{C}` bounded by a Jordan curve.

Boundedness is part of the definition: the two complementary domains of a Jordan curve in the
sphere have the same boundary, and it is the bounded one — the _interior_ of the curve — that the
Carathéodory correspondence compares to the unit disc. -/
structure IsJordanDomain (U : Set ℂ) : Prop where
  /-- A Jordan domain is open. -/
  isOpen : IsOpen U
  /-- A Jordan domain is connected, in particular nonempty. -/
  isConnected : IsConnected U
  /-- A Jordan domain is bounded. -/
  isBounded : Bornology.IsBounded U
  /-- The frontier of a Jordan domain is a Jordan curve. -/
  isJordanCurve_frontier : IsJordanCurve (frontier U)

/-- *A bounded convex domain of $`\mathbb{C}` is a Jordan domain.*

This is {forward}`TauCeti.isJordanDomain_ball` with the disc weakened to an arbitrary convex domain,
which it recovers at $`U = \operatorname{ball}(c, r)`. An elliptical disc, the interior of a convex
polygon, and any nonempty bounded intersection of _finitely many_ open half-planes are Jordan
domains — finitely many, since an infinite intersection of open half-planes is convex but need not
be open.

Of the four defining conditions, openness and boundedness are the hypotheses {lean}`ho` and
{lean}`hb`, taken over unchanged. Connectedness is {lean}`hU` with {lean}`hne`: a nonempty convex
set is connected. The Jordan frontier is {lean}`hU`, {lean}`hne` and {lean}`hb` together, by
{name}`TauCeti.isJordanCurve_frontier_of_convex`, whose solidity hypothesis
{lean}`(interior U).Nonempty` is {lean}`hne` read through {lean}`ho`, the interior of an open set
being the set itself. -/
theorem isJordanDomain_of_convex (hU : Convex ℝ U) (ho : IsOpen U) (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) : IsJordanDomain U where
  isOpen := ho
  isConnected := hU.isConnected hne
  isBounded := hb
  isJordanCurve_frontier :=
    isJordanCurve_frontier_of_convex hU (by rwa [ho.interior_eq]) hb

/-- A disc of positive radius is a Jordan domain: it is a bounded convex domain, and its frontier is
the circle of the same centre and radius. This is the model Jordan domain, and the target of every
Riemann map. -/
theorem isJordanDomain_ball (c : ℂ) (hr : 0 < r) : IsJordanDomain (ball c r) :=
  isJordanDomain_of_convex (convex_ball c r) isOpen_ball (nonempty_ball.mpr hr) isBounded_ball

/-- *The inside of a Jordan curve is a Jordan domain.* For a Jordan curve $`C \subseteq \mathbb{C}`,
its filled hull minus {lean}`C`, the bounded complementary component, is a Jordan domain with
frontier {lean}`C`. -/
theorem IsJordanCurve.isJordanDomain_filledHull_sdiff {C : Set ℂ} (hC : IsJordanCurve C) :
    IsJordanDomain (filledHull C \ C) where
  isOpen := hC.isClosed.isOpen_filledHull_sdiff
  isConnected := hC.isConnected_filledHull_sdiff
  isBounded := (isBounded_filledHull.mpr hC.isCompact.isBounded).subset sdiff_subset
  isJordanCurve_frontier := hC.frontier_filledHull_sdiff.symm ▸ hC

/-- *The inverted outside of a Jordan curve is a Jordan domain.* Inverting the outside
{lean}`(filledHull C)ᶜ` of a Jordan curve $`C \subseteq \mathbb{C}` about a point {lean}`p` of its
inside and adding $`0`, the image of infinity, gives a bounded domain whose frontier, the image of
{lean}`C` ({name}`TauCeti.IsJordanCurve.frontier_insert_zero_image_inv_sub_compl_filledHull`), is a
Jordan curve. -/
theorem IsJordanCurve.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull {C : Set ℂ}
    (hC : IsJordanCurve C) {p : ℂ} (hp : p ∈ filledHull C \ C) :
    IsJordanDomain (insert 0 ((fun z : ℂ => (z - p)⁻¹) '' (filledHull C)ᶜ)) := by
  have hpU := hC.notMem_closure_compl_filledHull hp
  have hUc : Bornology.IsBounded (filledHull C)ᶜᶜ := by
    rw [compl_compl]
    exact isBounded_filledHull.mpr hC.isCompact.isBounded
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hUb : ¬Bornology.IsBounded (filledHull C)ᶜ := fun h =>
    NormedSpace.unbounded_univ ℝ ℂ (by simpa using h.union hUc)
  refine ⟨isOpen_insert_zero_image_inv_sub hC.isClosed.isClosed_filledHull.isOpen_compl hUc,
    ⟨insert_nonempty 0 _, isPreconnected_insert_zero_image_inv_sub
      (isConnected_compl_filledHull hrank hC.isCompact.isBounded).isPreconnected
      (fun h ↦ hpU (subset_closure h)) hUb⟩,
    (isBounded_image_inv_sub hpU).insert 0, ?_⟩
  · rw [hC.frontier_insert_zero_image_inv_sub_compl_filledHull hp]
    exact hC.image
      (ContinuousOn.inv₀ (by fun_prop) fun z hz => sub_ne_zero.mpr fun h => hp.2 (h ▸ hz))
      (inv_injective.comp (sub_left_injective (b := p))).injOn

/-! ## Elementary consequences of being a Jordan domain -/

/-- A Jordan domain is nonempty. -/
theorem IsJordanDomain.nonempty (h : IsJordanDomain U) : U.Nonempty := h.isConnected.nonempty

/-- The closure of a Jordan domain is compact. -/
theorem IsJordanDomain.isCompact_closure (h : IsJordanDomain U) : IsCompact (closure U) :=
  h.isBounded.isCompact_closure

/-- The frontier of a Jordan domain is nonempty; in particular a Jordan domain is a _proper_ open
subset of $`\mathbb{C}`, so that, being also simply connected
({forward}`TauCeti.IsJordanDomain.isSimplyConnected`), it satisfies the hypotheses of the Riemann
mapping theorem. -/
theorem IsJordanDomain.frontier_nonempty (h : IsJordanDomain U) : (frontier U).Nonempty :=
  h.isJordanCurve_frontier.nonempty

/-- *The boundary of a Jordan domain is locally connected*, being a Jordan curve
({name}`TauCeti.IsJordanCurve.locallyConnectedSpace`).

This is the hypothesis under which Carathéodory's continuity theorem produces the continuous
extension, so it is what the hard direction of Carathéodory's theorem asks of a Jordan domain; the
converse reading — that any continuous extension _carries_ local connectedness to the image boundary
— is
{name (scope := "TauCeti.Analysis.Complex.Conformal.LocallyConnectedBoundary")}`TauCeti.locallyConnectedSpace_frontier_image`
in {module -checked}`TauCeti.Analysis.Complex.Conformal.LocallyConnectedBoundary`. -/
theorem IsJordanDomain.locallyConnectedSpace_frontier (h : IsJordanDomain U) :
    LocallyConnectedSpace (frontier U) :=
  h.isJordanCurve_frontier.locallyConnectedSpace

/-- *The boundary of a Jordan domain is uniformly locally connected*: nearby boundary points are
joined by connected subsets of the boundary that are small at a rate independent of where they sit.

This is {name}`TauCeti.IsJordanDomain.locallyConnectedSpace_frontier` upgraded by
{name}`IsCompact.isUniformlyLocallyConnected`, costing nothing because the boundary of a bounded set
is compact. The uniform form is what the hard direction of Carathéodory's theorem consumes:
Carathéodory's continuity theorem controls the image of a crosscut by joining its two boundary
endpoints inside a small connected piece of {lean}`frontier U`, and the estimate has to be uniform
over all crosscuts at once. -/
theorem IsJordanDomain.isUniformlyLocallyConnected_frontier (h : IsJordanDomain U) :
    IsUniformlyLocallyConnected (frontier U) :=
  haveI := h.locallyConnectedSpace_frontier
  (h.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).isUniformlyLocallyConnected

/-- A Jordan domain is not all of $`\mathbb{C}`. -/
theorem IsJordanDomain.ne_univ (h : IsJordanDomain U) : U ≠ univ := by
  intro hU
  obtain ⟨w, hw⟩ := h.frontier_nonempty
  rw [hU, frontier_univ] at hw
  exact hw

/-- *A Jordan domain is simply connected.* Its frontier is a Jordan curve, hence connected, and its
complement is unbounded because the domain is bounded, so it has no holes
({name}`TauCeti.isSimplyConnected_of_isPreconnected_frontier`). Together with
{name}`TauCeti.IsJordanDomain.ne_univ`, this says that a Jordan domain satisfies the hypotheses of
the Riemann mapping theorem. -/
theorem IsJordanDomain.isSimplyConnected (h : IsJordanDomain U) : IsSimplyConnected U :=
  isSimplyConnected_of_isPreconnected_frontier h.isOpen h.isConnected
    h.isJordanCurve_frontier.isConnected.isPreconnected fun hc =>
      NormedSpace.unbounded_univ ℝ ℂ (by simpa using h.isBounded.union hc)

/-! ## The converse half of the Carathéodory correspondence -/

/-- *A conformal map with an injective continuous extension transports the Jordan property back
across the boundary.* If a holomorphic {lean}`f` on a bounded open {lean}`U` has a continuous
extension {lean}`F` to {lean}`closure U` that is injective there, and the frontier of the image
$`f '' U` is a Jordan curve, then so is the frontier of {lean}`U`.

The extension carries {lean}`frontier U` onto {lean}`frontier (f '' U)`
({name}`TauCeti.image_frontier_eq_frontier_image`) and is continuous and injective there, and
{lean}`frontier U` is compact because {lean}`U` is bounded; {name}`TauCeti.IsJordanCurve.of_image`
does the rest. Injectivity of {lean}`f` on {lean}`U` is not assumed: it follows from that of
{lean}`F` on {lean}`closure U`. -/
theorem isJordanCurve_frontier_of_isJordanCurve_frontier_image (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hfd : DifferentiableOn ℂ f U)
    (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) (hFi : InjOn F (closure U))
    (h : IsJordanCurve (frontier (f '' U))) : IsJordanCurve (frontier U) := by
  have hcpt : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfi : InjOn f U := fun x hx y hy hxy =>
    hFi (subset_closure hx) (subset_closure hy) (by rw [hFf hx, hFf hy]; exact hxy)
  exact IsJordanCurve.of_image hcpt (hFc.mono frontier_subset_closure)
    (hFi.mono frontier_subset_closure)
    (image_frontier_eq_frontier_image hUo hUb hfd hfi hFc hFf ▸ h)

/-- *The converse half of the Carathéodory boundary correspondence.* A bounded open set of
$`\mathbb{C}` that a holomorphic map carries onto a connected set with Jordan frontier, extending
continuously and injectively to the closure, is itself a Jordan domain.

Carathéodory's theorem is the converse for the disc: for a Jordan domain such an extension _exists_.
Together the two say that, among bounded domains, being a Jordan domain is exactly the condition
under which the Riemann map extends to a homeomorphism of the closures.

Only two of the four properties of a Jordan domain are asked of the image, since the other two are
already carried across by {lean}`f`: the image of an open set under an injective holomorphic map is
open, and the image is bounded because {lean}`F` is continuous on the compact {lean}`closure U`. A
caller holding $`h` : {lean}`TauCeti.IsJordanDomain (f '' U)` supplies
{name}`TauCeti.IsJordanDomain.isConnected` of $`h` and
{name}`TauCeti.IsJordanDomain.isJordanCurve_frontier` of $`h`. Connectedness of {lean}`U` itself is
likewise not assumed: {lean}`f` is an open partial homeomorphism of {lean}`U` onto $`f '' U`
({name}`DifferentiableOn.toOpenPartialHomeomorph`), so {lean}`U` is the image of the connected
$`f '' U` under the continuous inverse. -/
theorem isJordanDomain_of_isJordanCurve_frontier_image (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hfd : DifferentiableOn ℂ f U)
    (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) (hFi : InjOn F (closure U))
    (himgc : IsConnected (f '' U)) (himg : IsJordanCurve (frontier (f '' U))) :
    IsJordanDomain U where
  isOpen := hUo
  isConnected := by
    have hfi : InjOn f U := fun x hx y hy hxy =>
      hFi (subset_closure hx) (subset_closure hy) (by rw [hFf hx, hFf hy]; exact hxy)
    set e := DifferentiableOn.toOpenPartialHomeomorph hfd hUo hfi with he
    have htgt : e.target = f '' U := DifferentiableOn.toOpenPartialHomeomorph_target hfd hUo hfi
    have hsymm : e.symm '' (f '' U) = U := by
      rw [← htgt, e.symm_image_target_eq_source, he,
        DifferentiableOn.toOpenPartialHomeomorph_source]
    exact hsymm ▸ himgc.image _ (e.continuousOn_symm.mono htgt.ge)
  isBounded := hUb
  isJordanCurve_frontier :=
    isJordanCurve_frontier_of_isJordanCurve_frontier_image hUo hUb hfd hFc hFf hFi himg

/-- *The converse half of the Carathéodory boundary correspondence, for the disc.* A bounded open
set of $`\mathbb{C}` that a holomorphic map carries onto a disc, extending continuously and
injectively to the closure, is a Jordan domain.

This is the case of {name}`TauCeti.isJordanDomain_of_isJordanCurve_frontier_image` in which the
image is the model Jordan domain, and it is the form the Carathéodory correspondence is stated in,
the disc being the target of every Riemann map. -/
theorem isJordanDomain_of_image_eq_ball (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hfd : DifferentiableOn ℂ f U)
    (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) (hFi : InjOn F (closure U))
    (hr : 0 < r) (himg : f '' U = ball c r) : IsJordanDomain U :=
  isJordanDomain_of_isJordanCurve_frontier_image hUo hUb hfd hFc hFf hFi
    (himg ▸ (isJordanDomain_ball c hr).isConnected)
    (himg ▸ (isJordanDomain_ball c hr).isJordanCurve_frontier)

end TauCeti
