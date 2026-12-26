/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Topology.LocallyConnected
import Mathlib.Analysis.Convex.GaugeRescale
import TauCeti.Topology.Homeomorph.CompactQuotient
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import scripts.DocRoles

set_option doc.verso true

/-!
# Jordan curves

A *Jordan curve* — a simple closed curve — is a subset of a topological space homeomorphic to
the circle. This file introduces the predicate {forward}`TauCeti.IsJordanCurve` and its basic API.

The circle is Mathlib's {name}`Circle`, the unit circle of $`\mathbb{C}` as a topological group; the
notion itself is purely topological, so {forward}`TauCeti.IsJordanCurve` is stated for a subset of
an arbitrary topological space. $`\mathbb{C}` is mentioned only by the two concrete curves towards
the end of the file: the model curve, a circle
{forward_lean (ns := TauCeti)}`Metric.sphere (c : ℂ) r` of positive radius, and the frontier of a
bounded convex set with nonempty interior. The model is built from the complex affine change of
coordinates $`w \mapsto (w - c) / r`, so it uses the field structure of $`\mathbb{C}` and not only
its metric, and the convex frontier is obtained from the model by transport.

Phrasing the predicate as _the set is homeomorphic to the circle_, rather than *the set is the range
of a continuous map on $`[0, 1]` that is injective except for matching endpoints*, is what makes it
usable: over a Hausdorff ambient space the two agree, because there a continuous injection out of a
compact space is an embedding, but the parametrized form buries that argument in every use. Passing
from a parametrization to the predicate is {forward}`TauCeti.IsJordanCurve.image`, which turns a
continuous injective map defined on a set already known to be a Jordan curve — a circle in
$`\mathbb{C}`, say — into a proof that its image is one; {forward}`TauCeti.IsJordanCurve.of_image`
runs the other way, transporting the property back to a compact set from an image already known to
be a Jordan curve.

## Main definitions

* {forward}`TauCeti.IsJordanCurve` — a set homeomorphic to the circle.
* {forward}`TauCeti.jordanParam` — the parametrization of a Jordan curve by the circle underlying a
  homeomorphism of the curve with {name}`Circle`.

## Main results

* {forward}`TauCeti.IsJordanCurve.isCompact`, {forward}`TauCeti.IsJordanCurve.isPathConnected`,
  {forward}`TauCeti.IsJordanCurve.nonempty` and {forward}`TauCeti.IsJordanCurve.not_subsingleton` —
  a Jordan curve is a nonempty compact path-connected set with more than one point.
* {forward}`TauCeti.IsJordanCurve.image` and {forward}`TauCeti.IsJordanCurve.of_image` — being a
  Jordan curve transfers in both directions along a map that is continuous and injective on the set.
  Carrying a Jordan curve forward ({forward (full := TauCeti.IsJordanCurve.image)}`image`) requires
  a Hausdorff codomain; carrying the property back from the image
  ({forward (full := TauCeti.IsJordanCurve.of_image)}`of_image`) requires a compact source set but
  no separation axiom on the ambient space.
* {forward}`TauCeti.IsJordanCurve.image_homeomorph` and
  {forward}`TauCeti.isJordanCurve_image_homeomorph_iff` — being a Jordan curve is invariant under a
  homeomorphism of the ambient spaces; no separation axiom is needed.
* {forward}`Homeomorph.isJordanCurve_range` — the range of a continuous injection from a space
  homeomorphic to {name}`Circle` into a Hausdorff space is a Jordan curve.
* {forward}`TauCeti.continuous_jordanParam`, {forward}`TauCeti.jordanParam_injective`,
  {forward}`TauCeti.isInducing_jordanParam`, {forward}`TauCeti.range_jordanParam`,
  {forward}`TauCeti.jordanParam_apply` and {forward}`TauCeti.jordanParam_apply_apply` — the
  parametrization of a Jordan curve by the circle is a continuous injection, is inducing, traces out
  exactly the curve, and undoes $`e`; this is what carries a statement about the circle to one about
  an arbitrary Jordan curve.
* {forward}`TauCeti.sphereCircleHomeomorph` and {forward}`TauCeti.isJordanCurve_sphere` — a circle
  of positive radius in $`\mathbb{C}` is a Jordan curve, by the affine change of coordinates
  $`w \mapsto (w - c) / r`.
* {forward}`TauCeti.isJordanCurve_frontier_of_convex` — the frontier of a bounded convex subset of
  $`\mathbb{C}` with nonempty interior is a Jordan curve. This is
  {forward}`TauCeti.isJordanCurve_sphere` with the disc weakened to an arbitrary convex body, the
  affine change of coordinates being replaced by Mathlib's gauge rescaling.
* {forward}`TauCeti.locallyConnectedSpace_sphere` and
  {forward}`TauCeti.IsJordanCurve.locallyConnectedSpace` — a circle in $`\mathbb{C}`, and hence
  every Jordan curve, is locally connected.

## Motivation

This is the vocabulary the Carathéodory boundary correspondence is stated in: it is about the
Riemann map of a _Jordan domain_. The complex-analytic half — Jordan domains, the discs among them,
and the boundary of a domain that a conformal map carries onto a disc — is in
{module -checked}`TauCeti.Analysis.Complex.Conformal.Jordan.Domain`.

Local connectedness of a Jordan curve is what Carathéodory's theorem needs of the _hypothesis_ side:
the route to the extension theorem for a Jordan domain $`\Omega` runs through Carathéodory's
continuity theorem, whose hypothesis is that $`\operatorname{frontier}(\Omega)` be locally
connected, and {forward}`TauCeti.IsJordanCurve.locallyConnectedSpace` is what discharges it (as
{name (scope := "TauCeti.Analysis.Complex.Conformal.Jordan.Domain")}`TauCeti.IsJordanDomain.locallyConnectedSpace_frontier`).
Mathlib knows the circle is compact, connected and path connected, but records no local
connectedness for it, and the property is not preserved by continuous images, so it is proved here
from {name}`TauCeti.locallyConnectedSpace_image_of_isCompact`.

## References

* C. Jordan, _Cours d'analyse de l'École Polytechnique_, vol. 3 (1887).
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, Ch. 2.
-/

public section

namespace TauCeti

open Metric Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X} {p : X} {r : ℝ}

/-- A *Jordan curve*, or simple closed curve, in a topological space: a subset homeomorphic to
the circle.

The predicate is {lean}`Nonempty (C ≃ₜ Circle)` rather than a chosen homeomorphism, so that it is a
{lean}`Prop`; {forward}`TauCeti.isJordanCurve_iff` recovers the homeomorphism from another module,
where the definition itself is not exposed. -/
def IsJordanCurve (C : Set X) : Prop := Nonempty (C ≃ₜ Circle)

/-- A set is a Jordan curve exactly when it is homeomorphic to the circle. This is the interface
to {name}`TauCeti.IsJordanCurve` outside its defining module. -/
theorem isJordanCurve_iff : IsJordanCurve C ↔ Nonempty (C ≃ₜ Circle) := Iff.rfl

/-- A Jordan curve is compact: the circle is. -/
theorem IsJordanCurve.isCompact (h : IsJordanCurve C) : IsCompact C := by
  obtain ⟨e⟩ := h
  exact isCompact_iff_compactSpace.mpr e.symm.compactSpace

/-- A Jordan curve in a Hausdorff space is closed. -/
theorem IsJordanCurve.isClosed [T2Space X] (h : IsJordanCurve C) : IsClosed C :=
  h.isCompact.isClosed

/-- A Jordan curve is path connected: the circle is. -/
theorem IsJordanCurve.isPathConnected (h : IsJordanCurve C) : IsPathConnected C := by
  obtain ⟨e⟩ := h
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (e.symm.surjective.pathConnectedSpace e.symm.continuous)

/-- A Jordan curve is connected. -/
theorem IsJordanCurve.isConnected (h : IsJordanCurve C) : IsConnected C :=
  h.isPathConnected.isConnected

/-- A Jordan curve is nonempty. -/
theorem IsJordanCurve.nonempty (h : IsJordanCurve C) : C.Nonempty := h.isConnected.nonempty

/-- A Jordan curve has more than one point: the circle contains both $`1` and $`-1`. Together with
{name}`TauCeti.IsJordanCurve.isConnected` this rules out the degenerate curves, so a Jordan curve is
a nondegenerate continuum. -/
theorem IsJordanCurve.not_subsingleton (h : IsJordanCurve C) : ¬ C.Subsingleton := by
  obtain ⟨e⟩ := h
  intro hsub
  exact Circle.neg_ne_self 1
    (e.symm.injective (Subtype.ext (hsub (e.symm (-1)).property (e.symm 1).property)))

/-- *A Jordan curve is carried to a Jordan curve by a continuous injection.* Only continuity and
injectivity _on the curve_ are needed, the curve supplying the compactness that upgrades them to a
homeomorphism onto the image. -/
theorem IsJordanCurve.image [T2Space Y] (h : IsJordanCurve C) {g : X → Y} (hg : ContinuousOn g C)
    (hgi : InjOn g C) : IsJordanCurve (g '' C) := by
  have hC := h.isCompact
  obtain ⟨e⟩ := h
  exact ⟨(hC.imageHomeomorph hg hgi).symm.trans e⟩

/-- *A compact set carried onto a Jordan curve by a continuous injection is a Jordan curve.* This is
the converse of {name}`TauCeti.IsJordanCurve.image`; compactness of the source has to be assumed
here, since it is no longer inherited from the curve. It is the form in which the predicate is
verified when the curve is the _unknown_ rather than the parameter: one exhibits a continuous
injective map of the set onto a set already known to be a Jordan curve, as the boundary
correspondence does with the boundary of a disc. -/
theorem IsJordanCurve.of_image (hC : IsCompact C) {g : X → Y} (hg : ContinuousOn g C)
    (hgi : InjOn g C) (h : IsJordanCurve (g '' C)) : IsJordanCurve C := by
  obtain ⟨e⟩ := h
  have : T2Space (g '' C) := e.symm.t2Space
  exact ⟨(hC.imageHomeomorph hg hgi).trans e⟩

/-- The image of a Jordan curve under a homeomorphism of the ambient spaces is a Jordan curve.
Unlike {name}`TauCeti.IsJordanCurve.image` this needs no separation axiom on the codomain, because
{name}`Homeomorph.image` supplies the homeomorphism onto the image outright. -/
theorem IsJordanCurve.image_homeomorph (h : IsJordanCurve C) (e : X ≃ₜ Y) :
    IsJordanCurve (e '' C) := by
  obtain ⟨f⟩ := h
  exact ⟨(e.image C).symm.trans f⟩

/-- Being a Jordan curve is invariant under a homeomorphism of the ambient spaces. This is the
characteristic form of {name}`TauCeti.IsJordanCurve.image_homeomorph`: the backward direction is
that lemma applied to {lean}`e.symm`, which no consumer then has to spell out. -/
@[simp]
theorem isJordanCurve_image_homeomorph_iff (e : X ≃ₜ Y) :
    IsJordanCurve (e '' C) ↔ IsJordanCurve C :=
  ⟨fun h => e.symm_image_image C ▸ h.image_homeomorph e.symm, fun h => h.image_homeomorph e⟩

/-- A set homeomorphic to a Jordan curve is a Jordan curve. -/
theorem IsJordanCurve.of_homeomorph {D : Set Y} (hD : IsJordanCurve D) (φ : D ≃ₜ C) :
    IsJordanCurve C := by
  obtain ⟨e⟩ := hD
  exact ⟨φ.symm.trans e⟩

/-- *The range of a continuous injection from a space homeomorphic to {name}`Circle` into a
Hausdorff space is a Jordan curve.* -/
theorem _root_.Homeomorph.isJordanCurve_range [T2Space Y] {Z : Type*} [TopologicalSpace Z]
    (e : Z ≃ₜ Circle) {g : Z → Y} (hg : Continuous g) (hgi : Function.Injective g) :
    IsJordanCurve (range g) := by
  have : CompactSpace Z := e.symm.compactSpace
  exact isJordanCurve_iff.mpr ⟨(hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph.symm.trans e⟩

/-! ## The parametrization by the circle

Every transport of a statement about {name}`Circle` to a Jordan curve goes through the
parametrization {forward}`TauCeti.jordanParam` of $`e` attached to a homeomorphism $`e`, so its
properties — continuity, injectivity, range, and that it is inducing — are collected here rather
than rebuilt at each use, both by the cutting of a curve at one or two of its points
({module -checked}`TauCeti.Topology.JordanCurve.Separation`) and by the quantitative form of that
cutting ({module -checked}`TauCeti.Topology.JordanCurve.SmallArc`). -/

/-- The parametrization of a Jordan curve by the circle underlying a homeomorphism {lean}`e`: the
composite of {lean}`e.symm` with the inclusion of the curve into the ambient space. -/
noncomputable def jordanParam (e : C ≃ₜ Circle) : Circle → X :=
  fun u => ((e.symm u : C) : X)

/-- The parametrization {name}`TauCeti.jordanParam` of a Jordan curve by the circle is continuous.
-/
lemma continuous_jordanParam (e : C ≃ₜ Circle) : Continuous (jordanParam e) :=
  continuous_subtypeVal.comp e.symm.continuous

/-- The parametrization {name}`TauCeti.jordanParam` of a Jordan curve by the circle is injective:
this is the simplicity of the curve. -/
lemma jordanParam_injective (e : C ≃ₜ Circle) : Function.Injective (jordanParam e) :=
  Subtype.val_injective.comp e.symm.injective

/-- The parametrization {name}`TauCeti.jordanParam` of a Jordan curve by the circle is inducing, so
preconnectedness of a subset of the curve may be tested on its preimage of parameters. -/
lemma isInducing_jordanParam (e : C ≃ₜ Circle) : Topology.IsInducing (jordanParam e) :=
  Topology.IsInducing.subtypeVal.comp e.symm.isInducing

/-- The parametrization {name}`TauCeti.jordanParam` of a Jordan curve by the circle traces out
exactly the curve. -/
@[simp]
lemma range_jordanParam (e : C ≃ₜ Circle) : range (jordanParam e) = C := by
  refine subset_antisymm ?_ fun x hx => ⟨e ⟨x, hx⟩, by simp [jordanParam]⟩
  rintro _ ⟨u, rfl⟩
  exact (e.symm u).property

/-- The defining equation of {name}`TauCeti.jordanParam`: the parameter {lean}`u` names the point
{lean}`e.symm u` of the curve, read in the ambient space. This is the general application lemma, so
a consumer never has to unfold the definition. -/
@[simp]
lemma jordanParam_apply (e : C ≃ₜ Circle) (u : Circle) :
    jordanParam e u = ((e.symm u : C) : X) := by
  simp [jordanParam]

/-- The parametrization {name}`TauCeti.jordanParam` of a Jordan curve by the circle undoes
{lean}`e`: it sends the parameter $`e \langle p, hp\rangle` of a point {lean}`p` of the curve back
to {lean}`p`. Simp proves this from {name}`TauCeti.jordanParam_apply`; it is stated for the
{tactic}`rw` steps that produce the point {lean}`p` itself rather than a coerced parameter. -/
lemma jordanParam_apply_apply (e : C ≃ₜ Circle) (hp : p ∈ C) :
    jordanParam e (e ⟨p, hp⟩) = p := by
  simp

/-! ## The model curve: a circle in $`\mathbb{C}` -/

/-- The affine parametrization $`w \mapsto (w - c) / r` of a circle of centre {lean}`c` and positive
radius {lean}`r` in $`\mathbb{C}` by the unit circle. It is the restriction to the spheres of the
inverse of Mathlib's ambient $`\operatorname{affineHomeomorph}(r, c)`, so only the membership
equivalence is proved here. -/
noncomputable def sphereCircleHomeomorph (c : ℂ) (hr : 0 < r) : sphere c r ≃ₜ Circle :=
  haveI hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  (((affineHomeomorph (r : ℂ) c hr0).symm).subtype fun w => by
      rw [affineHomeomorph_symm_apply]
      simp [mem_sphere_iff_norm, abs_of_pos hr, div_eq_one_iff_eq, hr.ne']).trans
    Circle.homeomorphSphere.symm

/-- The parametrization of {lean}`sphere c r` by the unit circle divides out the affine change of
coordinates. -/
@[simp]
lemma coe_sphereCircleHomeomorph_apply (c : ℂ) (hr : 0 < r) (w : sphere c r) :
    (sphereCircleHomeomorph c hr w : ℂ) = ((w : ℂ) - c) / r := by
  simp [sphereCircleHomeomorph]

/-- The inverse parametrization of {lean}`sphere c r` by the unit circle is the affine change of
coordinates. -/
@[simp]
lemma coe_sphereCircleHomeomorph_symm_apply (c : ℂ) (hr : 0 < r) (z : Circle) :
    (((sphereCircleHomeomorph c hr).symm z : sphere c r) : ℂ) = c + r * (z : ℂ) := by
  simp [sphereCircleHomeomorph, add_comm]

/-- A circle of positive radius in $`\mathbb{C}` is a Jordan curve. -/
theorem isJordanCurve_sphere (c : ℂ) (hr : 0 < r) : IsJordanCurve (sphere c r) :=
  isJordanCurve_iff.mpr ⟨sphereCircleHomeomorph c hr⟩

/-- *The frontier of a bounded convex subset of $`\mathbb{C}` with nonempty interior is a Jordan
curve.*

This is {name}`TauCeti.isJordanCurve_sphere` with the disc weakened to an arbitrary convex body,
which it recovers at $`s` equal to {name}`Metric.ball` with center $`c` and radius $`r`. The model
curve transports because Mathlib's gauge rescaling supplies an _ambient_ homeomorphism $`e` :
{lean}`ℂ ≃ₜ ℂ` carrying {lean}`frontier s` onto the unit circle
({name}`exists_homeomorph_image_interior_closure_frontier_eq_unitBall`), so the affine change of
coordinates above is simply replaced by a nonlinear one and no further topology is needed.

The set is asked neither to be open nor to be nonempty: what a convex set needs in order to have a
one-dimensional frontier is that it be _solid_, and that is {lean}`(interior s).Nonempty`. Without
it the statement fails — a segment is convex and bounded, and is its own frontier. -/
theorem isJordanCurve_frontier_of_convex {s : Set ℂ} (hs : Convex ℝ s)
    (hne : (interior s).Nonempty) (hb : Bornology.IsBounded s) : IsJordanCurve (frontier s) := by
  obtain ⟨e, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hne hb
  refine (isJordanCurve_image_homeomorph_iff e).mp ?_
  rw [hfr]
  exact isJordanCurve_sphere 0 one_pos

/-! ## Local connectedness -/

open Complex in
/-- *A circle in $`\mathbb{C}` is locally connected.* It is the image of the compact interval
$`[-\pi, \pi]`, which is convex and hence locally connected, under the continuous
$`\theta \mapsto c + r \cdot \exp (\theta \cdot I)`, so
{name}`TauCeti.locallyConnectedSpace_image_of_isCompact` applies. A sphere of negative radius is
empty, and vacuously locally connected. -/
instance locallyConnectedSpace_sphere (c : ℂ) (r : ℝ) : LocallyConnectedSpace (sphere c r) := by
  rcases lt_or_ge r 0 with hr | hr
  · have hempty : sphere c r = (∅ : Set ℂ) := by
      ext z
      simp only [mem_sphere_iff_norm, mem_empty_iff_false, iff_false]
      intro h
      have : (0 : ℝ) ≤ r := h ▸ norm_nonneg (z - c)
      linarith
    rw [hempty]
    exact ⟨fun x => absurd x.property (notMem_empty _)⟩
  · have hparam :
        sphere c r = (fun θ : ℝ => c + r * exp (θ * I)) '' Icc (-Real.pi) Real.pi := by
      ext z
      simp only [mem_sphere_iff_norm, mem_image, mem_Icc]
      constructor
      · intro hz
        refine ⟨arg (z - c), ⟨(neg_pi_lt_arg (z - c)).le, arg_le_pi (z - c)⟩, ?_⟩
        rw [← hz, norm_mul_exp_arg_mul_I (z - c)]
        ring
      · rintro ⟨θ, -, rfl⟩
        simp [abs_of_nonneg hr]
    have := (convex_Icc (-Real.pi) Real.pi).locallyPathConnectedSpace
    rw [hparam]
    exact locallyConnectedSpace_image_of_isCompact isCompact_Icc
      (Continuous.continuousOn (by fun_prop))

/-- *The circle is locally connected.* {name}`Circle` is the unit circle of $`\mathbb{C}`, so this
is the unit case of {name}`TauCeti.locallyConnectedSpace_sphere` transported along
{name}`TauCeti.sphereCircleHomeomorph`. Mathlib records the circle as compact, connected and path
connected, but not as locally connected. -/
instance locallyConnectedSpace_circle : LocallyConnectedSpace Circle :=
  (sphereCircleHomeomorph (0 : ℂ) one_pos).symm.locallyConnectedSpace

/-- *A Jordan curve is locally connected*, being homeomorphic to the circle.

This is the form in which the hypothesis of Carathéodory's continuity theorem — that the boundary of
the domain be locally connected — is met by a Jordan domain; see
{name (scope := "TauCeti.Analysis.Complex.Conformal.Jordan.Domain")}`TauCeti.IsJordanDomain.locallyConnectedSpace_frontier`.
-/
theorem IsJordanCurve.locallyConnectedSpace (h : IsJordanCurve C) : LocallyConnectedSpace C :=
  (isJordanCurve_iff.mp h).elim fun e => e.locallyConnectedSpace

end TauCeti
