/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.Complex.MaximumPrinciple.Infinity
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudoholomorphic curves with holomorphic projection lie in the strip

Let $`S` be a Riemann surface, for instance the interior of a compact Riemann surface with boundary
and boundary punctures, and let $`M` be a manifold. In Lipshitz's cylindrical reformulation of
Heegaard Floer homology the curves are maps
$`u : S \to (\mathbb{R} \times \mathbb{R}) \times \Sigma`, pseudoholomorphic for an almost complex
structure $`J` on $`(\mathbb{R} \times \mathbb{R}) \times \Sigma` whose projection to the plane
$`\mathbb{R} \times \mathbb{R}`, with coordinates $`(s, t)` and its standard structure, is
pseudoholomorphic. The analytic setup works in the boundaryless manifold
$`(\mathbb{R} \times \mathbb{R}) \times \Sigma`, while the curves are meant to lie in
$`W = [0, 1]_s \times \mathbb{R}_t \times \Sigma`. Their boundary is mapped into the cylinders
$`\alpha \times \{1\} \times \mathbb{R}` and $`\beta \times \{0\} \times \mathbb{R}`, and their ends
are asymptotic to chords $`x \times [0, 1] \times \{\pm\infty\}`. This file shows that the whole
curve lies in $`W` as soon as its $`s`-coordinate lies in $`[0, 1]` at infinity of $`S`; the
boundary and end conditions themselves are not formalized here, and deriving that hypothesis from
them is left to the user.

The projection $`w = \pi \circ u` is a pseudoholomorphic map to the plane, so that
$`s \circ w + i (t \circ w)` is a holomorphic function on $`S`
({name}`TauCeti.isPseudoholomorphic_iff_mdifferentiable_equivRealProdCLM_symm_comp`), with real part
the $`s`-coordinate of $`u`. The boundary and the punctures of the source are at infinity of its
interior $`S`, and the hypothesis is that $`s \circ u` lies in $`[0, 1]` at infinity: for every
$`\varepsilon > 0` it lies in $`[-\varepsilon, 1 + \varepsilon]` outside a compact subset of $`S`.
If no connected component of $`S` is compact, which holds as soon as every component of the source
has nonempty boundary, the maximum principle at infinity
({name}`MDifferentiable.re_mem_Icc_of_forall_eventually_cocompact`) gives $`s \circ u \in [0, 1]`
everywhere ({forward}`TauCeti.IsPseudoholomorphic.range_subset_Icc_prod_univ_prod_univ`). The strong
maximum principle puts $`s \circ u` in the open interval $`(0, 1)` on every connected component on
which it is not constant
({forward}`TauCeti.IsPseudoholomorphic.fst_fst_mem_Ioo_of_mem_connectedComponent`). The statements
are for an arbitrary interval $`[a, b]` in place of $`[0, 1]`.

Lipshitz's almost complex structures satisfy $`J \partial_s = \partial_t` and preserve the tangent
planes of $`\Sigma`. Given $`J \partial_s = \partial_t`, the projection to the plane is
pseudoholomorphic exactly when $`J` preserves these vertical tangent planes
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cylindrical")}`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_fst_iff_of_apply_stripTangent`).
Only the holomorphy of the projection is used here.

## Main results

* {forward}`TauCeti.IsPseudoholomorphic.fst_mem_Icc_of_forall_eventually_cocompact`,
  {forward}`TauCeti.IsPseudoholomorphic.fst_mem_Ioo_of_mem_connectedComponent`: for a
  pseudoholomorphic map to the plane, bounds on the first coordinate at infinity hold everywhere,
  strictly off components on which it is constant.
* {forward}`TauCeti.IsPseudoholomorphic.range_subset_Icc_prod_univ_prod_univ`: a pseudoholomorphic
  curve in $`(\mathbb{R} \times \mathbb{R}) \times M` with holomorphic projection to the plane,
  whose $`s`-coordinate lies in $`[a, b]` at infinity, lies in the strip
  $`[a, b] \times \mathbb{R} \times M`.
* {forward}`TauCeti.IsPseudoholomorphic.fst_fst_mem_Ioo_of_mem_connectedComponent`: it lies in the
  open strip $`(a, b) \times \mathbb{R} \times M` on every component on which its $`s`-coordinate is
  not constant.

## References

* R. Lipshitz, _A cylindrical reformulation of Heegaard Floer homology_, Geom. Topol. 10 (2006),
  955–1097, arXiv:math/0502404, Sections 1 and 3.
-/

public section

open Filter Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.IsPseudoholomorphic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

section Plane

variable {w : S → ℝ × ℝ}
  (hw : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
    (AlmostComplexStructure.product ℝ).constSmooth w)
  (hS : ∀ x : S, ¬IsCompact (connectedComponent x)) {a b : ℝ}
  (hab : ∀ ε > 0, ∀ᶠ x in cocompact S, (w x).1 ∈ Icc (a - ε) (b + ε))
include hw hS hab

/-- *Pseudoholomorphic maps to the plane obey the maximum principle at infinity.* Let {lean}`w` be a
pseudoholomorphic map from a Riemann surface {lean}`S`, none of whose connected components is
compact, to the plane $`\mathbb{R} \times \mathbb{R}` with its standard structure. If for every
$`\varepsilon > 0` the first coordinate of {lean}`w` lies in $`[a - \varepsilon, b + \varepsilon]`
outside a compact subset of {lean}`S`, then it lies in $`[a, b]` everywhere. -/
theorem fst_mem_Icc_of_forall_eventually_cocompact (x : S) : (w x).1 ∈ Icc a b := by
  simpa using MDifferentiable.re_mem_Icc_of_forall_eventually_cocompact
    (isPseudoholomorphic_iff_mdifferentiable_equivRealProdCLM_symm_comp.1 hw) hS
    (by simpa using hab) x

/-- *Pseudoholomorphic maps to the plane obey the strong maximum principle at infinity.* Under the
hypotheses of {name}`TauCeti.IsPseudoholomorphic.fst_mem_Icc_of_forall_eventually_cocompact`, the
first coordinate of {lean}`w` lies in the open interval $`(a, b)` at every point {lean}`x` whose
connected component contains a point {lean}`y` where the first coordinate of {lean}`w` takes a
different value. -/
theorem fst_mem_Ioo_of_mem_connectedComponent {x y : S} (hy : y ∈ connectedComponent x)
    (hne : (w y).1 ≠ (w x).1) : (w x).1 ∈ Ioo a b := by
  simpa using MDifferentiable.re_mem_Ioo_of_mem_connectedComponent
    (isPseudoholomorphic_iff_mdifferentiable_equivRealProdCLM_symm_comp.1 hw) hS
    (by simpa using hab) hy
    (by simpa using hne)

end Plane

section Cylinder

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℝ × ℝ).prod I) ((ℝ × ℝ) × M)} {u : S → (ℝ × ℝ) × M}
  (hπ : IsPseudoholomorphic J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst)
  (hu : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
  (hS : ∀ x : S, ¬IsCompact (connectedComponent x)) {a b : ℝ}
  (hab : ∀ ε > 0, ∀ᶠ x in cocompact S, (u x).1.1 ∈ Icc (a - ε) (b + ε))
include hπ hu hS hab

/-- *Curves with holomorphic projection lie in the strip.* Let {lean}`J` be an almost complex
structure on $`(\mathbb{R} \times \mathbb{R}) \times M` whose projection to the plane, with its
standard structure, is pseudoholomorphic, and let {lean}`u` be a {lean}`J`-holomorphic map from a
Riemann surface {lean}`S`, none of whose connected components is compact. If for every
$`\varepsilon > 0` the $`s`-coordinate of {lean}`u` lies in $`[a - \varepsilon, b + \varepsilon]`
outside a compact subset of {lean}`S`, then {lean}`u` takes values in the strip
$`[a, b] \times \mathbb{R} \times M`. -/
theorem range_subset_Icc_prod_univ_prod_univ : range u ⊆ (Icc a b ×ˢ univ) ×ˢ univ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨fst_mem_Icc_of_forall_eventually_cocompact (hπ.comp hu) hS hab x, mem_univ _⟩,
    mem_univ _⟩

/-- *Curves with holomorphic projection lie in the open strip off $`s`-constant components.* Under
the hypotheses of {name}`TauCeti.IsPseudoholomorphic.range_subset_Icc_prod_univ_prod_univ`, the
$`s`-coordinate of {lean}`u` lies in the open interval $`(a, b)` at every point {lean}`x` whose
connected component contains a point {lean}`y` where the $`s`-coordinate of {lean}`u` takes a
different value. -/
theorem fst_fst_mem_Ioo_of_mem_connectedComponent {x y : S} (hy : y ∈ connectedComponent x)
    (hne : (u y).1.1 ≠ (u x).1.1) : (u x).1.1 ∈ Ioo a b :=
  fst_mem_Ioo_of_mem_connectedComponent (hπ.comp hu) hS hab hy hne

end Cylinder

end TauCeti.IsPseudoholomorphic
