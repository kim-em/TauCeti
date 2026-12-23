/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.Topology.ConnectedComponents
import scripts.DocRoles

set_option doc.verso true

/-!
# Weakly differentiable gauge transformations stay in one component of $`G`

Let $`G` be a closed subgroup of the unitary group $`U(n)`, not necessarily connected. A gauge
transformation of Sobolev regularity on an open set $`\Omega` of a finite-dimensional space is a map
$`O : E \to \operatorname{Matrix}(n, n, \Bbbk)` with a weak derivative on $`\Omega` and values in
$`G` almost everywhere. Such a map need not be continuous, but on a connected $`\Omega` it cannot
jump between the connected components of $`G`: it takes values almost everywhere in a single
component ({forward}`ClosedSubgroup.exists_ae_mem_image_connectedComponent_of_hasWeakFDerivOn`). For
a finite $`G`, whose components are points, it is almost everywhere constant
({forward}`ClosedSubgroup.exists_ae_eq_of_hasWeakFDerivOn_of_finite`). This is how a gauge
transformation of the critical class $`W^{1,1}_{\mathrm{loc}}` is attached to a component of $`G`,
and it fails without connectedness of $`\Omega`: on the union of two disjoint balls, the map equal
to $`1` on one and to $`-1` on the other has weak derivative $`0` and values in the finite subgroup
$`\{\pm 1\}` of $`U(1)`.

Both statements are the general fact
{name}`TauCeti.HasWeakFDerivOn.exists_ae_mem_connectedComponentIn` for the compact set $`G` of
matrices. Weak derivatives are taken for the Frobenius norm
{name}`Matrix.frobeniusNormedAddCommGroup` (from the scope Matrix.Norms.Frobenius), whose topology
is that of the matrices; any other norm on the matrices gives the same weak derivatives.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Topology
open scoped Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {Ω : Opens E} {O : E → Matrix n n 𝕜} {DO : E → E →L[ℝ] Matrix n n 𝕜}
  (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- *A weakly differentiable {lean}`G`-valued map stays in one connected component of {lean}`G`.* If
{lean}`O` has a weak derivative on a preconnected open set {lean}`Ω` and takes values in {lean}`G`
almost everywhere on {lean}`Ω`, then for some $`g \in G` it takes values almost everywhere in the
connected component of $`g` in {lean}`G`. -/
theorem exists_ae_mem_image_connectedComponent_of_hasWeakFDerivOn
    (hO : TauCeti.HasWeakFDerivOn μ Ω O DO) (hΩ : IsPreconnected (Ω : Set E))
    (hG : ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ∃ g : G, ∀ᵐ x ∂μ.restrict Ω,
      O x ∈ (fun h : G => ((h : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) ''
        connectedComponent g := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | hΩne
  · exact ⟨1, by simp [hΩe]⟩
  set ι : G → Matrix n n 𝕜 := fun h => ((h : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range ι = ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G := by
    ext M
    simp [ι]
  obtain ⟨y, hy, hae⟩ := hO.exists_ae_mem_connectedComponentIn hΩ hΩne
    G.isCompact_image_coe_matrix hG
  rw [← hrange] at hy hae
  obtain ⟨g, rfl⟩ := hy
  refine ⟨g, hae.mono fun x hx => ?_⟩
  -- The component of `ι g` in the range of the embedding `ι` is the image of that of `g`.
  have himage := hι.isInducing.image_connectedComponentIn_preimage (F := range ι) (y := g)
    (connectedComponentIn_subset _ _)
  rw [preimage_range, connectedComponentIn_univ] at himage
  rwa [himage]

/-- *A weakly differentiable map into a finite subgroup is constant.* If {lean}`G` is finite and
{lean}`O` has a weak derivative on a preconnected open set {lean}`Ω` and takes values in {lean}`G`
almost everywhere on {lean}`Ω`, then {lean}`O` is almost everywhere equal to a single element of
{lean}`G`. -/
theorem exists_ae_eq_of_hasWeakFDerivOn_of_finite [Finite G]
    (hO : TauCeti.HasWeakFDerivOn μ Ω O DO) (hΩ : IsPreconnected (Ω : Set E))
    (hG : ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ∃ g ∈ G, ∀ᵐ x ∂μ.restrict Ω, O x = g := by
  obtain ⟨g, hg⟩ := G.exists_ae_mem_image_connectedComponent_of_hasWeakFDerivOn hO hΩ hG
  refine ⟨g, g.property, hg.mono fun x hx => ?_⟩
  rwa [connectedComponent_eq_singleton, image_singleton, mem_singleton_iff] at hx

end ClosedSubgroup
