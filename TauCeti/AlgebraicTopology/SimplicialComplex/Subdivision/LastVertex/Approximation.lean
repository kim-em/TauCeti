/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The last-vertex map approximates the subdivision homeomorphism

Let $`K` be a simplicial complex with linearly ordered vertices and $`\operatorname{sd}(K)` its
barycentric subdivision, with its vertices, the faces of $`K`, ordered by a linear extension of
inclusion ({name}`AbstractSimplicialComplex.orderedBarycentricSubdivision`). The canonical
homeomorphism $`b : |\operatorname{sd}(K)| \simeq_{t} |K|`
({name}`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`, in
{module}`TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph`) sends the vertex
standing for a face to the barycenter of that face and is affine on each simplex of
$`\operatorname{sd}(K)`
({name}`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph_apply`).

The last-vertex map $`\lambda : \operatorname{sd}(K) \to K` is a simplicial approximation of $`b`
({forward}`AbstractSimplicialComplex.isSimplicialApproximation_lastVertexMap`): a point of
$`|\operatorname{sd}(K)|` whose support is a chain of faces $`\tau_1 \subset \cdots \subset \tau_k`
is sent by $`b` to a point with support the largest face $`\tau_k`, and the last-vertex map sends
every $`\tau_i` to a vertex of $`\tau_k`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press 2002, Section 2.C, proof of
  Theorem 2C.3, pp. 179–180.
* J. R. Munkres, _Elements of Algebraic Topology_, Addison–Wesley 1984, §17.
-/

public section

noncomputable section

universe u

namespace AbstractSimplicialComplex

variable {α : Type u} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- *The last-vertex map is a simplicial approximation of the subdivision homeomorphism.* A point of
$`|\operatorname{sd}(K)|` in the open simplex of a chain of faces
$`\tau_1 \subset \cdots \subset \tau_k` of {lean}`K` is sent by
$`b : |\operatorname{sd}(K)| \simeq_{t} |K|` into the open simplex of $`\tau_k`, and the last-vertex
map sends every $`\tau_i` to a vertex of $`\tau_k`. -/
theorem isSimplicialApproximation_lastVertexMap :
    (lastVertexMap K).IsSimplicialApproximation
      (orderedBarycentricSubdivisionRealizationHomeomorph K) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.isSimplicialApproximation_iff]
  rintro x _ hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  exact (mem_support_orderedBarycentricSubdivisionRealizationHomeomorph K x).2
    ⟨p, hp, by rw [lastVertexMap_apply]; exact Finset.max'_mem _ _⟩

end AbstractSimplicialComplex
