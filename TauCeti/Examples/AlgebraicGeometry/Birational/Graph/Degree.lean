/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Degree
public import TauCeti.Examples.AlgebraicGeometry.Birational.TopologicalDegree

set_option doc.verso true

/-!
# Regression examples: the degrees of the projections of the graph of $`z \mapsto z^2`

For $`f = (z \mapsto z^2)` on the affine line over a field $`K`, with graph $`\Gamma_f` and
projections $`\pi_1 : \Gamma_f \to \mathbb{A}^1` and $`\pi_2 : \Gamma_f \to \mathbb{A}^1`:

* $`\pi_1` has topological degree $`1`: it is an isomorphism over the domain of definition of $`f`,
  which is the whole line;
* $`\pi_2` has topological degree $`2 = e(f)`, in every characteristic, although $`\pi_1` is
  birational: the second projection computes the degree of $`f`, not of the graph.

For the linear projection $`\mathbb{A}^2 \to \mathbb{A}^1`, $`\pi_2` is dominant but not generically
finite, so its topological degree is the junk value $`0`, that of the projection itself.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.RationalMap

universe u

namespace TauCeti.GraphDegreeExamples

open TauCeti.TopologicalDegreeExamples

variable (K : Type u) [Field K]

/-- The first projection of the graph of $`z \mapsto z^2` has topological degree $`1`. -/
theorem topologicalDegree_graphFst_squareMap :
    (graphFst (squareMap K).toRationalMap).toRationalMap.topologicalDegree = 1 :=
  topologicalDegree_graphFst _

/-- The second projection of the graph of $`z \mapsto z^2` has topological degree $`2 = e(f)`. -/
theorem topologicalDegree_graphSnd_squareMap :
    (graphSnd (squareMap K).toRationalMap).toRationalMap.topologicalDegree = 2 := by
  rw [topologicalDegree_graphSnd, topologicalDegree_squareMap]

-- In characteristic `2` as well, where `K(z) / K(z²)` is purely inseparable.
example : (graphSnd (squareMap (ZMod 2)).toRationalMap).toRationalMap.topologicalDegree = 2 :=
  topologicalDegree_graphSnd_squareMap _

/-- For the linear projection $`\mathbb{A}^2 \to \mathbb{A}^1`, $`(x, y) \mapsto x`, the second
projection of the graph has the junk topological degree $`0` of the projection itself: $`\pi_2` is
dominant but not generically finite. -/
theorem topologicalDegree_graphSnd_projection :
    (graphSnd (projection K).toRationalMap).toRationalMap.topologicalDegree = 0 := by
  rw [topologicalDegree_graphSnd, topologicalDegree_projection]

end TauCeti.GraphDegreeExamples
