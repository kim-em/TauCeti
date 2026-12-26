/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Second countability and σ-compactness of matrix unitary groups

The unitary group $`\operatorname{unitaryGroupOf}(A)` of a form $`A` is a subgroup of
$`\operatorname{GL}(n, R)`, closed when $`R` is a Hausdorff topological semiring with continuous
star ({name}`Matrix.isClosed_unitaryGroupOf`). It is therefore second countable when
$`\operatorname{GL}(n, R)` is, and σ-compact when $`\operatorname{GL}(n, R)` is. Both hold over
$`\mathbb{C}` and over the infinite adeles of a number field, as needed for Haar measures on these
groups.

## Main results

* {forward}`Matrix.unitaryGroupOf.instSecondCountableTopology`: $`\operatorname{unitaryGroupOf}(A)`
  is second countable when $`\operatorname{GL}(n, R)` is.
* {forward}`Matrix.unitaryGroup.instSecondCountableTopology`: the unitary group
  $`\operatorname{unitaryGroup}(n, R)` is second countable when $`R` is.
* {forward}`Matrix.unitaryGroupOf.instSigmaCompactSpace`: over a Hausdorff topological semiring with
  continuous star, $`\operatorname{unitaryGroupOf}(A)` is σ-compact when $`\operatorname{GL}(n, R)`
  is.
-/

public section

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R] [StarRing R]
  [TopologicalSpace R] {A : Matrix n n R}

/-- The unitary group of a form is second countable when {lean}`GL n R` is. -/
instance instSecondCountableTopology [SecondCountableTopology (GL n R)] :
    SecondCountableTopology (unitaryGroupOf A) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- Over a Hausdorff topological semiring with continuous star, the unitary group of a form is
σ-compact when {lean}`GL n R` is: it is a closed subgroup ({name}`Matrix.isClosed_unitaryGroupOf`).
-/
instance instSigmaCompactSpace [IsTopologicalSemiring R] [ContinuousStar R] [T2Space R]
    [SigmaCompactSpace (GL n R)] : SigmaCompactSpace (unitaryGroupOf A) :=
  (isClosed_unitaryGroupOf A).isClosedEmbedding_subtypeVal.sigmaCompactSpace

end Matrix.unitaryGroupOf

namespace Matrix.unitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [StarRing R]
  [TopologicalSpace R]

/-- The unitary group {lean}`unitaryGroup n R` is second countable when {lean}`R` is. The subtype
instance is stated for sets, so it is not found for the submonoid directly. -/
instance instSecondCountableTopology [SecondCountableTopology R] :
    SecondCountableTopology (unitaryGroup n R) :=
  inferInstanceAs (SecondCountableTopology (unitaryGroup n R : Set (Matrix n n R)))

end Matrix.unitaryGroup
