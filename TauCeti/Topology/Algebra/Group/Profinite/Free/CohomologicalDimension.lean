/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Free.EmbeddingProblem
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomological dimension of a free pro-$`p` group is at most one

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a type
$`X`. It is projective ({name}`TauCeti.isProjective_of_hasPGroupSolutions` at
{name}`TauCeti.hasPGroupSolutions_freeProP`), and a projective pro-$`p` group has $`p`-cohomological
dimension at most one ({name}`TauCeti.IsProjective.cohomologicalDimensionAt_le_one`): its second
continuous cohomology vanishes on every finite discrete $`p`-primary module, because every profinite
extension of it by such a module splits, and the $`p`-cohomological dimension of a compact group is
detected in degree two on finite coefficients. Hence $`cd_p F \le 1`.

No finiteness of $`X` is needed. This is the converse direction, for the free pro-$`p` groups
themselves, of Serre's theorem
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Free.Serre")}`TauCeti.IsProP.nonempty_continuousMulEquiv_freeProP_of_cohomologicalDimensionAt_le_one`,
which recovers a topologically finitely generated pro-$`p` group with $`cd_p \le 1` as a free
pro-$`p` group.

## Main results

* {forward}`TauCeti.freeProP.cohomologicalDimensionAt_le_one`: *$`cd_p F \le 1`* for a free pro-$`p`
  group.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §4.2.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. III, §5.
* H. Koch, _Galois Theory of $`p`-Extensions_, Springer (2002), Ch. 4.
-/

public section

namespace TauCeti

universe u

variable {p : ℕ} {X : Type u}

namespace freeProP

/-- *The cohomological dimension of a free pro-{lean}`p` group is at most one*: $`cd_p F \le 1` for
{forward_lean}`F = freeProP p X`, on any type {lean}`X` and for $`p \ne 0`. -/
theorem cohomologicalDimensionAt_le_one (hp : p ≠ 0) :
    cohomologicalDimensionAt.{u} p (freeProP p X) ≤ 1 :=
  IsProjective.cohomologicalDimensionAt_le_one hp
    (isProjective_of_hasPGroupSolutions (hasPGroupSolutions_freeProP p X)) (isProP_freeProP p X)

end freeProP

end TauCeti
