/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.EmbeddingProblem
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomological dimension of the free pro-$`p` group on a pointed space is at most one

Let $`F = F_p(X, x_0)` be the free pro-$`p` group on a pointed topological space, that is the free
pro-$`C` group {name}`TauCeti.freeProCPointed` of $`C` and $`x_0`, for $`C` the class of finite
$`p`-groups. It is projective ({name}`TauCeti.isProjective_freeProCPointed`), and a projective
pro-$`p` group has $`p`-cohomological dimension at most one
({name}`TauCeti.IsProjective.cohomologicalDimensionAt_le_one`), because every profinite extension of
it by a finite $`p`-primary module splits. Hence $`cd_p F \le 1`.

Neither compactness of $`X` nor any bound on its size is used. This is the converse direction, for
the free pro-$`p` groups on pointed spaces, of Serre's theorem at arbitrary rank
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.Serre")}`TauCeti.IsProP.exists_convergesToOne_continuousMulEquiv_presentation_of_cohomologicalDimensionAt_le_one`
(in the TauCeti namespace), which recovers a pro-$`p` group with $`cd_p \le 1` as such a free group;
the two directions are combined in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.Serre`. For the free
pro-$`p` group on a discrete type the same statement is
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Free.CohomologicalDimension")}`TauCeti.freeProP.cohomologicalDimensionAt_le_one`.

## Main results

* {forward}`TauCeti.freeProCPointed.cohomologicalDimensionAt_le_one`: *$`cd_p F \le 1`* for the free
  pro-$`p` group on a pointed space.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §4.2 and §5.9.
* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Section 7.7.
-/

public section

namespace TauCeti

universe u

variable (p : ℕ) {X : Type u} [TopologicalSpace X] (x₀ : X)

namespace freeProCPointed

/-- *The cohomological dimension of the free pro-{lean}`p` group on a pointed space is at most one*:
$`cd_p F_p(X, x_0) \le 1` for every pointed topological space $`(X, x_0)` and $`p \ne 0`. -/
theorem cohomologicalDimensionAt_le_one (hp : p ≠ 0) :
    cohomologicalDimensionAt.{u} p (freeProCPointed (finiteGroupClassP.{u} p) x₀) ≤ 1 :=
  (isProjective_freeProCPointed p x₀).cohomologicalDimensionAt_le_one hp
    (isProC_finiteGroupClassP_iff.mp (isProC_freeProCPointed (finiteGroupClassP.{u} p) x₀))

end freeProCPointed

end TauCeti
