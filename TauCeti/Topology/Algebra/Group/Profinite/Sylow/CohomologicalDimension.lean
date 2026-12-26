/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.IndexNotDvd
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-cohomological dimension of a profinite group is that of a Sylow subgroup

Let $`G` be a profinite group, $`p` a prime and $`P` a Sylow pro-$`p` subgroup of $`G`. Then
$`cd_p G = cd_p P` (Serre, _Galois Cohomology_, I §3.3, Cor. 1 to Prop. 14; NSW (3.3.6)). This is
a special case of {name}`TauCeti.cohomologicalDimensionAt_eq_of_isClosed_of_forall_not_dvd_index`,
which combines the following two inequalities.

* $`cd_p G \le cd_p P`: every open subgroup of $`G` containing $`P` has index prime to $`p`
  ({name}`TauCeti.IsProPSylow.not_dvd_index_of_le`), so restriction from $`G` to $`P` is injective
  on the cohomology of every discrete $`p`-primary torsion $`G`-module in every positive degree, and
  a vanishing statement for $`P` transfers to $`G`.
* $`cd_p P \le cd_p G`: $`P` is closed, and the $`p`-cohomological dimension is monotone in a closed
  subgroup by Shapiro's lemma ({name}`TauCeti.cohomologicalDimensionAt_le_of_isClosed`).

In particular all Sylow pro-$`p` subgroups of $`G` have the same $`p`-cohomological dimension, and
the computation of $`cd_p` for an arbitrary profinite group reduces to that of a pro-$`p` group.

## Main results

* {forward}`TauCeti.IsProPSylow.res_injective`: restriction $`H^n(G, X) \to H^n(P, X)` to a Sylow
  pro-$`p` subgroup $`P` is injective in every degree, for a smooth discrete $`p`-primary torsion
  representation $`X` of $`G`.
* {forward}`TauCeti.CohomologicalDimensionLE.of_isProPSylow`: the vanishing predicate
  $`cd_p P \le n` for a Sylow pro-$`p` subgroup $`P` implies $`cd_p G \le n`.
* {forward}`TauCeti.IsProPSylow.cohomologicalDimensionAt_le`: $`cd_p G \le cd_p P` for a Sylow
  pro-$`p` subgroup $`P` of a profinite group $`G`.
* {forward}`TauCeti.IsProPSylow.cohomologicalDimensionLE_iff`: the vanishing predicates
  $`cd_p G \le n` and $`cd_p P \le n` are equivalent for a Sylow pro-$`p` subgroup $`P`.
* {forward}`TauCeti.IsProPSylow.cohomologicalDimensionAt_eq`: *$`cd_p G = cd_p P`* for a Sylow
  pro-$`p` subgroup $`P` of a profinite group $`G`.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §3.3, Cor. 1 to Prop. 14.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.6.10) and
  (3.3.6).
-/

public section

namespace TauCeti

universe u v w

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {P : Subgroup G}

/-- *Restriction to a Sylow pro-{lean}`p` subgroup is injective* (NSW (1.6.10)): for a Sylow
pro-{lean}`p` subgroup {lean}`P` of a profinite group {lean}`G` and a smooth discrete
{lean}`p`-primary torsion representation {lean}`X` of {lean}`G`, restriction
$`H^n(G, X) \to H^n(P, X)` is injective in every degree {lean}`n`. -/
theorem IsProPSylow.res_injective (hP : IsProPSylow p P) {k : Type w} [Ring k]
    [TopologicalSpace k] {X : TopRep k G} (hX : IsSmoothDiscrete k X)
    (hX' : IsAddPGroup p X.V) (n : ℕ) :
    Function.Injective (ContinuousCohomology.res P X n).hom :=
  ContinuousCohomology.res_injective_of_forall_not_dvd_index Fact.out hX hX' hP.isClosed
    hP.not_dvd_index_of_le n

/-- *$`cd_p G \le cd_p P` for a Sylow pro-{lean}`p` subgroup {lean}`P`*, as the vanishing predicate:
for a Sylow pro-{lean}`p` subgroup {lean}`P` of a profinite group {lean}`G`,
{lean}`CohomologicalDimensionLE p P n` implies {lean}`CohomologicalDimensionLE p G n`. -/
theorem CohomologicalDimensionLE.of_isProPSylow (hP : IsProPSylow p P) {n : ℕ}
    (h : CohomologicalDimensionLE.{v} p P n) : CohomologicalDimensionLE.{v} p G n :=
  h.of_isClosed_of_forall_not_dvd_index Fact.out hP.isClosed hP.not_dvd_index_of_le

/-- *$`cd_p G \le cd_p P` for a Sylow pro-{lean}`p` subgroup {lean}`P` of a profinite group
{lean}`G`* (Serre, _Galois Cohomology_, I §3.3, Cor. 1 to Prop. 14): the {lean}`p`-cohomological
dimension of {lean}`G` is at most that of any of its Sylow pro-{lean}`p` subgroups. -/
theorem IsProPSylow.cohomologicalDimensionAt_le (hP : IsProPSylow p P) :
    cohomologicalDimensionAt.{v} p G ≤ cohomologicalDimensionAt.{v} p P :=
  cohomologicalDimensionAt_le_of_isClosed_of_forall_not_dvd_index Fact.out hP.isClosed
    hP.not_dvd_index_of_le

/-- *$`cd_p G = cd_p P` for a Sylow pro-{lean}`p` subgroup {lean}`P`*, as the vanishing predicate:
for a Sylow pro-{lean}`p` subgroup {lean}`P` of a profinite group {lean}`G`,
{lean}`CohomologicalDimensionLE p G n` holds if and only if {lean}`CohomologicalDimensionLE p P n`
does. -/
theorem IsProPSylow.cohomologicalDimensionLE_iff (hP : IsProPSylow p P) {n : ℕ} :
    CohomologicalDimensionLE.{u} p G n ↔ CohomologicalDimensionLE.{u} p P n :=
  ⟨fun h ↦ h.of_isClosed hP.isClosed, fun h ↦ h.of_isProPSylow hP⟩

/-- *$`cd_p G = cd_p P` for a Sylow pro-{lean}`p` subgroup {lean}`P` of a profinite group {lean}`G`*
(Serre, _Galois Cohomology_, I §3.3, Cor. 1 to Prop. 14; NSW (3.3.6)): the {lean}`p`-cohomological
dimension of a profinite group is that of any of its Sylow pro-{lean}`p` subgroups. -/
theorem IsProPSylow.cohomologicalDimensionAt_eq (hP : IsProPSylow p P) :
    cohomologicalDimensionAt.{u} p G = cohomologicalDimensionAt.{u} p P :=
  cohomologicalDimensionAt_eq_of_isClosed_of_forall_not_dvd_index Fact.out hP.isClosed
    hP.not_dvd_index_of_le

end TauCeti
