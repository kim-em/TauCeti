/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.Free.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.Serre
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed subgroups of a free pro-$`p` group are free pro-$`p`

This is the pro-$`p` *Nielsen–Schreier theorem*: a closed subgroup $`U` of a free pro-$`p` group
{forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X`, on any type $`X` of generators, is free
pro-$`p` on a pointed profinite space. More precisely $`U` has a subset $`s` converging to $`1` such
that the presentation $`F_p(\operatorname{insert}(1, s), 1) \to U` on $`s`
({name}`TauCeti.IsProP.presentation`) is a topological isomorphism; in the language of
Ribes–Zalesskii, $`s` is a basis of $`U` converging to $`1`.

The proof is cohomological. A free pro-$`p` group has $`cd_p F \le 1`
({name}`TauCeti.freeProP.cohomologicalDimensionAt_le_one`), and $`cd_p` is monotone in a closed
subgroup by Shapiro's lemma ({name}`TauCeti.cohomologicalDimensionAt_le_of_isClosed`), so
$`cd_p U \le 1`; Serre's theorem at arbitrary rank
({name (full := TauCeti.IsProP.exists_convergesToOne_continuousMulEquiv_presentation_of_cohomologicalDimensionAt_le_one)}`IsProP.exists_convergesToOne_continuousMulEquiv_presentation_of_cohomologicalDimensionAt_le_one`)
then identifies $`U` with the free pro-$`p` group on a pointed profinite space. The same argument
applies verbatim to a closed subgroup of any pro-$`p` group with $`cd_p \le 1`, and that is the form
proved first. Open subgroups of a free pro-$`p` group of finite rank are the case of finite rank,
where the Schreier index formula for the rank is available
({module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.OpenSubgroup`).

## Main results

* {forward (full := TauCeti.IsProP.exists_convergesToOne_continuousMulEquiv_of_cohomologicalDimensionAt_le_one_of_isClosed)}`IsProP.exists_convergesToOne_continuousMulEquiv_of_cohomologicalDimensionAt_le_one_of_isClosed`:
  a closed subgroup of a pro-$`p` group with $`cd_p \le 1` is free pro-$`p` on a pointed profinite
  space.
* {forward}`TauCeti.freeProP.cohomologicalDimensionAt_le_one_of_isClosed`: $`cd_p U \le 1` for a
  closed subgroup $`U` of a free pro-$`p` group.
* {forward}`TauCeti.freeProP.exists_convergesToOne_continuousMulEquiv_of_isClosed`: *the pro-$`p`
  Nielsen–Schreier theorem*, a closed subgroup of a free pro-$`p` group is free pro-$`p` on a
  pointed profinite space, with a basis converging to $`1`.

## Implementation notes

The isomorphism $`F_p(\operatorname{insert}(1, s), 1) \simeq_{t*} U` is recorded by its values on
the generators, the generator attached to a point of $`\operatorname{insert}(1, s)` going to that
point, rather than as the equation $`e = \operatorname{presentation}(s)` (as functions) used by
Serre's theorem for the ambient group. The presentation of $`U` on $`s` needs $`U` to be a profinite
group, and the {name}`CompactSpace` $`U` instance that closedness supplies is available inside a
proof but not in the statement of a theorem about an arbitrary closed subgroup. The two forms agree
by {name}`TauCeti.IsProP.presentation_of` and {name}`TauCeti.freeProCPointed.hom_ext`.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §4.2, Cor. 3 of Prop. 24.
* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Cor. 7.7.5.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. III, §5.
-/

public section

namespace TauCeti

universe u

variable {p : ℕ}

namespace IsProP

variable [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- *A closed subgroup of a pro-{lean}`p` group with $`cd_p \le 1` is free pro-{lean}`p` on a
pointed profinite space.* For {lean}`G` pro-{lean}`p` with $`cd_p G \le 1` and $`U \le G` closed,
some subset $`s` of {lean}`U` converging to $`1` has a topological isomorphism
$`F_p(\operatorname{insert}(1, s), 1) \simeq_{t*} U` sending the generator attached to each point of
$`\operatorname{insert}(1, s)` to that point; by {name}`TauCeti.freeProCPointed.hom_ext` it is the
presentation {name}`TauCeti.IsProP.presentation` of {lean}`U` on $`s`. -/
theorem exists_convergesToOne_continuousMulEquiv_of_cohomologicalDimensionAt_le_one_of_isClosed
    (hG : IsProP p G) (hcd : cohomologicalDimensionAt.{u} p G ≤ 1) {U : Subgroup G}
    (hU : IsClosed (U : Set G)) :
    ∃ s : Set U, ConvergesToOne s ∧ ∃ e : freeProPInsertOne p s ≃ₜ* U,
      ∀ x : ↥(insert (1 : U) s), e (freeProCPointed.of (finiteGroupClassP.{u} p) _ x) = x := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  have hcdU : cohomologicalDimensionAt.{u} p U ≤ 1 :=
    (cohomologicalDimensionAt_le_of_isClosed hU).trans hcd
  have hU' : IsProP p U := hG.subgroup U
  obtain ⟨s, hs, e, he⟩ :=
    hU'.exists_convergesToOne_continuousMulEquiv_presentation_of_cohomologicalDimensionAt_le_one
      hcdU
  exact ⟨s, hs, e, fun x ↦ (congrFun he _).trans (presentation_of _ _ x)⟩

end IsProP

namespace freeProP

variable {X : Type u}

/-- *$`cd_p U \le 1` for a closed subgroup {lean}`U` of a free pro-{lean}`p` group*, on any type
{lean}`X` of generators and for $`p \ne 0`: $`cd_p(\operatorname{freeProP}(p, X)) \le 1` passes to
closed subgroups. -/
theorem cohomologicalDimensionAt_le_one_of_isClosed (hp : p ≠ 0) {U : Subgroup (freeProP p X)}
    (hU : IsClosed (U : Set (freeProP p X))) : cohomologicalDimensionAt.{u} p U ≤ 1 :=
  (cohomologicalDimensionAt_le_of_isClosed hU).trans (cohomologicalDimensionAt_le_one hp)

/-- *The pro-{lean}`p` Nielsen–Schreier theorem.* A closed subgroup {lean}`U` of the free
pro-{lean}`p` group on any type {lean}`X` is free pro-{lean}`p` on a pointed profinite space: some
subset $`s` of {lean}`U` converging to $`1` has a topological isomorphism
$`F_p(\operatorname{insert}(1, s), 1) \simeq_{t*} U` sending the generator attached to each point of
$`\operatorname{insert}(1, s)` to that point, so that $`s` is a basis of {lean}`U` converging to
$`1`. -/
theorem exists_convergesToOne_continuousMulEquiv_of_isClosed [Fact p.Prime]
    {U : Subgroup (freeProP p X)} (hU : IsClosed (U : Set (freeProP p X))) :
    ∃ s : Set U, ConvergesToOne s ∧ ∃ e : freeProPInsertOne p s ≃ₜ* U,
      ∀ x : ↥(insert (1 : U) s), e (freeProCPointed.of (finiteGroupClassP.{u} p) _ x) = x :=
  IsProP.exists_convergesToOne_continuousMulEquiv_of_cohomologicalDimensionAt_le_one_of_isClosed
    (isProP_freeProP p X) (cohomologicalDimensionAt_le_one (Fact.out : p.Prime).ne_zero) hU

end freeProP

end TauCeti
