/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.E7.Minuscule.RootDatum
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Closure
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeE7.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The exceptional family $`E_7(q)` on the minuscule carrier

The classification list carries a single family on the $`E_7` diagram, the untwisted $`E_7(q)`, cut
out of the index datatype by {name}`TauCeti.TypeE7LieIndex`. Tau Ceti's explicit full-weight
Chevalley carrier for that diagram is {name}`TauCeti.E7Minuscule.groupScheme`, the Kostant toral
closure of the $`56`-dimensional minuscule representation $`V(\varpi_7)` inside
$`\operatorname{GL}_{56}` over $`\mathbb{Z}`.

This file attaches that carrier to such an index: the group of points over the algebraic closure of
the index's prime field, the simple root subgroups numbered by the Bourbaki nodes of the $`E_7`
diagram, the explicit unipotent matrix each of them is, and the pinning equation that reads their
characters as the simple roots of {name}`TauCeti.DynkinType.simplyConnectedRootDatum` at $`E_7`.

The minuscule representation rather than the adjoint one is what makes the carrier's character
lattice the full weight lattice of the $`E_7` root datum, which contains the root lattice with index
two; the adjoint carrier spans the character lattice exactly in the types $`E_8`, $`F_4` and $`G_2`,
where the two lattices coincide.

The Steinberg endomorphism and candidate group of $`E_7(q)` are formed on this carrier in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeE7.Frobenius`. The carrier is not
identified with the pinned simply connected Chevalley--Demazure group scheme of type $`E_7`: nothing
below asserts that it is reductive, that its weight torus is maximal, that it is that pinned group
scheme, or that any group named is finite, perfect or simple; none of those is proved of
{name}`TauCeti.E7Minuscule.groupScheme` here or in the files this one imports, and constructions on
the carrier transfer to the pinned group only along such an identification, once one is proved. What
is proved of the carrier against the $`E_7` diagram is the pinning equation
{forward}`TauCeti.TypeE7LieIndex.weightTorusPoints_conj_simpleRootSubgroup`.

## Main declarations

* {forward}`TauCeti.TypeE7LieIndex.AmbientGroup`: the algebraic-closure-valued points of the
  minuscule carrier.
* {forward}`TauCeti.TypeE7LieIndex.simpleRootSubgroup`: its positive simple-root subgroup at a
  Bourbaki-numbered node.

## Main results

* {forward}`TauCeti.TypeE7LieIndex.coe_simpleRootSubgroup`: a simple-root point is the explicit
  unipotent matrix $`1 + u E_i` in the minuscule basis.
* {forward}`TauCeti.TypeE7LieIndex.weightTorusPoints_conj_simpleRootSubgroup`: the weight torus
  rescales the parameter of the subgroup at node $`i` by the $`i`-th simple root of the uniform
  pinned $`E_7` datum, in the same Bourbaki numbering.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §§4.4 and 14, for the fixed-point construction of the
  exceptional families and their carriers.
* R. W. Carter, _Finite Groups of Lie Type: Conjugacy Classes and Complex Characters_, §1.17.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate VI, for the numbering of the
  $`E_7` diagram that the root subgroups below are indexed by.
-/

public section

namespace TauCeti

namespace TypeE7LieIndex

open DynkinType

noncomputable section

variable (d : TypeE7LieIndex)

/-! ## The ambient group and its simple root subgroups -/

/-- *The ambient group this file attaches to a validated $`E_7` index*: the points of the explicit
full-weight type-$`E_7` minuscule Chevalley carrier over the algebraic closure of its prime field.
No finiteness, reductivity, pinning or maximality statement is attached to it, and it is not
claimed to be the points of the pinned simply connected $`E_7` group scheme. -/
abbrev AmbientGroup : Type := E7Minuscule.points d.val.Closure

/-- The positive simple-root subgroup at the Bourbaki-numbered node {lean}`i` of the $`E_7` diagram.
It is the carrier's numbered raising subgroup at the same node, the index type {lean}`Fin d.1.rank`
being the upstream Bourbaki index type of the index's own Dynkin type. -/
def simpleRootSubgroup (i : Fin d.val.rank) : Multiplicative d.val.Closure →* d.AmbientGroup :=
  E7Minuscule.rootSubgroupPoints (.inl (finCongr d.rank_eq_seven i)) d.val.Closure

/-- The simple-root subgroup is the carrier's numbered raising subgroup at the corresponding node.
This is the equation through which the upstream root-subgroup API reaches
{name}`simpleRootSubgroup`. It is not a {tactic}`simp` lemma: {forward}`coe_simpleRootSubgroup` and
{forward}`weightTorusPoints_conj_simpleRootSubgroup` are the normal forms the equations of this file
are stated against, and unfolding to {name}`TauCeti.E7Minuscule.rootSubgroupPoints` would keep them
from firing. -/
theorem simpleRootSubgroup_def (i : Fin d.val.rank) :
    d.simpleRootSubgroup i =
      E7Minuscule.rootSubgroupPoints (.inl (finCongr d.rank_eq_seven i)) d.val.Closure :=
  (rfl)

/-- *A simple-root point is an explicit unipotent matrix.* At the Bourbaki-numbered node {lean}`i`
and parameter {lean}`u` it is $`1 + u E_i`, where $`E_i` is the integral raising matrix of the
minuscule basis, read in the algebraic closure. This is the sense in which the carrier of the family
is explicit data rather than a group produced by an existence theorem. -/
@[simp]
theorem coe_simpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    ((d.simpleRootSubgroup i u : Matrix.GeneralLinearGroup (Fin 56) d.val.Closure) :
        Matrix (Fin 56) (Fin 56) d.val.Closure) =
      1 + Multiplicative.toAdd u •
        (E7Minuscule.raisingMatrix (finCongr d.rank_eq_seven i)).map
          (Int.cast : ℤ → d.val.Closure) := by
  rw [simpleRootSubgroup_def]
  exact E7Minuscule.coe_rootSubgroupPoints_inl _ _ _

/-- *The simple-root subgroups sit at the simple roots of the $`E_7` root datum.* A point {lean}`s`
of the carrier's rank-seven split weight torus conjugates the subgroup at node {lean}`i` to itself,
rescaling its parameter by the value at {lean}`s` of the {lean}`i`-th simple root of
{name}`TauCeti.DynkinType.simplyConnectedRootDatum` at $`E_7`, in the same Bourbaki numbering. This
is the sense in which the minuscule carrier serves the diagram that the index names; it is not a
claim that the carrier is the pinned group of that diagram, no pinning being constructed for it.

The torus is indexed by the carrier's own {lean}`Fin 7`, which {lean}`finCongr d.rank_eq_seven`
identifies with the index's copy {lean}`Fin d.1.rank` of the Bourbaki index type. -/
theorem weightTorusPoints_conj_simpleRootSubgroup (i : Fin d.val.rank)
    (s : Fin 7 → d.val.Closureˣ) (u : Multiplicative d.val.Closure) :
    E7Minuscule.weightTorusPoints d.val.Closure s * d.simpleRootSubgroup i u *
        (E7Minuscule.weightTorusPoints d.val.Closure s)⁻¹ =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd
          ((torusCharacter s
              ((E7.simplyConnectedRootDatum DynkinType.valid_E7).root
                (E7.simpleIndex DynkinType.valid_E7 (finCongr d.rank_eq_seven i))) :
                  d.val.Closure) *
            Multiplicative.toAdd u)) := by
  rw [simpleRootSubgroup_def]
  exact E7Minuscule.weightTorusPoints_conj_rootSubgroupPoints_root_simpleIndex
    DynkinType.valid_E7 _ _ s u

end

end TypeE7LieIndex

end TauCeti
