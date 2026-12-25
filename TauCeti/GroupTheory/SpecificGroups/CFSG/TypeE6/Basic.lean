/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.E6.Minuscule.Frobenius
public import TauCeti.GroupTheory.FixedPointCandidate
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeE6.Index
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import scripts.DocRoles

set_option doc.verso true

/-!
# The untwisted family $`E_6(q)` on the minuscule carrier

The untwisted exceptional family $`E_6(q)` is built on the $`E_6` diagram, and Tau Ceti's explicit
full-weight Chevalley carrier for that diagram is {name}`TauCeti.E6Minuscule.groupScheme`, the
Kostant toral closure of the $`27`-dimensional minuscule representation inside
$`\operatorname{GL}_{27}` over $`\mathbb{Z}`. This file runs the classification recipe on it: for a
validated $`E_6` index it supplies the group of algebraic-closure-valued points of that carrier, its
Bourbaki-numbered simple root subgroups, the Steinberg endomorphism of an untwisted family, and the
candidate group built from it,

```
H_d = fixedSubgroup d.steinberg,        d.Group = [H_d, H_d] / Z([H_d, H_d]).
```

The Steinberg map is the $`q`-power Frobenius outright, as for every untwisted family, and
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.GraphTwisted")}`TauCeti.TypeE6LieIndex.diagramPerm_toGraphTwistedIndex`
is the check that the diagram permutation this index carries is indeed trivial: the nontrivial
symmetry of the $`E_6` diagram belongs to $`{}^2E_6(q)`, a different constructor.

The graph-twisted family $`{}^2E_6(q)` is therefore _not_ built here, although it is the other
classification-list family on this diagram. Its Steinberg map composes the Frobenius with the order
two graph automorphism $`\gamma_2`, which does not act on this carrier at all: the diagram
automorphism of $`E_6` exchanges the minuscule representation with its contragredient rather than
preserving either, so a carrier realizing it has to carry both, as
{module -checked}`TauCeti.Algebra.Lie.E6.DoubledMinuscule.Basic` records. Assembling that carrier
and that automorphism is separate work, and this file adds no index subtype for $`{}^2E_6(q)`.

Nothing here asserts that the carrier is reductive, that its weight torus is maximal, that it is
the pinned simply connected Chevalley--Demazure group scheme of type $`E_6`, or that any group below
is finite, perfect, or simple. What is proved of the carrier against the $`E_6` diagram is the
identification of numbered root characters,
{forward}`TauCeti.TypeE6LieIndex.rootGeneratorWeight_eq_root_simpleIndex`.

## Main declarations

* {forward}`TauCeti.TypeE6LieIndex.AmbientGroup`: the algebraic-closure-valued points of the
  minuscule carrier, the group the recipe is run inside.
* {forward}`TauCeti.TypeE6LieIndex.simpleRootSubgroup`: its positive simple-root subgroup at a
  Bourbaki-numbered node, with
  {forward}`TauCeti.TypeE6LieIndex.rootGeneratorWeight_eq_root_simpleIndex` identifying the
  character of that subgroup with the corresponding simple root of the $`E_6` root datum.
* {forward}`TauCeti.TypeE6LieIndex.steinberg`: the Steinberg endomorphism of the family, together
  with its pinned equation $`\operatorname{Frob}_q(x_i(u)) = x_i(u^q)` and the description
  {forward}`TauCeti.TypeE6LieIndex.mem_fixedSubgroup_steinberg_iff` of the group $`H_d` it fixes.
* {forward}`TauCeti.TypeE6LieIndex.Group`: the classification candidate
  $`[H_d, H_d] / Z([H_d, H_d])`.

* {forward}`TauCeti.TypeE6LieIndex.primeFrobenius`, with
  {forward}`TauCeti.TypeE6LieIndex.coe_primeFrobenius_apply`,
  {forward}`TauCeti.TypeE6LieIndex.primeFrobenius_simpleRootSubgroup` and
  {forward}`TauCeti.TypeE6LieIndex.steinberg_eq_primeFrobenius_pow`: the prime-field Frobenius, its
  pinned entrywise and simple-root-subgroup equations, and the Steinberg endomorphism as its $`e`-th
  power.
## References

* R. W. Carter, _Simple Groups of Lie Type_, §§4.4 and 14.
* R. W. Carter, _Finite Groups of Lie Type: Conjugacy Classes and Complex Characters_, §1.17.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate V, for the numbering of the
  $`E_6` diagram that the root subgroups below are indexed by.

## Relation to the pinned group

The points of the _pinned_ simply connected Chevalley--Demazure group scheme of
{name}`TauCeti.DynkinType.simplyConnectedRootDatum` at the diagram the index names, with its root
subgroups, are not constructed here, and *the minuscule carrier is not offered as a substitute for
that pinned group.* Neither the pinned group scheme and its pinning nor any identification of
{name}`TauCeti.E6Minuscule.groupScheme` with it is constructed here or in the files this one
imports. What this file supplies is the branch's explicit carrier, its numbered root characters read
in the $`E_6` root datum, the equation $`\operatorname{Frob}_q(x_i(u)) = x_i(u^q)` of an ordinary
Frobenius, and the fixed-point recipe run on it; they transfer to the pinned group along such an
identification, and not before. The counterparts on the other branches already assembled are
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeA.Basic` and
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.Unimodular`.
-/

public section

namespace TauCeti

namespace TypeE6LieIndex

open DynkinType

noncomputable section

variable (d : TypeE6LieIndex)

/-! ## The ambient group and its simple root subgroups -/

/-- *The ambient group this file attaches to a validated $`E_6` index*: the points of the explicit
full-weight type-$`E_6` minuscule Chevalley carrier over the algebraic closure of its prime field.
No finiteness, reductivity, pinning or maximality statement is attached to it, and it is not claimed
to be the points of the pinned $`E_6` group scheme, an identification discussed in the module
docstring. -/
abbrev AmbientGroup : Type := E6Minuscule.points d.val.Closure

/-- The positive simple-root subgroup at the Bourbaki-numbered node {lean}`i` of the $`E_6` diagram.
It is the carrier's numbered raising subgroup at the same node, the index type {lean}`Fin d.1.rank`
being the upstream Bourbaki index type of the index's own Dynkin type. -/
def simpleRootSubgroup (i : Fin d.val.rank) : Multiplicative d.val.Closure →* d.AmbientGroup :=
  E6Minuscule.rootSubgroupPoints (.inl (finCongr d.rank_eq_six i)) d.val.Closure

/-- The simple-root subgroup is the carrier's numbered raising subgroup at the corresponding node.
This is the equation through which the upstream root-subgroup API reaches
{name}`simpleRootSubgroup`. It is not a {tactic}`simp` lemma:
{forward}`steinberg_simpleRootSubgroup` is the normal form the pinned equations of this file are
stated against, and unfolding to {name}`TauCeti.E6Minuscule.rootSubgroupPoints` would keep it from
firing. -/
theorem simpleRootSubgroup_def (i : Fin d.val.rank) :
    d.simpleRootSubgroup i =
      E6Minuscule.rootSubgroupPoints (.inl (finCongr d.rank_eq_six i)) d.val.Closure :=
  (rfl)

/-- *The simple-root subgroups sit at the simple roots of the $`E_6` root datum.* The character by
which the carrier's split torus rescales the parameter of {forward_lean}`simpleRootSubgroup i` is
the {lean}`i`-th simple root of {name}`TauCeti.DynkinType.simplyConnectedRootDatum` at $`E_6`, in
the same Bourbaki numbering. This is the sense in which the minuscule carrier serves the diagram
that the index names; it is not a claim that the carrier is the pinned group of that diagram, no
pinning being constructed for it. -/
theorem rootGeneratorWeight_eq_root_simpleIndex (i : Fin d.val.rank) :
    E6.rootGeneratorWeight (.inl (finCongr d.rank_eq_six i)) =
      (E6.simplyConnectedRootDatum valid_E6).root
        (E6.simpleIndex valid_E6 (finCongr d.rank_eq_six i)) := by
  -- The uniform `root_simpleIndex` is instantiated by hand rather than rewritten with: its index
  -- argument lives in `Fin E6.rank`, which is only definitionally the `Fin 6` the carrier uses.
  have h := root_simpleIndex E6 valid_E6 (finCongr d.rank_eq_six i)
  rw [E6.rootGeneratorWeight_inl_eq_e6Root_e6SimpleIndex, root_e6SimpleIndex, h,
    cartanMatrix_E6]

/-! ## The Steinberg endomorphism -/

/-- *The Steinberg endomorphism of a validated $`E_6` index*: the $`q`-power Frobenius of the
ambient group, $`q` being the field order the index records. The family is untwisted, so no diagram
automorphism and no half-Frobenius enters;
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.GraphTwisted")}`TauCeti.TypeE6LieIndex.diagramPerm_toGraphTwistedIndex`
is the check that its diagram permutation is trivial. -/
def steinberg : d.AmbientGroup →* d.AmbientGroup :=
  E6Minuscule.frobenius d.val.characteristic d.val.fieldExponent d.val.Closure

/-- The Steinberg map of an $`E_6` index is the carrier's Frobenius at the exponent the index
records. This is its unfolding lemma; the definition itself stays sealed.

It is deliberately not a {tactic}`simp` lemma: {forward}`steinberg_simpleRootSubgroup` and
{forward}`coe_steinberg_apply` are the normal forms the pinned equations of this file are stated
against, and unfolding to {name}`TauCeti.E6Minuscule.frobenius` would keep them from firing. -/
theorem steinberg_def :
    d.steinberg = E6Minuscule.frobenius d.val.characteristic d.val.fieldExponent d.val.Closure :=
  (rfl)

/-- The Steinberg map acts on the ambient group by raising every matrix entry to the $`q`-th
power. -/
@[simp]
theorem coe_steinberg_apply (g : d.AmbientGroup) (r c : Fin 27) :
    ((d.steinberg g : Matrix.GeneralLinearGroup (Fin 27) d.val.Closure) :
        Matrix (Fin 27) (Fin 27) d.val.Closure) r c =
      ((g : Matrix.GeneralLinearGroup (Fin 27) d.val.Closure) :
        Matrix (Fin 27) (Fin 27) d.val.Closure) r c ^ d.val.fieldOrder := by
  rw [steinberg_def, d.val.fieldOrder_eq_characteristic_pow]
  exact E6Minuscule.coe_frobenius_apply _ _ _ g r c

/-- *The Steinberg map fixes the Bourbaki numbering of a simple-root subgroup and raises its
parameter to the $`q`-th power*, that is, $`\operatorname{Frob}_q(x_i(u)) = x_i(u^q)`. This is the
simple-root-subgroup equation of the Steinberg map of an untwisted family. -/
@[simp]
theorem steinberg_simpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.steinberg (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.fieldOrder)) := by
  rw [steinberg_def, simpleRootSubgroup_def, E6Minuscule.frobenius_rootSubgroupPoints,
    d.val.fieldOrder_eq_characteristic_pow]

/-- *The prime-field Frobenius of the minuscule $`E_6` carrier*, the $`p`-power map for $`p` the
defining characteristic. The Steinberg endomorphism of the family, which is its $`q`-power
Frobenius, is the $`e`-th power of this map, for $`e` the field exponent the index records, by
{forward}`steinberg_eq_primeFrobenius_pow`. -/
def primeFrobenius : d.AmbientGroup →* d.AmbientGroup :=
  E6Minuscule.frobenius d.val.characteristic 1 d.val.Closure

/-- The prime-field Frobenius is the carrier's Frobenius at exponent one. -/
-- Not a `simp` lemma, for the reason `steinberg_def` is not.
theorem primeFrobenius_def :
    d.primeFrobenius = E6Minuscule.frobenius d.val.characteristic 1 d.val.Closure :=
  (rfl)

/-- The prime-field Frobenius raises every matrix entry to the $`p`-th power. -/
@[simp]
theorem coe_primeFrobenius_apply (g : d.AmbientGroup) (r c : Fin 27) :
    ((d.primeFrobenius g : Matrix.GeneralLinearGroup (Fin 27) d.val.Closure) :
        Matrix (Fin 27) (Fin 27) d.val.Closure) r c =
      ((g : Matrix.GeneralLinearGroup (Fin 27) d.val.Closure) :
        Matrix (Fin 27) (Fin 27) d.val.Closure) r c ^ d.val.characteristic := by
  rw [primeFrobenius_def]
  simpa only [pow_one] using
    E6Minuscule.coe_frobenius_apply d.val.characteristic 1 d.val.Closure g r c

/-- *The prime-field Frobenius fixes the Bourbaki numbering of a simple-root subgroup and raises
its parameter to the $`p`-th power*, that is, $`\operatorname{Frob}_p(x_i(u)) = x_i(u^p)`. -/
@[simp]
theorem primeFrobenius_simpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.primeFrobenius (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.characteristic)) := by
  rw [primeFrobenius_def, simpleRootSubgroup_def, E6Minuscule.frobenius_rootSubgroupPoints,
    pow_one]

-- The `show` reads the prime-field Frobenius in the endomorphism monoid of the ambient group,
-- there being no power operation on `MonoidHom` itself; this is the form
-- `TauCeti.E6Minuscule.frobenius_pow` states the carrier's iteration law in.
/-- *The Steinberg endomorphism is the $`e`-th power of the prime-field Frobenius*, for $`e` the
field exponent the index records. -/
theorem steinberg_eq_primeFrobenius_pow :
    d.steinberg = (show Monoid.End _ from d.primeFrobenius) ^ d.val.fieldExponent := by
  rw [primeFrobenius_def, steinberg_def, E6Minuscule.frobenius_pow, Nat.one_mul]

/-- *A point of the ambient group is fixed by the Steinberg map exactly when all of its matrix
entries lie in the field of definition.* Writing $`\mathbb{F}_q` for
{name}`TauCeti.ValidLieTypeIndex.fixedField`, the copy of the field of $`q` elements inside the
algebraic closure, the group $`H_d` from which the classification candidate is built below is
therefore the group of points of the minuscule carrier whose entries lie in $`\mathbb{F}_q`.

As for
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.GeckCarrier")}`TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_geckFrobenius_iff`,
this is not a {tactic}`simp` lemma: {name}`TauCeti.fixedSubgroup` is {name}`MonoidHom.eqLocus`
against the identity, so {tactic}`simp` rewrites its left-hand side to {lean}`d.steinberg g = g`
through {name (scope := "TauCeti.Algebra.Group.Subgroup.Ker")}`MonoidHom.mem_eqLocus`, and the
{name (full := Batteries.Linter.simpNF)}`simpNF` linter rejects the annotation. -/
theorem mem_fixedSubgroup_steinberg_iff (g : d.AmbientGroup) :
    g ∈ fixedSubgroup d.steinberg ↔
      ∀ r c, ((g : Matrix.GeneralLinearGroup (Fin 27) d.val.Closure) :
        Matrix (Fin 27) (Fin 27) d.val.Closure) r c ∈ d.val.fixedField := by
  rw [mem_fixedSubgroup, steinberg_def, E6Minuscule.frobenius_eq_self_iff]
  simp only [mem_frobeniusFixedSubring, ValidLieTypeIndex.mem_fixedField,
    d.val.fieldOrder_eq_characteristic_pow]

/-! ## The classification candidate -/

/-- *The candidate simple group of the untwisted family $`E_6(q)`*: the derived subgroup of the
fixed points of its Steinberg map, modulo the centre of that derived subgroup.

This is the fixed-point recipe on the $`E_6` branch, run on the minuscule carrier. Nothing below
asserts that it is finite, perfect, or simple, nor that the carrier is the pinned simply connected
group of type $`E_6`. -/
abbrev Group : Type := FixedPointCandidate d.steinberg

/-- The candidate carries a group instance, supplied by the quotient construction. -/
example : _root_.Group d.Group := inferInstance

end

end TypeE6LieIndex

end TauCeti
