/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Frobenius
public import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.RootDatum
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Index
public import TauCeti.LinearAlgebra.RootSystem.RootLength
import scripts.DocRoles

set_option doc.verso true

/-!
# The two families on the rank-two diagram $`B_2`

Two classification-list families are built on the rank-two diagram $`B_2`: the untwisted $`B_2(q)`
and the Suzuki family $`{}^2B_2(2^{2m+1})`. They share a diagram, so they share a carrier, and
{name}`TauCeti.RankTwoBLieIndex` is the subtype that collects exactly them. This file supplies, for
every such index, the group of algebraic-closure-valued points of Tau Ceti's explicit full-weight
type-$`C` Chevalley carrier at its rank-two member, {lean}`TauCeti.SpStd.groupScheme 1`, together
with that group's Bourbaki-numbered simple root subgroups, its $`q`-power Frobenius, and the
description of the points that Frobenius fixes.

The rank-two type-$`C` carrier is not a substitution for the diagram the families name: the two
constructor names {lean}`TauCeti.DynkinType.B 2` and {lean}`TauCeti.DynkinType.C 2` denote the same
rank-two root system, which is why {name}`TauCeti.DynkinType.Valid` keeps only
{lean}`TauCeti.DynkinType.B 2` of the two, and the identification is recorded rather than assumed.
What is recorded is an identification of numbered root characters, not of group schemes.
{name}`TauCeti.SpStd.rootGeneratorWeight_inl_eq_root_simpleIndex_B_two` shows that the character by
which the carrier's split torus rescales the parameter of its $`k`-th numbered raising subgroup is
the simple root of the $`B_2` root datum at the _other_ node. So the node correspondence
{forward}`TauCeti.RankTwoBLieIndex.carrierNode` composes the rank equality with the swap of the two
nodes, and every numbered object below is indexed by
{forward_lean (ns := TauCeti)}`Fin (d : RankTwoBLieIndex).1.rank`, the upstream Bourbaki index
type of the index's own Dynkin type, rather than by a node of the carrier.

## What the shared Frobenius is for on each branch

The two families differ exactly in the endomorphism whose fixed points are taken. On the untwisted
branch that endomorphism is the $`q`-power Frobenius outright, in keeping with the trivial diagram
permutation that
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.GraphTwisted")}`TauCeti.TypeBLieIndex.diagramPerm_eq_one`
computes after the canonical inclusion into the general type-$`B` family: the $`B_2` diagram has no
symmetry to twist by, its two nodes carrying different root lengths. On the Suzuki branch it is
instead $`\tau^{2m+1}` for $`\tau` the special isogeny of this carrier in characteristic two,
{name (scope := "TauCeti.Algebra.Lie.Symplectic.StandardCarrier.SpecialIsogeny")}`TauCeti.SpStd.specialIsogeny`,
an endomorphism of the explicit type-$`C` carrier itself and not of the pinned $`B_2` group scheme,
which is not constructed here. That $`\tau` satisfies $`\tau^2 = \operatorname{Frob}_p` on the
carrier,
{name (scope := "TauCeti.Algebra.Lie.Symplectic.StandardCarrier.SpecialIsogeny")}`TauCeti.SpStd.specialIsogeny_specialIsogeny`.
Both Frobenius maps are supplied below: {forward}`TauCeti.RankTwoBLieIndex.frobenius` is the
$`q`-power one, the map the odd power $`\tau^{2m+1}` squares to, and
{forward}`TauCeti.RankTwoBLieIndex.primeFrobenius` is the $`p`-power one that $`\tau` itself squares
to. On a Suzuki index they differ, validity forcing $`1 \le m` and so $`q = 2^{2m+1}` above the
prime; on an untwisted index of prime field order they coincide. A Suzuki index reaches all of it
through
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Index")}`TauCeti.SuzukiLieIndex.toRankTwoBLieIndex`.

Neither branch gets a Steinberg endomorphism in this file. What is named below is named after what
it is: {forward}`TauCeti.RankTwoBLieIndex.frobenius` is the Frobenius of this carrier, and
{forward}`TauCeti.RankTwoBLieIndex.mem_fixedSubgroup_frobenius_iff` describes the group it fixes as
the points whose matrix entries lie in the field of definition $`\mathbb{F}_q`.

The Suzuki branch's Steinberg endomorphism and candidate group are stated on this carrier in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Basic`. Its identification with the
pinned simply connected group scheme is supplied separately in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Agreement`.

Nothing here asserts that the carrier is reductive, that its weight torus is maximal, or that any
group below is finite, perfect, or simple. This foundational module does not construct a pinning or
identify the carrier with the simply connected Chevalley--Demazure group scheme of type $`B_2`;
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Agreement` proves that later
comparison. The identification with the $`B_2` diagram proved below is the one on numbered root
characters stated in
{forward (full := TauCeti.RankTwoBLieIndex.rootGeneratorWeight_carrierNode_eq_root_simpleIndex)}`rootGeneratorWeight_carrierNode_eq_root_simpleIndex`.

The same carrier-and-Frobenius material on the branches already assembled is in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeA.Basic`,
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeE6.Basic` and
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.Unimodular`.

## Main declarations

* {forward}`TauCeti.RankTwoBLieIndex.carrierNode`: the node correspondence
  {forward_lean (ns := TauCeti)}`Fin (d : RankTwoBLieIndex).1.rank ≃ Fin 2` between
  the Bourbaki numbering of $`B_2` and the numbering of the rank-two type-$`C` carrier.
* {forward}`TauCeti.RankTwoBLieIndex.AmbientGroup`: the algebraic-closure-valued points of that
  carrier.
* {forward}`TauCeti.RankTwoBLieIndex.simpleRootSubgroup` and
  {forward}`TauCeti.RankTwoBLieIndex.negSimpleRootSubgroup`: the positive and negative simple-root
  subgroups at a Bourbaki node.
* {forward}`TauCeti.RankTwoBLieIndex.rootGeneratorWeight_carrierNode_eq_root_simpleIndex`: the
  character of that positive subgroup is the corresponding simple root of the $`B_2` root datum.
* {forward}`TauCeti.RankTwoBLieIndex.frobenius`,
  {forward}`TauCeti.RankTwoBLieIndex.coe_frobenius_apply` and
  {forward}`TauCeti.RankTwoBLieIndex.frobenius_simpleRootSubgroup`: the $`q`-power Frobenius, its
  entrywise description, and its simple-root-subgroup action formula
  $`\operatorname{Frob}_q(x_i(u)) = x_i(u^q)`.
* {forward}`TauCeti.RankTwoBLieIndex.mem_fixedSubgroup_frobenius_iff`: its fixed points are the
  points whose matrix entries lie in the field of definition $`\mathbb{F}_q`.
* {forward}`TauCeti.RankTwoBLieIndex.primeFrobenius`,
  {forward}`TauCeti.RankTwoBLieIndex.coe_primeFrobenius_apply` and
  {forward}`TauCeti.RankTwoBLieIndex.primeFrobenius_simpleRootSubgroup`: the prime-field Frobenius,
  its entrywise description, and its simple-root-subgroup action formula
  $`\operatorname{Frob}_p(x_i(u)) = x_i(u^p)`, the map an odd power of a half-Frobenius on this
  diagram is built over.

* {forward}`TauCeti.RankTwoBLieIndex.frobenius_eq_primeFrobenius_pow`: the $`q`-power Frobenius is
  the $`e`-th power of the prime-field one, for $`e` the field exponent the index records.
## References

* R. W. Carter, _Simple Groups of Lie Type_, §§4.4 and 14.
* R. W. Carter, _Finite Groups of Lie Type: Conjugacy Classes and Complex Characters_, §1.17.
* R. Steinberg, _Endomorphisms of linear algebraic groups_, Memoirs AMS *80* (1968), §11.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plates II and III, for the numbering
  of the two rank-two diagrams that the node correspondence below moves between.
-/

-- Reinstates, unchanged, the prime-field Frobenius first formalized in
-- https://github.com/TauCetiProject/TauCeti/pull/5921.

public section

namespace TauCeti

namespace RankTwoBLieIndex

open DynkinType

noncomputable section

variable (d : RankTwoBLieIndex)

/-! ## The node correspondence -/

/-- *The rank-two type-{name}`C` carrier node corresponding to a Bourbaki-numbered node of $`B_2`*,
with the inverse equivalence giving the correspondence back. It is the rank equality
{name}`TauCeti.RankTwoBLieIndex.rank_eq_two` followed by the swap of the two nodes, the swap being
what {name}`TauCeti.SpStd.rootGeneratorWeight_inl_eq_root_simpleIndex_B_two` shows the two
numberings differ by. -/
def carrierNode : Fin d.val.rank ≃ Fin 2 :=
  (finCongr d.rank_eq_two).trans (Equiv.swap 0 1)

@[simp] theorem carrierNode_apply (i : Fin d.val.rank) :
    d.carrierNode i = Equiv.swap 0 1 (finCongr d.rank_eq_two i) :=
  (rfl)

/-- *The final carrier node is the long simple root.* The $`B_2` diagram's long simple root is
Bourbaki node zero, and {name}`carrierNode` swaps the two numberings, so the long simple root is the
one the node correspondence sends to the final node of the rank-two type-{name}`C` carrier. -/
theorem carrierNode_eq_one_iff (i : Fin d.val.rank) :
    d.carrierNode i = 1 ↔ d.val.dynkinType.IsLongSimpleRoot i := by
  have hcarrier : d.carrierNode i = 1 ↔ (i : ℕ) = 0 := by
    rw [carrierNode_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp [Fin.ext_iff]
  have hlong : d.val.dynkinType.IsLongSimpleRoot i ↔ (i : ℕ) = 0 := by
    rw [DynkinType.isLongSimpleRoot_congr d.dynkinType_eq]
    simp only [DynkinType.isLongSimpleRoot_B, finCongr_apply, Fin.val_cast]
    omega
  exact hcarrier.trans hlong.symm

/-! ## The ambient group and its simple root subgroups -/

/-- *The ambient group this file attaches to a validated index on the $`B_2` diagram*: the points of
the explicit full-weight rank-two type-{name}`C` Chevalley carrier over the algebraic closure of its
prime field. It is infinite; no finiteness, reductivity, pinning or maximality statement is attached
to it, and it is not claimed to be the points of the pinned simply connected group scheme of type
$`B_2`; no such identification is available, as the module docstring explains.

It is the same group for the untwisted and the Suzuki family of a given field order, those two
differing only in the endomorphism taken of it. -/
abbrev AmbientGroup : Type := SpStd.points 1 d.val.Closure

/-- The positive simple-root subgroup at the Bourbaki-numbered node {lean}`i` of the $`B_2` diagram.
It is the carrier's numbered raising subgroup at the node that {name}`carrierNode` names. -/
def simpleRootSubgroup (i : Fin d.val.rank) : Multiplicative d.val.Closure →* d.AmbientGroup :=
  SpStd.rootSubgroupPoints 1 (.inl (d.carrierNode i)) d.val.Closure

/-- The simple-root subgroup is the carrier's numbered raising subgroup at the corresponding carrier
node. This is the equation through which the upstream root-subgroup API reaches
{name}`simpleRootSubgroup`. It is not a {tactic}`simp` lemma:
{forward}`frobenius_simpleRootSubgroup` is the normal form the simple-root-subgroup action equations
of this file are stated against, and unfolding to {name}`TauCeti.SpStd.rootSubgroupPoints` would
keep it from firing. -/
theorem simpleRootSubgroup_def (i : Fin d.val.rank) :
    d.simpleRootSubgroup i = SpStd.rootSubgroupPoints 1 (.inl (d.carrierNode i)) d.val.Closure :=
  (rfl)

/-- The negative simple-root subgroup at the Bourbaki-numbered node {lean}`i` of the $`B_2` diagram.
It is the carrier's numbered lowering subgroup at the node that {name}`carrierNode` names. -/
def negSimpleRootSubgroup (i : Fin d.val.rank) : Multiplicative d.val.Closure →* d.AmbientGroup :=
  SpStd.rootSubgroupPoints 1 (.inr (d.carrierNode i)) d.val.Closure

/-- The negative simple-root subgroup is the carrier's numbered lowering subgroup at the
corresponding carrier node. This unfolding equation is not a {tactic}`simp` lemma, so that action
formulas stated against {name}`negSimpleRootSubgroup` can fire without expanding the node adapter.
-/
theorem negSimpleRootSubgroup_def (i : Fin d.val.rank) :
    d.negSimpleRootSubgroup i = SpStd.rootSubgroupPoints 1 (.inr (d.carrierNode i)) d.val.Closure :=
  (rfl)

/-- *The simple-root subgroups sit at the simple roots of the $`B_2` root datum.* The character by
which the carrier's split torus rescales the parameter of {forward_lean}`simpleRootSubgroup i`, read
in the same node correspondence, is the {lean}`i`-th simple root of
{name}`TauCeti.DynkinType.simplyConnectedRootDatum` at {lean}`B 2`. This is the sense in which the
rank-two type-{name}`C` carrier serves the diagram that the two rank-two type-{name}`B` families
name; it is not a claim that the carrier is the pinned group of that diagram, no pinning being
constructed for it. -/
theorem rootGeneratorWeight_carrierNode_eq_root_simpleIndex (i j : Fin d.val.rank) :
    SpStd.rootGeneratorWeight 1 (.inl (d.carrierNode i)) (d.carrierNode j) =
      ((B 2).simplyConnectedRootDatum (valid_B.mpr le_rfl)).root
        ((B 2).simpleIndex (valid_B.mpr le_rfl) (finCongr d.rank_eq_two i))
        (finCongr d.rank_eq_two j) := by
  rw [carrierNode_apply, carrierNode_apply,
    SpStd.rootGeneratorWeight_inl_eq_root_simpleIndex_B_two (valid_B.mpr le_rfl),
    Equiv.swap_apply_self, Equiv.swap_apply_self]

/-! ## The Frobenius endomorphism -/

/-- *The $`q`-power Frobenius endomorphism of the ambient group of an index on the $`B_2` diagram*,
for $`q` the field order the index records. The map the Steinberg endomorphism of either family on
this diagram is built from is its counterpart on the pinned simply connected carrier: on the
untwisted family $`B_2(q)` that endomorphism is the $`q`-power Frobenius outright, and on the Suzuki
family it is the odd power $`\tau^{2m+1}` of the special isogeny, the map that odd power squares to
being the $`q`-power Frobenius. Neither is formed here. -/
def frobenius : d.AmbientGroup →* d.AmbientGroup :=
  SpStd.frobenius 1 d.val.characteristic d.val.fieldExponent d.val.Closure

/-- The Frobenius of an index on the $`B_2` diagram is the carrier's Frobenius at the exponent the
index records. This is its unfolding lemma; the definition itself stays sealed.

It is deliberately not a {tactic}`simp` lemma: {forward}`frobenius_simpleRootSubgroup` and
{forward}`coe_frobenius_apply` are the normal forms the simple-root-subgroup action equations of
this file are stated against, and unfolding to {name}`TauCeti.SpStd.frobenius` would keep them from
firing. -/
theorem frobenius_def :
    d.frobenius = SpStd.frobenius 1 d.val.characteristic d.val.fieldExponent d.val.Closure :=
  (rfl)

/-- The Frobenius acts on the ambient group by raising every matrix entry to the $`q`-th power.

The index type is written {lean}`Fin 4`, which is the carrier's own {lean}`Fin ((1 + 1) + (1 + 1))`
at $`n = 1` definitionally but not syntactically. Only the binders of {lean}`r` and {lean}`c` are
affected: the entry coercions elaborate at the carrier's index type either way. -/
@[simp]
theorem coe_frobenius_apply (g : d.AmbientGroup) (r c : Fin 4) :
    ((d.frobenius g : Matrix.GeneralLinearGroup (Fin 4) d.val.Closure) :
        Matrix (Fin 4) (Fin 4) d.val.Closure) r c =
      ((g : Matrix.GeneralLinearGroup (Fin 4) d.val.Closure) :
        Matrix (Fin 4) (Fin 4) d.val.Closure) r c ^ d.val.fieldOrder := by
  rw [frobenius_def, d.val.fieldOrder_eq_characteristic_pow]
  -- The upstream lemma is instantiated by hand rather than rewritten with: its entry arguments
  -- live in `Fin ((1 + 1) + (1 + 1))`, which is only definitionally the `Fin 4` stated above.
  exact SpStd.coe_frobenius_apply 1 _ _ _ g r c

/-- *The Frobenius fixes the Bourbaki numbering of a simple-root subgroup and raises its parameter
to the $`q`-th power*, that is, $`\operatorname{Frob}_q(x_i(u)) = x_i(u^q)`. This describes an
ordinary Frobenius factor of a Steinberg map on the numbered simple-root subgroups. -/
@[simp]
theorem frobenius_simpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.frobenius (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup i (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.fieldOrder))
          := by
  rw [frobenius_def, simpleRootSubgroup_def, SpStd.frobenius_rootSubgroupPoints,
    ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]

/-- The Frobenius fixes the Bourbaki numbering of a negative simple-root subgroup and raises
its parameter to the $`q`-th power. -/
@[simp]
theorem frobenius_negSimpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.frobenius (d.negSimpleRootSubgroup i u) =
      d.negSimpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.fieldOrder)) := by
  rw [frobenius_def, negSimpleRootSubgroup_def, SpStd.frobenius_rootSubgroupPoints,
    ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]

/-- *The prime-field Frobenius endomorphism of the ambient group of an index on the $`B_2`
diagram*, the $`p`-power map for $`p` the defining characteristic. It agrees with the $`q`-power map
{name}`TauCeti.RankTwoBLieIndex.frobenius` above exactly when the index has field order $`p`, which
happens on an untwisted branch of prime field order and never on a Suzuki index, whose validity
forces $`q = 2^{2m+1}` with $`1 \le m`. It is the map that the half-Frobenius of a Suzuki index
squares to. -/
def primeFrobenius : d.AmbientGroup →* d.AmbientGroup :=
  SpStd.frobenius 1 d.val.characteristic 1 d.val.Closure

/-- The prime-field Frobenius of an index on the $`B_2` diagram is the carrier's Frobenius at
exponent one. This is its unfolding lemma; the definition itself stays sealed.

As with {name}`frobenius_def` it is deliberately not a {tactic}`simp` lemma:
{forward}`primeFrobenius_simpleRootSubgroup` and {forward}`coe_primeFrobenius_apply` are the normal
forms stated against it. -/
theorem primeFrobenius_def :
    d.primeFrobenius = SpStd.frobenius 1 d.val.characteristic 1 d.val.Closure :=
  (rfl)

/-- The prime-field Frobenius acts on the ambient group by raising every matrix entry to the
$`p`-th power, for $`p` the defining characteristic. -/
@[simp]
theorem coe_primeFrobenius_apply (g : d.AmbientGroup) (r c : Fin 4) :
    ((d.primeFrobenius g : Matrix.GeneralLinearGroup (Fin 4) d.val.Closure) :
        Matrix (Fin 4) (Fin 4) d.val.Closure) r c =
      ((g : Matrix.GeneralLinearGroup (Fin 4) d.val.Closure) :
        Matrix (Fin 4) (Fin 4) d.val.Closure) r c ^ d.val.characteristic := by
  rw [primeFrobenius_def]
  simpa only [pow_one] using SpStd.coe_frobenius_apply 1 d.val.characteristic 1 d.val.Closure g r c

/-- *The prime-field Frobenius fixes the Bourbaki numbering of a simple-root subgroup and raises
its parameter to the $`p`-th power*, that is, $`\operatorname{Frob}_p(x_i(u)) = x_i(u^p)`. -/
@[simp]
theorem primeFrobenius_simpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.primeFrobenius (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.characteristic)) := by
  rw [primeFrobenius_def, simpleRootSubgroup_def, SpStd.frobenius_rootSubgroupPoints, pow_one]

/-- The prime-field Frobenius fixes the Bourbaki numbering of a negative simple-root subgroup
and raises its parameter to the $`p`-th power. -/
@[simp]
theorem primeFrobenius_negSimpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure)
    :
    d.primeFrobenius (d.negSimpleRootSubgroup i u) =
      d.negSimpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.characteristic)) := by
  rw [primeFrobenius_def, negSimpleRootSubgroup_def, SpStd.frobenius_rootSubgroupPoints, pow_one]

-- The `show` reads the prime-field Frobenius in the endomorphism monoid of the ambient group,
-- there being no power operation on `MonoidHom` itself; this is the form
-- `TauCeti.SpStd.frobenius_pow` states the carrier's iteration law in.
/-- *The $`q`-power Frobenius is the $`e`-th power of the prime-field Frobenius*, for $`e` the field
exponent the index records. On a Suzuki index that exponent is the odd number $`2m+1`. -/
theorem frobenius_eq_primeFrobenius_pow :
    d.frobenius = (show Monoid.End _ from d.primeFrobenius) ^ d.val.fieldExponent := by
  rw [primeFrobenius_def, frobenius_def, SpStd.frobenius_pow, Nat.one_mul]

/-- *A point of the ambient group is fixed by the Frobenius exactly when all of its matrix entries
lie in the field of definition.* Writing $`\mathbb{F}_q` for
{name}`TauCeti.ValidLieTypeIndex.fixedField`, the copy of the field of $`q` elements inside the
algebraic closure, the Frobenius fixed points are the points of the rank-two type-{name}`C` carrier
whose entries lie in $`\mathbb{F}_q`. As in {name}`coe_frobenius_apply`, the index type is written
{lean}`Fin 4` for the carrier's own {lean}`Fin ((1 + 1) + (1 + 1))` at $`n = 1`; here the two entry
binders are elaborated at the carrier's index type as well.

As for
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.GeckCarrier")}`TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_geckFrobenius_iff`,
this is not a {tactic}`simp` lemma: {name}`TauCeti.fixedSubgroup` is {name}`MonoidHom.eqLocus`
against the identity, so {tactic}`simp` rewrites its left-hand side to {lean}`d.frobenius g = g`
through {name (scope := "TauCeti.Algebra.Group.Subgroup.Ker")}`MonoidHom.mem_eqLocus`, and the
{name (full := Batteries.Linter.simpNF)}`simpNF` linter rejects the annotation. -/
theorem mem_fixedSubgroup_frobenius_iff (g : d.AmbientGroup) :
    g ∈ fixedSubgroup d.frobenius ↔
      ∀ r c, ((g : Matrix.GeneralLinearGroup (Fin 4) d.val.Closure) :
        Matrix (Fin 4) (Fin 4) d.val.Closure) r c ∈ d.val.fixedField := by
  rw [mem_fixedSubgroup, frobenius_def, SpStd.frobenius_eq_self_iff]
  simp only [mem_frobeniusFixedSubring, ValidLieTypeIndex.mem_fixedField,
    d.val.fieldOrder_eq_characteristic_pow]

end

end RankTwoBLieIndex

end TauCeti
