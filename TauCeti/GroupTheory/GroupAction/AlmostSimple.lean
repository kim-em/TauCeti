/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.AlmostSimple
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.GroupAction.Primitive.Socle
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost simple groups acting on sets

This file relates normal subgroups with trivial centralizer, and so almost simple groups, to
quasi-primitive and primitive actions.

## Centralizers in quasi-primitive groups

Let $`G` act quasi-primitively on $`\Omega`, and let $`T` be a normal subgroup of $`G` that is not
commutative, such that $`T` and its centralizer act faithfully on $`\Omega`; when $`G` acts
faithfully, so does every subgroup. Then either the centralizer of $`T` is trivial, or it is a
minimal normal subgroup of $`G` other than $`T`, and $`T` and its centralizer both act freely
({forward}`Subgroup.centralizer_eq_bot_or_isMinimalNormal_of_not_isMulCommutative`). Both are
nontrivial normal subgroups, so they also act transitively, hence regularly, by
{name}`MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot`. Neither simplicity nor
minimality of $`T` is assumed. Indeed, a nontrivial centralizer $`C` of a nontrivial normal subgroup
acts freely, and every nontrivial normal subgroup of $`G` inside $`C` is transitive, hence all of
$`C` ({forward}`Subgroup.isMinimalNormal_centralizer_of_normal`); and $`C \ne T` because $`T` is not
commutative.

If $`T` is moreover a minimal normal subgroup, in particular if $`T` is simple, the second case is
the case of two distinct minimal normal subgroups of
{module}`TauCeti.GroupTheory.GroupAction.Primitive.Socle`, so $`T` and its centralizer are
isomorphic ({name}`Subgroup.IsMinimalNormal.mulEquivOfNe`). If $`T` is simple, the first case says
that $`G` is almost simple with socle $`T`
({forward}`Subgroup.isAlmostSimple_or_isMinimalNormal_centralizer`).

## The normalizer of a primitive group

Let $`K` be a subgroup of $`G` acting primitively and not freely on $`\Omega`, such that $`K` and
its centralizer act faithfully; the main case is a subgroup $`K` of {forward_lean}`Equiv.Perm Ω`,
where every subgroup acts faithfully. The centralizer of $`K` is trivial
({name}`Subgroup.centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul`), so conjugation embeds
the normalizer of $`K` in the automorphism group of $`K`
({forward}`Subgroup.normalizerMonoidHom_injective_of_isPreprimitive`), and the order of the
normalizer divides the order of $`\operatorname{MulAut}(K)`, with no finiteness hypothesis
({forward}`Subgroup.natCard_normalizer_dvd_natCard_mulAut_of_isPreprimitive`). Every subgroup $`H`
with $`K` normal in $`H` lies in the normalizer, by Mathlib's
{name}`Subgroup.le_normalizer_of_normal_subgroupOf`. If $`K` is a nonabelian simple group, it cannot
act freely, since a group acting primitively and freely is cyclic
({name}`MulAction.IsPreprimitive.isCyclic_of_isCancelSMul`); then every subgroup between $`K` and
its normalizer, the normalizer included, is almost simple with socle $`K`
({forward}`Subgroup.isAlmostSimple_of_le_normalizer_of_isPreprimitive`).

## Transitive subgroups

For an almost simple group $`G` whose socle $`T` acts transitively on $`\Omega`, the socle
supplements every point stabilizer, $`T \sqcup \operatorname{stabilizer}(G, a) = \top`, by
{name (scope := "TauCeti.GroupTheory.GroupAction.Stabilizer.Supplement")}`Subgroup.sup_stabilizer_eq_top`
in {module -checked}`TauCeti.GroupTheory.GroupAction.Stabilizer.Supplement`, and $`\Omega` is
isomorphic as a $`T`-set to the cosets of $`\operatorname{stabilizer}(T, a)`, by
{name (scope := "TauCeti.GroupTheory.GroupAction.Transitive")}`TauCeti.quotientStabilizerEquiv` and
{name (scope := "TauCeti.GroupTheory.GroupAction.Transitive")}`TauCeti.quotientStabilizerEquiv_smul`
applied to the action of $`T`.

## Main results

* {forward}`Subgroup.isMinimalNormal_centralizer_of_normal`: in a quasi-primitive group, a
  nontrivial centralizer of a nontrivial normal subgroup is a minimal normal subgroup.
* {forward}`Subgroup.centralizer_eq_bot_or_isMinimalNormal_of_not_isMulCommutative`: the centralizer
  of a noncommutative normal subgroup $`T` of a quasi-primitive group is trivial, or a minimal
  normal subgroup other than $`T`, with $`T` and its centralizer both acting freely.
* {forward}`Subgroup.isAlmostSimple_or_isMinimalNormal_centralizer`: a quasi-primitive group with a
  nonabelian simple normal subgroup $`T` is almost simple, or the centralizer of $`T` is a second
  minimal normal subgroup.
* {forward}`Subgroup.normalizerMonoidHom_injective_of_isPreprimitive`,
  {forward}`Subgroup.natCard_normalizer_dvd_natCard_mulAut_of_isPreprimitive`: the normalizer of a
  primitive group that does not act freely embeds in its automorphism group.
* {forward}`Subgroup.isAlmostSimple_of_le_normalizer_of_isPreprimitive`: the groups between a
  nonabelian simple primitive group and its normalizer are almost simple.
* {forward}`Subgroup.socle_eq_subgroupOf_of_le_normalizer_of_isPreprimitive`: their socle is the
  copy of the simple primitive group.

## References

* J. D. Dixon and B. Mortimer, _Permutation Groups_, Graduate Texts in Mathematics 163, Springer,
  1996, §4.3 and §4.2, Theorem 4.2A.
* P. J. Cameron, _Permutation Groups_, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §4.2.
-/

public section

open MulAction TauCeti

namespace Subgroup

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-! ### Centralizers of normal subgroups of quasi-primitive groups -/

section QuasiPreprimitive

variable [IsQuasiPreprimitive G Ω]

variable (Ω) in
/-- In a group acting quasi-primitively on {lean}`Ω`, let {lean}`N` be a nontrivial normal subgroup
such that {lean}`N` and its centralizer act faithfully on {lean}`Ω`. If the centralizer of {lean}`N`
is nontrivial, it is a minimal normal subgroup: it acts freely, and a nontrivial normal subgroup of
a quasi-primitive group that acts freely is minimal normal. When the whole group acts faithfully, so
does every subgroup. -/
theorem isMinimalNormal_centralizer_of_normal (N : Subgroup G) [N.Normal] [FaithfulSMul N Ω]
    [FaithfulSMul (centralizer (N : Set G)) Ω] (hN : N ≠ ⊥)
    (hC : centralizer (N : Set G) ≠ ⊥) : (centralizer (N : Set G)).IsMinimalNormal :=
  have := isCancelSMul_centralizer_of_normal_of_ne_bot (X := Ω) N hN
  have := (nontrivial_iff_ne_bot _).mpr hC
  have := FaithfulSMul.nonempty (centralizer (N : Set G)) Ω
  isMinimalNormal_of_normal_of_isCancelSMul Ω _ hC

variable (Ω) in
/-- *The centralizer of a normal subgroup of a quasi-primitive group.* In a group acting
quasi-primitively on {lean}`Ω`, let {lean}`T` be a normal subgroup that is not commutative, such
that {lean}`T` and its centralizer act faithfully on {lean}`Ω`. Then either the centralizer of
{lean}`T` is trivial, or it is a minimal normal subgroup other than {lean}`T`, and {lean}`T` and its
centralizer both act freely; by
{name}`MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot` they also act
transitively, hence regularly. Neither simplicity nor minimality of {lean}`T` is assumed. When the
whole group acts faithfully, so does every subgroup. -/
theorem centralizer_eq_bot_or_isMinimalNormal_of_not_isMulCommutative (T : Subgroup G) [T.Normal]
    [FaithfulSMul T Ω] [FaithfulSMul (centralizer (T : Set G)) Ω] (hT : ¬IsMulCommutative T) :
    centralizer (T : Set G) = ⊥ ∨
      (centralizer (T : Set G)).IsMinimalNormal ∧ centralizer (T : Set G) ≠ T ∧
        IsCancelSMul T Ω ∧ IsCancelSMul (centralizer (T : Set G)) Ω := by
  refine or_iff_not_imp_left.mpr fun hC ↦ ?_
  -- The trivial subgroup is commutative, so `T` is not trivial.
  have hT' : T ≠ ⊥ := by
    rintro rfl
    exact hT ⟨⟨fun a b ↦ Subsingleton.elim (a * b) (b * a)⟩⟩
  refine ⟨isMinimalNormal_centralizer_of_normal Ω T hT' hC, fun h ↦ hT ?_,
    isCancelSMul_of_normal_of_centralizer_ne_bot T hC,
    isCancelSMul_centralizer_of_normal_of_ne_bot T hT'⟩
  exact le_centralizer_iff_isMulCommutative.mp h.ge

variable (Ω) in
/-- In a group {lean}`G` acting quasi-primitively on {lean}`Ω`, let {lean}`T` be a normal subgroup
that is a nonabelian simple group, such that {lean}`T` and its centralizer act faithfully on
{lean}`Ω`. Then either {lean}`G` is almost simple, with socle {lean}`T` by
{name}`Subgroup.socle_eq_of_centralizer_eq_bot`, or the centralizer of {lean}`T` is a minimal normal
subgroup other than {lean}`T`, and {lean}`T` and its centralizer both act freely (and transitively,
by {name}`MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot`). In the second case
{lean}`T` and its centralizer are isomorphic, by {name}`Subgroup.IsMinimalNormal.mulEquivOfNe`. When
the whole group acts faithfully, so does every subgroup. -/
theorem isAlmostSimple_or_isMinimalNormal_centralizer (T : Subgroup G) [T.Normal]
    [IsSimpleGroup T] [FaithfulSMul T Ω] [FaithfulSMul (centralizer (T : Set G)) Ω]
    (hT : ¬IsMulCommutative T) :
    IsAlmostSimple G ∨
      (centralizer (T : Set G)).IsMinimalNormal ∧ centralizer (T : Set G) ≠ T ∧
        IsCancelSMul T Ω ∧ IsCancelSMul (centralizer (T : Set G)) Ω :=
  (centralizer_eq_bot_or_isMinimalNormal_of_not_isMulCommutative Ω T hT).imp_left fun hC ↦
    isAlmostSimple_def.mpr ⟨T, ‹_›, ‹_›, hT, hC⟩

end QuasiPreprimitive

/-! ### The normalizer of a primitive group -/

section Normalizer

variable (K : Subgroup G) [FaithfulSMul K Ω] [FaithfulSMul (centralizer (K : Set G)) Ω]
  [IsPreprimitive K Ω]

/-- Let {lean}`K` be a subgroup acting primitively and not freely on {lean}`Ω`, such that {lean}`K`
and its centralizer act faithfully. Then conjugation embeds the normalizer of {lean}`K` in the
automorphism group of {lean}`K`, since the centralizer of {lean}`K` is trivial. For a subgroup
{lean}`K` of {lean}`Equiv.Perm Ω` the faithfulness hypotheses hold automatically. -/
theorem normalizerMonoidHom_injective_of_isPreprimitive (hK : ¬IsCancelSMul K Ω) :
    Function.Injective K.normalizerMonoidHom := by
  rw [← MonoidHom.ker_eq_bot_iff, normalizerMonoidHom_ker,
    centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul K hK, bot_subgroupOf]

/-- Let {lean}`K` be a subgroup acting primitively and not freely on {lean}`Ω`, such that {lean}`K`
and its centralizer act faithfully. Then the order of the normalizer of {lean}`K` divides the order
of the automorphism group of {lean}`K`. No finiteness is assumed: the order of an infinite group is
$`0`. -/
theorem natCard_normalizer_dvd_natCard_mulAut_of_isPreprimitive (hK : ¬IsCancelSMul K Ω) :
    Nat.card (normalizer (K : Set G)) ∣ Nat.card (MulAut K) :=
  card_dvd_of_injective _ (normalizerMonoidHom_injective_of_isPreprimitive K hK)

/-- Let {lean}`K` be a simple subgroup acting primitively and not freely on {lean}`Ω`, such that
{lean}`K` and its centralizer act faithfully. Then the socle of every subgroup {lean}`H` lying
between {lean}`K` and the normalizer of {lean}`K` is the copy of {lean}`K` in {lean}`H`, since the
centralizer of {lean}`K` is trivial. -/
theorem socle_eq_subgroupOf_of_le_normalizer_of_isPreprimitive [IsSimpleGroup K]
    (hK : ¬IsCancelSMul K Ω) {H : Subgroup G} (hKH : K ≤ H) (hH : H ≤ normalizer (K : Set G)) :
    socle H = K.subgroupOf H :=
  socle_eq_subgroupOf_of_le_normalizer
    (centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul K hK) hKH hH

variable (Ω) in
include Ω in
/-- Let {lean}`K` be a subgroup acting primitively on {lean}`Ω`, such that {lean}`K` and its
centralizer act faithfully, and let {lean}`K` be a nonabelian simple group. Every subgroup {lean}`H`
lying between {lean}`K` and the normalizer of {lean}`K`, for instance the normalizer itself, is
almost simple; its socle is {lean}`K`, by {name}`TauCeti.socle_eq_subgroupOf_of_le_normalizer`. Here
{lean}`K` does not act freely, since a group acting primitively and freely is cyclic. -/
theorem isAlmostSimple_of_le_normalizer_of_isPreprimitive [IsSimpleGroup K]
    (hK : ¬IsMulCommutative K) {H : Subgroup G} (hKH : K ≤ H)
    (hH : H ≤ normalizer (K : Set G)) : IsAlmostSimple H :=
  have := FaithfulSMul.nonempty K Ω
  have hfree : ¬IsCancelSMul K Ω := fun _ ↦
    have := IsPreprimitive.isCyclic_of_isCancelSMul (G := K) (X := Ω)
    hK inferInstance
  isAlmostSimple_of_le_normalizer hK
    (centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul K hfree) hKH hH

end Normalizer

end Subgroup
