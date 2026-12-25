/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugation action of a subgroup on sets

A subgroup $`L` of a group $`G` acts on the subsets of $`G` by conjugation. The stabilizer of a set
$`C` is the part $`L \sqcap \operatorname{normalizer}(C)` of its normalizer in $`L`, so summing over
the $`L`-conjugates of $`C` a function constant on them multiplies its value by
$`|L : L \sqcap \operatorname{normalizer}(C)|`.

## Main definitions

* {forward}`Subgroup.conjSetAction`: the conjugation action of $`L` on {forward_lean}`Set G`. It is
  not an instance.

## Main results

* {forward}`Subgroup.conjSetAction_smul`: an element $`l` of $`L` acts on a set as conjugation by
  $`l`.
* {forward}`Subgroup.orbitRel_conjSetAction_iff`: two sets are in the same orbit exactly when an
  element of $`L` conjugates one to the other.
* {forward}`Subgroup.stabilizer_conjSetAction`: the stabilizer of $`C` is
  $`L \sqcap \operatorname{normalizer}(C)`.
* {forward}`Subgroup.natCard_nsmul_eq_finsum_conj_smul`: the sum over the $`L`-conjugates of a set
  of a function constant on them.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

/-- The conjugation action of a subgroup {lean}`L` of {lean}`G` on the subsets of {lean}`G`. It is
not an instance, since {lean}`L` also acts on them by left multiplication. -/
abbrev conjSetAction (L : Subgroup G) : MulAction L (Set G) :=
  MulAction.compHom (Set G) ((MulAut.conj (G := G)).comp L.subtype)

variable {L : Subgroup G}

/-- Under {name}`Subgroup.conjSetAction`, an element {lean}`l` of {lean}`L` acts on a set as
conjugation by {lean}`l`. -/
@[simp]
theorem conjSetAction_smul (l : L) (C : Set G) :
    -- This shadows the pointwise action by left multiplication.
    letI := (conjSetAction L).toSMul
    l • C = MulAut.conj (l : G) • C :=
  rfl

/-- Two sets are in the same orbit of the conjugation action of {lean}`L` exactly when an element of
{lean}`L` conjugates one to the other. -/
theorem orbitRel_conjSetAction_iff {B C : Set G} :
    letI := conjSetAction L
    MulAction.orbitRel L (Set G) B C ↔ ∃ l ∈ L, MulAut.conj l • C = B := by
  -- These shadow the pointwise action by left multiplication.
  let act := conjSetAction L
  let := act.toSMul
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.exists]
  simp only [conjSetAction_smul, exists_prop]

/-- The stabilizer of a set {lean}`C` under the conjugation action of {lean}`L` is
{lean}`L ⊓ normalizer C`. -/
theorem stabilizer_conjSetAction (C : Set G) :
    letI := conjSetAction L
    MulAction.stabilizer L C = (L ⊓ normalizer C).subgroupOf L := by
  -- These shadow the pointwise action by left multiplication.
  let act := conjSetAction L
  let := act.toSMul
  ext l
  rw [MulAction.mem_stabilizer_iff, conjSetAction_smul, mem_subgroupOf, mem_inf,
    and_iff_right l.property]
  -- Conjugating a set by `l` is taking its image under conjugation.
  exact mem_normalizer_iff_conj_image_eq.symm

/-- *Sums over the {lean}`L`-conjugates of a set*: a set {lean}`C` has
$`|L : L \sqcap \operatorname{normalizer}(C)|` conjugates under a finite subgroup {lean}`L`, so
$`|L|` times the value at {lean}`C` of a function constant on them is
$`|L \sqcap \operatorname{normalizer}(C)|` times its sum over them. This is
{name}`TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul` for {name}`Subgroup.conjSetAction`.
-/
theorem natCard_nsmul_eq_finsum_conj_smul [Finite L] {M : Type*} [AddCommMonoid M] (C : Set G)
    {F : Set G → M} (hF : ∀ l ∈ L, F (MulAut.conj l • C) = F C) :
    Nat.card L • F C = Nat.card (L ⊓ normalizer C : Subgroup G) •
      ∑ᶠ B ∈ {B | ∃ l ∈ L, MulAut.conj l • C = B}, F B := by
  have := Fintype.ofFinite L
  -- These shadow the pointwise action by left multiplication.
  let act := conjSetAction L
  let := act.toSMul
  have horbit : MulAction.orbit L C = {B | ∃ l ∈ L, MulAut.conj l • C = B} :=
    Set.ext fun B => by
      rw [← MulAction.orbitRel_apply, orbitRel_conjSetAction_iff, Set.mem_ofPred_eq]
  have h := TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul (G := L) F C
  rw [stabilizer_conjSetAction, Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv,
    horbit] at h
  rw [← h]
  simp only [conjSetAction_smul, hF _ (SetLike.coe_mem _), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

end Subgroup
