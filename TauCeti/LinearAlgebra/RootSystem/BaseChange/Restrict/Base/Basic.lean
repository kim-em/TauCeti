/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Base.Basic
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Basic
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic
import TauCeti.Algebra.Group.Submonoid.Closure
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of a base under scalar restriction

A base $`b` of a balanced root pairing $`P` taking values in $`K` restricts to a base
{forward}`RootPairing.Base.restrictScalars'` of $`b` over $`K` of the root pairing
{name}`RootPairing.restrictScalars'` of $`P` over $`K`, with the same simple-root support. This file
defines that restricted base and records compatibility with duality
({name (full := RootPairing.Base.flip)}`Base.flip`) and crystallographic restriction
({forward (full := RootPairing.Base.restrictScalars)}`Base.restrictScalars`).

## Main definitions

* {forward}`RootPairing.Base.restrictScalars'` (and {forward}`RootPairing.Base.restrictScalars`): a
  base $`b` of $`P` restricted to a base of {name}`RootPairing.restrictScalars'` of $`P` over
  $`K`, with the same support.
* {forward}`RootPairing.Base.supportRestrictScalars'Equiv`: the canonical identification an
  equivalence between the {name}`RootPairing.Base.support` of
  {forward}`RootPairing.Base.restrictScalars'` (of $`b` over $`K`) and the support of $`b`.

## Main results

* {forward}`RootPairing.mem_closure_root_restrictScalars'_iff`,
  {forward}`RootPairing.mem_closure_coroot_restrictScalars'_iff`: sums of roots (coroots) of
  {name}`RootPairing.restrictScalars'` of $`P` over $`K` are the sums of the corresponding roots
  (coroots) of $`P`.
* {forward}`RootPairing.Base.support_restrictScalars'` and
  {forward}`RootPairing.Base.flip_restrictScalars'`: support and duality for
  {forward}`RootPairing.Base.restrictScalars'` of $`b` over $`K`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.
* M. Demazure, A. Grothendieck (eds.), _Schémas en groupes III_ (SGA 3), Exposé XXI, §§1, 6.
-/

public section

open Set Submodule

namespace RootPairing

variable {ι L M N : Type*} [Field L] [AddCommGroup M] [AddCommGroup N] [Module L M] [Module L N]
  {P : RootPairing ι L M N} (K : Type*) [Field K] [Algebra K L]
  [Module K M] [Module K N] [IsScalarTower K L M] [IsScalarTower K L N]
  [P.IsBalanced]

section Valued

variable [P.IsValuedIn K] (b : P.Base)

variable {K} in
/-- A vector of the {lean}`K`-span of the roots is a sum of roots of {lean}`P.restrictScalars' K`
indexed by {lean}`s` exactly when it is a sum of the corresponding roots of {lean}`P`. -/
theorem mem_closure_root_restrictScalars'_iff {s : Set ι} {x : span K (range P.root)} :
    x ∈ AddSubmonoid.closure ((P.restrictScalars' K).root '' s) ↔
      (x : M) ∈ AddSubmonoid.closure (P.root '' s) :=
  AddSubmonoid.mem_closure_image_iff_coe (P.restrictScalars_coe_root K)

variable {K} in
/-- A vector of the {lean}`K`-span of the coroots is a sum of coroots of
{lean}`P.restrictScalars' K` indexed by {lean}`s` exactly when it is a sum of the corresponding
coroots of {lean}`P`. -/
theorem mem_closure_coroot_restrictScalars'_iff {s : Set ι} {y : span K (range P.coroot)} :
    y ∈ AddSubmonoid.closure ((P.restrictScalars' K).coroot '' s) ↔
      (y : N) ∈ AddSubmonoid.closure (P.coroot '' s) :=
  AddSubmonoid.mem_closure_image_iff_coe (P.restrictScalars_coe_coroot K)

/-- A base {lean}`b` of {lean}`P` restricts to a base of {lean}`P.restrictScalars' K` with the same
support. -/
noncomputable def Base.restrictScalars' : (P.restrictScalars' K).Base where
  support := b.support
  linearIndepOn_root :=
    LinearIndependent.of_comp (span K (range P.root)).subtype
      (b.linearIndepOn_root.restrict_scalars' K)
  linearIndepOn_coroot :=
    LinearIndependent.of_comp (span K (range P.coroot)).subtype
      (b.linearIndepOn_coroot.restrict_scalars' K)
  root_mem_or_neg_mem i := by
    refine (b.root_mem_or_neg_mem i).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
      exact mem_closure_root_restrictScalars'_iff.mpr h
  coroot_mem_or_neg_mem i := by
    refine (b.coroot_mem_or_neg_mem i).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
      exact mem_closure_coroot_restrictScalars'_iff.mpr h

/-- {name}`Base.restrictScalars'` preserves the simple-root support. -/
@[simp]
theorem Base.support_restrictScalars' : (b.restrictScalars' K).support = b.support :=
  (rfl)

/-- {name}`Base.restrictScalars'` commutes with {name}`Base.flip`. -/
@[simp]
theorem Base.flip_restrictScalars' :
    (b.restrictScalars' K).flip = b.flip.restrictScalars' K :=
  Base.ext rfl

/-- The canonical identification between the support subtype of {lean}`b.restrictScalars' K` and
that of {lean}`b` ({name}`Base.support_restrictScalars'`). -/
def Base.supportRestrictScalars'Equiv :
    (b.restrictScalars' K).support ≃ b.support :=
  _root_.Equiv.subtypeEquivRight fun _ ↦ by rw [Base.support_restrictScalars']

/-- {name}`Base.supportRestrictScalars'Equiv` preserves the underlying root index. -/
@[simp]
theorem Base.coe_supportRestrictScalars'Equiv (i : (b.restrictScalars' K).support) :
    (b.supportRestrictScalars'Equiv K i : ι) = i :=
  (rfl)

/-- the inverse {name}`Equiv.symm` of {name}`Base.supportRestrictScalars'Equiv` preserves the
underlying root index. -/
@[simp]
theorem Base.coe_supportRestrictScalars'Equiv_symm (i : b.support) :
    ((b.supportRestrictScalars'Equiv K).symm i : ι) = i :=
  (rfl)

end Valued

/-- Restriction of a base for a crystallographic balanced root pairing. -/
noncomputable abbrev Base.restrictScalars [P.IsCrystallographic] (b : P.Base) :
    (P.restrictScalars K).Base :=
  have := IsValuedIn.trans P K ℤ
  b.restrictScalars' K

end RootPairing
