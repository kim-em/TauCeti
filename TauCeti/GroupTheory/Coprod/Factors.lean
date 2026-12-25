/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ULift
public import TauCeti.GroupTheory.CoprodI
import TauCeti.Algebra.Group.ULift
import scripts.DocRoles

set_option doc.verso true

/-!
# The free product of two monoids as a free product of a family

Mathlib builds the free product $`M * N` of two monoids independently of the free product
{name}`Monoid.CoprodI` of an indexed family. The free product of two monoids, possibly in different
universes, is the free product of the family of their {name}`ULift`s indexed by {name}`Bool`, by the
isomorphism matching the canonical inclusions. Through it, results about free products of families
apply to free products of two monoids. The same family indexes the two factors of an amalgamated
product {name (scope := "Mathlib.GroupTheory.PushoutI")}`Monoid.PushoutI` of two monoids.

## Main definitions

* {forward_lean}`Monoid.Coprod.Factors M N`: the family indexed by {name}`Bool` with
  {forward_lean}`ULift M` at {name}`false` and {forward_lean}`ULift N` at {name}`true`, with its
  monoid structure, and its group structure when $`M` and $`N` are groups.
* {forward}`Monoid.Coprod.equivCoprodI`: the isomorphism
  {forward_lean (ns := Monoid.Coprod)}`∀ (M N : Type) [Monoid M] [Monoid N], M ∗ N ≃* Monoid.CoprodI (Factors M N)`,
  with simp lemmas for it and its inverse on generators and on the factor inclusions.
-/

public section

universe u v

namespace Monoid.Coprod

variable (M : Type u) (N : Type v)

/-- The factors of $`M * N`, or of an amalgamated product of {lean}`M` and {lean}`N`, as a family
indexed by {name}`Bool`, lifted to a common universe: {name}`false` gives {lean}`M` and {name}`true`
gives {lean}`N`. -/
abbrev Factors : Bool → Type max u v
  | false => ULift.{v} M
  | true => ULift.{u} N

variable {M N}

/-- The monoid structures of {lean}`ULift M` and {lean}`ULift N` on the factors of $`M * N`. -/
instance instMonoidFactors [Monoid M] [Monoid N] : ∀ b, Monoid (Factors M N b)
  | false => inferInstanceAs (Monoid (ULift M))
  | true => inferInstanceAs (Monoid (ULift N))

-- The monoid structure is the one of `instMonoidFactors`, so that free products of the family
-- built from the monoid and from the group structure agree; the other operations are those of
-- `ULift M` and `ULift N`, so that at `false` and `true` this is their group structure.
/-- The group structures of {lean}`ULift M` and {lean}`ULift N` on the factors of the free product
of two groups. -/
instance instGroupFactors [Group M] [Group N] (b : Bool) : Group (Factors M N b) where
  toMonoid := instMonoidFactors b
  inv := Bool.rec (motive := fun b => Factors M N b → Factors M N b)
    (Inv.inv : ULift M → ULift M) (Inv.inv : ULift N → ULift N) b
  div := Bool.rec (motive := fun b => Factors M N b → Factors M N b → Factors M N b)
    (HDiv.hDiv : ULift M → ULift M → ULift M) (HDiv.hDiv : ULift N → ULift N → ULift N) b
  zpow := Bool.rec (motive := fun b => ℤ → Factors M N b → Factors M N b)
    (fun n (x : ULift M) => x ^ n) (fun n (x : ULift N) => x ^ n) b
  div_eq_mul_inv := by cases b <;> exact DivInvMonoid.div_eq_mul_inv
  zpow_zero' := by cases b <;> exact DivInvMonoid.zpow_zero'
  zpow_succ' := by cases b <;> exact DivInvMonoid.zpow_succ'
  zpow_neg' := by cases b <;> exact DivInvMonoid.zpow_neg'
  inv_mul_cancel := by cases b <;> exact inv_mul_cancel

variable [Monoid M] [Monoid N]

/-- The free product of two monoids is the free product of the family {lean}`Factors M N`: the
inclusion of {lean}`M` corresponds to that of {lean}`ULift M` at {name}`false`, and the inclusion of
{lean}`N` to that of {lean}`ULift N` at {name}`true`. -/
def equivCoprodI : M ∗ N ≃* CoprodI (Factors M N) :=
  (MulEquiv.coprodCongr MulEquiv.ulift.symm MulEquiv.ulift.symm).trans
    (CoprodI.boolEquivCoprod (Factors M N)).symm

@[simp]
theorem equivCoprodI_inl (m : M) :
    equivCoprodI (inl m : M ∗ N) = CoprodI.of (M := Factors M N) (i := false) (ULift.up m) := by
  simp [equivCoprodI]

@[simp]
theorem equivCoprodI_inr (n : N) :
    equivCoprodI (inr n : M ∗ N) = CoprodI.of (M := Factors M N) (i := true) (ULift.up n) := by
  simp [equivCoprodI]

-- The factor element is `no_index`: the discrimination tree would store the type
-- `Factors M N false` of `CoprodI.of (i := false)` unreduced, and the lemma would never fire.
@[simp]
theorem equivCoprodI_symm_of_false (x : ULift.{v} M) :
    equivCoprodI.symm (no_index (CoprodI.of (M := Factors M N) (i := false) x)) = inl x.down := by
  simp [equivCoprodI]

@[simp]
theorem equivCoprodI_symm_of_true (x : ULift.{u} N) :
    equivCoprodI.symm (no_index (CoprodI.of (M := Factors M N) (i := true) x)) = inr x.down := by
  simp [equivCoprodI]

/-- On the factor {lean}`M`, {name}`equivCoprodI` is the inclusion of {lean}`ULift M` at
{name}`false`. -/
@[simp]
theorem equivCoprodI_comp_inl :
    (MonoidHom.ofClass (equivCoprodI : M ∗ N ≃* _)).comp inl =
      (CoprodI.of (M := Factors M N) (i := false)).comp MulEquiv.ulift.symm.toMonoidHom := by
  ext; simp

/-- On the factor {lean}`N`, {name}`equivCoprodI` is the inclusion of {lean}`ULift N` at
{name}`true`. -/
@[simp]
theorem equivCoprodI_comp_inr :
    (MonoidHom.ofClass (equivCoprodI : M ∗ N ≃* _)).comp inr =
      (CoprodI.of (M := Factors M N) (i := true)).comp MulEquiv.ulift.symm.toMonoidHom := by
  ext; simp

-- The domain `Factors M N b` of the composite is `no_index`: the discrimination tree would store
-- it unreduced, and the lemma would never fire.
/-- On the factor at {name}`false`, the inverse of {name}`equivCoprodI` is the inclusion of
{lean}`M`. -/
@[simp]
theorem equivCoprodI_symm_comp_of_false :
    (MonoidHom.ofClass (equivCoprodI : M ∗ N ≃* _).symm).comp (M := no_index (Factors M N false))
        (CoprodI.of (M := Factors M N) (i := false)) =
      (inl : M →* M ∗ N).comp MulEquiv.ulift.toMonoidHom := by
  ext; simp

/-- On the factor at {name}`true`, the inverse of {name}`equivCoprodI` is the inclusion of
{lean}`N`. -/
@[simp]
theorem equivCoprodI_symm_comp_of_true :
    (MonoidHom.ofClass (equivCoprodI : M ∗ N ≃* _).symm).comp (M := no_index (Factors M N true))
        (CoprodI.of (M := Factors M N) (i := true)) =
      (inr : N →* M ∗ N).comp MulEquiv.ulift.toMonoidHom := by
  ext; simp

end Monoid.Coprod
