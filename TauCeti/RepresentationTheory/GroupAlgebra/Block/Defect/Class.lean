/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Defect classes of blocks

Let $`k` be a field, $`G` a finite group, $`e_B` a block idempotent of $`k[G]` and
$`\lambda_B : Z(k[G]) \to k` a central character of the block, a $`k`-algebra homomorphism with
$`\lambda_B(e_B) = 1`. Write $`e_B = \sum_C a_B(C) K_C` in the basis of class sums $`K_C` of the
centre. A *defect class* of $`B` is a conjugacy class $`C` with $`a_B(C) \lambda_B(K_C) \ne 0`
(Martínez, Definition 3.2, p. 17).

Applying $`\lambda_B` to $`e_B = \sum_C a_B(C) K_C` gives $`\sum_C a_B(C) \lambda_B(K_C) = 1`, so
every block with a central character has a defect class; over an algebraically closed field every
block has one.

The definition takes the homomorphism $`\lambda` as an argument, since a central character need not
exist over a field that does not split $`G`.

## Main definitions

* {forward}`TauCeti.IsDefectClass` applied to φ, b and C: the conjugacy class $`C` has
  $`a_b(C) \varphi(K_C) \ne 0`.

## Main results

* {forward}`TauCeti.isDefectClass_iff_ne_zero_and`: $`C` is a defect class exactly when both factors
  $`a_b(C)` and $`\varphi(K_C)` are nonzero.
* {forward}`TauCeti.isDefectClass_mk_iff`: the condition read at a representative $`g` of $`C`.
* {forward}`TauCeti.exists_isDefectClass`: if $`\varphi(b) = 1`, then $`b` has a defect class for
  $`\varphi`.
* {forward}`TauCeti.IsBlockIdempotent.exists_isDefectClass`: over an algebraically closed field,
  every block has a defect class for its central character.

## References

* A. Martínez, _Modular representation theory of finite groups_, Definition 3.2, p. 17.
-/

public section

namespace TauCeti

variable {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- A *defect class* of $`b \in Z(k[G])` for a {lean}`k`-algebra homomorphism
$`\varphi : Z(k[G]) \to k`: a conjugacy class {lean}`C` whose coefficient $`a_b(C)` in {lean}`b` and
value $`\varphi(K_C)` at the class sum have nonzero product (Martínez, Definition 3.2, p. 17). The
predicate is defined for every {lean}`φ`, but it is Martínez's defect class only when
$`\varphi(b) = 1`, as for a block idempotent {lean}`b` with its central character {lean}`φ`. -/
def IsDefectClass (φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k)
    (b : Subalgebra.center k (MonoidAlgebra k G)) (C : ConjClasses G) : Prop :=
  classSumBasis.repr b C * φ (classSumCenter C) ≠ 0

/-- Unfolding lemma for {name}`IsDefectClass`. -/
theorem isDefectClass_iff {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {b : Subalgebra.center k (MonoidAlgebra k G)} {C : ConjClasses G} :
    IsDefectClass φ b C ↔ classSumBasis.repr b C * φ (classSumCenter C) ≠ 0 :=
  Iff.rfl

/-- {lean}`C` is a defect class of {lean}`b` for {lean}`φ` exactly when both the coefficient of
{lean}`b` on {lean}`C` and the value of {lean}`φ` at the class sum of {lean}`C` are nonzero. -/
theorem isDefectClass_iff_ne_zero_and {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {b : Subalgebra.center k (MonoidAlgebra k G)} {C : ConjClasses G} :
    IsDefectClass φ b C ↔ classSumBasis.repr b C ≠ 0 ∧ φ (classSumCenter C) ≠ 0 :=
  mul_ne_zero_iff

/-- The coefficient of {lean}`b` on a defect class is nonzero. -/
theorem IsDefectClass.repr_ne_zero {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {b : Subalgebra.center k (MonoidAlgebra k G)} {C : ConjClasses G} (h : IsDefectClass φ b C) :
    classSumBasis.repr b C ≠ 0 :=
  (isDefectClass_iff_ne_zero_and.1 h).1

/-- The value of {lean}`φ` at the class sum of a defect class is nonzero. -/
theorem IsDefectClass.apply_classSumCenter_ne_zero
    {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {b : Subalgebra.center k (MonoidAlgebra k G)} {C : ConjClasses G} (h : IsDefectClass φ b C) :
    φ (classSumCenter C) ≠ 0 :=
  (isDefectClass_iff_ne_zero_and.1 h).2

/-- The coefficient of {lean}`b` at a representative {lean}`g` of a defect class is nonzero. -/
theorem IsDefectClass.coeff_ne_zero {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {b : Subalgebra.center k (MonoidAlgebra k G)} {g : G}
    (h : IsDefectClass φ b (ConjClasses.mk g)) : (b : MonoidAlgebra k G).coeff g ≠ 0 := by
  simpa [classSumBasis_repr_apply, centerToConjClasses_mk] using h.repr_ne_zero

/-- The class of {lean}`g` is a defect class of {lean}`b` for {lean}`φ` exactly when the coefficient
of {lean}`b` at {lean}`g` times {lean}`φ` of the class sum of {lean}`g` is nonzero. -/
theorem isDefectClass_mk_iff {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {b : Subalgebra.center k (MonoidAlgebra k G)} (g : G) :
    IsDefectClass φ b (ConjClasses.mk g) ↔
      (b : MonoidAlgebra k G).coeff g * φ (classSumCenter (ConjClasses.mk g)) ≠ 0 := by
  rw [isDefectClass_iff, classSumBasis_repr_apply, centerToConjClasses_mk]

/-- *Defect classes exist.* If $`\varphi(b) = 1`, for instance for a block idempotent {lean}`b` and
its central character {lean}`φ`, then {lean}`b` has a defect class for {lean}`φ`: applying {lean}`φ`
to $`b = \sum_C a_b(C) K_C` gives $`\sum_C a_b(C) \varphi(K_C) = 1`. -/
theorem exists_isDefectClass {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {b : Subalgebra.center k (MonoidAlgebra k G)} (hφ : φ b = 1) :
    ∃ C, IsDefectClass φ b C := by
  classical
  have : Fintype (ConjClasses G) := Fintype.ofFinite _
  by_contra! h
  have hb := congrArg φ (classSumBasis.sum_repr b)
  simp only [map_sum, map_smul, classSumBasis_apply, smul_eq_mul, hφ] at hb
  rw [Finset.sum_eq_zero fun C _ => not_not.1 (h C)] at hb
  exact zero_ne_one hb

/-- *Every block has a defect class.* Over an algebraically closed field, a block idempotent
of $`k[G]` has a defect class for its central character. -/
theorem IsBlockIdempotent.exists_isDefectClass [IsAlgClosed k]
    {b : Subalgebra.center k (MonoidAlgebra k G)} (hb : IsBlockIdempotent b) :
    ∃ C, IsDefectClass hb.centralCharacter b C :=
  TauCeti.exists_isDefectClass hb.centralCharacter_self

end TauCeti
