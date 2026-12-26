/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.CenterMap
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Class
import scripts.DocRoles

set_option doc.verso true

/-!
# Defect classes under scalar extension

Let $`f : k \to k'` be a homomorphism of fields, $`G` a finite group, and
$`f_* : Z(k[G]) \to Z(k'[G])` the induced map of centres ({name}`MonoidAlgebra.centerMapRingHom`
applied to $`G` and $`f`). A $`k`-algebra homomorphism $`\lambda : Z(k[G]) \to k`, for instance the
central character of a block, extends uniquely to a $`k'`-algebra homomorphism
$`\lambda' : Z(k'[G]) \to k'` with $`\lambda'(f_*(x)) = f(\lambda(x))`
({name}`TauCeti.existsUnique_algHom_centerMapRingHom`).

For such $`\lambda'`, the conjugacy class $`C` is a defect class of $`f_*(b)` for $`\lambda'`
exactly when it is a defect class of $`b` for $`\lambda`: $`f_*` applies $`f` to the coefficients in
the class-sum basis and sends class sums to class sums, so
$`a_{f_*(b)}(C)\, \lambda'(K_C) = f(a_b(C)\, \lambda(K_C))`, and $`f` is injective. So the defect
classes of a block, like its defect groups
({name (scope := "TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.ScalarExtension")}`TauCeti.isDefectGroup_centerMapRingHom_iff`),
do not change under scalar extension.

## Main results

* {forward}`TauCeti.classSumBasis_repr_centerMapRingHom_apply_mul`: the product
  $`a(C)\, \lambda(K_C)` for $`f_*(b)` and $`\lambda'` is $`f` of that for $`b` and $`\lambda`, over
  any commutative semirings.
* {forward}`TauCeti.isDefectClass_centerMapRingHom_iff`: defect classes are invariant under scalar
  extension.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- For $`\lambda'` extending $`\lambda` along {lean}`f`, the product $`a(C)\, \lambda(K_C)` of the
coefficient of $`f_*(b)` on the class {lean}`C` and the value of $`\lambda'` at the class sum $`K_C`
is {lean}`f` of the same product for {lean}`b` and $`\lambda`. -/
theorem classSumBasis_repr_centerMapRingHom_apply_mul {R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) {φ : Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R}
    {φ' : Subalgebra.center S (MonoidAlgebra S G) →ₐ[S] S}
    (hφ : ∀ x, φ' (centerMapRingHom G f x) = f (φ x))
    (b : Subalgebra.center R (MonoidAlgebra R G)) (C : ConjClasses G) :
    classSumBasis.repr (centerMapRingHom G f b) C * φ' (classSumCenter C) =
      f (classSumBasis.repr b C * φ (classSumCenter C)) := by
  rw [classSumBasis_repr_apply, classSumBasis_repr_apply, centerToConjClasses_centerMapRingHom,
    ← centerMapRingHom_classSumCenter f C, hφ, map_mul]

/-- *Defect classes under scalar extension.* For a homomorphism of fields $`f : k \to k'` and a
{lean}`k'`-algebra homomorphism $`\lambda'` of $`Z(k'[G])` extending $`\lambda` along {lean}`f`, a
conjugacy class is a defect class of $`f_*(b)` for $`\lambda'` exactly when it is a defect class of
{lean}`b` for $`\lambda`. -/
theorem isDefectClass_centerMapRingHom_iff {k k' : Type*} [Field k] [Field k'] (f : k →+* k')
    {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    {φ' : Subalgebra.center k' (MonoidAlgebra k' G) →ₐ[k'] k'}
    (hφ : ∀ x, φ' (centerMapRingHom G f x) = f (φ x))
    {b : Subalgebra.center k (MonoidAlgebra k G)} {C : ConjClasses G} :
    IsDefectClass φ' (centerMapRingHom G f b) C ↔ IsDefectClass φ b C := by
  rw [isDefectClass_iff, isDefectClass_iff, classSumBasis_repr_centerMapRingHom_apply_mul f hφ,
    map_ne_zero]

end TauCeti
