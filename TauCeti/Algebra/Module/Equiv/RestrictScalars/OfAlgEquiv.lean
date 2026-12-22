/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear equivalences along algebra equivalences are linear

Let $`\varphi`, an {name}`AlgEquiv` from $`A` to $`B` over $`R`, be an equivalence of $`R`-algebras,
$`M` an $`A`-module and $`N` a $`B`-module, both $`R`-modules through the algebras
({name}`IsScalarTower` for $`R`, $`A`, $`M`, {name}`IsScalarTower` for $`R`, $`B`, $`N`). An
equivalence $`f : M \simeq_{\varphi} N`, semilinear along the underlying ring equivalence of
$`\varphi`, is $`R`-linear, since $`\varphi` fixes the scalars of $`R`. Mathlib's
{name}`LinearEquiv.restrictScalars` covers only the linear case $`A = B`, $`\varphi` =
{name}`AlgEquiv.refl`. A typical use is an equivalence semilinear along the renaming
$`\operatorname{renameEquiv}(R, e)` of polynomial variables.

## Main definitions

* {forward}`LinearEquiv.restrictScalarsOfAlgEquiv`: the $`R`-linear equivalence underlying an
  equivalence semilinear along an $`R`-algebra equivalence.
-/

public section

namespace LinearEquiv

variable {R A B M N : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
  [Algebra R B] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module A M]
  [IsScalarTower R A M] [Module R N] [Module B N] [IsScalarTower R B N]
  {φ : A ≃ₐ[R] B} {σ' : B →+* A} [RingHomInvPair (φ.toRingEquiv : A →+* B) σ']
  [RingHomInvPair σ' (φ.toRingEquiv : A →+* B)]

/-- An equivalence {lean}`f : M ≃ₛₗ[φ] N`, semilinear along (the ring equivalence underlying) an
{lean}`R`-algebra equivalence {lean}`φ`, is {lean}`R`-linear, with the same underlying function. -/
def restrictScalarsOfAlgEquiv (f : M ≃ₛₗ[(φ.toRingEquiv : A →+* B)] N) : M ≃ₗ[R] N :=
  { f.toAddEquiv with
    map_smul' := fun r x ↦ by
      have h := f.map_smulₛₗ (algebraMap R A r) x
      have hr : (φ.toRingEquiv : A →+* B) (algebraMap R A r) = algebraMap R B r := φ.commutes r
      rw [hr, algebraMap_smul, algebraMap_smul] at h
      exact h }

/-- The {lean}`R`-linear equivalence {lean}`f.restrictScalarsOfAlgEquiv` has the underlying function
of {lean}`f`. -/
@[simp]
theorem coe_restrictScalarsOfAlgEquiv (f : M ≃ₛₗ[(φ.toRingEquiv : A →+* B)] N) :
    ⇑f.restrictScalarsOfAlgEquiv = f :=
  (rfl)

end LinearEquiv
