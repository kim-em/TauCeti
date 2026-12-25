/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognizing a basis over a larger ring

Let $`R` act on a ring $`S`, and let $`S` act on $`M` compatibly. If $`b` is a basis of $`S` over
$`R` and $`v` is a basis of $`M` over $`S`, then the products $`b j \cdot v i` form a basis of $`M`
over $`R` ({name (scope := "Mathlib.RingTheory.AlgebraTower")}`Module.Basis.smulTower'`). This file
proves the converse: if these products form a basis of $`M` over $`R`, then $`v` is a basis of $`M`
over $`S`. Neither ring has to be commutative.

## Main definitions

* {forward}`Module.Basis.ofSMulTower'`: the family $`v`, as a basis of $`M` over $`S`.
-/

public section

namespace Module.Basis

variable {R S M ι κ : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R S]
  [Module S M] [Module R M] [IsScalarTower R S M]
  (b : Basis κ R S) (c : Basis (ι × κ) R M) (v : ι → M)

/-- If the products $`b j \cdot v i` form a basis of {lean}`M` over {lean}`R`, then every element of
{lean}`M` is a unique finite combination of the $`v i` with coefficients in {lean}`S`. -/
private theorem bijective_linearCombination (h : ∀ i j, c (i, j) = b j • v i) :
    Function.Bijective (Finsupp.linearCombination S v) := by
  -- Over `R`, the map carries the basis of `ι →₀ S` built from `b` to the basis `c`.
  let d : Basis (ι × κ) R (ι →₀ S) :=
    (Finsupp.basis fun _ ↦ b).reindex (Equiv.sigmaEquivProd ι κ)
  have hd : (Finsupp.linearCombination S v).restrictScalars R =
      (d.equiv c (.refl _)).toLinearMap := d.ext fun ⟨i, j⟩ ↦ by
    rw [LinearEquiv.coe_toLinearMap, equiv_apply, Equiv.refl_apply, h]
    simp [d]
  rw [← LinearMap.coe_restrictScalars R, hd]
  exact LinearEquiv.bijective _

/-- *The converse of {name (scope := "Mathlib.RingTheory.AlgebraTower")}`Module.Basis.smulTower'`.*
Let {lean}`b` be a basis of {lean}`S` over {lean}`R`. If the products $`b j \cdot v i` form a basis
{lean}`c` of {lean}`M` over {lean}`R`, then the family {lean}`v` is a basis of {lean}`M` over
{lean}`S`. -/
noncomputable def ofSMulTower' (h : ∀ i j, c (i, j) = b j • v i) : Basis ι S M :=
  .ofRepr (LinearEquiv.ofBijective _ (bijective_linearCombination b c v h)).symm

@[simp]
theorem ofSMulTower'_apply (h : ∀ i j, c (i, j) = b j • v i) (i : ι) :
    b.ofSMulTower' c v h i = v i := by
  simp [ofSMulTower']

end Module.Basis
