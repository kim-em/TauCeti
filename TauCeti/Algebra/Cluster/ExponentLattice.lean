/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Order.Group.Int

import Mathlib.Algebra.Order.Monoid.Submonoid

set_option doc.verso true

/-!
# Exponent constraints at two cluster coordinates

The pair lattice consists of Laurent exponents vanishing in both selected coordinates. The pair
halfspace requires vanishing in the first coordinate and allows nonnegative exponents in the
second. For distinct coordinates, these describe monomials in the other coordinates, with
nonnegative powers of the second coordinate adjoined in the halfspace case.
-/

public section

namespace TauCeti

/-- The subgroup of Laurent exponents vanishing at both coordinates {lean}`i` and {lean}`j`. -/
noncomputable def pairLattice {I : Type*} (i j : I) : AddSubgroup (I →₀ ℤ) :=
  (FunLike.evalAddMonoidHom _ i).ker ⊓ (FunLike.evalAddMonoidHom _ j).ker

@[simp]
theorem mem_pairLattice {I : Type*} {i j : I} {a : I →₀ ℤ} :
    a ∈ pairLattice i j ↔ a i = 0 ∧ a j = 0 := by
  simp [pairLattice]

/-- The submonoid of Laurent exponents vanishing at {lean}`i` and nonnegative at {lean}`j`. -/
noncomputable def pairHalfspace {I : Type*} (i j : I) : AddSubmonoid (I →₀ ℤ) :=
  (FunLike.evalAddMonoidHom _ i).ker.toAddSubmonoid ⊓
    (AddSubmonoid.nonneg ℤ).comap (FunLike.evalAddMonoidHom (I →₀ ℤ) j)

@[simp]
theorem mem_pairHalfspace {I : Type*} {i j : I} {a : I →₀ ℤ} :
    a ∈ pairHalfspace i j ↔ a i = 0 ∧ 0 ≤ a j := by
  simp [pairHalfspace]

end TauCeti
