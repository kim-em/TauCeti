/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.FiniteDimensional.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear automorphisms carrying one linearly independent family to another

Over a division ring $`K`, the group $`V \simeq_{K} V` of linear automorphisms of a vector space
$`V` carries any linearly independent family indexed by a finite type to any other indexed by the
same type, whatever the dimension of $`V`. A family $`v : \iota \to V` is linearly independent
exactly when the linear map {name}`Finsupp.linearCombination` $`K` $`v` from $`\iota \to_0 K` to
$`V` is injective, so this is the case of {name}`TauCeti.exists_linearEquiv_comp_eq_of_injective`
for the finite-dimensional space $`\iota \to_0 K`. In particular the linear automorphisms act
transitively on the nonzero vectors.

## Main results

* {forward}`LinearIndependent.exists_linearEquiv_apply_eq`: for linearly independent families $`v`
  and $`w` indexed by the same finite type, some linear automorphism $`e` has $`e(v(i)) = w(i)` for
  all $`i`.
* {forward}`TauCeti.exists_linearEquiv_apply_eq_of_ne_zero`: for nonzero vectors $`v` and $`w`, some
  linear automorphism carries $`v` to $`w`.
-/

public section

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Over a division ring, two linearly independent families {lean}`v` and {lean}`w` in the same
vector space, indexed by the same finite type, are matched by a linear automorphism $`e` of the
space: $`e(v(i)) = w(i)` for all $`i`. The space need not be finite-dimensional. -/
theorem LinearIndependent.exists_linearEquiv_apply_eq {ι : Type*} [Finite ι] {v w : ι → V}
    (hv : LinearIndependent K v) (hw : LinearIndependent K w) :
    ∃ e : V ≃ₗ[K] V, ∀ i, e (v i) = w i := by
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_eq_of_injective
    hv.finsuppLinearCombination_injective hw.finsuppLinearCombination_injective
  exact ⟨e, fun i ↦ by simpa using LinearMap.congr_fun he (Finsupp.single i 1)⟩

namespace TauCeti

/-- Over a division ring, the linear automorphisms of a vector space act transitively on its nonzero
vectors: for nonzero {lean}`v` and {lean}`w`, some linear automorphism carries {lean}`v` to
{lean}`w`. This is the algebraic counterpart of Mathlib's
{name (scope := "Mathlib.Analysis.LocallyConvex.SeparatingDual")}`SeparatingDual.exists_continuousLinearEquiv_apply_eq`.
-/
theorem exists_linearEquiv_apply_eq_of_ne_zero {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e v = w :=
  ((linearIndependent_unique_iff (v := fun _ : Unit ↦ v)).mpr hv).exists_linearEquiv_apply_eq
    ((linearIndependent_unique_iff (v := fun _ : Unit ↦ w)).mpr hw) |>.imp fun _ he ↦ he ()

end TauCeti
