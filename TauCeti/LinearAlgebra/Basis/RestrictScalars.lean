/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates in a basis with restricted scalars

Let $`b` be a finite basis of an $`S`-module $`M`, and $`R` a subring of $`S` (an $`R`-algebra $`S`
without $`R`-torsion). Mathlib's {name}`Module.Basis.restrictScalars` makes $`b` a basis over $`R`
of the $`R`-span of its vectors. The vector of that span with coordinates $`n : \iota \to R` is, in
$`M`, the vector with coordinates $`i \mapsto \operatorname{algebraMap}(R, S)(n(i))` in $`b`. This
is how a sum over integer coordinates is reindexed as a sum over the lattice
$`\operatorname{span}_{\mathbb{Z}}(\operatorname{range}(b))`.

## Main results

* {forward}`Module.Basis.repr_restrictScalars_equivFun_symm`: the $`b`-coordinates of the vector
  with coordinates $`n` in {name}`Module.Basis.restrictScalars` applied to $`b` and $`R` are
  $`\operatorname{algebraMap}(R, S)(n(i))`.
* {forward}`Module.Basis.coe_restrictScalars_equivFun_symm`: that vector, in $`M`, is the image of
  $`i \mapsto \operatorname{algebraMap}(R, S)(n(i))` under the inverse of
  {name}`Module.Basis.equivFun` of $`b`.
-/

public section

namespace Module.Basis

variable {ι R S M : Type*} [Finite ι] [CommRing R] [IsDomain R] [Ring S] [Nontrivial S]
  [AddCommGroup M] [Algebra R S] [Module S M] [Module R M] [IsScalarTower R S M]
  [IsTorsionFree R S] (b : Basis ι S M)

/-- The {lean}`b`-coordinates of the vector with coordinates {lean}`n` in
{lean}`b.restrictScalars R` are the images {lean}`algebraMap R S (n i)` of its coordinates. -/
@[simp↓]
theorem repr_restrictScalars_equivFun_symm (n : ι → R) (i : ι) :
    b.repr ((b.restrictScalars R).equivFun.symm n : M) i = algebraMap R S (n i) := by
  rw [← b.restrictScalars_repr_apply R, ← equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The vector with coordinates {lean}`n` in {lean}`b.restrictScalars R` is, in {lean}`M`, the
vector with coordinates {lean}`fun i ↦ algebraMap R S (n i)` in {lean}`b`. -/
theorem coe_restrictScalars_equivFun_symm (n : ι → R) :
    ((b.restrictScalars R).equivFun.symm n : M) = b.equivFun.symm fun i ↦ algebraMap R S (n i) :=
  b.equivFun.eq_symm_apply.2 <| funext fun i ↦ by
    rw [equivFun_apply, repr_restrictScalars_equivFun_symm]

end Module.Basis
