/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie modules in coordinates

Let a Lie algebra $`L` act on a free module $`M` through $`\rho : L \to \operatorname{End} M`, and
on the coordinate space $`n \to R` through matrices $`g : L \to gl n R`, acting by multiplication on
vectors ({name}`Matrix.lie_apply`). If $`g(x)` is the matrix of $`\rho x` in a basis $`B` of $`M`
for every $`x`, then taking coordinates in $`B` intertwines the two actions.
{forward}`TauCeti.lieModuleEquivOfToMatrix` packages this as an equivalence of Lie modules; it is
how a representation given by explicit matrices is identified with a pulled-back standard module.

## Main definitions

* {forward}`TauCeti.lieModuleEquivOfToMatrix`: taking coordinates in $`B`, as an equivalence of Lie
  modules from $`M`, acted on through $`\rho`, to $`n \to R`, acted on through $`g`.
-/

public section

open Module

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M n : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [Fintype n] [DecidableEq n]

/-- *Coordinates in a basis as an equivalence of Lie modules.* Let {lean}`L` act on {lean}`M`
through {lean}`ρ`, and on $`n \to R` through the matrices {lean}`g`. If $`g(x)` is the matrix of
$`\rho x` in a basis {lean}`B` of {lean}`M` for every $`x`, then taking coordinates in {lean}`B` is
an equivalence of Lie modules. -/
noncomputable def lieModuleEquivOfToMatrix (ρ : L →ₗ⁅R⁆ Module.End R M)
    (g : L →ₗ⁅R⁆ Matrix n n R) (B : Basis n R M)
    (hg : ∀ x, g x = LinearMap.toMatrix B B (ρ x)) :
    letI : LieRingModule L M := LieRingModule.compLieHom _ ρ
    letI : LieRingModule L (n → R) := LieRingModule.compLieHom _ g
    M ≃ₗ⁅R, L⁆ (n → R) :=
  letI : LieRingModule L M := LieRingModule.compLieHom _ ρ
  letI : LieRingModule L (n → R) := LieRingModule.compLieHom _ g
  { B.equivFun with
    map_lie' := fun {x s} ↦ by
      simp only [LieRingModule.compLieHom_apply, Matrix.lie_apply, Module.End.lie_apply,
        AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap, hg,
        Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr] }

/-- The Lie module equivalence {name}`lieModuleEquivOfToMatrix` takes coordinates in {lean}`B`. -/
@[simp]
theorem lieModuleEquivOfToMatrix_apply (ρ : L →ₗ⁅R⁆ Module.End R M)
    (g : L →ₗ⁅R⁆ Matrix n n R) (B : Basis n R M)
    (hg : ∀ x, g x = LinearMap.toMatrix B B (ρ x)) (s : M) :
    letI : LieRingModule L M := LieRingModule.compLieHom _ ρ
    letI : LieRingModule L (n → R) := LieRingModule.compLieHom _ g
    lieModuleEquivOfToMatrix ρ g B hg s = B.equivFun s :=
  (rfl)

/-- The inverse of the Lie module equivalence {name}`lieModuleEquivOfToMatrix` reconstructs a vector
from its coordinates in {lean}`B`. -/
@[simp]
theorem lieModuleEquivOfToMatrix_symm_apply (ρ : L →ₗ⁅R⁆ Module.End R M)
    (g : L →ₗ⁅R⁆ Matrix n n R) (B : Basis n R M)
    (hg : ∀ x, g x = LinearMap.toMatrix B B (ρ x)) (v : n → R) :
    letI : LieRingModule L M := LieRingModule.compLieHom _ ρ
    letI : LieRingModule L (n → R) := LieRingModule.compLieHom _ g
    (lieModuleEquivOfToMatrix ρ g B hg).symm v = B.equivFun.symm v :=
  (rfl)

end TauCeti
