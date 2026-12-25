/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Separating bilinear maps and torsion

A module carrying a map that is linear and separating in its first argument, with values in a
torsion-free module, is itself torsion-free: if $`r` is regular and $`r \cdot x_1 = r \cdot x_2`,
then $`r \cdot B (x_1 - x_2) y = B (r \cdot x_1 - r \cdot x_2) y = 0` forces $`B (x_1 - x_2) y = 0`
for every $`y`, so $`x_1 = x_2`. For instance, an abelian group carrying a nondegenerate integral
bilinear form is torsion-free, hence flat over $`\mathbb{Z}`.

## Main results

* {forward}`LinearMap.SeparatingLeft.isTorsionFree`: a module with a left-separating map, linear in
  its first argument and semilinear in its second, into a torsion-free module is torsion-free.
* {forward}`LinearMap.BilinForm.isTorsionFree_of_pos`: a positive definite form makes the module
  torsion-free.
-/

public section

namespace LinearMap

variable {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [AddCommGroup M] [Module R M]
  [AddCommMonoid N] [Module S N] [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]
  {I : S →+* R}

/-- A module carrying a map that is linear in its first argument, semilinear in its second and
separates points in its first argument, with values in a torsion-free module, is torsion-free. -/
theorem SeparatingLeft.isTorsionFree {B : M →ₗ[R] N →ₛₗ[I] P} (hB : B.SeparatingLeft) :
    Module.IsTorsionFree R M where
  isSMulRegular _ hr x₁ x₂ h := sub_eq_zero.1 <| hB _ fun y ↦ hr.smul_eq_zero_iff_right.1 <| by
    rw [← map_smul₂, smul_sub, sub_eq_zero.2 h, map_zero₂]

end LinearMap

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- *A positive definite form makes the module torsion-free.* If {lean}`∀ x : M, B x x > 0` for
every nonzero $`x`, then the form is left-separating, so the module is torsion-free by
{name}`LinearMap.SeparatingLeft.isTorsionFree`. -/
theorem isTorsionFree_of_pos [LinearOrder R] {B : LinearMap.BilinForm R M}
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) : Module.IsTorsionFree R M :=
  SeparatingLeft.isTorsionFree (B := B) fun x hx ↦ by
    by_contra h
    exact (hpos x h).ne' (hx x)

end LinearMap.BilinForm
