/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Algebra.Star.StarAlgHom
public import TauCeti.Algebra.Ring.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Corner unitization of non-unital $`\star`-algebra homomorphisms as $`\star`-monoid homomorphisms

Given a possibly non-unital $`\star`-algebra homomorphism $`\rho` (a {name}`NonUnitalStarAlgHom`
over $`R`) from a unital $`\star`-semiring $`A` into a unital $`\star`-ring $`B`, the image
$`\rho 1` is an idempotent self-adjoint element and $`a \mapsto \rho a + (1 - \rho 1)` extends
$`\rho` by the identity on the complementary corner $`1 - \rho 1` to a {name}`StarMonoidHom`
from $`A` to $`B` ({forward}`NonUnitalStarAlgHom.unitizeStarMonoidHom`), built on
{name}`MulHom.unitize`. Composing with the induced map on unitary groups pushes unitaries of $`A`
to unitaries of $`B` whose conjugation action on $`\rho b` sends $`\rho b` to
$`\rho(u \cdot b \cdot \operatorname{star}(u))`
({forward}`NonUnitalStarAlgHom.unitizeStarMonoidHom_mul_apply_mul_star`).

## Main definitions and results

* {forward}`NonUnitalStarAlgHom.unitizeStarMonoidHom`: the $`\star`-monoid homomorphism
  $`a \mapsto \rho a + (1 - \rho 1)`.
* {forward}`NonUnitalStarAlgHom.toMonoidHom_unitizeStarMonoidHom`: forgetting {name}`star`
  identifies $`\rho`'s {forward}`NonUnitalStarAlgHom.unitizeStarMonoidHom` with
  {name}`MulHom.unitize`.
* {forward}`NonUnitalStarAlgHom.unitizeStarMonoidHom_mul_apply` and
  {forward}`NonUnitalStarAlgHom.apply_mul_unitizeStarMonoidHom`: absorption against $`\rho b` on
  either side.
* {forward}`NonUnitalStarAlgHom.unitizeStarMonoidHom_mul_apply_mul_star`: conjugation of $`\rho b`
  by $`\rho`'s {forward}`NonUnitalStarAlgHom.unitizeStarMonoidHom` applied to $`a` equals
  $`\rho(a \cdot b \cdot \operatorname{star}(a))`.

## References

* M. Rørdam, _Classification of Nuclear C⋆-Algebras_, Encyclopaedia of Mathematical Sciences 126,
  Springer (2002), §2.1.
-/

public section

namespace NonUnitalStarAlgHom

variable {R A B : Type*} [Monoid R]
  [Semiring A] [DistribMulAction R A] [StarMul A]
  [Ring B] [DistribMulAction R B] [StarRing B]

/-- Extend a possibly non-unital $`\star`-algebra homomorphism {lean}`ρ : A →⋆ₙₐ[R] B` between
unital $`\star`-rings to a {name}`StarMonoidHom` {lean}`A →⋆* B` via
$`a \mapsto \rho a + (1 - \rho 1)`, acting as the identity on the complementary corner
{lean}`1 - ρ 1` so that the induced map on unitary groups sends unitaries of {lean}`A` to unitaries
of {lean}`B`. -/
def unitizeStarMonoidHom (ρ : A →⋆ₙₐ[R] B) : A →⋆* B where
  toMonoidHom := MulHom.unitize (ρ : A →ₙ* B)
  map_star' a := by
    simp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MulHom.unitize_apply, MulHom.coe_coe,
      star_add, star_sub, star_one, ← map_star]

/-- Forgetting {name}`star` identifies {lean}`ρ.unitizeStarMonoidHom` with {name}`MulHom.unitize`.
-/
@[simp]
theorem toMonoidHom_unitizeStarMonoidHom (ρ : A →⋆ₙₐ[R] B) :
    ρ.unitizeStarMonoidHom.toMonoidHom = MulHom.unitize (ρ : A →ₙ* B) := by
  rfl

/-- Explicit formula {lean}`ρ.unitizeStarMonoidHom a = ρ a + (1 - ρ 1)`. -/
theorem unitizeStarMonoidHom_apply (ρ : A →⋆ₙₐ[R] B) (a : A) :
    ρ.unitizeStarMonoidHom a = ρ a + (1 - ρ 1) := by
  rw [← StarMonoidHom.coe_toMonoidHom, toMonoidHom_unitizeStarMonoidHom, MulHom.unitize_apply]
  simp only [MulHom.coe_coe]

/-- When {lean}`ρ 1 = 1`, {lean}`ρ.unitizeStarMonoidHom` agrees pointwise with {lean}`ρ`. -/
theorem unitizeStarMonoidHom_apply_of_map_one {ρ : A →⋆ₙₐ[R] B} (hρ : ρ 1 = 1) (a : A) :
    ρ.unitizeStarMonoidHom a = ρ a := by
  rw [unitizeStarMonoidHom_apply, hρ, sub_self, add_zero]

/-- Left multiplication by {lean}`ρ.unitizeStarMonoidHom a` on {lean}`ρ b` drops the complementary
corner {lean}`1 - ρ 1`. -/
@[simp]
theorem unitizeStarMonoidHom_mul_apply (ρ : A →⋆ₙₐ[R] B) (a b : A) :
    ρ.unitizeStarMonoidHom a * ρ b = ρ (a * b) := by
  rw [unitizeStarMonoidHom_apply, add_mul, TauCeti.one_sub_map_one_mul_apply, add_zero, ← map_mul]

/-- Right multiplication by {lean}`ρ.unitizeStarMonoidHom b` on {lean}`ρ a` drops the complementary
corner {lean}`1 - ρ 1`. -/
@[simp]
theorem apply_mul_unitizeStarMonoidHom (ρ : A →⋆ₙₐ[R] B) (a b : A) :
    ρ a * ρ.unitizeStarMonoidHom b = ρ (a * b) := by
  rw [unitizeStarMonoidHom_apply, mul_add, TauCeti.apply_mul_one_sub_map_one, add_zero, ← map_mul]

/-- Conjugating {lean}`ρ b` by {lean}`ρ.unitizeStarMonoidHom a` coincides with applying {lean}`ρ` to
{lean}`a * b * star a`.
-/
theorem unitizeStarMonoidHom_mul_apply_mul_star (ρ : A →⋆ₙₐ[R] B) (a b : A) :
    ρ.unitizeStarMonoidHom a * ρ b * star (ρ.unitizeStarMonoidHom a) = ρ (a * b * star a) := by
  rw [unitizeStarMonoidHom_mul_apply, ← map_star, apply_mul_unitizeStarMonoidHom, mul_assoc]

end NonUnitalStarAlgHom
