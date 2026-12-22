/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import TauCeti.Order.Hereditary
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct {name}`SMul` instance, order-hereditary nonunital $`\star`-subalgebras, and
$`\operatorname{star}(a) \cdot A \cdot a`

Mathlib defines {name}`NonUnitalStarSubalgebra.instModule` at default priority while leaving the
direct {forward_lean}`SMul R S` instance to {name}`SetLike.smul` at priority $`50`. Consequently,
synthesizing {forward_lean}`SMul R S` directly (as {name}`StarAlgEquiv` does) traverses the module
and action hierarchy instead of resolving on {name}`NonUnitalStarSubalgebra` immediately, which can
time out on operator algebras over submodules. We register
{forward}`NonUnitalStarSubalgebra.instSMul`, defined as {name}`SetLike.smul` applied to $`S`, at
default priority, definitionally equal to the scalar multiplication projected from the module
instance {name}`NonUnitalStarSubalgebra.instModule` of $`S`.

This file also provides lattice closure properties of order heredity ({name}`TauCeti.IsHereditary`)
for {name}`NonUnitalStarSubalgebra`: $`\top` and $`\bot` are hereditary, and the infimum
$`B_1 \sqcap B_2` of two hereditary nonunital $`\star`-subalgebras is hereditary.

Finally, for any element $`a`, the elements $`\operatorname{star}(a) \cdot x \cdot a` form a
nonunital $`\star`-subalgebra {forward}`NonUnitalStarSubalgebra.starMulMul` $`a`, since
$`(\operatorname{star}(a) \cdot x \cdot a) \cdot (\operatorname{star}(a) \cdot y \cdot a) = \operatorname{star}(a) \cdot (x \cdot a \cdot \operatorname{star}(a) \cdot y) \cdot a`.
Its closure in a C⋆-algebra is hereditary, and for a projection $`p` it is the corner $`pAp`.
-/

public section

namespace NonUnitalStarSubalgebra

/-- Direct {lean}`R`-scalar action on the carrier of a {lean}`NonUnitalStarSubalgebra R A`,
definitionally equal to {lean}`S.instModule.toSMul`. -/
instance instSMul {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [Star A] (S : NonUnitalStarSubalgebra R A) : SMul R S :=
  SetLike.smul S

open TauCeti

variable {R A : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]

/-- The top nonunital $`\star`-subalgebra is hereditary. -/
@[simp]
theorem isHereditary_top [LE A] : IsHereditary (⊤ : NonUnitalStarSubalgebra R A) :=
  isHereditary_def.mpr fun _ _ _ _ _ => trivial

/-- The bottom nonunital $`\star`-subalgebra is hereditary in any partially ordered ambient type. -/
@[simp]
theorem isHereditary_bot [PartialOrder A] : IsHereditary (⊥ : NonUnitalStarSubalgebra R A) := by
  rw [isHereditary_def]
  intro a b ha hab hb
  rw [NonUnitalStarAlgebra.mem_bot] at hb ⊢
  exact le_antisymm (hab.trans_eq hb) ha

/-- The intersection of two hereditary nonunital $`\star`-subalgebras is hereditary. -/
theorem isHereditary_inf [LE A] {B₁ B₂ : NonUnitalStarSubalgebra R A}
    (h₁ : IsHereditary B₁) (h₂ : IsHereditary B₂) : IsHereditary (B₁ ⊓ B₂) :=
  isHereditary_def.mpr fun _ _ ha hab hb => ⟨h₁.mem_of_le ha hab hb.1, h₂.mem_of_le ha hab hb.2⟩

section StarMulMul

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [StarRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The nonunital $`\star`-subalgebra $`\operatorname{star}(a) \cdot A \cdot a` of elements
$`\operatorname{star}(a) \cdot x \cdot a`. -/
def starMulMul (a : A) : NonUnitalStarSubalgebra R A where
  carrier := Set.range fun x ↦ star a * x * a
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by simp only [mul_add, add_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * a * star a * y, by simp only [mul_assoc]⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    exact ⟨c • x, by simp only [mul_smul_comm, smul_mul_assoc]⟩
  star_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨star x, by simp [mul_assoc]⟩

variable {a x : A}

/-- Membership in $`\operatorname{star}(a) \cdot A \cdot a`. -/
@[simp]
theorem mem_starMulMul : x ∈ starMulMul (R := R) a ↔ ∃ y, star a * y * a = x :=
  Iff.rfl

/-- The underlying set of $`\operatorname{star}(a) \cdot A \cdot a`. -/
@[simp]
theorem coe_starMulMul (a : A) :
    (starMulMul (R := R) a : Set A) = Set.range fun x ↦ star a * x * a :=
  (rfl)

/-- $`\operatorname{star}(a) \cdot A \cdot a` contains every {lean}`star a * x * a`. -/
theorem star_mul_mul_mem_starMulMul (a x : A) : star a * x * a ∈ starMulMul (R := R) a :=
  ⟨x, rfl⟩

end StarMulMul

end NonUnitalStarSubalgebra
