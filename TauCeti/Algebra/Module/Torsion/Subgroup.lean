/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion in additive subgroups

Every additive subgroup $`H` of a $`\mathbb{Z}`-torsion-free abelian group $`G` inherits
$`\mathbb{Z}`-torsion-freeness along {name}`AddSubgroup.subtype` of $`H`
({forward}`AddSubgroup.instIsTorsionFree`), matching {name}`Submodule.instIsTorsionFree`.

If an additive subgroup $`D` contains all the $`n`-torsion of $`A`, then its own $`n`-torsion is
linearly equivalent to the ambient $`n`-torsion over {forward_lean}`ZMod n`, for any module
structures on these groups ({forward}`AddSubgroup.torsionByEquivOfLE`). This includes $`n = 0`.

Every homomorphism from an additive monoid killed by $`n` to an abelian group factors uniquely
through the $`n`-torsion subgroup of the target ({forward}`AddMonoidHom.torsionByEquiv`).
-/

public section

namespace AddSubgroup

/-- An additive subgroup of a torsion-free abelian group is torsion-free over $`\mathbb{Z}`. -/
instance instIsTorsionFree {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (H : AddSubgroup G) : Module.IsTorsionFree ℤ H :=
  H.subtype_injective.moduleIsTorsionFree H.subtype fun _ _ ↦ rfl

/-- If {lean}`D` contains the ambient {lean}`n`-torsion, it has the same {lean}`n`-torsion as the
ambient group. The equivalence respects any supplied {lean}`ZMod n`-module structures, including
when $`n = 0`. -/
noncomputable def torsionByEquivOfLE {A : Type*} [AddCommGroup A] (D : AddSubgroup A)
    (n : ℕ) [Module (ZMod n) A[n]] [Module (ZMod n) D[n]]
    (hD : A[n] ≤ D) : A[n] ≃ₗ[ZMod n] D[n] :=
  let e : A[n] ≃+ D[n] :=
    { toFun := fun x ↦ ⟨⟨x, hD x.property⟩, torsionBy.nsmul_iff.mpr <|
        Subtype.ext (torsionBy.nsmul_iff.mp x.property)⟩
      invFun := fun y ↦ ⟨y.val.val, torsionBy.nsmul_iff.mpr <|
        congrArg Subtype.val (torsionBy.nsmul_iff.mp y.property)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  { e with map_smul' := (e.toAddMonoidHom.toZModLinearMap n).map_smul }

/-- The equivalence with torsion inside a subgroup preserves the underlying ambient element. -/
@[simp↓]
theorem torsionByEquivOfLE_apply_coe {A : Type*} [AddCommGroup A] (D : AddSubgroup A)
    (n : ℕ) [Module (ZMod n) A[n]] [Module (ZMod n) D[n]]
    (hD : A[n] ≤ D) (x : A[n]) : ((D.torsionByEquivOfLE n hD x : D) : A) = x := by
  -- The linear equivalence uses `e`'s forward map, whose two subtype projections recover `x`.
  rfl

/-- The inverse equivalence with torsion inside a subgroup preserves the ambient element. -/
@[simp↓]
theorem torsionByEquivOfLE_symm_apply_coe {A : Type*} [AddCommGroup A] (D : AddSubgroup A)
    (n : ℕ) [Module (ZMod n) A[n]] [Module (ZMod n) D[n]]
    (hD : A[n] ≤ D) (x : D[n]) : ((D.torsionByEquivOfLE n hD).symm x : A) = (x : D) := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (D.torsionByEquivOfLE_apply_coe n hD ((D.torsionByEquivOfLE n hD).symm x)).symm

end AddSubgroup

namespace AddMonoidHom

open scoped AddSubgroup

variable {A B : Type*} [AddMonoid A] [AddCommGroup B] {n : ℕ}

/-- Homomorphisms from a monoid killed by {lean}`n` take values in the {lean}`n`-torsion of the
target. -/
def torsionByEquiv (h : ∀ x : A, n • x = 0) : (A →+ B[n]) ≃ (A →+ B) where
  toFun f := (AddSubgroup.torsionBy B (n : ℤ)).subtype.comp f
  invFun f := f.codRestrict _ fun x ↦ AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← map_nsmul, h, map_zero])
  -- Restriction and inclusion preserve values and change only the membership proof.
  left_inv _ := rfl
  right_inv _ := rfl

variable (h : ∀ x : A, n • x = 0)

/-- Forgetting the torsion condition includes each value into the ambient group. -/
@[simp↓]
theorem torsionByEquiv_apply (f : A →+ B[n]) (x : A) :
    torsionByEquiv h f x = (f x : B) := (rfl)

/-- Restricting the codomain to torsion leaves each underlying value unchanged. -/
@[simp↓]
theorem torsionByEquiv_symm_apply (f : A →+ B) (x : A) :
    ((torsionByEquiv h).symm f x : B) = f x := (rfl)

end AddMonoidHom
