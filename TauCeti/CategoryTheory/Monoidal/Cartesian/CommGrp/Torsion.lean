/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import scripts.DocRoles

set_option doc.verso true

/-!
# The annihilator of a point of a commutative group object

Let $`C` be a braided cartesian monoidal category, $`G` a commutative group object of $`C`, and let
a semiring $`O` act on $`G` through a ring homomorphism $`\rho` from $`O` to
$`\operatorname{End}(G)` into the endomorphism ring of $`G` in the preadditive category
{name}`CategoryTheory.CommGrp` of $`C`. An element $`a \in O` kills a point $`x` from $`Z` to the
underlying object of $`G` when the composite of $`x` with $`\rho a` is the unit point. The elements
killing $`x` form a left ideal of $`O`, the annihilator $`\operatorname{torsionOf}(\rho, x)` of
$`x`. This is the categorical analogue of Mathlib's
{name (scope := "Mathlib.Algebra.Module.Torsion.Basic")}`Ideal.torsionOf` for an element of a
module. For commutative group schemes over a base $`S`, that is $`C = \operatorname{Over}(S)`, the
point $`x` is a point of $`G` with values in a scheme $`Z` over $`S`.

## Main declarations

* {forward}`RingHom.torsionOf`: the left ideal of the elements of $`O` killing a point of $`G`.
* {forward}`RingHom.comp_mul_asHom`: acting by $`a \cdot b` on a point acts by $`b` and then by
  $`a`.
* {forward}`RingHom.torsionOf_le_torsionOf_comp`: an element killing a point also kills its
  composites.
* {forward}`RingHom.intCast_mem_torsionOf_iff`: an integer kills a point exactly when the point is
  torsion of that order.
-/

public section

open CategoryTheory

open scoped CategoryTheory.MonObj

namespace RingHom

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {G : CommGrp C} {O : Type w} [Semiring O] (ρ : O →+* End G)

/-- Acting through {lean}`ρ` by $`a \cdot b` on a point {lean}`x` of {lean}`G` applies {lean}`ρ b`
to {lean}`x` and then applies {lean}`ρ a` to the result. -/
theorem comp_mul_asHom {Z : C} (x : Z ⟶ G.X) (a b : O) :
    x ≫ (ρ (a * b)).asHom.hom.hom.hom =
      (x ≫ (ρ b).asHom.hom.hom.hom) ≫ (ρ a).asHom.hom.hom.hom := by
  simp [End.mul_asHom]

/-- *The annihilator of a point.* The left ideal of the elements $`a \in O` whose action through
{lean}`ρ` kills the point {lean}`x` of {lean}`G`. -/
def torsionOf {Z : C} (x : Z ⟶ G.X) : Ideal O where
  carrier := {a | x ≫ (ρ a).asHom.hom.hom.hom = 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, End.add_asHom, CommGrp.add_hom_hom_hom,
      MonObj.comp_mul] at ha hb ⊢
    rw [ha, hb, mul_one]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, End.zero_asHom, CommGrp.zero_hom_hom_hom,
      MonObj.comp_one]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [comp_mul_asHom, ha, MonObj.one_comp]

/-- An element {lean}`a` kills the point {lean}`x` exactly when the composite of {lean}`x` with
{lean}`ρ a` is the unit point. -/
@[simp]
theorem mem_torsionOf_iff {Z : C} (x : Z ⟶ G.X) (a : O) :
    a ∈ ρ.torsionOf x ↔ x ≫ (ρ a).asHom.hom.hom.hom = 1 :=
  Iff.rfl

/-- A point killed by $`a` stays killed by $`a` after composition with any morphism. -/
theorem torsionOf_le_torsionOf_comp {Y Z : C} (g : Y ⟶ Z) (x : Z ⟶ G.X) :
    ρ.torsionOf x ≤ ρ.torsionOf (g ≫ x) := fun a ha ↦ by
  rw [mem_torsionOf_iff, Category.assoc, (mem_torsionOf_iff ρ x a).1 ha, MonObj.comp_one]

section Ring

variable {R : Type w} [Ring R] (σ : R →+* End G)

/-- An integer {lean}`n` kills a point of {lean}`G`, acting through {lean}`σ`, exactly when the
point is {lean}`n`-torsion. It takes precedence over {name}`RingHom.mem_torsionOf_iff`, which would
leave the composite with multiplication by {lean}`n`. -/
@[simp high]
theorem intCast_mem_torsionOf_iff {Z : C} (x : Z ⟶ G.X) (n : ℤ) :
    (n : R) ∈ σ.torsionOf x ↔ x ^ n = 1 := by
  rw [mem_torsionOf_iff, map_intCast, CommGrp.intCast_hom_hom_hom, GrpObj.comp_zpow,
    Category.comp_id]

end Ring

end RingHom
