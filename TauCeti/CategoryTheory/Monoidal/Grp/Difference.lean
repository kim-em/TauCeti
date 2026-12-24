/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import scripts.DocRoles

set_option doc.verso true

/-!
# The difference of a morphism to a group object

Let $`G` be a group object in a cartesian monoidal category $`C` and $`X` an object of $`C`. The
*difference* of a morphism $`a : X \longrightarrow G` is the morphism
$`X \otimes X \longrightarrow G`, $`(x, y) \mapsto a y / a x`, in Mathlib's multiplicative notation
for the group of points $`T \longrightarrow G`. It vanishes on the diagonal, is inverted by swapping
the factors, satisfies the cocycle relation $`d(y, z) \cdot d(x, y) = d(x, z)`, and is unchanged
when $`a` is right-translated by a global point. None of this needs $`G` to be commutative.

For a curve $`X` over a base $`S` with a degree-one point and Abel map $`a : X \longrightarrow J` to
its relative Jacobian, working in {name}`CategoryTheory.Over` $`S` (where $`\otimes` is the fibre
product over $`S`), the difference of $`a` is the curve difference $`j(x, y) = [y] - [x]`. Since
every statement here is an equality of morphisms, it holds on points with values in every
$`S`-scheme, nonreduced ones included.

Restricting the difference to the slice $`\{x_0\} \otimes X` at a global point $`x_0` gives the
*pointed translate* $`x \mapsto a x / a x_0` of $`a`, which sends $`x_0` to the identity. For a
scheme with a rational point and a morphism to an abelian variety, this is the normalization
$`x \mapsto a(x) - a(x_0)` through which the morphism factors through an Albanese morphism.

The difference commutes with a monoidal, equivalently finite-product-preserving, functor
$`F : C \to D` (for instance base change along $`S' \longrightarrow S`) through the product
comparison map {name}`CategoryTheory.CartesianMonoidalCategory.prodComparison`, with $`F(G)`
carrying the image group structure.

## Main definitions

* {forward}`TauCeti.GrpObj.difference` $`a`: the morphism $`(x, y) \mapsto a y / a x`.
* {forward}`TauCeti.GrpObj.pointedTranslate` x₀ a: the morphism $`x \mapsto a x / a x_0`.

## Main results

* {forward}`TauCeti.GrpObj.lift_comp_difference`: the difference on points with values in an object.
* {forward}`TauCeti.GrpObj.lift_comp_difference_mul_lift_comp_difference`: the cocycle relation.
* {forward}`TauCeti.GrpObj.difference_mul_toUnit_comp`: the difference does not see right
  translation by a global point.
* {forward}`TauCeti.GrpObj.map_difference`: compatibility with monoidal functors.
* {forward}`TauCeti.GrpObj.comp_pointedTranslate_eq_one`: the pointed translate sends $`x_0` to the
  identity.
* {forward}`TauCeti.GrpObj.pointedTranslate_pointedTranslate`: translating again at another global
  point $`x_1` is translating at $`x_1`.

## References

* V. Dimitrov, Z. Gao, P. Habegger, _Uniformity in Mordell–Lang for curves_, Ann. of Math. 194
  (2021), arXiv:2001.10276v3, §6.1, equation (6.3).
* X. Yuan, _Arithmetic bigness and a uniform Bogomolov-type result_, arXiv:2108.05625v4, §2.2.1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.GrpObj

universe v v' u u'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {X G : C} [GrpObj G]

/-- The *difference* of a morphism $`a : X \longrightarrow G` to a group object: the morphism
$`X \otimes X \longrightarrow G` sending a pair of points $`(x, y)` to $`a(y) / a(x)`
({forward}`lift_comp_difference`). -/
noncomputable def difference (a : X ⟶ G) : X ⊗ X ⟶ G :=
  snd X X ≫ a / fst X X ≫ a

theorem difference_def (a : X ⟶ G) : difference a = snd X X ≫ a / fst X X ≫ a :=
  (rfl)

/-- The difference of {lean}`a` sends a pair of points $`(x, y)` to $`a(y) / a(x)`. -/
@[reassoc (attr := simp)]
theorem lift_comp_difference {T : C} (x y : T ⟶ X) (a : X ⟶ G) :
    lift x y ≫ difference a = y ≫ a / x ≫ a := by
  simp [difference_def, GrpObj.comp_div]

/-- The difference vanishes on the diagonal. -/
theorem lift_self_comp_difference {T : C} (x : T ⟶ X) (a : X ⟶ G) :
    lift x x ≫ difference a = 1 := by
  simp

/-- Swapping the two points inverts the difference. -/
theorem lift_comp_difference_swap {T : C} (x y : T ⟶ X) (a : X ⟶ G) :
    lift y x ≫ difference a = (lift x y ≫ difference a)⁻¹ := by
  simp

/-- The *cocycle relation* of the difference, $`d(y, z) \cdot d(x, y) = d(x, z)`. The order of the
factors matters when {lean}`G` is not commutative. -/
theorem lift_comp_difference_mul_lift_comp_difference {T : C} (x y z : T ⟶ X) (a : X ⟶ G) :
    (lift y z ≫ difference a) * (lift x y ≫ difference a) = lift x z ≫ difference a := by
  simp

/-- Right-translating {lean}`a` by a global point {lean}`c` of {lean}`G` does not change its
difference. -/
@[simp]
theorem difference_mul_toUnit_comp (a : X ⟶ G) (c : 𝟙_ C ⟶ G) :
    difference (a * (toUnit X ≫ c)) = difference a := by
  simp [difference_def, MonObj.comp_mul, mul_div_mul_right_eq_div]

/-- Composing {lean}`a` with a homomorphism of group objects composes its difference. -/
theorem difference_comp {H : C} [GrpObj H] (a : X ⟶ G) (f : G ⟶ H) [IsMonHom f] :
    difference (a ≫ f) = difference a ≫ f := by
  simp [difference_def, GrpObj.div_comp]

/-- Precomposing {lean}`a` with $`g : Y \longrightarrow X` precomposes its difference with
$`g \otimes g`. -/
theorem tensorHom_comp_difference {Y : C} (g : Y ⟶ X) (a : X ⟶ G) :
    (g ⊗ₘ g) ≫ difference a = difference (g ≫ a) := by
  simp [difference_def, GrpObj.comp_div]

open scoped CategoryTheory.Obj in
/-- A monoidal functor sends the difference of {lean}`a` to the difference of {lean}`F.map a`
through the product comparison map, where {lean}`F.obj G` carries the image group structure. -/
theorem map_difference {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] (a : X ⟶ G) :
    F.map (difference a) = prodComparison F X X ≫ difference (F.map a) := by
  simp only [difference_def, div_eq_mul_inv, Functor.map_mul, Functor.map_inv', F.map_comp,
    MonObj.comp_mul, GrpObj.comp_inv, CartesianMonoidalCategory.prodComparison_fst_assoc,
    CartesianMonoidalCategory.prodComparison_snd_assoc]

/-! ### The translate by the value at a global point -/

section PointedTranslate

variable (x₀ : 𝟙_ C ⟶ X)

/-- The *pointed translate* of $`a : X \longrightarrow G` at a global point
$`x_0 : 𝟙_C \longrightarrow X`: the slice of the difference of {lean}`a` at {lean}`x₀`, the morphism
$`x \mapsto a x / a x_0` ({forward}`pointedTranslate_eq_div`). It sends {lean}`x₀` to the identity
({forward}`comp_pointedTranslate_eq_one`). -/
noncomputable def pointedTranslate (a : X ⟶ G) : X ⟶ G :=
  lift (toUnit X ≫ x₀) (𝟙 X) ≫ difference a

/-- The pointed translate of {lean}`a` at {lean}`x₀` is the difference of {lean}`a` on the slice
$`\{x_0\} \otimes X`. -/
theorem pointedTranslate_def (a : X ⟶ G) :
    pointedTranslate x₀ a = lift (toUnit X ≫ x₀) (𝟙 X) ≫ difference a :=
  (rfl)

/-- The pointed translate of {lean}`a` at {lean}`x₀` is {lean}`a` divided by the constant point
$`a x_0`. -/
theorem pointedTranslate_eq_div (a : X ⟶ G) :
    pointedTranslate x₀ a = a / (toUnit X ≫ x₀ ≫ a) := by
  simp [pointedTranslate_def]

/-- The pointed translate at {lean}`x₀` sends {lean}`x₀` to the identity. -/
@[reassoc (attr := simp)]
theorem comp_pointedTranslate_eq_one (a : X ⟶ G) : x₀ ≫ pointedTranslate x₀ a = η[G] := by
  rw [pointedTranslate_eq_div, GrpObj.comp_div, ← Category.assoc x₀, comp_toUnit, toUnit_unit,
    Category.id_comp, div_self', Hom.one_def, toUnit_unit, Category.id_comp]

variable {x₀} in
/-- A morphism sending {lean}`x₀` to the identity is its own pointed translate. -/
@[simp]
theorem pointedTranslate_eq_self {a : X ⟶ G} (ha : x₀ ≫ a = η[G]) : pointedTranslate x₀ a = a := by
  rw [pointedTranslate_eq_div, ha, ← Hom.one_def, div_one]

/-- Composing {lean}`a` with a homomorphism of group objects composes its pointed translate. -/
theorem pointedTranslate_comp {H : C} [GrpObj H] (a : X ⟶ G) (f : G ⟶ H) [IsMonHom f] :
    pointedTranslate x₀ (a ≫ f) = pointedTranslate x₀ a ≫ f := by
  rw [pointedTranslate_def, pointedTranslate_def, difference_comp, Category.assoc]

/-- Translating at {lean}`x₁` after translating at {lean}`x₀` is translating at {lean}`x₁`: the two
translates differ by a constant point, which the second translation removes. -/
@[simp]
theorem pointedTranslate_pointedTranslate (x₁ : 𝟙_ C ⟶ X) (a : X ⟶ G) :
    pointedTranslate x₁ (pointedTranslate x₀ a) = pointedTranslate x₁ a := by
  have h : x₁ ≫ toUnit X = 𝟙 _ := by rw [comp_toUnit, toUnit_unit]
  simp only [pointedTranslate_eq_div, GrpObj.comp_div, ← Category.assoc x₁, h, Category.id_comp]
  rw [div_div_div_cancel_right]

end PointedTranslate

end TauCeti.GrpObj
