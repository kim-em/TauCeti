/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import scripts.DocRoles

set_option doc.verso true

/-!
# A coset in a group object, with a point, is a group object

Let $`A` be a group object of a cartesian monoidal category $`C` and $`i : X \longrightarrow A` a
monomorphism whose image is stable under $`(x, y, z) \mapsto x \cdot y^{-1} \cdot z` on $`T`-points,
for every $`T`. A point $`a` of $`X` turns $`X` into a group, with unit $`a` and product
$`(x, y) \mapsto x \cdot a^{-1} \cdot y` computed in $`A`: right translation by $`a^{-1}` identifies
$`X` with a subgroup of $`A`, so that $`X` is a coset of that subgroup in the sense of the functor
of points.

The construction is made after a change of category. For an adjunction
$`\operatorname{adj} : L \dashv R` between $`D` and $`C` and a point
$`a : L(\mathbb{1}_D) \longrightarrow X`, the object $`R(X)` of $`D` is a group object
({forward}`CategoryTheory.Adjunction.grpObjOfPointedCoset`): its $`T`-points are the maps
$`L(T) \longrightarrow X`, which right translation by the inverse of $`a` identifies with a subgroup
of the group of maps $`L(T) \longrightarrow A` ({forward}`TauCeti.GrpObj.translateSubgroup`). The
group structure is Mathlib's {name}`CategoryTheory.GrpObj.ofRepresentableBy`, applied to the
presheaf of these subgroups. For schemes, $`L` is the functor that regards a scheme over $`S'` as a
scheme over $`S` along $`S' \longrightarrow S` and $`R` is base change: such an $`X` in a group
scheme over $`S` becomes a group scheme after base change to $`S'` as soon as it has a point with
values in $`S'`. The case $`L = R = \operatorname{Id}_C` is the statement of the first paragraph.

## Main definitions

* {forward}`TauCeti.GrpObj.translateSubgroup`: the subgroup of $`L(T) \longrightarrow A` of the
  right translates by the inverse of $`a` of the $`L(T)`-points of $`X`.
* {forward}`TauCeti.GrpObj.translatePresheaf`: these subgroups as a presheaf of groups on $`D`.
* {forward}`CategoryTheory.Adjunction.translatePresheafRepresentableBy`: the underlying presheaf of
  sets (the composite of {forward}`TauCeti.GrpObj.translatePresheaf` with the forgetful functor
  {name}`CategoryTheory.forget`) is represented by $`R(X)`.
* {forward}`CategoryTheory.Adjunction.grpObjOfPointedCoset`: the resulting structure of a group
  object on $`R(X)`, given by {name}`CategoryTheory.GrpObj.ofRepresentableBy`.
* {forward}`CategoryTheory.Adjunction.grpObjOfPointedCoset.homMulEquiv`: the group of $`T`-points of
  $`R(X)` is isomorphic to
  {forward (full := TauCeti.GrpObj.translateSubgroup)}`translateSubgroup`.

## Main results

* {forward}`CategoryTheory.Adjunction.grpObjOfPointedCoset.homEquiv_symm_one`,
  {forward}`CategoryTheory.Adjunction.grpObjOfPointedCoset.homEquiv_symm_mul_comp`,
  {forward}`CategoryTheory.Adjunction.grpObjOfPointedCoset.homEquiv_symm_inv_comp`: the unit of this
  group is $`a`, its product is $`(x, y) \mapsto x \cdot a^{-1} \cdot y` and its inverse is
  $`x \mapsto a \cdot x^{-1} \cdot a`.

## References

* R. Baer, _Zur Einführung des Scharbegriffs_, J. Reine Angew. Math. 160 (1929), pp. 199–207, for
  the operation $`(x, y, z) \mapsto x \cdot y^{-1} \cdot z` on a coset and the group that a point
  makes of it.
* Mathlib's {name}`CategoryTheory.GrpObj.ofRepresentableBy` (with
  {name (full := CategoryTheory.MonObj.ofRepresentableBy)}`MonObj.ofRepresentableBy`), which
  supplies the group structure on $`R(X)` and its unit and product.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
  {A X : C} [GrpObj A] {i : X ⟶ A}
  (hi : ∀ ⦃T : C⦄ (x y z : T ⟶ X), ∃ w : T ⟶ X, w ≫ i = x ≫ i * (y ≫ i)⁻¹ * z ≫ i)
  (a : L.obj (𝟙_ D) ⟶ X)

namespace TauCeti.GrpObj

include hi in
/-- For $`i : X \longrightarrow A` with image stable under
$`(x, y, z) \mapsto x \cdot y^{-1} \cdot z` and a point {lean}`a` of {lean}`X`, the right translates
by the inverse of {lean}`a` of the {lean}`L.obj T`-points of {lean}`X` form a subgroup of the group
of {lean}`L.obj T`-points of {lean}`A`. -/
def translateSubgroup (T : D) : Subgroup (L.obj T ⟶ A) where
  carrier := Set.range fun x : L.obj T ⟶ X ↦ x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := hi x (L.map (toUnit T) ≫ a) y
    exact ⟨w, by simp [hw, _root_.mul_assoc]⟩
  one_mem' := ⟨L.map (toUnit T) ≫ a, by simp⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := hi (L.map (toUnit T) ≫ a) x (L.map (toUnit T) ≫ a)
    exact ⟨w, by simp [hw, _root_.mul_assoc]⟩

/-- An {lean}`L.obj T`-point of {lean}`A` is in {name}`translateSubgroup` exactly when it is the
right translate by the inverse of {lean}`a` of an {lean}`L.obj T`-point of {lean}`X`. -/
@[simp]
theorem mem_translateSubgroup_iff {T : D} {g : L.obj T ⟶ A} :
    g ∈ translateSubgroup hi a T ↔
      ∃ x : L.obj T ⟶ X, x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹ = g :=
  Iff.rfl

/-- Right translation by the inverse of {lean}`a` commutes with precomposition: for
$`f : T' \longrightarrow T` and {lean}`x : L.obj T ⟶ X`, the translate of {lean}`x` precomposed with
{lean}`L.map f` is the translate of {lean}`L.map f ≫ x`. -/
theorem map_comp_comp_mul_inv {T T' : D} (f : T' ⟶ T) (x : L.obj T ⟶ X) :
    L.map f ≫ (x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹) =
      (L.map f ≫ x) ≫ i * (L.map (toUnit T') ≫ a ≫ i)⁻¹ := by
  rw [comp_mul, GrpObj.comp_inv, ← L.map_comp_assoc, comp_toUnit, Category.assoc]

/-- The subgroups {lean}`translateSubgroup hi a` evaluated at $`T` as a presheaf of groups in $`T`,
with precomposition as restriction maps. Its body is exposed: the groups of sections are
{name}`translateSubgroup`, which {forward}`Adjunction.translatePresheafRepresentableBy` and the
restriction lemma {forward}`coe_translatePresheaf_map_apply` state in their types. -/
@[expose]
def translatePresheaf : Dᵒᵖ ⥤ GrpCat.{v₁} where
  obj T := GrpCat.of (translateSubgroup hi a T.unop)
  map {T T'} g := GrpCat.ofHom
    { toFun y := ⟨L.map g.unop ≫ y.val, by
        obtain ⟨_, x, rfl⟩ := y
        exact ⟨L.map g.unop ≫ x, (map_comp_comp_mul_inv a g.unop x).symm⟩⟩
      map_one' := Subtype.ext (comp_one _)
      map_mul' y z := Subtype.ext (comp_mul _ _ _) }
  map_id T := by
    ext y
    simp
  map_comp f g := by
    ext y
    simp

/-- The restriction maps of {name}`translatePresheaf` are precomposition. -/
@[simp]
theorem coe_translatePresheaf_map_apply {T T' : Dᵒᵖ} (g : T ⟶ T')
    (y : translateSubgroup hi a T.unop) :
    Subtype.val (α := L.obj T'.unop ⟶ A) ((translatePresheaf hi a).map g y) =
      L.map g.unop ≫ (y : L.obj T.unop ⟶ A) :=
  (rfl)

variable [Mono i]

/-- Right translation by the inverse of {lean}`a`, as a bijection from the {lean}`L.obj T`-points of
{lean}`X` to {lean}`translateSubgroup hi a T`. -/
noncomputable def translateEquiv (T : D) : (L.obj T ⟶ X) ≃ translateSubgroup hi a T :=
  Equiv.ofInjective (fun x ↦ x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹)
    fun _ _ h ↦ (cancel_mono i).1 (mul_right_cancel h)

/-- {name}`translateEquiv` is right translation by the inverse of {lean}`a`, composed with
{lean}`i`. -/
@[simp]
theorem coe_translateEquiv_apply (T : D) (x : L.obj T ⟶ X) :
    (translateEquiv hi a T x : L.obj T ⟶ A) = x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹ :=
  (rfl)

end TauCeti.GrpObj

namespace CategoryTheory.Adjunction

open TauCeti.GrpObj

variable [Mono i]

/-- The underlying presheaf of sets {lean}`translatePresheaf hi a ⋙ forget _` on {lean}`D` is
represented by {lean}`R.obj X`: a map $`T \longrightarrow R(X)` corresponds to a map
$`L(T) \longrightarrow X` by the adjunction, and that to its right translate by the inverse of
{lean}`a`. The group structure on {lean}`R.obj X` that this induces is
{forward}`CategoryTheory.Adjunction.grpObjOfPointedCoset`. -/
noncomputable def translatePresheafRepresentableBy :
    (translatePresheaf hi a ⋙ forget _).RepresentableBy (R.obj X) where
  homEquiv {T} := (adj.homEquiv T X).symm.trans (translateEquiv hi a T)
  homEquiv_comp {T T'} g f := Subtype.ext <| by
    -- Both sides lie in `(translatePresheaf hi a ⋙ forget _).obj (op T)`, which is the subgroup
    -- `translateSubgroup hi a T` only after unfolding, so `simp` cannot apply `Equiv.trans_apply`
    -- or `coe_translatePresheaf_map_apply` there. `change` states the equation on the underlying
    -- maps `L.obj T ⟶ A`, by the definitions of `homEquiv` and of the restriction maps, which are
    -- also the statements of `coe_translateEquiv_apply` and `coe_translatePresheaf_map_apply`.
    change (adj.homEquiv T X).symm (g ≫ f) ≫ i * _ =
      L.map g ≫ ((adj.homEquiv T' X).symm f ≫ i * _)
    rw [Adjunction.homEquiv_naturality_left_symm, map_comp_comp_mul_inv]

/-- *A coset with a point is a group.* Let {lean}`A` be a group object of {lean}`C`,
$`i : X \longrightarrow A` a monomorphism whose image is stable under
$`(x, y, z) \mapsto x \cdot y^{-1} \cdot z` on $`T`-points for every $`T`, {lean}`adj : L ⊣ R` an
adjunction between {lean}`D` and {lean}`C`, and {lean}`a : L.obj (𝟙_ D) ⟶ X` a point. Then
{lean}`R.obj X` is a group object of {lean}`D`: the product of two points is
$`x \cdot a^{-1} \cdot y`, computed in {lean}`A`. -/
@[instance_reducible]
noncomputable def grpObjOfPointedCoset : GrpObj (R.obj X) :=
  .ofRepresentableBy _ (translatePresheaf hi a) (adj.translatePresheafRepresentableBy hi a)

namespace grpObjOfPointedCoset

/-- For the group structure {name}`grpObjOfPointedCoset`, the {lean}`T`-points of {lean}`R.obj X`
form a group isomorphic to {lean}`translateSubgroup hi a T`: a map {lean}`T ⟶ R.obj X` goes to the
right translate by the inverse of {lean}`a` of the corresponding map {lean}`L.obj T ⟶ X`. -/
noncomputable def homMulEquiv (T : D) :
    letI := adj.grpObjOfPointedCoset hi a
    (T ⟶ R.obj X) ≃* translateSubgroup hi a T :=
  (adj.translatePresheafRepresentableBy hi a).homMulEquiv T

/-- {name}`homMulEquiv` sends a map {lean}`T ⟶ R.obj X` to the right translate by the inverse of
{lean}`a` of the corresponding map {lean}`L.obj T ⟶ X`. -/
@[simp]
theorem coe_homMulEquiv_apply {T : D} (x : T ⟶ R.obj X) :
    letI := adj.grpObjOfPointedCoset hi a
    (homMulEquiv adj hi a T x : L.obj T ⟶ A) =
      (adj.homEquiv T X).symm x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹ := by
  -- `homMulEquiv` is the representing bijection (`Functor.RepresentableBy.homMulEquiv_apply`),
  -- which for `translatePresheafRepresentableBy` is by definition the adjunction followed by
  -- `translateEquiv`, whose value is given by `coe_translateEquiv_apply`.
  exact (congrArg Subtype.val (Functor.RepresentableBy.homMulEquiv_apply _ x)).trans
    (coe_translateEquiv_apply hi a T _)

/-- The unit of the group {lean}`R.obj X` is the point {lean}`a`: a unit map {lean}`T ⟶ R.obj X`
corresponds by the adjunction to the constant map {lean}`L.obj T ⟶ X` with value {lean}`a`. -/
@[simp]
theorem homEquiv_symm_one (T : D) :
    letI := adj.grpObjOfPointedCoset hi a
    (adj.homEquiv T X).symm (1 : T ⟶ R.obj X) = L.map (toUnit T) ≫ a := by
  let := adj.grpObjOfPointedCoset hi a
  have h := congrArg Subtype.val (map_one (homMulEquiv adj hi a T))
  rw [coe_homMulEquiv_apply, OneMemClass.coe_one, mul_inv_eq_one] at h
  exact (cancel_mono i).1 (h.trans (Category.assoc _ _ _).symm)

/-- The product of the group {lean}`R.obj X` is $`(x, y) \mapsto x \cdot a^{-1} \cdot y`, computed
in {lean}`A`: for maps $`x, y : T \longrightarrow R(X)`, with $`x'` and $`y'` the corresponding maps
{lean}`L.obj T ⟶ X`, the product $`x \cdot y` corresponds to the map whose composition with
{lean}`i` is $`x' \cdot a^{-1} \cdot y'`. -/
@[simp]
theorem homEquiv_symm_mul_comp {T : D} (x y : T ⟶ R.obj X) :
    letI := adj.grpObjOfPointedCoset hi a
    (adj.homEquiv T X).symm (x * y) ≫ i = (adj.homEquiv T X).symm x ≫ i *
      (L.map (toUnit T) ≫ a ≫ i)⁻¹ * (adj.homEquiv T X).symm y ≫ i := by
  let := adj.grpObjOfPointedCoset hi a
  have h := congrArg Subtype.val (map_mul (homMulEquiv adj hi a T) x y)
  rwa [Subgroup.coe_mul, coe_homMulEquiv_apply, coe_homMulEquiv_apply, coe_homMulEquiv_apply,
    ← _root_.mul_assoc, mul_left_inj] at h

/-- The inverse of the group {lean}`R.obj X` is $`x \mapsto a \cdot x^{-1} \cdot a`, computed in
{lean}`A`: for a map {lean}`x : T ⟶ R.obj X`, with $`x'` the corresponding map {lean}`L.obj T ⟶ X`,
the inverse $`x^{-1}` corresponds to the map whose composition with {lean}`i` is
$`a \cdot x'^{-1} \cdot a`. -/
@[simp]
theorem homEquiv_symm_inv_comp {T : D} (x : T ⟶ R.obj X) :
    letI := adj.grpObjOfPointedCoset hi a
    (adj.homEquiv T X).symm x⁻¹ ≫ i = (L.map (toUnit T) ≫ a ≫ i) *
      ((adj.homEquiv T X).symm x ≫ i)⁻¹ * (L.map (toUnit T) ≫ a ≫ i) := by
  let := adj.grpObjOfPointedCoset hi a
  have h := congrArg Subtype.val (map_inv (homMulEquiv adj hi a T) x)
  rwa [Subgroup.coe_inv, coe_homMulEquiv_apply, coe_homMulEquiv_apply, _root_.mul_inv_rev,
    _root_.inv_inv, mul_inv_eq_iff_eq_mul] at h

end grpObjOfPointedCoset

end CategoryTheory.Adjunction
