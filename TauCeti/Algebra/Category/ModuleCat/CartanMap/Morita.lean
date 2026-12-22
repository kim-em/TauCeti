/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Morita.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.Equivalence
public import TauCeti.CategoryTheory.Adjunction.Additive
import scripts.DocRoles

set_option doc.verso true

/-!
# Morita invariance of $`K_0(\operatorname{proj}(A))`, $`G_0(\operatorname{mod}(A))` and the Cartan
map

An equivalence of categories $`e : \operatorname{ModuleCat}(A) \simeq \operatorname{ModuleCat}(B)`
between the module categories of two rings -- for instance the underlying equivalence of a Morita
equivalence -- preserves and reflects finite generation and projectivity, and it is exact. It
therefore restricts to exact equivalences between the finitely generated modules and between the
finitely generated projective modules over the two rings, and on Grothendieck groups it induces
isomorphisms

```
K₀(proj A) ≃ K₀(proj B),   G₀(mod A) ≃ G₀(mod B),
```

both sending the class of a module $`M` to the class of its image under the functor of $`e`. The
square they form with the two Cartan maps commutes, so the Cartan map of $`A` is an isomorphism if
and only if that of $`B` is. In particular, for Morita equivalent algebras $`A` and $`B` in
Mathlib's sense ({name}`IsMoritaEquivalent` $`R` $`A` $`B`), the groups
$`K_0(\operatorname{proj}(A))` and $`G_0(\operatorname{mod}(A))` and the bijectivity of the Cartan
map are Morita invariants.

For the equivalence {name}`ModuleCat.restrictScalarsEquivalenceOfRingEquiv` $`e` induced by a ring
isomorphism $`e`, the induced maps send the class of a module to the class of the same module with
scalars restricted along $`e`; their functoriality in $`e` is proved in
{module -checked}`TauCeti.Algebra.Category.ModuleCat.CartanMap.RingEquiv`.

The API is dot notation on the equivalence: use
{forward}`CategoryTheory.Equivalence.finiteModulesK0Equiv` of $`e`,
{forward}`CategoryTheory.Equivalence.finiteProjectiveModulesK0Equiv` of $`e` and
{forward}`CategoryTheory.Equivalence.cartanMap_bijective_iff` of $`e`. The two rings may live in
different universes; only the Morita corollaries put them in one, as Mathlib's
{name}`MoritaEquivalence` does.

## Main definitions

* {forward}`CategoryTheory.Equivalence.finiteModulesEquivalence` and
  {forward}`CategoryTheory.Equivalence.finiteProjectiveModulesEquivalence`: the restrictions of an
  equivalence of module categories to the finitely generated, respectively finitely generated
  projective, modules over the two rings.
* {forward}`CategoryTheory.Equivalence.finiteModulesK0Equiv` and
  {forward}`CategoryTheory.Equivalence.finiteProjectiveModulesK0Equiv`: the induced isomorphisms
  $`G_0(\operatorname{mod}(A)) \simeq_{+} G_0(\operatorname{mod}(B))` and
  $`K_0(\operatorname{proj}(A)) \simeq_{+} K_0(\operatorname{proj}(B))`.

## Main results

* {forward}`CategoryTheory.Equivalence.finiteProjectiveModules_inverseImage`: an equivalence of
  module categories pulls the finitely generated projective modules back to the finitely generated
  projective modules.
* {forward}`CategoryTheory.Equivalence.cartanMap_comp_finiteProjectiveModulesK0Equiv` and
  {forward}`CategoryTheory.Equivalence.cartanMap_finiteProjectiveModulesK0Equiv`: the Cartan maps of
  $`A` and $`B` commute with the two induced isomorphisms.
* {forward}`CategoryTheory.Equivalence.cartanMap_bijective_iff`: the Cartan map of $`A` is bijective
  if and only if the Cartan map of $`B` is.
* {forward}`IsMoritaEquivalent.nonempty_finiteProjectiveModulesK0Equiv`,
  {forward}`IsMoritaEquivalent.nonempty_finiteModulesK0Equiv` and
  {forward}`IsMoritaEquivalent.cartanMap_bijective_iff`: the same statements for Morita equivalent
  algebras.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, Section 2,
  for the Morita invariance of $`K_0` of a ring.
-/

public section

namespace CategoryTheory.Equivalence

open CategoryTheory.ObjectProperty TauCeti

universe u u'

variable {A : Type u} [Ring A] {B : Type u'} [Ring B] (e : ModuleCat.{u} A ≌ ModuleCat.{u'} B)

/-! ### The two object properties -/

/-- An equivalence of module categories pulls the finitely generated projective {lean}`B`-modules
back to the finitely generated projective {lean}`A`-modules. -/
@[simp]
theorem finiteProjectiveModules_inverseImage :
    (finiteProjectiveModules B).inverseImage e.functor = finiteProjectiveModules A := by
  funext M
  rw [prop_inverseImage_iff, finiteProjectiveModules_iff, finiteProjectiveModules_iff,
    e.finite_functor_obj_iff, e.projective_functor_obj_iff]

/-! ### The equivalences of module subcategories -/

/-- *Finitely generated modules along an equivalence of module categories.* An equivalence
{lean}`e : ModuleCat A ≌ ModuleCat B` restricts to an equivalence from the finitely generated
{lean}`A`-modules to the finitely generated {lean}`B`-modules. -/
noncomputable def finiteModulesEquivalence : FGModuleCat.{u} A ≌ FGModuleCat.{u'} B :=
  e.congrFullSubcategory e.isFG_inverseImage

/-- *Finitely generated projective modules along an equivalence of module categories.* An
equivalence {lean}`e : ModuleCat A ≌ ModuleCat B` restricts to an equivalence from the finitely
generated projective {lean}`A`-modules to the finitely generated projective {lean}`B`-modules. -/
noncomputable def finiteProjectiveModulesEquivalence :
    (finiteProjectiveModules A).FullSubcategory ≌ (finiteProjectiveModules B).FullSubcategory :=
  e.congrFullSubcategory e.finiteProjectiveModules_inverseImage

instance : e.finiteModulesEquivalence.functor.Additive := by
  unfold finiteModulesEquivalence
  infer_instance

instance : e.finiteProjectiveModulesEquivalence.functor.Additive := by
  unfold finiteProjectiveModulesEquivalence
  infer_instance

open scoped ModuleCat.Algebra in
/-- The restriction to finitely generated modules of an {lean}`R`-linear equivalence is
{lean}`R`-linear. -/
instance {R : Type*} [CommSemiring R] [Algebra R A] [Algebra R B] [e.functor.Linear R] :
    e.finiteModulesEquivalence.functor.Linear R where
  -- `congrFullSubcategory` acts on underlying morphisms as `e.functor`, by definition.
  map_smul f r := ObjectProperty.hom_ext _ (e.functor.map_smul r f.hom)

@[simp]
theorem finiteModulesEquivalence_functor_obj_obj (M : FGModuleCat.{u} A) :
    (e.finiteModulesEquivalence.functor.obj M).obj = e.functor.obj M.obj := by
  simp [finiteModulesEquivalence]

@[simp]
theorem finiteModulesEquivalence_functor_map_hom {M N : FGModuleCat.{u} A} (f : M ⟶ N) :
    (e.finiteModulesEquivalence.functor.map f).hom =
      eqToHom (e.finiteModulesEquivalence_functor_obj_obj M) ≫ e.functor.map f.hom ≫
        eqToHom (e.finiteModulesEquivalence_functor_obj_obj N).symm := by
  have h : e.finiteModulesEquivalence.functor ⋙ (ModuleCat.isFG B).ι =
      (ModuleCat.isFG A).ι ⋙ e.functor := by
    rw [finiteModulesEquivalence, Equivalence.congrFullSubcategory_functor,
      ObjectProperty.lift_comp_ι]
  simpa only [Functor.comp_map, ObjectProperty.ι_map] using
    ObjectProperty.map_hom_of_comp_ι_eq h f
      (e.finiteModulesEquivalence_functor_obj_obj M) (e.finiteModulesEquivalence_functor_obj_obj N)

@[simp]
theorem finiteModulesEquivalence_inverse_obj_obj (M : FGModuleCat.{u'} B) :
    (e.finiteModulesEquivalence.inverse.obj M).obj = e.inverse.obj M.obj := by
  simp [finiteModulesEquivalence]

@[simp]
theorem finiteModulesEquivalence_inverse_map_hom {M N : FGModuleCat.{u'} B} (f : M ⟶ N) :
    (e.finiteModulesEquivalence.inverse.map f).hom =
      eqToHom (e.finiteModulesEquivalence_inverse_obj_obj M) ≫ e.inverse.map f.hom ≫
        eqToHom (e.finiteModulesEquivalence_inverse_obj_obj N).symm := by
  have h : e.finiteModulesEquivalence.inverse ⋙ (ModuleCat.isFG A).ι =
      (ModuleCat.isFG B).ι ⋙ e.inverse := by
    rw [finiteModulesEquivalence, Equivalence.congrFullSubcategory_inverse,
      ObjectProperty.lift_comp_ι]
  simpa only [Functor.comp_map, ObjectProperty.ι_map] using
    ObjectProperty.map_hom_of_comp_ι_eq h f
      (e.finiteModulesEquivalence_inverse_obj_obj M) (e.finiteModulesEquivalence_inverse_obj_obj N)

@[simp]
theorem finiteProjectiveModulesEquivalence_functor_obj_obj
    (M : (finiteProjectiveModules A).FullSubcategory) :
    (e.finiteProjectiveModulesEquivalence.functor.obj M).obj = e.functor.obj M.obj := by
  simp [finiteProjectiveModulesEquivalence]

@[simp]
theorem finiteProjectiveModulesEquivalence_functor_map_hom
    {M N : (finiteProjectiveModules A).FullSubcategory} (f : M ⟶ N) :
    (e.finiteProjectiveModulesEquivalence.functor.map f).hom =
      eqToHom (e.finiteProjectiveModulesEquivalence_functor_obj_obj M) ≫ e.functor.map f.hom ≫
        eqToHom (e.finiteProjectiveModulesEquivalence_functor_obj_obj N).symm := by
  have h : e.finiteProjectiveModulesEquivalence.functor ⋙ (finiteProjectiveModules B).ι =
      (finiteProjectiveModules A).ι ⋙ e.functor := by
    rw [finiteProjectiveModulesEquivalence, Equivalence.congrFullSubcategory_functor,
      ObjectProperty.lift_comp_ι]
  simpa only [Functor.comp_map, ObjectProperty.ι_map] using
    ObjectProperty.map_hom_of_comp_ι_eq h f
      (e.finiteProjectiveModulesEquivalence_functor_obj_obj M)
      (e.finiteProjectiveModulesEquivalence_functor_obj_obj N)

@[simp]
theorem finiteProjectiveModulesEquivalence_inverse_obj_obj
    (M : (finiteProjectiveModules B).FullSubcategory) :
    (e.finiteProjectiveModulesEquivalence.inverse.obj M).obj = e.inverse.obj M.obj := by
  simp [finiteProjectiveModulesEquivalence]

@[simp]
theorem finiteProjectiveModulesEquivalence_inverse_map_hom
    {M N : (finiteProjectiveModules B).FullSubcategory} (f : M ⟶ N) :
    (e.finiteProjectiveModulesEquivalence.inverse.map f).hom =
      eqToHom (e.finiteProjectiveModulesEquivalence_inverse_obj_obj M) ≫ e.inverse.map f.hom ≫
        eqToHom (e.finiteProjectiveModulesEquivalence_inverse_obj_obj N).symm := by
  have h : e.finiteProjectiveModulesEquivalence.inverse ⋙ (finiteProjectiveModules A).ι =
      (finiteProjectiveModules B).ι ⋙ e.inverse := by
    rw [finiteProjectiveModulesEquivalence, Equivalence.congrFullSubcategory_inverse,
      ObjectProperty.lift_comp_ι]
  simpa only [Functor.comp_map, ObjectProperty.ι_map] using
    ObjectProperty.map_hom_of_comp_ι_eq h f
      (e.finiteProjectiveModulesEquivalence_inverse_obj_obj M)
      (e.finiteProjectiveModulesEquivalence_inverse_obj_obj N)

/-! ### Exactness of the restricted equivalences -/

/-- The restriction of an equivalence of module categories to the finitely generated modules is
conflation-exact. -/
theorem isConflationExact_finiteModulesEquivalence_functor :
    (finiteModulesExactStructure A).IsConflationExact (finiteModulesExactStructure B)
      e.finiteModulesEquivalence.functor :=
  isConflationExact_finiteModules_congrFullSubcategory_functor _ _

/-- The inverse of the restriction of an equivalence of module categories to the finitely
generated modules is conflation-exact. -/
theorem isConflationExact_finiteModulesEquivalence_inverse :
    (finiteModulesExactStructure B).IsConflationExact (finiteModulesExactStructure A)
      e.finiteModulesEquivalence.inverse :=
  isConflationExact_finiteModules_congrFullSubcategory_inverse _ _

/-- The restriction of an equivalence of module categories to the finitely generated projective
modules is conflation-exact. -/
theorem isConflationExact_finiteProjectiveModulesEquivalence_functor :
    (finiteProjectiveModulesExactStructure A).IsConflationExact
      (finiteProjectiveModulesExactStructure B) e.finiteProjectiveModulesEquivalence.functor :=
  isConflationExact_finiteProjectiveModules_congrFullSubcategory_functor _ _

/-- The inverse of the restriction of an equivalence of module categories to the finitely
generated projective modules is conflation-exact. -/
theorem isConflationExact_finiteProjectiveModulesEquivalence_inverse :
    (finiteProjectiveModulesExactStructure B).IsConflationExact
      (finiteProjectiveModulesExactStructure A) e.finiteProjectiveModulesEquivalence.inverse :=
  isConflationExact_finiteProjectiveModules_congrFullSubcategory_inverse _ _

/-! ### The induced isomorphisms of Grothendieck groups -/

/-- *Morita invariance of $`G_0(\operatorname{mod}(A))`.* An equivalence
{lean}`e : ModuleCat A ≌ ModuleCat B` induces
$`G_0(\operatorname{mod}(A)) \simeq_{+} G_0(\operatorname{mod}(B))`, sending the class of a finitely
generated {lean}`A`-module $`M` to the class of its image under {lean}`e.functor`. -/
noncomputable def finiteModulesK0Equiv :
    ExactK0.{u} (finiteModulesExactStructure A) ≃+ ExactK0.{u'} (finiteModulesExactStructure B) :=
  ExactK0.mapEquiv e.finiteModulesEquivalence e.isConflationExact_finiteModulesEquivalence_functor
    e.isConflationExact_finiteModulesEquivalence_inverse

/-- *Morita invariance of $`K_0(\operatorname{proj}(A))`.* An equivalence
{lean}`e : ModuleCat A ≌ ModuleCat B` induces
$`K_0(\operatorname{proj}(A)) \simeq_{+} K_0(\operatorname{proj}(B))`, sending the class of a
finitely generated projective {lean}`A`-module $`M` to the class of its image under
{lean}`e.functor`. -/
noncomputable def finiteProjectiveModulesK0Equiv :
    ExactK0.{u} (finiteProjectiveModulesExactStructure A) ≃+
      ExactK0.{u'} (finiteProjectiveModulesExactStructure B) :=
  ExactK0.mapEquiv e.finiteProjectiveModulesEquivalence
    e.isConflationExact_finiteProjectiveModulesEquivalence_functor
    e.isConflationExact_finiteProjectiveModulesEquivalence_inverse

@[simp]
theorem finiteModulesK0Equiv_of (M : FGModuleCat.{u} A) :
    e.finiteModulesK0Equiv (ExactK0.of M) = ExactK0.of (e.finiteModulesEquivalence.functor.obj M) :=
  ExactK0.mapEquiv_of.{u, u'} _ _ _ M

@[simp]
theorem finiteModulesK0Equiv_symm_of (M : FGModuleCat.{u'} B) :
    e.finiteModulesK0Equiv.symm (ExactK0.of M) =
      ExactK0.of (e.finiteModulesEquivalence.inverse.obj M) :=
  ExactK0.mapEquiv_symm_of.{u, u'} _ _ _ M

@[simp]
theorem finiteProjectiveModulesK0Equiv_of (M : (finiteProjectiveModules A).FullSubcategory) :
    e.finiteProjectiveModulesK0Equiv (ExactK0.of.{u} M) =
      ExactK0.of.{u'} (e.finiteProjectiveModulesEquivalence.functor.obj M) :=
  ExactK0.mapEquiv_of.{u, u'} _ _ _ M

@[simp]
theorem finiteProjectiveModulesK0Equiv_symm_of
    (M : (finiteProjectiveModules B).FullSubcategory) :
    e.finiteProjectiveModulesK0Equiv.symm (ExactK0.of.{u'} M) =
      ExactK0.of.{u} (e.finiteProjectiveModulesEquivalence.inverse.obj M) :=
  ExactK0.mapEquiv_symm_of.{u, u'} _ _ _ M

/-! ### Compatibility with the Cartan map -/

/-- *Morita naturality of the Cartan map.* The Cartan maps of two rings with equivalent module
categories are intertwined by the induced isomorphisms of Grothendieck groups. -/
theorem cartanMap_comp_finiteProjectiveModulesK0Equiv :
    (cartanMap B).comp e.finiteProjectiveModulesK0Equiv.toAddMonoidHom =
      e.finiteModulesK0Equiv.toAddMonoidHom.comp (cartanMap A) := by
  apply ExactK0.hom_ext
  rintro ⟨M, hM⟩
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    finiteProjectiveModulesK0Equiv_of, cartanMap_of A ⟨M, hM⟩, finiteModulesK0Equiv_of]
  rw [cartanMap_of B (e.finiteProjectiveModulesEquivalence.functor.obj ⟨M, hM⟩)]
  exact congrArg ExactK0.of (FullSubcategory.ext (by simp))

/-- Pointwise form of
{name}`CategoryTheory.Equivalence.cartanMap_comp_finiteProjectiveModulesK0Equiv`: applying the
Cartan map of {lean}`B` after transporting a class from $`K_0(\operatorname{proj}(A))` along
{lean}`e` agrees with transporting its image under the Cartan map of {lean}`A` from
$`G_0(\operatorname{mod}(A))` along {lean}`e`. -/
@[simp]
theorem cartanMap_finiteProjectiveModulesK0Equiv
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure A)) :
    cartanMap B (e.finiteProjectiveModulesK0Equiv x) =
      e.finiteModulesK0Equiv (cartanMap A x) :=
  DFunLike.congr_fun e.cartanMap_comp_finiteProjectiveModulesK0Equiv x

include e in
/-- *Bijectivity of the Cartan map is a Morita invariant*: for rings with equivalent module
categories, the Cartan map of {lean}`A` is bijective if and only if the Cartan map of {lean}`B` is.
-/
theorem cartanMap_bijective_iff :
    Function.Bijective (cartanMap A) ↔ Function.Bijective (cartanMap B) := by
  have hB : ⇑(cartanMap B) =
      ⇑e.finiteModulesK0Equiv ∘ ⇑(cartanMap A) ∘ ⇑e.finiteProjectiveModulesK0Equiv.symm := by
    ext x
    simp only [Function.comp_apply, ← cartanMap_finiteProjectiveModulesK0Equiv,
      AddEquiv.apply_symm_apply]
  have hA : ⇑(cartanMap A) =
      ⇑e.finiteModulesK0Equiv.symm ∘ ⇑(cartanMap B) ∘ ⇑e.finiteProjectiveModulesK0Equiv := by
    ext x
    simp only [Function.comp_apply, cartanMap_finiteProjectiveModulesK0Equiv,
      AddEquiv.symm_apply_apply]
  constructor
  · intro h
    rw [hB]
    exact e.finiteModulesK0Equiv.bijective.comp
      (h.comp e.finiteProjectiveModulesK0Equiv.symm.bijective)
  · intro h
    rw [hA]
    exact e.finiteModulesK0Equiv.symm.bijective.comp
      (h.comp e.finiteProjectiveModulesK0Equiv.bijective)

end CategoryTheory.Equivalence

/-! ### Morita equivalent algebras -/

namespace IsMoritaEquivalent

open CategoryTheory TauCeti

universe u₀ u

variable {R : Type u₀} [CommSemiring R] {A B : Type u} [Ring A] [Ring B] [Algebra R A]
  [Algebra R B] (h : IsMoritaEquivalent R A B)

include h

/-- *$`K_0(\operatorname{proj}(A))` is a Morita invariant*: Morita equivalent algebras have
isomorphic Grothendieck groups of finitely generated projective modules. -/
theorem nonempty_finiteProjectiveModulesK0Equiv :
    Nonempty (ExactK0.{u} (finiteProjectiveModulesExactStructure A) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure B)) :=
  h.cond.map fun e ↦ e.eqv.finiteProjectiveModulesK0Equiv

/-- *$`G_0(\operatorname{mod}(A))` is a Morita invariant*: Morita equivalent algebras have
isomorphic Grothendieck groups of finitely generated modules. -/
theorem nonempty_finiteModulesK0Equiv :
    Nonempty (ExactK0.{u} (finiteModulesExactStructure A) ≃+
      ExactK0.{u} (finiteModulesExactStructure B)) :=
  h.cond.map fun e ↦ e.eqv.finiteModulesK0Equiv

/-- *Bijectivity of the Cartan map is a Morita invariant*: for Morita equivalent algebras, the
Cartan map of {lean}`A` is bijective if and only if the Cartan map of {lean}`B` is. -/
theorem cartanMap_bijective_iff :
    Function.Bijective (cartanMap A) ↔ Function.Bijective (cartanMap B) :=
  h.cond.elim fun e ↦ e.eqv.cartanMap_bijective_iff

end IsMoritaEquivalent
