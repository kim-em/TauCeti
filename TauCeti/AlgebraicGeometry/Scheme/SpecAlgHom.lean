/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectrum of ring and algebra homomorphisms

For a ring map $`f : R \longrightarrow S`, the map
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`Spec.map f` on global functions is $`f`, up to
the isomorphisms {name}`AlgebraicGeometry.Scheme.ΓSpecIso` between the global functions of
$`\operatorname{Spec} R` and $`R`. This is Mathlib's naturality square
{name}`AlgebraicGeometry.Scheme.ΓSpecIso_naturality` solved for
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`(Spec.map f).appTop`. It transfers properties of
$`f` to {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`(Spec.map f).appTop`.

For commutative $`R`-algebras $`A` and $`B`, an $`R`-algebra homomorphism $`f : A \to B` commutes
with the structure maps,
$`f \circ \operatorname{algebraMap}(R, A) = \operatorname{algebraMap}(R, B)`. Hence
$`\operatorname{Spec} f : \operatorname{Spec} B \longrightarrow \operatorname{Spec} A` commutes with
the structure morphisms to $`\operatorname{Spec} R`. In particular, for a scalar tower
$`R \to S \to T` the structure morphisms
$`\operatorname{Spec} T \longrightarrow \operatorname{Spec} S \longrightarrow \operatorname{Spec} R`
compose to $`\operatorname{Spec} T \longrightarrow \operatorname{Spec} R`. Hence, for a morphism
$`X \longrightarrow Y` over $`\operatorname{Spec} R`, an $`A`-point of $`Y` over
$`\operatorname{Spec} R` and an $`A`-algebra $`B` whose $`R`-algebra structure is compatible with
$`R \to A \to B`, every lift $`\operatorname{Spec} B \longrightarrow X` of the induced $`B`-point
lies over $`\operatorname{Spec} R` through $`\operatorname{Spec}(\operatorname{algebraMap}(R, B))`.

## Main declarations

* {forward}`AlgebraicGeometry.Spec.map_appTop`:
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`(Spec.map f).appTop` is $`f` conjugated by
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`ΓSpecIso`.
* {forward}`AlgebraicGeometry.Spec.map_appTop_ΓSpecIso_inv`: this map evaluates on the section
  corresponding to $`x` as the section corresponding to $`f(x)`.
* {forward}`AlgebraicGeometry.Scheme.Hom.appTop_ΓSpecIso_inv_algebraMap`: pulling back a section
  obtained from the algebra map is pullback from the base spectrum.
* {forward}`AlgebraicGeometry.Spec.map_appTop_surjective_iff`:
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`(Spec.map f).appTop` is surjective if and only
  if $`f` is.
* {forward}`AlgebraicGeometry.Spec.map_algHom_comp_map_algebraMap`: $`\operatorname{Spec} f`
  followed by the structure morphism $`\operatorname{Spec} A \longrightarrow \operatorname{Spec} R`
  is the structure morphism $`\operatorname{Spec} B \longrightarrow \operatorname{Spec} R`, for any
  $`f` in a type of $`R`-algebra homomorphisms (such as $`R`-algebra homomorphisms $`A \to B` or
  $`R`-algebra isomorphisms $`A \simeq B`).
* {forward}`AlgebraicGeometry.Spec.algebraMap_comp_algebraMap`: for a scalar tower $`R \to S \to T`,
  the structure morphisms compose,
  $`\operatorname{Spec} T \longrightarrow \operatorname{Spec} S \longrightarrow \operatorname{Spec} R`
  is $`\operatorname{Spec} T \longrightarrow \operatorname{Spec} R`.
* {forward}`AlgebraicGeometry.Spec.comp_hom_eq_algebraMap_of_comp_eq`: over an $`A`-algebra $`B`
  with a compatible $`R`-algebra structure, a lift of an $`A`-point through a morphism over
  $`\operatorname{Spec} R` lies over $`\operatorname{Spec} R` through
  $`\operatorname{Spec}(\operatorname{algebraMap}(R, B))`.

The lemma on lifts is adapted from Richard Eager's Grassmannians refinement family development.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Spec

universe u

section appTop

variable {R S : CommRingCat.{u}} (f : R ⟶ S)

/-- On global functions, {lean}`Spec.map f` is {lean}`f` conjugated by the isomorphisms
{name}`Scheme.ΓSpecIso`. -/
theorem map_appTop :
    (Spec.map f).appTop = (Scheme.ΓSpecIso R).hom ≫ f ≫ (Scheme.ΓSpecIso S).inv := by
  rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A global section coming from a ring element pulls back to the section of its image. -/
@[simp]
theorem map_appTop_ΓSpecIso_inv (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  simpa only [CommRingCat.comp_apply] using
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) x).symm

/-- {lean}`Spec.map f` is surjective on global functions if and only if {lean}`f` is surjective. -/
theorem map_appTop_surjective_iff :
    Function.Surjective (Spec.map f).appTop ↔ Function.Surjective f := by
  rw [map_appTop]
  exact (EquivLike.comp_surjective _ (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.symm).trans
    (EquivLike.surjective_comp (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv _)

end appTop

/-- An {lean}`R`-algebra map $`f : A \to B` gives a morphism
$`\operatorname{Spec} f : \operatorname{Spec} B \longrightarrow \operatorname{Spec} A` over
$`\operatorname{Spec} R`. In particular, every $`\sigma \in \operatorname{Gal}(\Omega/K)` gives an
automorphism $`\operatorname{Spec} \sigma` of the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` over $`\operatorname{Spec} K`.
-/
@[reassoc (attr := simp)]
theorem map_algHom_comp_map_algebraMap {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {F : Type*} [FunLike F A B] [AlgHomClass F R A B] (f : F) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg _ (congrArg _ (RingHom.ext (AlgHomClass.commutes f)))

/-- A rational point of an affine scheme over {lean}`R` splits its structure morphism. -/
theorem map_algHom_comp_map_algebraMap_self {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (p : A →ₐ[R] R) :
    Spec.map (CommRingCat.ofHom (p : A →+* R)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = 𝟙 _ := by
  simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id,
    Spec.map_id] using Spec.map_algHom_comp_map_algebraMap p

/-- For a scalar tower $`R \to S \to T`, the morphism
$`\operatorname{Spec} T \longrightarrow \operatorname{Spec} S`, followed by
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`, is
$`\operatorname{Spec} T \longrightarrow \operatorname{Spec} R`. Applied to fields
$`K \to L \to \Omega`, this says the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} L` lies over the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K`. -/
@[reassoc (attr := simp)]
theorem algebraMap_comp_algebraMap (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    Spec.algebraMap S T ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- Let $`f : X \longrightarrow Y` be a morphism over $`\operatorname{Spec} R`, {lean}`y` an
{lean}`A`-point of {lean}`Y` over $`\operatorname{Spec} R`, and {lean}`B` an {lean}`A`-algebra whose
{lean}`R`-algebra structure is compatible with $`R \to A \to B`. A lift {lean}`b` of {lean}`y`
through {lean}`f` lies over $`\operatorname{Spec} R` through the canonical map:
{lean}`b ≫ X.hom = Spec.algebraMap R B`. -/
theorem comp_hom_eq_algebraMap_of_comp_eq {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) (y : Over.mk (Spec.algebraMap R A) ⟶ Y)
    (b : Spec (.of B) ⟶ X.left) (hb : b ≫ f.left = Spec.algebraMap A B ≫ y.left) :
    b ≫ X.hom = Spec.algebraMap R B := by
  rw [← Over.w f, reassoc_of% hb, Over.w y]
  simp only [Over.mk_hom, algebraMap_comp_algebraMap]

end AlgebraicGeometry.Spec

namespace AlgebraicGeometry.Scheme

universe u

/-- Pullback of a section obtained from the algebra map is pullback from the base spectrum. -/
theorem Hom.appTop_ΓSpecIso_inv_algebraMap {X : Scheme.{u}} {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] (f : X ⟶ Spec (.of B)) (a : A) :
    f.appTop ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a)) =
      (f ≫ Spec.algebraMap A B).appTop ((Scheme.ΓSpecIso (.of A)).inv a) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.algebraMap,
    Spec.map_appTop_ΓSpecIso_inv]
  simp

end AlgebraicGeometry.Scheme
