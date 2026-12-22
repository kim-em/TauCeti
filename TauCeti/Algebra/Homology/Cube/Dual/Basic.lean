/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.LinearAlgebra.Dual.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of a cube of modules

A commutative cube of $`R`-modules indexed by a finite type $`\iota` is a functor
$`F \colon \operatorname{Finset}(\iota) \rightsquigarrow \operatorname{ModuleCat}(R)`. Taking duals
reverses every edge, and complementation $`S \mapsto S^c` reverses the inclusion order of the
vertices, so the two reversals compose to a cube pointing in the original direction: the _dual cube_
{forward}`CategoryTheory.Functor.dualCube` of $`F` has vertex $`\operatorname{Dual}_R(F(S^c))` at
$`S`, and along an inclusion $`S \subseteq T` it is the transpose of the map of $`F` along
$`T^c \subseteq S^c`. Its height-$`r` vertices are the duals of the height-$`(\#\iota - r)` vertices
of $`F`.

This is the cube of the dual complex: mirroring a link diagram exchanges the two smoothings at every
crossing, and the Frobenius pairing identifies the cube of resolutions of the mirror with the dual
cube of the cube of resolutions of the diagram
({name (scope := "TauCeti.KnotTheory.Khovanov.Resolution.Mirror")}`TauCeti.PDCode.mirrorResolutionCubeIso`).

## Main definitions

* {forward}`CategoryTheory.Functor.dualCube` $`F`: the dual cube of $`F`, with maps characterized by
  {forward (full := CategoryTheory.Functor.dualCube_map_hom)}`Functor.dualCube_map_hom`.

## References

* M. Khovanov, _A categorification of the Jones polynomial_, Duke Math. J. 101 (2000), §7.
-/

public section

open CategoryTheory Finset

universe w u

namespace CategoryTheory.Functor

variable {ι : Type w} [Fintype ι] [DecidableEq ι] {R : Type u} [CommRing R]
  (F : Finset ι ⥤ ModuleCat.{u} R)

/-- The *dual cube* of a cube of modules {lean}`F`: its vertex $`S` is the dual of the complementary
vertex $`F(S^c)`, and along an inclusion $`S \subseteq T` it is the transpose of the map of
{lean}`F` along the reversed inclusion $`T^c \subseteq S^c`. It is reducible so that an element of a
vertex is a linear form on the complementary vertex of {lean}`F`. -/
abbrev dualCube : Finset ι ⥤ ModuleCat.{u} R where
  obj S := ModuleCat.of R (Module.Dual R (F.obj Sᶜ))
  map f := ModuleCat.ofHom (F.map (homOfLE (compl_subset_compl.2 (leOfHom f)))).hom.dualMap
  map_id S := by
    ext φ x
    simp [homOfLE_refl]
  map_comp f g := by
    ext φ x
    simp [← ModuleCat.comp_apply, ← F.map_comp]

/-- The vertex {lean}`S` of the dual cube is the dual of the vertex $`S^c` of the cube. -/
theorem dualCube_obj (S : Finset ι) :
    F.dualCube.obj S = ModuleCat.of R (Module.Dual R (F.obj Sᶜ)) :=
  (rfl)

/-- Along an inclusion $`S \subseteq T`, the dual cube is the transpose of the map of the cube along
$`T^c \subseteq S^c`: it precomposes a linear form on $`F(S^c)` with that map. -/
theorem dualCube_map_hom {S T : Finset ι} (f : S ⟶ T) :
    (F.dualCube.map f).hom = (F.map (homOfLE (compl_subset_compl.2 (leOfHom f)))).hom.dualMap :=
  (rfl)

/-- Along an inclusion $`S \subseteq T`, the dual cube precomposes a linear form on $`F(S^c)` with
the map of the cube along $`T^c \subseteq S^c`. -/
theorem dualCube_map_hom_apply {S T : Finset ι} (f : S ⟶ T) (φ : F.dualCube.obj S)
    (x : F.obj Tᶜ) :
    (F.dualCube.map f).hom φ x = φ ((F.map (homOfLE (compl_subset_compl.2 (leOfHom f)))).hom x) :=
  (rfl)

end CategoryTheory.Functor
