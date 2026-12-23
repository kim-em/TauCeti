/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Presheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher direct images of scheme modules as sheafified cohomology

Let $`f : X \longrightarrow Y` be a morphism of schemes and $`M` a sheaf of modules on $`X`. The
higher direct image $`R^q f_* M` is computed by injective resolutions in the category of sheaves of
modules on $`X` ({name}`AlgebraicGeometry.Scheme.Hom.higherDirectImage`). This file shows that its
underlying abelian sheaf is the sheafification of the presheaf $`V \mapsto H^q(f^{-1} V, M)` on $`Y`
({forward}`AlgebraicGeometry.Scheme.Hom.toSheafHigherDirectImageObjIsoSheafify`).

The module presheaf {name}`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheaf` of $`f` in degree
$`q` retains the module structures in this computation. Its sheafification is the higher direct
image as a sheaf of modules
({name}`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheafSheafificationIso`), and its
underlying abelian presheaf is $`V \mapsto H^q(f^{-1} V, M)`
({name}`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheafToPresheafIso`). Forgetting scalars
commutes with sheafification, giving the abelian-sheaf comparison here.

This is the starting point for computing higher direct images over the affine opens of the base,
for instance for quasi-coherent sheaves along quasi-compact quasi-separated morphisms.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.toSheafHigherDirectImageObjIsoSheafify`: the underlying
  abelian sheaf of $`R^q f_* M` is the sheafification of $`V \mapsto H^q(f^{-1} V, M)`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Proposition III.8.1.
* [Stacks Project, Lemma 21.7.4 (Tag 072W)](https://stacks.math.columbia.edu/tag/072W), for
  morphisms of sites.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- *Higher direct images are sheafified cohomology presheaves.* For a morphism of schemes
$`f : X \longrightarrow Y` and a sheaf of modules {lean}`M` on {lean}`X`, the underlying abelian
sheaf of the higher direct image $`R^q f_* M` is the sheafification of the presheaf
$`V \mapsto H^q(f^{-1} V, M)` on {lean}`Y`. -/
def toSheafHigherDirectImageObjIsoSheafify (M : X.Modules) (q : ℕ) :
    (toSheaf Y).obj ((f.higherDirectImage q).obj M) ≅
      (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
        ((Opens.map f.base).op ⋙ ((toSheaf X).obj M).cohomologyPresheaf q) :=
  (toSheaf Y).mapIso ((f.higherDirectImagePresheafSheafificationIso q).app M).symm ≪≫
    (PresheafOfModules.sheafificationCompToSheaf (𝟙 Y.ringCatSheaf.obj)).app
      ((f.higherDirectImagePresheaf q).obj M) ≪≫
    (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).mapIso
      (f.higherDirectImagePresheafToPresheafIso M q)

end AlgebraicGeometry.Scheme.Hom
