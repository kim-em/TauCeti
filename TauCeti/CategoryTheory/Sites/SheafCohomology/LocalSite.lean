/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Category.Grp.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive-degree cohomology on local sites

On a $`w`-locally small local site the global sections functor of sheaves of abelian groups in
{forward_lean}`AddCommGrpCat.{w}` is a left adjoint, by Mathlib's
{name (full := CategoryTheory.GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint)}`GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint`,
so it preserves epimorphisms. Its left adjoint, the constant sheaf functor, therefore sends the
projective group $`\mathbb{Z}` to a projective sheaf, through Mathlib's
{name (full := CategoryTheory.constantSheafΓAdj)}`constantSheafΓAdj` and
{name (full := CategoryTheory.Adjunction.map_projective)}`Adjunction.map_projective`. Sheaf
cohomology is $`\operatorname{Ext}` out of that constant sheaf, so it vanishes in positive degrees
by Mathlib's
{name (full := CategoryTheory.Abelian.Ext.subsingleton_of_projective)}`Abelian.Ext.subsingleton_of_projective`.

This is the standard argument for the small étale site of a separably closed field, stated for every
$`w`-locally small local site $`J` on which sheaves in {forward_lean}`AddCommGrpCat.{w}` admit
sheafification
({forward_lean (ns := CategoryTheory)}`HasSheafify J AddCommGrpCat.{w}`) and whose abelian sheaf
category has $`\operatorname{Ext}` groups ({name (full := CategoryTheory.HasExt)}`HasExt` for
{name (full := CategoryTheory.Sheaf)}`Sheaf` $`J` {name}`AddCommGrpCat` in universe $`w`). Examples
are that étale site
({name (scope := "TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed")}`AlgebraicGeometry.Scheme.isLocalSite_smallEtaleTopology`)
and the small Nisnevich site of a henselian local ring
({name (scope := "TauCeti.AlgebraicGeometry.Sites.Nisnevich.Henselian")}`CommRingCat.isLocalSite_smallNisnevichTopology`).
-/

public section

open CategoryTheory.Limits

universe w' w u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [LocallySmall.{w} C] [J.IsLocalSite] [HasSheafify J AddCommGrpCat.{w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- All positive-degree cohomology of an abelian sheaf on a $`w`-locally small local site vanishes,
provided abelian sheaves admit sheafification and their category has $`\operatorname{Ext}` groups.
-/
instance subsingleton_H_succ_of_isLocalSite (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Subsingleton (H F (n + 1)) :=
  have := GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{w} J AddCommGrpCat.{w}
  have : Projective ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafΓAdj J _).map_projective _ inferInstance
  Abelian.Ext.subsingleton_of_projective _ F n

end CategoryTheory.Sheaf
