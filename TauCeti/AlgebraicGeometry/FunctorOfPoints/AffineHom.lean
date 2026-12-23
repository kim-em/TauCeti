/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine morphisms of functors on the algebraic affine site

A morphism $`\alpha : G \longrightarrow F` of presheaves on the algebraic affine site
$`(\operatorname{CommAlgCat}(R))^{\mathrm{op}}` is _affine_
({forward}`TauCeti.FunctorOfPoints.IsAffineHom`) if for every point $`h_A \longrightarrow F` the
pullback of $`\alpha` is represented by an $`R`-algebra, that is, $`\alpha` is relatively
representable for the Yoneda embedding (Mathlib's
{name (full := CategoryTheory.Functor.relativelyRepresentable)}`Functor.relativelyRepresentable`).
The definition uses relative representability, not open or closed subfunctors.

Since {forward (full := TauCeti.FunctorOfPoints.IsAffineHom)}`IsAffineHom` is an abbreviation for
{name (full := CategoryTheory.Functor.relativelyRepresentable)}`Functor.relativelyRepresentable` of
{name (full := CategoryTheory.yoneda)}`yoneda`, Mathlib's API applies directly: isomorphisms are
affine
({name (full := CategoryTheory.Functor.relativelyRepresentable.of_isIso)}`Functor.relativelyRepresentable.of_isIso`),
and affine morphisms are stable under composition
({name (full := CategoryTheory.MorphismProperty.comp_mem)}`MorphismProperty.comp_mem`, from the
{name (full := CategoryTheory.MorphismProperty.IsMultiplicative)}`IsMultiplicative` instance) and
base change
({name (full := CategoryTheory.MorphismProperty.of_isPullback)}`MorphismProperty.of_isPullback`,
from the
{name (full := CategoryTheory.MorphismProperty.IsStableUnderBaseChange)}`IsStableUnderBaseChange`
instance). Every morphism $`h_B \longrightarrow h_A` of representable functors is affine, since
algebras have pushouts
({name (full := CategoryTheory.Functor.relativelyRepresentable.map)}`Functor.relativelyRepresentable.map`).
A morphism to $`h_A` is affine exactly when its source is representable (Tau Ceti's general
{name (full := CategoryTheory.Functor.relativelyRepresentable.yoneda_iff_isRepresentable)}`Functor.relativelyRepresentable.yoneda_iff_isRepresentable`).
In particular, since $`h_R` is the terminal functor
({forward (full := TauCeti.FunctorOfPoints.isTerminalYonedaSelf)}`isTerminalYonedaSelf`), the affine
morphisms to the terminal functor are exactly those from the functors $`h_A` of $`R`-algebras
({forward (full := TauCeti.FunctorOfPoints.isAffineHom_isTerminal_from_iff)}`isAffineHom_isTerminal_from_iff`).

## References

* Demazure–Gabriel, _Groupes algébriques_, I, §2, no. 3.
* [Stacks Project, Section 01LQ](https://stacks.math.columbia.edu/tag/01LQ), for the relative
  spectrum in the locally ringed space setting.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- A morphism $`\alpha : G \longrightarrow F` of presheaves on the algebraic affine site is
_affine_ if its pullback along every point $`h_A \longrightarrow F` is represented by an algebra. -/
abbrev IsAffineHom {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : G ⟶ F) : Prop :=
  yoneda.relativelyRepresentable α

variable (R) in
/-- The functor $`h_R` of the base ring, represented by the initial {lean}`R`-algebra, is terminal.
-/
noncomputable def isTerminalYonedaSelf :
    IsTerminal (yoneda.obj (op (CommAlgCat.of R R)) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  IsTerminal.isTerminalObj yoneda _ (CommAlgCat.isInitialSelf (R := R)).op

/-- Over the terminal functor $`\ast`, the affine morphisms are exactly those from representable
functors $`h_A`. -/
lemma isAffineHom_isTerminal_from_iff {T : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (hT : IsTerminal T)
    (G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : IsAffineHom (hT.from G) ↔ G.IsRepresentable :=
  Functor.relativelyRepresentable.isTerminal_from_iff_isRepresentable
    (CommAlgCat.isInitialSelf (R := R)).op hT G

end TauCeti.FunctorOfPoints
