/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.QuotientSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient sheaf of a pre-relation of schemes

Let $`s t : R \longrightarrow U` be a pair of morphisms of schemes, a _pre-relation_ on $`U`: a
point $`r` of $`R` relates $`t(r)` to $`s(r)`. The _quotient sheaf_ $`U/R` is the fppf
sheafification of the presheaf coequaliser $`T \mapsto U(T)/R(T)` (Stacks, Definition 39.20.1
(02VG)). It is the instance $`J` :=
{name (full := AlgebraicGeometry.Scheme.fppfTopology)}`Scheme.fppfTopology` of the quotient sheaf
{name}`TauCeti.CategoryTheory.quotientSheaf` applied to $`J`, $`s` and $`t` of a pre-relation on a
subcanonical site, whose API applies to it directly: the projection
{name (full := TauCeti.CategoryTheory.quotientSheaf.π)}`quotientSheaf.π`
$`: h_U \longrightarrow U/R` is the coequaliser of $`h_R \rightrightarrows h_U` in fppf sheaves
({name}`TauCeti.CategoryTheory.quotientSheaf.isColimit`), is fppf locally surjective
({name}`TauCeti.CategoryTheory.quotientSheaf.isLocallySurjective_π`), and has kernel pair
$`h_R \rightrightarrows h_U` when $`(t, s)` is an equivalence relation
({name}`TauCeti.CategoryTheory.quotientSheaf.kernelPair`; Stacks, Lemma 39.20.4 (045Y), together
with the injectivity of $`R \longrightarrow U \times U`).

Mathlib's type-valued sheafification for the big fppf site of
{name (full := AlgebraicGeometry.Scheme)}`Scheme` in universe $`u` produces sheaves of
{forward_lean}`Type (u + 1)`, since the site is a large category. The quotient sheaf is therefore a
sheaf of {forward_lean}`Type (u + 1)`, and the representable sheaves are the universe-lifted ones
{lean}`AlgebraicGeometry.Scheme.fppfTopology.uliftYoneda`.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t`: the fppf sheafification $`U/R`
  of the presheaf quotient.

## References

* [Stacks Project, Definition 39.20.1](https://stacks.math.columbia.edu/tag/02VG)
* [Stacks Project, Lemma 39.20.4](https://stacks.math.columbia.edu/tag/045Y)
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {R U : Scheme.{u}} (s t : R ⟶ U)

/-- The quotient sheaf $`U/R` of a pre-relation $`s t : R \longrightarrow U` of schemes: the fppf
sheafification of the presheaf quotient $`T \mapsto U(T)/R(T)` (Stacks, Definition 39.20.1 (02VG)),
the instance $`J` := {name (full := AlgebraicGeometry.Scheme.fppfTopology)}`Scheme.fppfTopology` of
{name}`TauCeti.CategoryTheory.quotientSheaf`. It is a sheaf of {lean}`Type (u + 1)`, where Mathlib's
sheafification for the big fppf site lands. -/
noncomputable abbrev quotientSheaf : Sheaf Scheme.fppfTopology.{u} (Type (u + 1)) :=
  TauCeti.CategoryTheory.quotientSheaf.{u + 1} Scheme.fppfTopology s t

end TauCeti.AlgebraicGeometry.Spaces
