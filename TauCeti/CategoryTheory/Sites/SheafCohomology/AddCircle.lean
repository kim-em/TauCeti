/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.Algebra.Category.Grp.AddCircle
public import TauCeti.CategoryTheory.Sites.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# The constant sheaves $`0 \to \mathbb{Z} \to \mathbb{k} \to \operatorname{AddCircle}(p) \to 0`

On a site $`(C, J)` on which abelian presheaves can be sheafified, applying the constant sheaf
functor to the short exact sequence
$`0 \to \mathbb{Z} \to \mathbb{k} \to \operatorname{AddCircle}(p) \to 0` of abelian groups
({name}`AddCommGrpCat.addCircleShortComplex`) gives the sequence of constant sheaves
{forward}`CategoryTheory.Sheaf.constantAddCircleShortComplex` applied to $`J` and $`p`. It is again
short exact ({forward}`CategoryTheory.Sheaf.constantAddCircleShortComplex_shortExact`), because the
constant sheaf functor preserves finite limits and colimits. For $`\mathbb{k} = \mathbb{R}` and
$`p = 1` this is the sequence $`0 \to \mathbb{Z} \to \mathbb{R} \to \mathbb{R}/\mathbb{Z} \to 0` of
constant sheaves, whose connecting maps
{name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.Relative")}`CategoryTheory.Sheaf.H.δ`
in sheaf cohomology are the Bockstein maps
$`H^n(X; \mathbb{R}/\mathbb{Z}) \to H^{n+1}(X; \mathbb{Z})`.

## Main definitions

* {forward}`CategoryTheory.Sheaf.constantAddCircleShortComplex` applied to $`J` and $`p`: the
  sequence of constant sheaves $`\mathbb{Z} \to \mathbb{k} \to \operatorname{AddCircle}(p)`.

## Main results

* {forward}`CategoryTheory.Sheaf.constantAddCircleShortComplex_shortExact`: it is short exact when
  $`\mathbb{k}` is torsion-free and $`p \ne 0`.
-/

public noncomputable section

open CategoryTheory

universe v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{0}] {𝕜 : Type} [AddCommGroup 𝕜] (p : 𝕜)

/-- The sequence {lean}`ℤ → 𝕜 → AddCircle p` of constant sheaves of abelian groups on $`(C, J)`: the
image of {lean}`AddCommGrpCat.addCircleShortComplex p` under the constant sheaf functor. -/
abbrev constantAddCircleShortComplex : ShortComplex (Sheaf J AddCommGrpCat.{0}) :=
  -- Written with `ShortComplex.mk` rather than `ShortComplex.map`, so that its objects are
  -- reducibly the constant sheaves with values `ℤ`, `𝕜` and `AddCircle p`.
  ShortComplex.mk
    ((constantSheaf J AddCommGrpCat.{0}).map (AddCommGrpCat.ofHom (zmultiplesHom 𝕜 p)))
    ((constantSheaf J AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples p))))
    ((AddCommGrpCat.addCircleShortComplex p).map (constantSheaf J AddCommGrpCat.{0})).zero

/-- *The sequence $`0 \to \mathbb{Z} \to \mathbb{k} \to \operatorname{AddCircle}(p) \to 0` of
constant sheaves is short exact* when {lean}`𝕜` is torsion-free and $`p \ne 0`. -/
theorem constantAddCircleShortComplex_shortExact [IsAddTorsionFree 𝕜] {p : 𝕜} (hp : p ≠ 0) :
    (constantAddCircleShortComplex J p).ShortExact :=
  (AddCommGrpCat.addCircleShortComplex_shortExact hp).map_of_exact _

end CategoryTheory.Sheaf
