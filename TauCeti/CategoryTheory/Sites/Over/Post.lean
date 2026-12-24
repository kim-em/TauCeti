/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of {forward_lean (ns := CategoryTheory)}`Over.post (Over.map p)`

For a morphism $`p : S' \longrightarrow S` and an object $`X` of
{name (full := CategoryTheory.Over)}`Over` $`S'`, the functor
{name (full := CategoryTheory.Over.post)}`Over.post` of
{name (full := CategoryTheory.Over.map)}`Over.map` $`p` sends an object $`V \longrightarrow X` of
the slice of {name (full := CategoryTheory.Over)}`Over` $`S'` over $`X` to the same morphism, now
regarded in the slice of {name (full := CategoryTheory.Over)}`Over` $`S` over the image of $`X`
under {name (full := CategoryTheory.Over.map)}`Over.map` $`p`. Up to the iterated slice equivalences
it is the identity of the slice of $`C` over {name (full := CategoryTheory.Comma.left)}`left` of
$`X` ({forward}`CategoryTheory.Over.iteratedSliceIsoPostMap`), so it is continuous for the induced
topologies ({forward}`CategoryTheory.Over.isContinuous_post_map`). Mathlib already shows that it is
cocontinuous.

A sheaf on the slice of {name (full := CategoryTheory.Over)}`Over` $`S` over an object $`U` thus
restricts to a sheaf on the slice of {name (full := CategoryTheory.Over)}`Over` $`S'` over the base
change $`U \times_S S'`, through the composite of
{forward_lean (ns := CategoryTheory)}`Over.post (Over.map p)` with the projection to
$`U`; this is how sheaves over $`U` are base changed along $`p`.
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S S' : C} (p : S' ⟶ S) (X : Over S')

/-- On the slice over {lean}`X`, the functor {lean}`Over.post (Over.map p)` is the iterated-slice
equivalence for {lean}`X` followed by the inverse iterated-slice equivalence for
{lean}`(Over.map p).obj X`: both send $`V \longrightarrow X` to the same morphism
$`V.\mathrm{left} \longrightarrow X.\mathrm{left}` of {lean}`C`. -/
@[expose, simps!]
def iteratedSliceIsoPostMap :
    X.iteratedSliceForward ⋙ ((Over.map p).obj X).iteratedSliceBackward ≅
      Over.post (X := X) (Over.map p) :=
  NatIso.ofComponents
    (fun V ↦ Over.isoMk (Over.isoMk (Iso.refl _)
      (by dsimp; rw [Category.id_comp, ← Over.w V.hom, Category.assoc])) (by ext; simp))
    (fun _ ↦ by ext; simp)

/-- {lean}`Over.post (Over.map p)` is continuous for the topologies induced on the slices by a
topology {lean}`J` on {lean}`C`. -/
instance isContinuous_post_map (J : GrothendieckTopology C) :
    (Over.post (X := X) (Over.map p)).IsContinuous ((J.over S').over X)
      ((J.over S).over ((Over.map p).obj X)) := by
  -- The instance for the inverse iterated-slice equivalence is stated over
  -- `J.over ((Over.map p).obj X).left`, which is `J.over X.left` only up to unfolding `Over.map`.
  have : ((Over.map p).obj X).iteratedSliceBackward.IsContinuous (J.over X.left)
      ((J.over S).over ((Over.map p).obj X)) :=
    inferInstanceAs (((Over.map p).obj X).iteratedSliceBackward.IsContinuous
      (J.over ((Over.map p).obj X).left) _)
  have := Functor.isContinuous_comp X.iteratedSliceForward
    ((Over.map p).obj X).iteratedSliceBackward ((J.over S').over X) (J.over X.left)
    ((J.over S).over _)
  exact Functor.isContinuous_of_iso (iteratedSliceIsoPostMap p X) _ _

end CategoryTheory.Over
