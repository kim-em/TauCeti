/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.Codiscrete
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.IsStack
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant gerbes for the bottom topology

For the bottom Grothendieck topology $`\bot` on a category $`C`, whose only covering sieves are the
maximal ones, every pseudofunctor is a stack
({name (full := CategoryTheory.Pseudofunctor.isStack_bot)}`Pseudofunctor.isStack_bot`), so the
constant pseudofunctor
{name (full := CategoryTheory.Pseudofunctor.constant)}`Pseudofunctor.constant` applied to $`C` and
$`D` is a gerbe for $`\bot` as soon as $`D` is a nonempty groupoid any two of whose objects are
isomorphic
({name (full := CategoryTheory.Pseudofunctor.isGerbe_constant)}`Pseudofunctor.isGerbe_constant`). In
particular, on the point category
{forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`Discrete PUnit`, the constant
diagram with fibre the one-object groupoid
{forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`Discrete PUnit × SingleObj G` of a
group $`G` is a gerbe
({forward (full := CategoryTheory.Pseudofunctor.BandFixtures.point_connected_gerbe)}`BandFixtures.point_connected_gerbe`):
this is the gerbe $`B G` on a point used for the fixtures of the intrinsic band of the Stacks
Project, Lemma 8.11.8 (0CJY). More generally, for a nonempty type $`I`, the constant diagram with
the connected fibre
{forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`Codiscrete I × SingleObj G` is a
gerbe
({forward (full := CategoryTheory.Pseudofunctor.ConnectedBandFixtures.connected_point_gerbe)}`ConnectedBandFixtures.connected_point_gerbe`):
any two objects are isomorphic by the unique arrow of
{forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`Codiscrete I` and the unit of $`G`.
No commutativity of $`G` is used.

## Main results

* {forward}`CategoryTheory.Pseudofunctor.BandFixtures.point_connected_gerbe`: the constant diagram
  $`B G` on the point is a gerbe for $`\bot`.
* {forward}`CategoryTheory.Pseudofunctor.ConnectedBandFixtures.connected_point_gerbe`: the constant
  diagram with fibre
  {forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`Codiscrete I × SingleObj G` on
  the point is a gerbe for $`\bot` when $`I` is nonempty.

## References

* [The Stacks Project, Definition 8.11.1 (06NZ)](https://stacks.math.columbia.edu/tag/06NZ)
* [The Stacks Project, Lemma 8.11.8 (0CJY)](https://stacks.math.columbia.edu/tag/0CJY)
-/

public section

universe u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.BandFixtures

/-- *The constant diagram $`B G` on the point is a gerbe*: on {lean}`Discrete PUnit` with the bottom
topology, the constant diagram with fibre {lean}`Discrete PUnit × SingleObj G` of a group {lean}`G`
is a gerbe. -/
instance point_connected_gerbe (G : Type v') [Group G] :
    (constant (Discrete PUnit.{u + 1}) (Discrete PUnit.{u' + 1} × SingleObj G)).IsGerbe ⊥ :=
  isGerbe_constant ⊥ fun x y ↦ ⟨eqToIso (Subsingleton.elim x y)⟩

end CategoryTheory.Pseudofunctor.BandFixtures

namespace CategoryTheory.Pseudofunctor.ConnectedBandFixtures

/-- *The connected constant diagram on the point is a gerbe*: for a nonempty type {lean}`I` and any
group {lean}`G`, the constant diagram with fibre {lean}`Codiscrete I × SingleObj G` on
{lean}`Discrete PUnit` is a gerbe for the bottom topology. -/
instance connected_point_gerbe (I : Type u') [Nonempty I] (G : Type v') [Group G] :
    (constant (Discrete PUnit.{u + 1}) (Codiscrete I × SingleObj G)).IsGerbe ⊥ :=
  haveI : Nonempty (Codiscrete I × SingleObj G) :=
    ⟨(⟨Classical.arbitrary I⟩, SingleObj.star G)⟩
  isGerbe_constant ⊥ fun x y ↦
    ⟨Iso.prod (Codiscrete.iso x.1 y.1) (eqToIso (Subsingleton.elim (α := SingleObj G) x.2 y.2))⟩

end CategoryTheory.Pseudofunctor.ConnectedBandFixtures
