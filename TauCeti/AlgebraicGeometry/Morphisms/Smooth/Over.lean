/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth objects of the cartesian monoidal category
{forward_lean (ns := AlgebraicGeometry)}`CategoryTheory.Over (S : Scheme)`

The objects of {forward_lean (ns := AlgebraicGeometry)}`CategoryTheory.Over (S : Scheme)` that are
smooth over $`S` are closed under the cartesian monoidal structure: the product $`X \otimes Y` of
two smooth $`S`-schemes is smooth over $`S`, and so is the unit
$`\mathbb{1}_{\operatorname{Over}(S)}`, the base $`S` itself. These instances make the domains of
the structure maps of a group object of
{forward_lean (ns := AlgebraicGeometry)}`CategoryTheory.Over (S : Scheme)`, and of its axioms,
available as smooth test objects.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.smooth_tensorObj_hom`: products of smooth $`S`-schemes are
  smooth.

The instance that the unit is smooth, {name}`TauCeti.AlgebraicGeometry.smooth_tensorUnit_hom`, lives
in {module}`TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit`, which this file imports.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

/-- The product in {lean}`Over S` of two smooth {lean}`S`-schemes is smooth over {lean}`S`. -/
instance smooth_tensorObj_hom (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

end TauCeti.AlgebraicGeometry
