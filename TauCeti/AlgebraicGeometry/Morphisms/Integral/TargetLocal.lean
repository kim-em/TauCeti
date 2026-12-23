/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral morphisms are local on the target, for instance search

Mathlib proves that integral morphisms of schemes are local on the target through the instance
{name (full := AlgebraicGeometry.IsIntegralHom.hasAffineProperty)}`IsIntegralHom.hasAffineProperty`,
whose affine property
{forward_lean (ns := AlgebraicGeometry)}`fun (X Y : Scheme) (f : X ⟶ Y) (_ : IsAffine Y) ↦ IsAffine X ∧ RingHom.IsIntegral (f.app ⊤).hom`
is stored as a lambda whose type is a dependent function type, not
{forward_lean (ns := AlgebraicGeometry)}`AffineTargetMorphismProperty`. Instance search cannot
assign it to the out-parameter of {forward_lean (ns := AlgebraicGeometry)}`HasAffineProperty`, so
{forward_lean (ns := AlgebraicGeometry)}`IsZariskiLocalAtTarget @IsIntegralHom` and
{forward_lean (ns := AlgebraicGeometry)}`HasAffineProperty @IsIntegralHom _` fail to synthesize.

This file restates the instance with the affine property written as Mathlib's constant
{forward_lean (ns := AlgebraicGeometry)}`affineAnd RingHom.IsIntegral`, of type
{forward_lean (ns := AlgebraicGeometry)}`AffineTargetMorphismProperty`, so instance search finds it.
The same is done for affine morphisms in
{module -checked}`TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal`.

## Main results

* {forward}`AlgebraicGeometry.hasAffineProperty_isIntegralHom`: the
  {forward_lean (ns := AlgebraicGeometry)}`HasAffineProperty` instance.
* {forward}`AlgebraicGeometry.isZariskiLocalAtTarget_isIntegralHom`: being integral is local on the
  target.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A morphism to an affine scheme is integral exactly when its source is affine and its map of
global sections is integral, as an instance that instance search can use. -/
instance hasAffineProperty_isIntegralHom :
    HasAffineProperty @IsIntegralHom.{u} (affineAnd RingHom.IsIntegral) :=
  IsIntegralHom.hasAffineProperty

/-- *Being integral is local on the target.* -/
instance isZariskiLocalAtTarget_isIntegralHom : IsZariskiLocalAtTarget @IsIntegralHom.{u} :=
  HasAffineProperty.instIsZariskiLocalAtTarget (Q := affineAnd RingHom.IsIntegral)

end AlgebraicGeometry
