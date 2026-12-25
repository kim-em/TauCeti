/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of scalars as an isomorphism of groups of affine automorphisms

Let $`P` be an affine space over $`V`, where $`V` is a module over two rings $`R` and $`S`. If every
$`S`-linear endomorphism of $`V` commutes with the $`R`-scalars and every $`R`-linear endomorphism
commutes with the $`S`-scalars (Mathlib's {name}`LinearMap.CompatibleSMul` for $`V`, $`V`, $`R`,
$`S` and {name}`LinearMap.CompatibleSMul` for $`V`, $`V`, $`S`, $`R`), then $`P` has the same affine
automorphisms over $`R` as over $`S`: an affine automorphism over $`S` is one over $`R` with the
same underlying function and with linear part the restriction of scalars of its linear part. This is
an isomorphism between the two groups, compatible with linear parts through
{name (scope := "TauCeti.Algebra.Module.Equiv.RestrictScalars.Basic")}`LinearEquiv.restrictScalarsMulEquiv`
and with translations.

For $`R = \mathbb{Z}` and $`S` = {forward_lean}`ZMod n` the hypotheses are Mathlib's
{name}`LinearMap.CompatibleSMul.intModule` and the instance
{name (scope := "TauCeti.Algebra.Module.ZMod.CompatibleSMul")}`LinearMap.CompatibleSMul.zmodModule`,
so an affine space $`P` over a $`\operatorname{ZMod}(n)`-module has the isomorphism
{forward}`AffineEquiv.restrictScalarsMulEquiv` for $`\mathbb{Z}`, $`\operatorname{ZMod}(n)` and
$`P`, of type $`(P \simeq^{a}_{\operatorname{ZMod}(n)} P) \simeq_{*} (P \simeq^{a}_{\mathbb{Z}} P)`.

## Main definitions

* {forward}`AffineEquiv.restrictScalarsMulEquiv`: the group isomorphism
  $`(P \simeq^{a}_{S} P) \simeq_{*} (P \simeq^{a}_{R} P)`.
-/

public section

namespace AffineEquiv

variable (R S : Type*) {V : Type*} (P : Type*) [Ring R] [Ring S] [AddCommGroup V] [Module R V]
  [Module S V] [AddTorsor V P] [LinearMap.CompatibleSMul V V R S]
  [LinearMap.CompatibleSMul V V S R]

/-- For an affine space {lean}`P` over a module {lean}`V` over rings {lean}`R` and {lean}`S` such
that every {lean}`S`-linear endomorphism of {lean}`V` commutes with the {lean}`R`-scalars and every
{lean}`R`-linear endomorphism with the {lean}`S`-scalars, restriction of scalars is an isomorphism
from the group of affine automorphisms of {lean}`P` over {lean}`S` to the group of its affine
automorphisms over {lean}`R`. It does not change the underlying function, and it acts on linear
parts as
{name (scope := "TauCeti.Algebra.Module.Equiv.RestrictScalars.Basic")}`LinearEquiv.restrictScalarsMulEquiv`
for {lean}`R`, {lean}`S` and {lean}`V`. -/
def restrictScalarsMulEquiv : (P ≃ᵃ[S] P) ≃* (P ≃ᵃ[R] P) where
  toFun e :=
    { toEquiv := e.toEquiv
      linear := e.linear.restrictScalars R
      map_vadd' := e.map_vadd }
  invFun e :=
    { toEquiv := e.toEquiv
      linear := e.linear.restrictScalars S
      map_vadd' := e.map_vadd }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {R S P}

/-- The isomorphism {lean}`AffineEquiv.restrictScalarsMulEquiv R S P` does not change the underlying
function. -/
@[simp]
theorem coe_restrictScalarsMulEquiv_apply (e : P ≃ᵃ[S] P) :
    ⇑(restrictScalarsMulEquiv R S P e) = e :=
  (rfl)

/-- The inverse of the isomorphism {lean}`AffineEquiv.restrictScalarsMulEquiv R S P` does not change
the underlying function. -/
@[simp]
theorem coe_restrictScalarsMulEquiv_symm_apply (e : P ≃ᵃ[R] P) :
    ⇑((restrictScalarsMulEquiv R S P).symm e) = e :=
  (rfl)

/-- The linear part of the image of {lean}`e` under
{lean}`AffineEquiv.restrictScalarsMulEquiv R S P` is the restriction of scalars to {lean}`R` of the
linear part of {lean}`e`, its image under
{name (scope := "TauCeti.Algebra.Module.Equiv.RestrictScalars.Basic")}`LinearEquiv.restrictScalarsMulEquiv`
for {lean}`R`, {lean}`S` and {lean}`V`. -/
@[simp]
theorem linear_restrictScalarsMulEquiv_apply (e : P ≃ᵃ[S] P) :
    (restrictScalarsMulEquiv R S P e).linear = e.linear.restrictScalars R :=
  (rfl)

/-- The linear part of the image of {lean}`e` under the inverse of
{lean}`AffineEquiv.restrictScalarsMulEquiv R S P` is the restriction of scalars to {lean}`S` of the
linear part of {lean}`e`. -/
@[simp]
theorem linear_restrictScalarsMulEquiv_symm_apply (e : P ≃ᵃ[R] P) :
    ((restrictScalarsMulEquiv R S P).symm e).linear = e.linear.restrictScalars S :=
  (rfl)

/-- The isomorphism {lean}`AffineEquiv.restrictScalarsMulEquiv R S P` sends the translation by
{lean}`v` to the translation by {lean}`v`. -/
@[simp]
theorem restrictScalarsMulEquiv_constVAdd (v : V) :
    restrictScalarsMulEquiv R S P (constVAdd S P v) = constVAdd R P v :=
  AffineEquiv.ext fun _ ↦ rfl

/-- The inverse of the isomorphism {lean}`AffineEquiv.restrictScalarsMulEquiv R S P` sends the
translation by {lean}`v` to the translation by {lean}`v`. -/
@[simp]
theorem restrictScalarsMulEquiv_symm_constVAdd (v : V) :
    (restrictScalarsMulEquiv R S P).symm (constVAdd R P v) = constVAdd S P v :=
  AffineEquiv.ext fun _ ↦ rfl

end AffineEquiv
