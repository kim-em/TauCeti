/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.LittleWedderburn
import scripts.DocRoles

set_option doc.verso true

/-!
# Promoting finite associative non-associative rings to fields

A finite nontrivial {name}`NonAssocRing` with {name}`NoZeroDivisors` whose multiplication is
associative is a {name}`Field` by Wedderburn's little theorem ({name}`Finite.isDomain_to_isField`).
This file packages that promotion as {forward}`TauCeti.fieldOfFiniteOfAssoc`, together with
{name}`rfl` agreement lemmas for {name}`HAdd.hAdd`, {name}`Neg.neg`, subtraction, {name}`HMul.hMul`,
$`1`, and $`0` so callers do not rely on definitional unfolding.

## Main definitions

* {forward}`TauCeti.fieldOfFiniteOfAssoc`: promotes a finite nontrivial associative
  {name}`NonAssocRing` with no zero divisors to a {name}`Field`.

## Main results

* {forward}`TauCeti.fieldOfFiniteOfAssoc_add`, {forward}`TauCeti.fieldOfFiniteOfAssoc_neg`,
  {forward}`TauCeti.fieldOfFiniteOfAssoc_sub`, {forward}`TauCeti.fieldOfFiniteOfAssoc_mul`,
  {forward}`TauCeti.fieldOfFiniteOfAssoc_one`, {forward}`TauCeti.fieldOfFiniteOfAssoc_zero`:
  {name}`rfl` agreement lemmas between the promoted {name}`Field` operations and the existing
  {name}`NonAssocRing` operations.
-/

public section

namespace TauCeti

/-- Promote a finite associative {name}`NonAssocRing` with no zero divisors to a {name}`Field`. The
accompanying {name}`rfl` lemmas {forward}`fieldOfFiniteOfAssoc_add`,
{forward}`fieldOfFiniteOfAssoc_neg`, {forward}`fieldOfFiniteOfAssoc_sub`,
{forward}`fieldOfFiniteOfAssoc_mul`, {forward}`fieldOfFiniteOfAssoc_one`, and
{forward}`fieldOfFiniteOfAssoc_zero` witness that its {name}`HAdd.hAdd`, {name}`Neg.neg`,
subtraction, {name}`HMul.hMul`, $`1`, and $`0` agree with the existing {lean}`NonAssocRing A`
operations. -/
@[instance_reducible]
noncomputable def fieldOfFiniteOfAssoc {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z)) :
    Field A :=
  let : Ring A := { (inferInstance : NonAssocRing A) with mul_assoc := hassoc }
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  (Finite.isDomain_to_isField A).toField

/-- Multiplication in {name}`fieldOfFiniteOfAssoc` agrees with the existing {name}`NonAssocRing`
multiplication. -/
theorem fieldOfFiniteOfAssoc_mul {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x y : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; x * y) = x * y :=
  (rfl)

/-- $`1` in {name}`fieldOfFiniteOfAssoc` agrees with the existing {name}`NonAssocRing` identity. -/
theorem fieldOfFiniteOfAssoc_one {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z)) :
    (letI := fieldOfFiniteOfAssoc hassoc; (1 : A)) = (1 : A) :=
  (rfl)

/-- $`0` in {name}`fieldOfFiniteOfAssoc` agrees with the existing {name}`NonAssocRing` zero. -/
theorem fieldOfFiniteOfAssoc_zero {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z)) :
    (letI := fieldOfFiniteOfAssoc hassoc; (0 : A)) = (0 : A) :=
  (rfl)

/-- Addition in {name}`fieldOfFiniteOfAssoc` agrees with the existing {name}`NonAssocRing` addition.
-/
theorem fieldOfFiniteOfAssoc_add {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x y : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; x + y) = x + y :=
  (rfl)

/-- Negation in {name}`fieldOfFiniteOfAssoc` agrees with the existing {name}`NonAssocRing` negation.
-/
theorem fieldOfFiniteOfAssoc_neg {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; -x) = -x :=
  (rfl)

/-- Subtraction in {name}`fieldOfFiniteOfAssoc` agrees with the existing {name}`NonAssocRing`
subtraction. -/
theorem fieldOfFiniteOfAssoc_sub {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x y : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; x - y) = x - y :=
  (rfl)

end TauCeti
