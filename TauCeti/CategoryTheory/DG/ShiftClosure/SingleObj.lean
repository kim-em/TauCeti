/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.ShiftClosure.Basic
public import TauCeti.CategoryTheory.DG.SingleObj
import scripts.DocRoles

set_option doc.verso true

/-!
# The shift closure of the one-object differential graded category of an algebra

For a differential graded algebra $`(A, d)`, the shift closure of its one-object differential graded
category {name}`TauCeti.DGSingleObj` of $`h` has the objects $`\star[r]`, and a morphism
$`\star[r] \to \star[s]` of degree $`n` is an element of $`A` of degree $`n + s - r`. This file
names that element, {forward}`TauCeti.DGSingleObj.shiftCoeff`, and computes the differential and
composition of the shift closure on it: the differential is $`(-1)^{s - r} d`, and composition is
multiplication in the reversed order with the product of the shift-closure sign and the Koszul sign
of the one-object category.

These formulas turn statements about matrices of morphisms between shifted copies of $`\star`, such
as the twisting matrices of one-sided twisted complexes over $`A`, into identities in $`A`.

## Main definitions

* {forward}`TauCeti.DGSingleObj.shiftCoeff`: the element of $`A` underlying a morphism
  $`\star[r] \to \star[s]`.
* {forward}`TauCeti.DGSingleObj.ofShiftCoeff`: the morphism $`\star[r] \to \star[s]` with a given
  underlying element.

## Main results

* {forward}`TauCeti.DGSingleObj.shiftCoeff_injective`: a morphism is determined by its underlying
  element.
* {forward}`TauCeti.DGSingleObj.shiftCoeff_dgId`: the identity is $`1`.
* {forward}`TauCeti.DGSingleObj.shiftCoeff_dgDifferential`: the differential is $`(-1)^{s - r} d`.
* {forward}`TauCeti.DGSingleObj.shiftCoeff_dgComp`: composition is signed multiplication in the
  reversed order.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace DGSingleObj

variable {R : Type u} {A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

/-- The element of {lean}`A` underlying a morphism $`\star[r] \to \star[s]` of degree {lean}`n` of
the shift closure of the one-object differential graded category: it has degree $`n + s - r`. -/
noncomputable def shiftCoeff {X Y : DGShiftClosure (DGSingleObj h)} {n : ℤ} :
    DGHom R n X Y →ₗ[R] A :=
  (𝒜 _).subtype ∘ₗ (dgHomEquiv X.obj Y.obj _).toLinearMap ∘ₗ
    (DGShiftClosure.dgHomEquiv R X Y n).toLinearMap

theorem shiftCoeff_apply {X Y : DGShiftClosure (DGSingleObj h)} {n : ℤ} (f : DGHom R n X Y) :
    shiftCoeff f = (dgHomEquiv X.obj Y.obj _ (DGShiftClosure.dgHomEquiv R X Y n f) : A) :=
  (rfl)

/-- The underlying element of a morphism $`\star[r] \to \star[s]` of degree {lean}`n` has degree
$`n + s - r`.
-/
theorem shiftCoeff_mem {X Y : DGShiftClosure (DGSingleObj h)} {n : ℤ} (f : DGHom R n X Y) :
    shiftCoeff f ∈ 𝒜 (n + (Y.shift - X.shift)) :=
  (dgHomEquiv X.obj Y.obj _ (DGShiftClosure.dgHomEquiv R X Y n f)).property

/-- A morphism of the shift closure is determined by its underlying element. -/
theorem shiftCoeff_injective {X Y : DGShiftClosure (DGSingleObj h)} {n : ℤ} :
    Function.Injective (shiftCoeff (X := X) (Y := Y) (n := n)) := fun _ _ hfg ↦
  (DGShiftClosure.dgHomEquiv R X Y n).injective <|
    (dgHomEquiv X.obj Y.obj _).injective <| Subtype.ext hfg

/-- The morphism $`\star[r] \to \star[s]` of degree {lean}`n` of the shift closure of the one-object
differential graded category whose underlying element is {lean}`a`, of degree $`n + s - r`. -/
noncomputable def ofShiftCoeff {X Y : DGShiftClosure (DGSingleObj h)} {n : ℤ} (a : A)
    (ha : a ∈ 𝒜 (n + (Y.shift - X.shift))) : DGHom R n X Y :=
  (DGShiftClosure.dgHomEquiv R X Y n).symm <| (dgHomEquiv X.obj Y.obj _).symm ⟨a, ha⟩

/-- The morphism with underlying element {lean}`a` has underlying element {lean}`a`. -/
@[simp]
theorem shiftCoeff_ofShiftCoeff {X Y : DGShiftClosure (DGSingleObj h)} {n : ℤ} (a : A)
    (ha : a ∈ 𝒜 (n + (Y.shift - X.shift))) :
    shiftCoeff (ofShiftCoeff (X := X) (Y := Y) a ha) = a := by
  simp [ofShiftCoeff, shiftCoeff_apply]

/-- A morphism is the morphism with its underlying element. -/
@[simp]
theorem ofShiftCoeff_shiftCoeff {X Y : DGShiftClosure (DGSingleObj h)} {n : ℤ}
    (f : DGHom R n X Y) : ofShiftCoeff (shiftCoeff f) (shiftCoeff_mem f) = f :=
  shiftCoeff_injective (shiftCoeff_ofShiftCoeff _ _)

/-- The identity of $`\star[r]` in the shift closure has underlying element $`1`. -/
@[simp↓]
theorem shiftCoeff_dgId (X : DGShiftClosure (DGSingleObj h)) : shiftCoeff (dgId R X) = 1 := by
  have hcast {p q : ℤ} (hpq : p = q) (f : DGHom R p X.obj X.obj) :
      (dgHomEquiv X.obj X.obj q (((dgHomComplex R X.obj X.obj).XIsoOfEq hpq).hom f) : A) =
        dgHomEquiv X.obj X.obj p f := by
    subst hpq
    rfl
  rw [shiftCoeff_apply, DGShiftClosure.dgHomEquiv_dgId, hcast, dgHomEquiv_dgId]

/-- The *differential of the shift closure* on underlying elements: for
$`f \colon \star[r] \to \star[s]`, it is $`(-1)^{s - r} d`. -/
@[simp↓]
theorem shiftCoeff_dgDifferential {X Y : DGShiftClosure (DGSingleObj h)} (n : ℤ)
    (f : DGHom R n X Y) :
    shiftCoeff (dgDifferential R n f) = (Y.shift - X.shift).negOnePow • d (shiftCoeff f) := by
  rw [shiftCoeff_apply, shiftCoeff_apply, DGShiftClosure.dgHomEquiv_dgDifferential,
    map_zsmul_unit, Units.smul_def, Units.smul_def, Submodule.coe_smul_of_tower,
    dgHomEquiv_dgHomComplex_d (by ring)]

/-- *Composition in the shift closure* on underlying elements: a degree-{lean}`p` morphism
$`f \colon \star[r] \to \star[s]` followed by $`g \colon \star[s] \to \star[t]` of degree {lean}`q`
is $`g \cdot f`, with the sign $`(-1)^{(t - s) \cdot (p + s - r)}` of the shift closure and the
Koszul sign of the one-object category for the degrees $`p + s - r` and $`q + t - s` of the
underlying elements. -/
@[simp↓]
theorem shiftCoeff_dgComp {X Y Z : DGShiftClosure (DGSingleObj h)} {p q n : ℤ}
    (f : DGHom R p X Y) (g : DGHom R q Y Z) (hpq : p + q = n) :
    shiftCoeff (dgComp R f g hpq) =
      ((Z.shift - Y.shift) * (p + (Y.shift - X.shift))).negOnePow •
        ((p + (Y.shift - X.shift)) * (q + (Z.shift - Y.shift))).negOnePow •
          (shiftCoeff g * shiftCoeff f) := by
  rw [shiftCoeff_apply, shiftCoeff_apply, shiftCoeff_apply, DGShiftClosure.dgHomEquiv_dgComp,
    map_zsmul_unit, Units.smul_def, Submodule.coe_smul_of_tower, dgHomEquiv_dgComp,
    ← Units.smul_def]

end DGSingleObj

end TauCeti
