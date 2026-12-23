/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated integral cup products with coefficients in {lean}`ULift ℤ`

Euler classes of real and complex vector bundles
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass")}`TauCeti.complexEulerClass`)
live in the singular cohomology of the base with chain coefficients and cochain values the copy
{lean}`ULift ℤ` of the integers, and the Whitney product formula multiplies them by the cup product
along the isomorphism
$`\operatorname{ULift} \mathbb{Z} \otimes \operatorname{ULift} \mathbb{Z} \cong \operatorname{ULift} \mathbb{Z}`,
$`a \otimes b \mapsto a b` ({name}`ModuleCat.uliftTensorSelfIso`).

This file defines the iterated cup product $`c_0 \smile (c_1 \smile (\cdots \smile c_r))` of
$`r + 1` classes of degree two in this convention, nested to the right, as a multilinear map
$`(H^2(X; \mathbb{Z}))^{r + 1} \to H^{2r + 2}(X; \mathbb{Z})`
({forward}`TopCat.degreeTwoCupMultilinear`), and proves that it is natural in $`X`
({forward}`TopCat.singularCohomologyMap_degreeTwoCupMultilinear`). The target degree $`2r + 2` is
the degree of the Euler class of a complex vector bundle of rank $`r + 1`, so the iterated product
of the first Chern classes of $`r + 1` line bundles is directly comparable with the Euler class of
their direct sum.

## Main definitions

* {forward_lean}`TopCat.degreeTwoCupMultilinear X r`: the iterated cup product of $`r + 1` classes
  of degree two.

## Main results

* {forward}`TopCat.degreeTwoCupMultilinear_zero_apply`: the product of one class is that class.
* {forward}`TopCat.degreeTwoCupMultilinear_succ_apply`: the product of $`r + 2` classes is the cup
  product of the first one with the product of the others.
* {forward}`TopCat.singularCohomologyMap_degreeTwoCupMultilinear`: naturality of the iterated cup
  product.
-/

public section

noncomputable section

open CategoryTheory

namespace TopCat

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable (X : TopCat.{0})

/-- The *iterated cup product* $`c_0 \smile (c_1 \smile (\cdots \smile c_r))` of $`r + 1` classes of
degree two in the singular cohomology of {lean}`X` with chain coefficients and cochain values
{lean}`ULift ℤ`, nested to the right, for the cup product along
{name}`ModuleCat.uliftTensorSelfIso`: a multilinear map
$`(H^2(X; \mathbb{Z}))^{r + 1} \to H^{2r + 2}(X; \mathbb{Z})`. This is the convention of the Euler
classes
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass")}`TauCeti.complexEulerClass`.
-/
def degreeTwoCupMultilinear : (r : ℕ) → MultilinearMap (RingHom.id ℤ)
    (fun _ : Fin (r + 1) ↦ X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
      (2 * r + 2))
  | 0 => MultilinearMap.ofSubsingleton (ι := Fin 1) (RingHom.id ℤ) _ _ 0 LinearMap.id
  | r + 1 => MultilinearMap.mk'
      (fun c ↦ X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * r + 2) (2 * (r + 1) + 2) (by omega) (c 0)
        (degreeTwoCupMultilinear r (Fin.tail c)))
      (fun c i a b ↦ by cases i using Fin.cases <;> simp [Ne.symm])
      (fun c i k a ↦ by cases i using Fin.cases <;> simp [Ne.symm])

/-- The iterated cup product of a single class is that class. -/
@[simp]
theorem degreeTwoCupMultilinear_zero_apply
    (c : Fin 1 → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    X.degreeTwoCupMultilinear 0 c = c 0 :=
  (rfl)

/-- The iterated cup product of $`r + 2` classes is the cup product of the first one with the
iterated cup product of the others. -/
theorem degreeTwoCupMultilinear_succ_apply (r : ℕ)
    (c : Fin (r + 2) → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    X.degreeTwoCupMultilinear (r + 1) c =
      X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        2 (2 * r + 2) (2 * (r + 1) + 2) (by omega) (c 0)
        (X.degreeTwoCupMultilinear r (Fin.tail c)) :=
  (rfl)

/-- *Naturality of the iterated cup product*: pulling back an iterated cup product along a
continuous map {lean}`f` is the iterated cup product of the pulled-back classes. -/
theorem singularCohomologyMap_degreeTwoCupMultilinear {Y : TopCat.{0}} (f : Y ⟶ X) (r : ℕ)
    (c : Fin (r + 1) → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    TopCat.singularCohomologyMap f (2 * r + 2) (X.degreeTwoCupMultilinear r c) =
      Y.degreeTwoCupMultilinear r (fun j ↦ TopCat.singularCohomologyMap f 2 (c j)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [degreeTwoCupMultilinear_succ_apply, degreeTwoCupMultilinear_succ_apply,
      ← singularCup_naturality, ih]
    rfl

end TopCat
