/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.Killing
public import TauCeti.LinearAlgebra.BilinearForm.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# An orthonormal basis of $`sp l \mathbb{R}` for the Cartan metric

Over $`\mathbb{R}`, the Cartan metric $`\langle X, Y\rangle = -\kappa(X, \theta(Y))` of the
symplectic Lie algebra $`sp l \mathbb{R}`, where $`\kappa` is the Killing form and
$`\theta X = -X^T` the Cartan involution, is a positive definite symmetric bilinear form
({name}`LieAlgebra.Symplectic.isCartanInvolution_cartanInvolution`); it is
$`(2 n + 2) \operatorname{trace}(X Y^T)`
({name}`LieAlgebra.Symplectic.twistedKillingForm_cartanInvolution_apply`). This file chooses a basis
of $`sp l \mathbb{R}` that is orthonormal for it
({name}`LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one`).

## Main definitions

* {forward}`LieAlgebra.Symplectic.cartanBasis` of $`l`: an orthonormal basis of $`sp l \mathbb{R}`
  for the Cartan metric.

## Main results

* {forward}`LieAlgebra.Symplectic.toMatrix₂_cartanBasis`: the Cartan metric has the identity matrix
  in {forward (full := LieAlgebra.Symplectic.cartanBasis)}`cartanBasis`.
-/

public section

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace LieAlgebra.Symplectic

variable (l) in
/-- *An orthonormal basis of {lean}`sp l ℝ` for its Cartan metric*
$`\langle X, Y\rangle = -\kappa(X, \theta(Y))`, which is $`(2 n + 2) \operatorname{trace}(X Y^T)`
({name}`LieAlgebra.Symplectic.twistedKillingForm_cartanInvolution_apply`).
-/
def cartanBasis : Basis (Fin (finrank ℝ (sp l ℝ))) ℝ (sp l ℝ) :=
  (LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one
    (isCartanInvolution_cartanInvolution (l := l)).isSymm_twistedKillingForm
    isCartanInvolution_cartanInvolution.posDef_twistedKillingForm).choose

/-- The Cartan metric has the identity matrix in {name}`cartanBasis`. -/
theorem toMatrix₂_cartanBasis :
    LinearMap.toMatrix₂ (cartanBasis l) (cartanBasis l)
      (cartanInvolution l ℝ).twistedKillingForm = 1 :=
  (LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one
    (isCartanInvolution_cartanInvolution (l := l)).isSymm_twistedKillingForm
    isCartanInvolution_cartanInvolution.posDef_twistedKillingForm).choose_spec

end LieAlgebra.Symplectic
