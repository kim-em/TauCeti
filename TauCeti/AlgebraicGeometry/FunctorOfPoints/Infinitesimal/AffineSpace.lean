/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.InfinitesimallyLinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Tangent spaces of affine space

The affine space $`\mathbb{A}^{\sigma}` over $`R` is the affine functor $`h_{R[X_i | i \in \sigma]}`
represented by the polynomial algebra $`\operatorname{MvPolynomial}(\sigma, R)` (definitionally
the object of
{name (scope := "TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation")}`CommAlgCat.free`
$`R` at $`\sigma`). Its $`A`-points are the families $`\sigma \to A`, and its tangent space at any
$`A`-point $`x` is $`A^{\sigma}` with the obvious module structure: a tangent vector is
a dual-number point $`X_i \mapsto x_i + d_i \varepsilon`, and corresponds to $`d : \sigma \to A`.
For $`\sigma` a singleton and $`A = k` a field this gives $`T_0 \mathbb{A}^1_k = k`.

## Main declarations

* {forward}`TauCeti.FunctorOfPoints.mvPolynomialDerivationLinearEquiv`: for an $`A`-point $`x` of
  $`\mathbb{A}^{\sigma}`, derivations $`\operatorname{MvPolynomial}(\sigma, R) \to A` are the
  families $`\sigma \to A`, $`A`-linearly.
* {forward}`TauCeti.FunctorOfPoints.tangentSpaceMvPolynomialLinearEquiv`: the tangent space of
  $`\mathbb{A}^{\sigma}` at $`x`, with its intrinsic module structure, is $`A`-linearly equivalent
  to $`\sigma \to A`.
* {forward}`TauCeti.FunctorOfPoints.tangentSpaceAffineLineLinearEquiv`: the tangent space of the
  affine line at any $`A`-point is $`A`.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt MvPolynomial

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R] {σ : Type u} {A : CommAlgCat.{u} R}

/-- For an {lean}`A`-point {lean}`x` of $`\mathbb{A}^{\sigma}`, {lean}`R`-derivations
{lean}`MvPolynomial σ R → A` are determined by their values on the variables, {lean}`A`-linearly. -/
noncomputable def mvPolynomialDerivationLinearEquiv
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    Derivation R (CommAlgCat.of R (MvPolynomial σ R)) A ≃ₗ[A] (σ → A) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  { (mkDerivationEquiv (σ := σ) (A := A) R).symm with
    map_smul' c D := funext fun i ↦ smul_apply D c (X i) }

@[simp]
lemma mvPolynomialDerivationLinearEquiv_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A)))
    (D : letI := corepresentablePointAlgebra x; Derivation R (CommAlgCat.of R (MvPolynomial σ R)) A)
    (i : σ) :
    mvPolynomialDerivationLinearEquiv x D i = D (X i) :=
  (rfl)

@[simp]
lemma mvPolynomialDerivationLinearEquiv_symm_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) (d : σ → A) :
    letI := corepresentablePointAlgebra x
    haveI := corepresentablePoint_isScalarTower x
    (mvPolynomialDerivationLinearEquiv x).symm d = mkDerivation R d :=
  (rfl)

/-- *The tangent space of affine space.* At any {lean}`A`-point {lean}`x` of $`\mathbb{A}^{\sigma}`,
the tangent space with its intrinsic module structure is $`A^{\sigma}`: a tangent vector
$`X_i \mapsto x_i + d_i \varepsilon` corresponds to $`d`. -/
noncomputable def tangentSpaceMvPolynomialLinearEquiv
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) x ≃ₗ[A] (σ → A) :=
  letI := corepresentablePointAlgebra x
  (tangentSpaceCorepresentableLinearEquivIntrinsic x).trans
    (mvPolynomialDerivationLinearEquiv x)

@[simp]
lemma tangentSpaceMvPolynomialLinearEquiv_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) x) (i : σ) :
    tangentSpaceMvPolynomialLinearEquiv x v i = snd (v.val.unop.hom (X i)) := by
  let := corepresentablePointAlgebra x
  rw [tangentSpaceMvPolynomialLinearEquiv, LinearEquiv.trans_apply,
    mvPolynomialDerivationLinearEquiv_apply, tangentSpaceCorepresentableLinearEquivIntrinsic_apply,
    tangentSpaceCorepresentableEquiv_apply]

/-- The tangent vector of $`\mathbb{A}^{\sigma}` at {lean}`x` with coordinates {lean}`d` is the
dual-number point $`X_i \mapsto x_i + d_i \varepsilon`. -/
@[simp]
lemma tangentSpaceMvPolynomialLinearEquiv_symm_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) (d : σ → A)
    (i : σ) :
    ((tangentSpaceMvPolynomialLinearEquiv x).symm d).val.unop.hom (X i) =
      inl (x.unop.hom (X i)) + inr (d i) := by
  let := corepresentablePointAlgebra x
  have := corepresentablePoint_isScalarTower x
  have h : (tangentSpaceMvPolynomialLinearEquiv x).symm d =
      (tangentSpaceCorepresentableEquiv x).symm (mkDerivation R d) :=
    (tangentSpaceMvPolynomialLinearEquiv x).injective <| funext fun j ↦ by
      rw [LinearEquiv.apply_symm_apply, tangentSpaceMvPolynomialLinearEquiv_apply,
        tangentSpaceCorepresentableEquiv_symm_apply]
      simp
  rw [h, tangentSpaceCorepresentableEquiv_symm_apply, mkDerivation_X]

/-- *The tangent space of the affine line.* At any {lean}`A`-point of $`\mathbb{A}^1`, the tangent
space is {lean}`A`. For $`A = k` a field and the origin this is $`T_0 \mathbb{A}^1_k = k`. -/
noncomputable def tangentSpaceAffineLineLinearEquiv
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))) x ≃ₗ[A] A :=
  (tangentSpaceMvPolynomialLinearEquiv x).trans (LinearEquiv.funUnique PUnit A A)

@[simp]
lemma tangentSpaceAffineLineLinearEquiv_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))) x) :
    tangentSpaceAffineLineLinearEquiv x v = snd (v.val.unop.hom (X PUnit.unit)) := by
  simp [tangentSpaceAffineLineLinearEquiv]

/-- The tangent vector of $`\mathbb{A}^1` at {lean}`x` with coordinate {lean}`a` is the dual-number
point $`X \mapsto x + a \varepsilon`. -/
@[simp]
lemma tangentSpaceAffineLineLinearEquiv_symm_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))).obj (op (op A)))
    (a : A) :
    ((tangentSpaceAffineLineLinearEquiv x).symm a).val.unop.hom (X PUnit.unit) =
      inl (x.unop.hom (X PUnit.unit)) + inr a := by
  rw [tangentSpaceAffineLineLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    tangentSpaceMvPolynomialLinearEquiv_symm_apply]
  simp

end TauCeti.FunctorOfPoints
