/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv
public import TauCeti.RepresentationTheory.Tensor.Pi.External

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-place equivalence between product Schur representations and rational Weyl modules

For a finite index type $`\Phi`, ranks $`N : \Phi \to \mathbb{N}`, Young diagrams
$`\mu : \Phi \to \operatorname{YoungDiagram}`, and determinant twists $`e : \Phi \to \mathbb{Z}`,
the product-group representation $`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` on
$`\left(\prod_{\tau} \operatorname{BoundedSSYT}(N(\tau), \mu(\tau))\right) \to R` acts by the
Kronecker product of the one-place Schur matrices $`\operatorname{schurRep}(\mu(\tau), e(\tau))`.
Identifying $`\left(\prod_{\tau} \operatorname{BoundedSSYT}(N(\tau), \mu(\tau))\right) \to R` with
the tensor product $`\bigotimes_{R,\,\tau} (\operatorname{BoundedSSYT}(N(\tau), \mu(\tau)) \to R)`
via the tensor product of standard bases gives an explicit {name}`Representation.Equiv` with the
external tensor product {name}`Representation.piExternalTensor` of the one-place representations
({forward}`TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor`) over any commutative ring
$`R`.

Over $`\mathbb{C}`, combining this identification with the one-place equivalence
{name}`TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep` shows that whenever
$`\operatorname{colLen}(\mu(\tau), 0) \le N(\tau)` for every $`\tau`,
$`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` is equivalent to the external tensor
product of the rational Weyl modules
$`\operatorname{rationalWeylRep}(\mathbb{C}, N(\tau), \operatorname{shift}(\operatorname{weightOfShape}(N(\tau), \mu(\tau)), e(\tau)))`
({forward}`TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep`),
and that $`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` is irreducible.

## Main definitions

* {forward}`TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor`: explicit equivalence over any
  commutative ring $`R` between $`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` and
  $`\operatorname{piExternalTensor}(\tau \mapsto \operatorname{ofGL}(\operatorname{schurRep}(\mu(\tau), e(\tau))))`.

## Main results

* {forward}`TauCeti.DualWeylModule.toMatrix_piExternalTensor_ofGL_schurRep`: in the tensor product
  of the standard bases, the matrix of the external tensor product of one-place Schur
  representations at $`g` equals $`\operatorname{prodSchurRep}(\mu, e, g)`.
* {forward}`TauCeti.DualWeylModule.ofGL_prodSchurRep_repr_eq_repr_piExternalTensor`: the coordinate
  action of $`\operatorname{prodSchurRep}(\mu, e, g)` agrees with
  {name}`Representation.piExternalTensor` in the tensor product of the standard bases.
* {forward}`TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor_symm_apply`: identifies the
  inverse map with the coordinate equivalence (equivFun) of the tensor product basis
  (Basis.piTensorProduct) of the standard bases (Pi.basisFun) over $`R`.
* {forward}`TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor_single`: evaluates the forward
  map on a standard basis vector the function {name}`Pi.single` at $`q` with value $`1` as
  $`\bigotimes_{R,\,\tau} \operatorname{single}(q(\tau), 1)`.
* {forward}`TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor_symm_tprod`: evaluates the
  inverse equivalence on pure tensors $`\bigotimes_{R,\,\tau} v(\tau)` as
  $`p \mapsto \prod_{\tau} v(\tau)(p(\tau))`.
* {forward}`TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep`:
  over $`\mathbb{C}`, equivalence with the external tensor product of rational Weyl modules when
  every $`\mu \tau` has at most $`N \tau` rows.
* {forward}`TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_weylRepOfShape`:
  the untwisted ($`e = 0`) equivalence with the external tensor product of
  {forward_lean (ns := TauCeti.DualWeylModule)}`weylRepOfShape` (with no row-count restriction).
* {forward}`TauCeti.DualWeylModule.isIrreducible_ofGL_prodSchurRep`: irreducibility of
  $`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` over $`\mathbb{C}`.

## Provenance

Original formalization with no external formal source; combines the one-place equivalence in
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv` with
{module}`TauCeti.RepresentationTheory.Tensor.Pi.External`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_ (2009), Chapter 5.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti.DualWeylModule

section CommRing

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
variable {N : Φ → ℕ} (μ : Φ → YoungDiagram) (e : Φ → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- In the tensor product of the standard bases, the matrix of the external tensor product of
the one-place Schur representations at {lean}`g` equals {lean}`prodSchurRep μ e g`. -/
theorem toMatrix_piExternalTensor_ofGL_schurRep (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    LinearMap.toMatrix
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ)))
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ)))
      (Representation.piExternalTensor
        (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g) =
      (prodSchurRep μ e g : Matrix _ _ R) := by
  ext p q
  rw [Representation.toMatrix_piExternalTensor, coe_prodSchurRep_eq_kroneckerPi,
    Matrix.kroneckerPi_apply]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simp [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply']

/-- In the tensor product of the standard bases, the coordinate action of {lean}`prodSchurRep μ e g`
agrees with the external tensor product of the one-place Schur representations. -/
theorem ofGL_prodSchurRep_repr_eq_repr_piExternalTensor (g : ∀ τ : Φ, GL (Fin (N τ)) R)
    (x : ⨂[R] τ, (BoundedSSYT (N τ) (μ τ) → R)) :
    Representation.ofGL (prodSchurRep (R := R) (N := N) μ e) g
        ((Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).repr x) =
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).repr
        (Representation.piExternalTensor
          (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g x) := by
  rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    ← toMatrix_piExternalTensor_ofGL_schurRep]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ x

/-- Over any commutative ring {lean}`R`, the product Schur representation
$`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` is equivalent to the external tensor
product of the one-place Schur representations
$`\operatorname{ofGL}(\operatorname{schurRep}(\mu(\tau), e(\tau)))`. -/
noncomputable def prodSchurRepEquivPiExternalTensor :
    (Representation.ofGL (prodSchurRep (R := R) (N := N) μ e)).Equiv
      (Representation.piExternalTensor fun τ ↦
        Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) :=
  (Representation.Equiv.ofBasisAction
    (Representation.piExternalTensor fun τ ↦
      Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ)))
    (Representation.ofGL (prodSchurRep (R := R) (N := N) μ e))
    (LinearEquiv.refl R _)
    (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ)))
    (fun g ↦ Representation.piExternalTensor
      (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g)
    (fun _ _ ↦ rfl)
    (ofGL_prodSchurRep_repr_eq_repr_piExternalTensor μ e)).symm

/-- The inverse of {name}`prodSchurRepEquivPiExternalTensor` is the coordinate equivalence
{lean}`(Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).equivFun`. -/
theorem prodSchurRepEquivPiExternalTensor_symm_apply
    (x : ⨂[R] τ, (BoundedSSYT (N τ) (μ τ) → R)) :
    (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm x =
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).equivFun x :=
  Representation.Equiv.ofBasisAction_apply _ _ _ _ _ _ _ x

/-- The inverse of {name}`prodSchurRepEquivPiExternalTensor` sends a pure tensor
{lean}`⨂ₜ[R] τ, v τ` to the coordinatewise product $`p \mapsto \prod_{\tau} v(\tau)(p(\tau))`. -/
@[simp]
theorem prodSchurRepEquivPiExternalTensor_symm_tprod
    (v : ∀ τ, BoundedSSYT (N τ) (μ τ) → R) (p : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm
      (PiTensorProduct.tprod R v) p = ∏ τ, v τ (p τ) := by
  rw [prodSchurRepEquivPiExternalTensor_symm_apply, Module.Basis.equivFun_apply,
    Basis.piTensorProduct_repr_tprod_apply]
  simp only [Pi.basisFun_repr]

/-- {name}`prodSchurRepEquivPiExternalTensor` sends the standard basis vector the function
{name}`Pi.single` at $`q` with value $`1` to the pure tensor
{lean}`⨂ₜ[R] τ, (Pi.single (q τ) 1 : BoundedSSYT (N τ) (μ τ) → R)`. -/
@[simp]
theorem prodSchurRepEquivPiExternalTensor_single (q : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e (Pi.single q 1) =
      PiTensorProduct.tprod R fun τ ↦ Pi.single (q τ) 1 := by
  apply (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm.injective
  ext p
  simp [Pi.single_apply, Finset.prod_boole, funext_iff, eq_comm]

end CommRing

section Complex

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
variable (N : Φ → ℕ) (μ : Φ → YoungDiagram) (e : Φ → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- *Multi-place equivalence with rational Weyl modules.* Over $`\mathbb{C}`, whenever
$`\operatorname{colLen}(\mu(\tau), 0) \le N(\tau)` for every $`\tau`,
$`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` is equivalent to the external tensor
product of
$`\operatorname{rationalWeylRep}(\mathbb{C}, N(\tau), \operatorname{shift}(\operatorname{weightOfShape}(N(\tau), \mu(\tau)), e(\tau)))`.
-/
theorem nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    Nonempty ((Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ e)).Equiv
      (Representation.piExternalTensor fun τ ↦
        rationalWeylRep ℂ (N τ) ((weightOfShape (N τ) (μ τ)).shift (e τ)))) :=
  ⟨(prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ e).trans
    (Representation.Equiv.piExternalTensor fun τ ↦
      Classical.choice (nonempty_equiv_ofGL_schurRep_rationalWeylRep (N τ) (μ τ) (hμ τ) (e τ)))⟩

/-- *Untwisted multi-place equivalence with polynomial Weyl modules.* Over $`\mathbb{C}`, for any
family of Young diagrams {lean}`μ`, {lean}`Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ 0)`
is equivalent to the external tensor product of
$`\operatorname{weylRepOfShape}(\mathbb{C}, N(\tau), \mu(\tau))`. -/
theorem nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_weylRepOfShape :
    Nonempty ((Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ 0)).Equiv
      (Representation.piExternalTensor fun τ ↦ weylRepOfShape ℂ (N τ) (μ τ))) :=
  ⟨(prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ 0).trans
    (Representation.Equiv.piExternalTensor fun τ ↦
      Classical.choice (nonempty_equiv_ofGL_schurRep_weylRepOfShape (N τ) (μ τ)))⟩

/-- Over $`\mathbb{C}`, $`\operatorname{ofGL}(\operatorname{prodSchurRep}(\mu, e))` is irreducible
whenever $`\operatorname{colLen}(\mu(\tau), 0) \le N(\tau)` for every $`\tau`. -/
theorem isIrreducible_ofGL_prodSchurRep (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    Representation.IsIrreducible (Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ e)) := by
  have hirr : ∀ τ, Representation.IsIrreducible
      (Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))) :=
    fun τ ↦ isIrreducible_ofGL_schurRep (N τ) (μ τ) (hμ τ) (e τ)
  exact (prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ e).symm.isIrreducible
    (Representation.isIrreducible_piExternalTensor (k := ℂ)
      (fun τ ↦ Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))) hirr)

end Complex

end TauCeti.DualWeylModule
