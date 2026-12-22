/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The cofree comodule as a comodule of functions

Let $`C` be a bialgebra over a commutative semiring $`R`, the coordinate algebra of an affine monoid
scheme $`G` when $`C` is commutative, and let $`M` be an $`R`-module. A tensor
$`F : M \otimes_{R} C` is an $`M`-valued regular function on $`G`: its value at a point $`g`, an
$`R`-algebra homomorphism from $`C` to $`A`, is {forward}`TauCeti.Comodule.pointCochain` applied to
$`M`, $`g` and $`F`, an element of $`A \otimes_{R} M`, obtained by pushing the $`C`-factor of $`F`
through $`g`. This file reads the structure of the cofree comodule {name}`TauCeti.Comodule.cofree`
(for $`R`, $`C` and $`M`) on $`M \otimes_{R} C` in these terms:

* the counit projection {name}`TauCeti.Comodule.cofreeCounit` is evaluation at the identity point;
* a point $`a` acts by right translation, $`(a \cdot F)(g) = F(g a)`.

Neither statement needs a hypothesis on $`M`, and both hold for points with values in every
commutative $`R`-algebra, not only in $`R`. Right translation passes to every comodule $`N` with a
comodule morphism $`\iota : N \to M \otimes_{R} C`, in particular to the subcomodules of
$`M \otimes_{R} C`: such a morphism is a family of functions on which the points of $`G` act by
right translation.

Over a Hopf algebra, the antipode replaces a function $`F` by $`F'(g) = F(g^{-1})`, the value of
$`(id \otimes S) F` ({name}`TauCeti.Comodule.pointCochain_lTensor_antipode`), and right translation
becomes left translation by the inverse, $`(a \cdot F')(g) = F'(a^{-1} g)`.

## Main declarations

* {forward}`TauCeti.Comodule.pointCochain_convOne`: the value of $`F` at the identity point
  is $`1 \otimes (id \otimes \varepsilon) F`.
* {forward}`TauCeti.Comodule.liftBaseChange_pointCochain_comp_endOfPoint_cofree`: evaluating at $`g`
  after acting by a point $`a` is evaluating at $`g \cdot a`.
* {forward}`TauCeti.Comodule.Hom.liftBaseChange_pointCochain_comp_endOfPoint`: the same for a
  comodule with a morphism to the cofree comodule.
* {forward}`TauCeti.Comodule.Hom.liftBaseChange_pointCochain_lTensor_antipode_comp_endOfPoint`: over
  a Hopf algebra, points act on the functions with inverted argument by left translation by the
  inverse.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., I.2.7 and I.3.3.
-/

public section

open scoped TensorProduct
open WithConv

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.Comodule

variable {R C A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable (M : Type*) [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module R N]

section Bialgebra

variable [Semiring C] [Bialgebra R C]

/-- *Evaluation at the identity.* The value of an {lean}`M`-valued function $`F : M \otimes_{R} C`
at the identity point is its counit projection $`(id \otimes \varepsilon) F`, extended to the value
algebra. -/
@[simp]
theorem pointCochain_convOne (F : M ⊗[R] C) :
    pointCochain M (1 : WithConv (C →ₐ[R] A)).ofConv F = 1 ⊗ₜ[R] cofreeCounit R C M F := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  | tmul m c =>
    rw [pointCochain_tmul, cofreeCounit_tmul, AlgHom.convOne_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- *Right translation.* A point {lean}`a` acts on the cofree comodule $`M \otimes_{R} C` of
{lean}`M`-valued functions by right translation: evaluating at a point {lean}`g` after acting by
{lean}`a` is evaluating at the product $`g \cdot a`. -/
theorem liftBaseChange_pointCochain_comp_endOfPoint_cofree (g a : WithConv (C →ₐ[R] A)) :
    (pointCochain M g.ofConv).liftBaseChange A ∘ₗ endOfPoint (M ⊗[R] C) a.ofConv =
      (pointCochain M (g * a).ofConv).liftBaseChange A := by
  refine TensorProduct.AlgebraTensorModule.ext fun r F ↦ ?_
  rw [LinearMap.comp_apply, endOfPoint_tmul, map_smul, LinearMap.liftBaseChange_tmul,
    pointCochain_convMul]
  congr 1
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul m c =>
    rw [cofree_coact_tmul, LinearMap.lTensor_tmul]
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul x y => simp [TensorProduct.smul_tmul', mul_comm]

variable {M} [Comodule R C N]

/-- *Right translation of a family of functions.* A comodule morphism
$`\iota : N \to M \otimes_{R} C` to the cofree comodule reads the elements of {lean}`N` as
{lean}`M`-valued functions, on which a point {lean}`a` acts by right translation: evaluating at a
point {lean}`g` after acting by {lean}`a` is evaluating at the product $`g \cdot a`. -/
theorem Hom.liftBaseChange_pointCochain_comp_endOfPoint (ι : Hom R C N (M ⊗[R] C))
    (g a : WithConv (C →ₐ[R] A)) :
    (pointCochain M g.ofConv ∘ₗ ι.toLinearMap).liftBaseChange A ∘ₗ endOfPoint N a.ofConv =
      (pointCochain M (g * a).ofConv ∘ₗ ι.toLinearMap).liftBaseChange A := by
  rw [LinearMap.liftBaseChange_comp, LinearMap.comp_assoc, baseChange_comp_endOfPoint,
    ← LinearMap.comp_assoc, liftBaseChange_pointCochain_comp_endOfPoint_cofree,
    ← LinearMap.liftBaseChange_comp]

end Bialgebra

section HopfAlgebra

variable {M} [Semiring C] [HopfAlgebra R C] [Comodule R C N]

/-- *Left translation of the functions with inverted argument.* Over a Hopf algebra, let a comodule
morphism $`\iota : N \to M \otimes_{R} C` to the cofree comodule read the elements of {lean}`N` as
{lean}`M`-valued functions $`F`, and let $`F'(g) = F(g^{-1})` be the value of $`(id \otimes S) F`. A
point {lean}`a` acts on the functions $`F'` by left translation by its inverse:
$`(a \cdot F')(g) = F'(a^{-1} g)`. -/
theorem Hom.liftBaseChange_pointCochain_lTensor_antipode_comp_endOfPoint
    (ι : Hom R C N (M ⊗[R] C)) (g a : WithConv (C →ₐ[R] A)) :
    (pointCochain M g.ofConv ∘ₗ (HopfAlgebra.antipode R (A := C)).lTensor M ∘ₗ
          ι.toLinearMap).liftBaseChange A ∘ₗ endOfPoint N a.ofConv =
      (pointCochain M (a⁻¹ * g).ofConv ∘ₗ (HopfAlgebra.antipode R (A := C)).lTensor M ∘ₗ
        ι.toLinearMap).liftBaseChange A := by
  have key (p : WithConv (C →ₐ[R] A)) :
      pointCochain M p.ofConv ∘ₗ (HopfAlgebra.antipode R (A := C)).lTensor M =
        pointCochain M (p⁻¹).ofConv :=
    LinearMap.ext (pointCochain_lTensor_antipode M p)
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, key, key, mul_inv_rev, inv_inv]
  exact ι.liftBaseChange_pointCochain_comp_endOfPoint g⁻¹ a

end HopfAlgebra

end TauCeti.Comodule
