/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.Algebra.MonoidAlgebra.Ideal
public import TauCeti.Algebra.MonoidAlgebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products with monoid algebras

This file records the standard linear identification of a tensor product with a monoid algebra
as a space of finitely supported functions.

It also shows that the formation of the quotient of an additive monoid algebra by a monomial ideal
commutes with base change. For a commutative ring $`R`, a commutative additive monoid $`M`, every
set $`D \subseteq M` (translation-stable or not) and every $`R`-algebra $`S`, the scalar extension
$`S \otimes_{R} (R[M] / (D))` is the quotient $`S[M] / (D)` by the ideal spanned by the same
monomials over $`S`.

## Main definitions

* {forward}`TauCeti.MonoidAlgebra.tensorEquivFinsupp`: the linear equivalence
  $`k[G] \otimes W \simeq_{k} (G \to_0 W)`.
* {forward}`MonoidAlgebra.piTensorEquiv`: the $`R`-linear equivalence
  $`(P \to R[M]) \otimes_{R} (Q \to R[N]) \simeq_{R} (P \times Q \to R[M \times N])` built from
  {name}`MonoidAlgebra.tensorEquiv`, sending $`v \otimes w` to $`(x, y) \mapsto v x \otimes w y`
  ({forward}`MonoidAlgebra.piTensorEquiv_tmul`); the augmentation of its $`(q, q')`-component is
  computed by {forward}`MonoidAlgebra.augmentation_piTensorEquiv_apply`.
* {forward}`AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv`: the base change of the quotient by a
  monomial ideal is the quotient by the same monomial ideal over the new coefficients.

## Main results

* {forward}`TauCeti.MonoidAlgebra.tensorEquivFinsupp_single_tmul` and
  {forward}`TauCeti.MonoidAlgebra.tensorEquivFinsupp_symm_single`: the equivalence and its inverse
  on generators.
* {forward}`MonoidAlgebra.coeff_tensorEquiv_tmul`, with its additive version: under Mathlib's
  {name}`MonoidAlgebra.tensorEquiv`, the $`R`-linear equivalence
  $`R[M] \otimes_{R} R[N] \simeq_{R} R[M \times N]`, the coefficient of $`x \otimes y`
  at $`(m, n)` is $`x(m) y(n)`.
* {forward}`MonoidAlgebra.tensorEquiv_tmul`: for monoids $`M` and $`N`, $`x \otimes y` is the
  product of the images of $`x` and $`y` under $`M \to M \times N` and $`N \to M \times N`.
* {forward}`MonoidAlgebra.augmentation_tensorEquiv_tmul`: the augmentation of
  $`x \otimes y \in R[M \times N]` is the product of the augmentations of $`x` and $`y`.
* {forward}`MonoidAlgebra.scalarTensorEquiv_one_tmul` and
  {forward}`MonoidAlgebra.scalarTensorEquiv_comp_includeRight`, with their additive versions:
  Mathlib's base change $`S \otimes_R R[M] \simeq_{S} S[M]` (an isomorphism of $`S`-algebras),
  restricted to $`1 \otimes R[M]`, is the coefficient change $`R \to S`.
* {forward}`AddMonoidAlgebra.ext_threefold'`: linear maps out of $`M \otimes (R[G] \otimes N)` are
  determined by their values on $`m \otimes (\operatorname{single}(g, 1) \otimes n)`.
* {forward}`AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv_tmul` and
  {forward}`AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv_symm_mk_single`: the base-change
  equivalence of monomial quotients on pure tensors, and its inverse on classes of monomials.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.MonoidAlgebra

variable {k G W : Type*} [CommSemiring k] [AddCommMonoid W] [Module k W]

variable (k G W) in
/-- The standard identification $`k[G] \otimes W \simeq_{k} (G \to_0 W)` (a $`k`-linear
equivalence), sending $`\operatorname{single}(g, r) \otimes w` to
$`\operatorname{single}(g, r \cdot w)`. -/
def tensorEquivFinsupp : _root_.MonoidAlgebra k G ⊗[k] W ≃ₗ[k] G →₀ W := by
  classical
  exact TensorProduct.congr (_root_.MonoidAlgebra.coeffLinearEquiv k) (.refl k W) ≪≫ₗ
    TensorProduct.finsuppScalarLeft k W G

/-- The tensor/Finsupp equivalence sends a pure tensor supported at {lean}`g` to a Finsupp supported
at {lean}`g`. -/
@[simp]
theorem tensorEquivFinsupp_single_tmul (g : G) (r : k) (w : W) :
    tensorEquivFinsupp k G W (_root_.MonoidAlgebra.single g r ⊗ₜ[k] w) =
      Finsupp.single g (r • w) := by
  simp [tensorEquivFinsupp, TensorProduct.finsuppScalarLeft_apply_tmul]

/-- The inverse of the tensor/Finsupp equivalence sends a Finsupp supported at {lean}`g` to a pure
tensor supported at {lean}`g`. -/
@[simp]
theorem tensorEquivFinsupp_symm_single (g : G) (w : W) :
    (tensorEquivFinsupp k G W).symm (Finsupp.single g w) =
      _root_.MonoidAlgebra.single g (1 : k) ⊗ₜ[k] w := by
  simp [LinearEquiv.symm_apply_eq]

end TauCeti.MonoidAlgebra

namespace MonoidAlgebra

open TensorProduct

/-- The coefficient of $`x \otimes y \in R[M \times N]` at $`(m, n)` is $`x(m) y(n)`. -/
@[to_additive (dont_translate := R)
/-- The coefficient of `x ⊗ y ∈ R[M × N]` at `(m, n)` is `x(m) y(n)`. -/]
theorem coeff_tensorEquiv_tmul {R M N : Type*} [CommSemiring R] (x : MonoidAlgebra R M)
    (y : MonoidAlgebra R N) (g : M × N) :
    (tensorEquiv R (x ⊗ₜ y)).coeff g = x.coeff g.1 * y.coeff g.2 := by
  obtain ⟨m, n⟩ := g
  simp [finsuppTensorFinsupp'_apply_apply]

section Mul

variable {R M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]

/-- Under {name}`MonoidAlgebra.tensorEquiv`, $`x \otimes y \in R[M \times N]` is the product of the
images of {lean}`x` under $`M \to M \times N` and of {lean}`y` under $`N \to M \times N`. -/
theorem tensorEquiv_tmul (x : MonoidAlgebra R M) (y : MonoidAlgebra R N) :
    tensorEquiv R (x ⊗ₜ y) =
      mapDomainRingHom R (MonoidHom.inl M N) x * mapDomainRingHom R (MonoidHom.inr M N) y := by
  induction x using induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_tmul, map_add, h₁, h₂, map_add, add_mul]
  | single m r =>
    induction y using induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [tmul_add, map_add, h₁, h₂, map_add, mul_add]
    | single n s => simp

/-- Under {name}`MonoidAlgebra.tensorEquiv`, the augmentation of $`x \otimes y \in R[M \times N]` is
the product of the augmentations of {lean}`x` and {lean}`y`. -/
@[simp]
theorem augmentation_tensorEquiv_tmul (x : MonoidAlgebra R M) (y : MonoidAlgebra R N) :
    augmentation R (M × N) (tensorEquiv R (x ⊗ₜ y)) = augmentation R M x * augmentation R N y := by
  rw [tensorEquiv_tmul, map_mul, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom,
    ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]

end Mul

section Pi

variable (R M N P Q : Type*) [CommSemiring R] [Fintype P] [DecidableEq P] [Fintype Q]
  [DecidableEq Q]

/-- Families of elements of $`R[M]` on {lean}`P` tensored with families of elements of $`R[N]` on
{lean}`Q` are the families of elements of $`R[M \times N]` on $`P \times Q`:
$`v \otimes w \mapsto ((x, y) \mapsto v x \otimes w y)`, through Mathlib's
{name}`MonoidAlgebra.tensorEquiv`. -/
def piTensorEquiv :
    (P → MonoidAlgebra R M) ⊗[R] (Q → MonoidAlgebra R N) ≃ₗ[R] (P × Q → MonoidAlgebra R (M × N)) :=
  TensorProduct.piLeft R _ (fun _ : P ↦ MonoidAlgebra R M) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ TensorProduct.piRight R R _ _ ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ tensorEquiv R) ≪≫ₗ
    (LinearEquiv.curry R _ P Q).symm

variable {R M N P Q}

/-- {name}`piTensorEquiv` sends $`v \otimes w` to $`(x, y) \mapsto v x \otimes w y`, read through
{name}`tensorEquiv`. -/
@[simp]
theorem piTensorEquiv_tmul (v : P → MonoidAlgebra R M) (w : Q → MonoidAlgebra R N) (x : P × Q) :
    piTensorEquiv R M N P Q (v ⊗ₜ w) x = tensorEquiv R (v x.1 ⊗ₜ w x.2) := by
  obtain ⟨x, y⟩ := x
  simp [piTensorEquiv, Function.uncurry, TensorProduct.piRightHom_tmul]

/-- Under {name}`piTensorEquiv`, the augmentation of the $`(q, q')`-component is the augmentation of
the {lean}`q`-component after the augmentation of the {lean}`q'`-component of the second factor: on
$`v \otimes w` both are the product of the augmentations of $`v(q)` and $`w(q')`. -/
theorem augmentation_piTensorEquiv_apply [Monoid M] [Monoid N] (q : P) (q' : Q)
    (z : (P → MonoidAlgebra R M) ⊗[R] (Q → MonoidAlgebra R N)) :
    augmentation R (M × N) (piTensorEquiv R M N P Q z (q, q')) =
      augmentation R M (TensorProduct.rid R _
        ((augmentationLinearMap R N ∘ₗ LinearMap.proj q').lTensor _ z) q) := by
  suffices h : augmentationLinearMap R (M × N) ∘ₗ LinearMap.proj (q, q') ∘ₗ
      (piTensorEquiv R M N P Q).toLinearMap =
      augmentationLinearMap R M ∘ₗ LinearMap.proj q ∘ₗ (TensorProduct.rid R _).toLinearMap ∘ₗ
        (augmentationLinearMap R N ∘ₗ LinearMap.proj q').lTensor _ by
    simpa using LinearMap.congr_fun h z
  refine TensorProduct.ext' fun v w ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_proj,
    Function.eval, piTensorEquiv_tmul, augmentation_tensorEquiv_tmul,
    augmentationLinearMap_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Pi.smul_apply,
    augmentation_smul]
  exact mul_comm _ _

end Pi

variable {R M : Type*} [CommSemiring R] [CommMonoid M] (S : Type*) [CommSemiring S] [Algebra R S]

/-- Base change of $`R[M]` to {lean}`S` sends $`1 \otimes p` to the image of {lean}`p` under the
coefficient change $`R \to S`. -/
@[to_additive (dont_translate := R S) scalarTensorEquiv_one_tmul
/-- Base change of `R[M]` to `S` sends `1 ⊗ p` to the image of `p` under the coefficient change
`R → S`. -/]
theorem scalarTensorEquiv_one_tmul (p : MonoidAlgebra R M) :
    scalarTensorEquiv R S (1 ⊗ₜ p) = mapRingHom M (algebraMap R S) p := by
  ext m
  simp

/-- Including $`R[M]` into $`S \otimes_{R} R[M]` and then identifying the result with $`S[M]` is the
coefficient change $`R \to S`. -/
@[to_additive (dont_translate := R S)
/-- Including `R[M]` into `S ⊗[R] R[M]` and then identifying the result with `S[M]` is the
coefficient change `R → S`. -/]
theorem scalarTensorEquiv_comp_includeRight :
    (scalarTensorEquiv R S (M := M) : S ⊗[R] MonoidAlgebra R M →+* MonoidAlgebra S M).comp
        (Algebra.TensorProduct.includeRight (R := R) (A := S) : MonoidAlgebra R M →ₐ[R] _) =
      mapRingHom M (algebraMap R S) :=
  RingHom.ext (scalarTensorEquiv_one_tmul S)

end MonoidAlgebra

namespace AddMonoidAlgebra

open TensorProduct

variable {R M : Type*} [CommRing R] [AddCommMonoid M] (S : Type*) [CommRing S] [Algebra R S]
  (D : Set M)

/-- The formation of the quotient by a monomial ideal commutes with base change: for every
{lean}`R`-algebra {lean}`S`, the scalar extension $`S \otimes_{R} (R[M] / (D))` is the quotient
$`S[M] / (D)` by the ideal spanned by the same monomials over {lean}`S`. -/
def quotientSpanOf'ImageTensorEquiv :
    S ⊗[R] (AddMonoidAlgebra R M ⧸ Ideal.span (of' R M '' D)) ≃ₐ[S]
      AddMonoidAlgebra S M ⧸ Ideal.span (of' S M '' D) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S _ S _).trans <|
    Ideal.quotientEquivAlg _ _ (scalarTensorEquiv R S) <| by
      rw [Ideal.map_map, ← map_mapRingHom_ideal_span_of'_image (algebraMap R S),
        ← scalarTensorEquiv_comp_includeRight]
      rfl

/-- The base-change equivalence of monomial quotients sends $`s \otimes [p]` to the class of
{lean}`s` times the image of {lean}`p` under the coefficient change $`R \to S`. -/
@[simp]
theorem quotientSpanOf'ImageTensorEquiv_tmul (s : S) (p : AddMonoidAlgebra R M) :
    quotientSpanOf'ImageTensorEquiv S D (s ⊗ₜ Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (s • mapRingHom M (algebraMap R S) p) := by
  rw [← scalarTensorEquiv_one_tmul]
  simp [quotientSpanOf'ImageTensorEquiv]

/-- The inverse of the base-change equivalence of monomial quotients sends the class of the monomial
{lean}`single m s` over {lean}`S` to $`s \otimes` the class of the monomial {lean}`single m 1` over
{lean}`R`. -/
@[simp]
theorem quotientSpanOf'ImageTensorEquiv_symm_mk_single (m : M) (s : S) :
    (quotientSpanOf'ImageTensorEquiv (R := R) S D).symm (Ideal.Quotient.mk _ (single m s)) =
      s ⊗ₜ Ideal.Quotient.mk (Ideal.span (of' R M '' D)) (single m 1) := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanOf'ImageTensorEquiv_tmul]
  simp

end AddMonoidAlgebra

namespace AddMonoidAlgebra

open TensorProduct in
/-- Linear maps out of $`M \otimes (R[G] \otimes N)` agreeing on the vectors
$`m \otimes (\operatorname{single}(g, 1) \otimes n)` are equal. -/
theorem ext_threefold' {R G M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {φ ψ : M ⊗[R] (AddMonoidAlgebra R G ⊗[R] N) →ₗ[R] P}
    (h : ∀ m g n, φ (m ⊗ₜ (single g 1 ⊗ₜ n)) = ψ (m ⊗ₜ (single g 1 ⊗ₜ n))) : φ = ψ := by
  refine TensorProduct.ext_threefold' fun m a n => ?_
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
  | single g c =>
    have hc : single g c = c • single g (1 : R) := by simp
    rw [hc, ← smul_tmul', tmul_smul, map_smul, map_smul, h]

end AddMonoidAlgebra
