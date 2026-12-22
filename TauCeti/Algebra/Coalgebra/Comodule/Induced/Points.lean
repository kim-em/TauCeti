/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Points
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotensor induction on points

Let $`f : C \to D` be a morphism of bialgebras over a commutative ring $`R`, with $`C` flat, and let
$`M` be a right $`D`-comodule. When $`C` and $`D` are commutative, $`f` is the comorphism of a
homomorphism $`H \to G` of affine monoid schemes, $`M` is a representation of $`H`, and a tensor
$`F : M \otimes_{R} C` is an $`M`-valued regular function on $`G`, with value
{name}`TauCeti.Comodule.pointCochain` applied to $`M`, $`g` and $`F`, an element of
$`A \otimes_{R} M`, at a point $`g`, an $`R`-algebra homomorphism from $`C` to $`A`, of $`G`. A
point $`h` of $`H` has the image {forward}`BialgHom.mapDomain` of $`f` applied to $`h` in $`G`.

This file describes the induced comodule $`\operatorname{induced}(f, M) = M \mathbin{\square_D} C`
in these terms. Its elements are the functions $`F` that are equivariant under left translation by
$`H`,

```
F(h g) = h • F(g)      for all points h of H and g of G with values in the same algebra,
```

where $`h g` is the product of the image of $`h` in $`G` with $`g`. It suffices to test the
universal pair of points, the two tensor inclusions into $`D \otimes_{R} C`, and there is no
hypothesis on $`M`. Testing points with values in $`R`, or in fields, is not enough: for
$`H = G = \mu_p` over $`\mathbb{F}_p` every field-valued point is trivial, so every function passes
that test, while $`\operatorname{Ind}_f M` is a proper submodule of $`M \otimes_{R} C` for
$`M \ne 0`.

The comodule structure on $`\operatorname{Ind}_f M` is right translation,
$`(a \cdot F)(g) = F(g a)`: this holds for every subcomodule of the cofree comodule
$`M \otimes_{R} C`, by {name}`TauCeti.Comodule.Hom.liftBaseChange_pointCochain_comp_endOfPoint`
applied to the inclusion {name}`TauCeti.Subcomodule.subtype`. Frobenius reciprocity sends a morphism
$`u : N \to M` of $`D`-comodules to the family of functions $`g \mapsto u(g \cdot n)`. Evaluation at
the identity, {name}`TauCeti.Comodule.inducedEval`, is the value at the identity point, by
{name}`TauCeti.Comodule.pointCochain_convOne`.

For Hopf algebras, the antipode turns $`F` into the function $`F'(g) = F(g^{-1})`, the value of
$`(id \otimes S) F`. The induced functions are then those with $`F'(g h) = h^{-1} \cdot F'(g)`, and
a point $`a` acts by left translation, $`(a \cdot F')(g) = F'(a^{-1} g)`, by
{name}`TauCeti.Comodule.Hom.liftBaseChange_pointCochain_lTensor_antipode_comp_endOfPoint`. This is
the convention in which the induced modules of a reductive group are usually written.

## Main declarations

* {forward}`TauCeti.Comodule.pointCochain_mapDomain_convMul_of_mem_induced`: an induced function
  satisfies $`F(h g) = h \cdot F(g)` at every pair of points.
* {forward}`TauCeti.Comodule.mem_induced_iff_pointCochain_of_injective`: a pair of points at which
  $`M \otimes_{R} (D \otimes_{R} C) \to M \otimes_{R} A` is injective detects the induced comodule.
* {forward}`TauCeti.Comodule.mem_induced_iff_pointCochain_include` and
  {forward}`TauCeti.Comodule.mem_induced_iff_pointCochain_algEquiv`: the universal pair of points,
  and every pair that identifies $`D \otimes_{R} C` with the value algebra, detects the induced
  comodule.
* {forward}`TauCeti.Comodule.mem_induced_iff_forall_pointCochain`: the induced comodule consists of
  the functions that are equivariant at every pair of points with values in every commutative
  algebra.
* {forward}`TauCeti.Comodule.pointCochain_inducedLift`: the function attached to $`u` by Frobenius
  reciprocity is $`g \mapsto u(g \cdot n)`.
* {forward}`TauCeti.Comodule.pointCochain_lTensor_antipode_convMul_mapDomain_of_mem_induced` and
  {forward}`TauCeti.Comodule.mem_induced_iff_forall_pointCochain_lTensor_antipode`: the induced
  comodule consists of the functions with $`F'(g h) = h^{-1} \cdot F'(g)`.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., I.3.3–I.3.4.
-/

public section

open scoped TensorProduct
open WithConv

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.Comodule

universe u v w x y

variable {R : Type u} [CommRing R] {C : Type v} {D : Type w}
variable {M : Type x} [AddCommMonoid M] [Module R M]
variable {A : Type*} [CommSemiring A] [Algebra R A]

/-! ### Reciprocity -/

section Reciprocity

variable [Semiring C] [Algebra R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D] [Comodule R D M]
variable (f : C →ₗc[R] D)
variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- *Frobenius reciprocity on points.* The element of the induced comodule attached to a morphism of
{lean}`D`-comodules $`u : N \to M` and a vector {lean}`n` is the function $`g \mapsto u(g \cdot n)`.
-/
theorem pointCochain_inducedLift (u : letI := Corestrict (M := N) f; Hom R D N M)
    (g : C →ₐ[R] A) (n : N) :
    letI := Corestrict (M := N) f
    pointCochain M g (inducedLift f u n : M ⊗[R] C) =
      u.toLinearMap.baseChange A (endOfPoint N g (1 ⊗ₜ[R] n)) := by
  rw [coe_inducedLift_apply, pointCochain_rTensor, endOfPoint_one_tmul]

end Reciprocity

/-! ### The equalizer condition on points -/

section Equivariance

variable [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D]
variable (f : C →ₐc[R] D)

/-- The value of a function $`t : M \otimes_{R} C` at the product of the image of a point {lean}`h`
of {lean}`D` with a point {lean}`g` of {lean}`C` is the value at the pair $`(h, g)` of
$`(id \otimes (f \otimes id) \circ \Delta) t`, the second map of the cotensor equalizer. -/
private theorem pointCochain_mapDomain_convMul (h : WithConv (D →ₐ[R] A))
    (g : WithConv (C →ₐ[R] A)) (t : M ⊗[R] C) :
    pointCochain M (f.mapDomain h * g).ofConv t =
      pointCochain M (Algebra.TensorProduct.lift h.ofConv g.ofConv fun _ _ ↦ .all _ _)
        (((f.toCoalgHom : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul).lTensor M t) := by
  rw [pointCochain_convMul]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul m c =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, pointCochain_tmul, pointCochain_tmul,
      LinearMap.comp_apply]
    congr 1
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x y => simp

variable [Comodule R D M] [Module.Flat R C]

/-- *Induced functions are equivariant.* An element {lean}`t` of the induced comodule
$`\operatorname{Ind}_f M`, read as an {lean}`M`-valued function, satisfies $`t(h g) = h \cdot t(g)`
for every point {lean}`h` of {lean}`D` and every point {lean}`g` of {lean}`C` with values in the
same commutative algebra. -/
theorem pointCochain_mapDomain_convMul_of_mem_induced {t : M ⊗[R] C}
    (ht : t ∈ induced f.toCoalgHom M) (h : WithConv (D →ₐ[R] A)) (g : WithConv (C →ₐ[R] A)) :
    pointCochain M (f.mapDomain h * g).ofConv t =
      endOfPoint M h.ofConv (pointCochain M g.ofConv t) := by
  rw [pointCochain_mapDomain_convMul, endOfPoint_pointCochain, (mem_induced_iff _).mp ht,
    LinearEquiv.apply_symm_apply]

/-- A pair of points $`(h, g)` for which $`M \otimes_{R} (D \otimes_{R} C) \to M \otimes_{R} A` is
injective detects the induced comodule: a function {lean}`t` lies in $`\operatorname{Ind}_f M`
exactly when $`t(h g) = h \cdot t(g)`.

The injectivity holds for the universal pair, and for every pair with $`D \otimes_{R} C \to A`
injective when {lean}`M` is flat. -/
theorem mem_induced_iff_pointCochain_of_injective (h : WithConv (D →ₐ[R] A))
    (g : WithConv (C →ₐ[R] A))
    (hinj : Function.Injective
      ((Algebra.TensorProduct.lift h.ofConv g.ofConv fun _ _ ↦ .all _ _).toLinearMap.lTensor M))
    {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      pointCochain M (f.mapDomain h * g).ofConv t =
        endOfPoint M h.ofConv (pointCochain M g.ofConv t) := by
  rw [pointCochain_mapDomain_convMul, endOfPoint_pointCochain, mem_induced_iff]
  simp [pointCochain_apply, hinj.eq_iff, LinearEquiv.eq_symm_apply, eq_comm]

end Equivariance

section Universal

variable [CommSemiring C] [Bialgebra R C] [CommSemiring D] [Bialgebra R D] [Comodule R D M]
variable [Module.Flat R C] (f : C →ₐc[R] D)

/-- *The universal pair of points detects the induced comodule.* For commutative {lean}`C` and
{lean}`D`, a function {lean}`t` lies in $`\operatorname{Ind}_f M` exactly when
$`t(h g) = h \cdot t(g)` for the two tensor inclusions $`h : D \to D \otimes_{R} C` and
$`g : C \to D \otimes_{R} C`. -/
theorem mem_induced_iff_pointCochain_include {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      pointCochain M
          (f.mapDomain (toConv (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] C)) *
            toConv Algebra.TensorProduct.includeRight).ofConv t =
        endOfPoint M (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] C)
          (pointCochain M Algebra.TensorProduct.includeRight t) :=
  mem_induced_iff_pointCochain_of_injective f
    (toConv (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] C))
    (toConv (Algebra.TensorProduct.includeRight : C →ₐ[R] D ⊗[R] C)) <| by
      rw [ofConv_toConv, ofConv_toConv, Algebra.TensorProduct.lift_includeLeft_includeRight,
        AlgHom.toLinearMap_id, LinearMap.lTensor_id]
      exact Function.injective_id

/-- A pair of points that identifies $`D \otimes_{R} C` with the value algebra detects the induced
comodule. Examples are the universal pair and its universe lifts. -/
theorem mem_induced_iff_pointCochain_algEquiv (e : D ⊗[R] C ≃ₐ[R] A) {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      pointCochain M
          (f.mapDomain
              (toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft)) *
            toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight)).ofConv t =
        endOfPoint M ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft)
          (pointCochain M ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight) t) :=
  mem_induced_iff_pointCochain_of_injective f
    (toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft))
    (toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight)) <| by
      have he : Algebra.TensorProduct.lift
          ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft)
          ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight)
          (fun _ _ ↦ .all _ _) = (e : D ⊗[R] C →ₐ[R] A) := by
        ext <;> simp
      rw [ofConv_toConv, ofConv_toConv, he, AlgEquiv.toAlgHom_toLinearMap,
        ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap]
      exact (e.toLinearEquiv.lTensor M).injective

/-- *The induced comodule on points.* For commutative {lean}`C` and {lean}`D`, the induced comodule
$`\operatorname{Ind}_f M` consists of the {lean}`M`-valued functions {lean}`t` with
$`t(h g) = h \cdot t(g)` for every point $`h` of {lean}`D` and every point $`g` of {lean}`C` with
values in every commutative algebra.

The value algebras range over a universe containing those of {lean}`C` and {lean}`D`, so that a
universe lift of $`D \otimes_{R} C`, with its universal pair of points, is among them. -/
theorem mem_induced_iff_forall_pointCochain {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      ∀ (A : Type max v w y) [CommSemiring A] [Algebra R A] (h : WithConv (D →ₐ[R] A))
        (g : WithConv (C →ₐ[R] A)),
        pointCochain M (f.mapDomain h * g).ofConv t =
          endOfPoint M h.ofConv (pointCochain M g.ofConv t) := by
  refine ⟨fun ht A _ _ h g ↦ pointCochain_mapDomain_convMul_of_mem_induced f ht h g, fun H ↦ ?_⟩
  exact (mem_induced_iff_pointCochain_algEquiv f
    (ULift.algEquiv (R := R) (A := D ⊗[R] C)).symm).mpr (H (ULift.{y} (D ⊗[R] C)) _ _)

end Universal

/-! ### Inverting the argument

For Hopf algebras, the value of $`(id \otimes S) t` at a point $`g` is the value of $`t` at
$`g^{-1}` ({name}`TauCeti.Comodule.pointCochain_lTensor_antipode`). The statements above therefore
have a second form, for the function $`t'(g) = t(g^{-1})`. -/

section Antipode

variable [Semiring C] [HopfAlgebra R C] [Semiring D] [HopfAlgebra R D]
variable [Comodule R D M] [Module.Flat R C] (f : C →ₐc[R] D)

/-- *Induced functions with inverted argument.* For an element {lean}`t` of the induced comodule
$`\operatorname{Ind}_f M`, the function $`t' = (id \otimes S) t`, with $`t'(g) = t(g^{-1})`,
satisfies $`t'(g h) = h^{-1} \cdot t'(g)` for every point {lean}`g` of {lean}`C` and every point
{lean}`h` of {lean}`D` with values in the same commutative algebra. -/
theorem pointCochain_lTensor_antipode_convMul_mapDomain_of_mem_induced {t : M ⊗[R] C}
    (ht : t ∈ induced f.toCoalgHom M) (h : WithConv (D →ₐ[R] A)) (g : WithConv (C →ₐ[R] A)) :
    pointCochain M (g * f.mapDomain h).ofConv ((HopfAlgebra.antipode R (A := C)).lTensor M t) =
      endOfPoint M (h⁻¹).ofConv
        (pointCochain M g.ofConv ((HopfAlgebra.antipode R (A := C)).lTensor M t)) := by
  rw [pointCochain_lTensor_antipode, mul_inv_rev, ← map_inv,
    pointCochain_mapDomain_convMul_of_mem_induced f ht, pointCochain_lTensor_antipode]

end Antipode

section AntipodeUniversal

variable [CommSemiring C] [HopfAlgebra R C] [CommSemiring D] [HopfAlgebra R D]
variable [Comodule R D M] [Module.Flat R C] (f : C →ₐc[R] D)

/-- *The induced comodule on points, with inverted argument.* For commutative Hopf algebras
{lean}`C` and {lean}`D`, a function {lean}`t` lies in $`\operatorname{Ind}_f M` exactly when
$`t' = (id \otimes S) t`, with $`t'(g) = t(g^{-1})`, satisfies $`t'(g h) = h^{-1} \cdot t'(g)` for
every point $`g` of {lean}`C` and every point $`h` of {lean}`D` with values in every commutative
algebra. -/
theorem mem_induced_iff_forall_pointCochain_lTensor_antipode {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      ∀ (A : Type max v w y) [CommSemiring A] [Algebra R A] (h : WithConv (D →ₐ[R] A))
        (g : WithConv (C →ₐ[R] A)),
        pointCochain M (g * f.mapDomain h).ofConv
            ((HopfAlgebra.antipode R (A := C)).lTensor M t) =
          endOfPoint M (h⁻¹).ofConv
            (pointCochain M g.ofConv ((HopfAlgebra.antipode R (A := C)).lTensor M t)) := by
  refine ⟨fun ht A _ _ h g ↦
      pointCochain_lTensor_antipode_convMul_mapDomain_of_mem_induced f ht h g,
    fun H ↦ (mem_induced_iff_forall_pointCochain.{u, v, w, x, y} f).mpr fun A _ _ h g ↦ ?_⟩
  have key := H A h⁻¹ g⁻¹
  rwa [pointCochain_lTensor_antipode, mul_inv_rev, ← map_inv, pointCochain_lTensor_antipode,
    inv_inv, inv_inv] at key

end AntipodeUniversal

end TauCeti.Comodule
