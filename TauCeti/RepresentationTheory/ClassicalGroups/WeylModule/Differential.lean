/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# The differentiated rational Weyl modules are the irreducible $`\mathfrak{gl}_n`-modules

A rational representation $`\rho` of $`\operatorname{GL} n \mathbb{C}` differentiates to a
representation $`d\rho` = {name}`TauCeti.IsRationalRep.differential` of the matrix Lie algebra
$`\mathfrak{gl}_n(\mathbb{C})`. On the Lie algebra side the irreducible finite-dimensional module of
a dominant weight $`\mu` is named: $`\operatorname{glIrreducible}(n, \mu)`
({name}`TauCeti.glIrreducible`). This file identifies the two sides.

* An irreducible rational representation with a highest weight vector of dominant weight $`\lambda`
  differentiates to $`\operatorname{glIrreducible}(n, \lambda)`
  ({name}`TauCeti.IsRationalRep.nonempty_lieModuleEquiv_glIrreducible`). Hence the rational Weyl
  module $`V_\lambda = \operatorname{rationalWeylRep}(\mathbb{C}, n, \lambda)`
  ({name}`TauCeti.rationalWeylRep`) of every dominant weight $`\lambda` differentiates to
  $`\operatorname{glIrreducible}(n, \lambda)`
  ({forward}`TauCeti.nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible`), and the Weyl module
  $`\mathbb{S}^{\mu}(\mathbb{C}^n)` of a Young diagram $`\mu` with at most $`n` rows differentiates
  to $`\operatorname{glIrreducible}(n, \mu)`
  ({forward}`TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible`).
* Since the differential of a tensor product is the tensor product of the differentials
  ({name}`TauCeti.IsRationalRep.differential_tprod`,
  {name}`TauCeti.IsRationalRep.tprodLieModuleEquiv`), the tensor product $`V_\lambda \otimes V_\mu`
  differentiates to
  $`\operatorname{glIrreducible}(n, \lambda) \otimes \operatorname{glIrreducible}(n, \mu)`
  ({forward}`TauCeti.nonempty_lieModuleEquiv_tprod_rationalWeylRep_glIrreducible`). Decompositions
  of tensor products of rational Weyl modules therefore transfer to the named
  $`\mathfrak{gl}_n`-irreducibles.

Only dominant weights with integer entries arise here. The other dominant weights of
$`\mathfrak{gl}_n`, which differ from these by a non-integral shift along the central direction, are
not considered.

## Implementation notes

The carrier of $`V_\lambda` is a submodule, whose additive monoid structure is the submodule's own.
The differential {name}`TauCeti.IsRationalRep.differential` is stated for representations on
additive groups, and its endomorphisms form a ring only over an additive group. The statements below
therefore first name the additive group structure of the carrier (a local instance bound to
{name}`inferInstance`), so that the carrier, its endomorphisms and its tensor products
elaborate with additive structures built from it.

## Main results

* {forward}`TauCeti.nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible`: the rational Weyl module
  of a dominant weight $`\lambda` differentiates to $`\operatorname{glIrreducible}(n, \lambda)`.
* {forward}`TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible`: the Weyl module of a
  Young diagram $`\mu` with at most $`n` rows differentiates to
  $`\operatorname{glIrreducible}(n, \mu)`.
* {forward}`TauCeti.nonempty_lieModuleEquiv_tprod_rationalWeylRep_glIrreducible`: the tensor product
  of two rational Weyl modules differentiates to the tensor product of the named irreducibles.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lectures 8 and 15.
* J. C. Jantzen, _Representations of Algebraic Groups_, Part I, Chapter 7.
-/

public section

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : ℕ}

/-- *The rational Weyl module of a dominant weight $`\lambda` differentiates to
$`\operatorname{glIrreducible}(n, \lambda)`*: $`V_\lambda`, with the action of
$`\mathfrak{gl}_n(\mathbb{C})` through the differential of
$`\operatorname{rationalWeylRep}(\mathbb{C}, n, \lambda)`, is isomorphic to the named irreducible
$`\mathfrak{gl}_n`-module of highest weight $`\lambda`. -/
theorem nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible (l : DominantWeight n) :
    letI : AddCommGroup (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule := inferInstance
    letI := LieRingModule.compLieHom (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
      (isRationalRep_rationalWeylRep n l).differential
    Nonempty ((weylModuleOfShape ℂ n l.detShiftShape).toSubmodule ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆
      glIrreducible n fun i ↦ (l.val i : ℂ)) := by
  obtain ⟨v, hvl, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
  exact (isRationalRep_rationalWeylRep n l).nonempty_lieModuleEquiv_glIrreducible hv0 hvl
    fun _ _ hij ↦ rationalWeylRep_apply_transvectionUnit_eq_self l hij hvl

/-- *The Weyl module of a Young diagram {lean}`μ` with at most {lean}`n` rows differentiates to
$`\operatorname{glIrreducible}(n, \mu)`*: $`\mathbb{S}^{\mu}(\mathbb{C}^n)`, with the action of
$`\mathfrak{gl}_n(\mathbb{C})` through the differential of {lean}`TauCeti.weylRepOfShape ℂ n μ`, is
isomorphic to the named irreducible $`\mathfrak{gl}_n`-module whose highest weight is the row-length
vector $`(\mu_0, \ldots, \mu_{n-1})` of {lean}`μ`. -/
theorem nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    letI : AddCommGroup (weylModuleOfShape ℂ n μ).toSubmodule := inferInstance
    letI := LieRingModule.compLieHom (weylModuleOfShape ℂ n μ).toSubmodule
      (isPolynomialRep_weylRepOfShape n μ).isRationalRep.differential
    Nonempty ((weylModuleOfShape ℂ n μ).toSubmodule ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆
      glIrreducible n fun i ↦ (μ.rowLen i : ℂ)) := by
  have := (isIrreducible_weylRepOfShape_iff (k := ℂ) μ).mpr hμ
  obtain ⟨v, hvμ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := ℂ) hμ)
  have h := (isPolynomialRep_weylRepOfShape n μ).isRationalRep.nonempty_lieModuleEquiv_glIrreducible
    hv0 hvμ fun _ _ hij ↦ weylRepOfShape_apply_transvectionUnit_eq_self μ hij hvμ
  have hμ' : (fun i : Fin n ↦ ((weightOfShape n μ).val i : ℂ)) =
      fun i : Fin n ↦ (μ.rowLen i : ℂ) :=
    funext fun i ↦ by rw [weightOfShape_apply, Int.cast_natCast]
  rwa [hμ'] at h

/-- *The tensor product of two rational Weyl modules differentiates to the tensor product of the
named irreducibles*: $`V_\lambda \otimes V_\mu`, with the action of $`\mathfrak{gl}_n(\mathbb{C})`
through the differential of the tensor product representation, is isomorphic to
$`\operatorname{glIrreducible}(n, \lambda) \otimes \operatorname{glIrreducible}(n, \mu)` with its
tensor product $`\mathfrak{gl}_n`-module structure. -/
theorem nonempty_lieModuleEquiv_tprod_rationalWeylRep_glIrreducible (l m : DominantWeight n) :
    letI : AddCommGroup (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule := inferInstance
    letI : AddCommGroup (weylModuleOfShape ℂ n m.detShiftShape).toSubmodule := inferInstance
    letI := LieRingModule.compLieHom
      ((weylModuleOfShape ℂ n l.detShiftShape).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n m.detShiftShape).toSubmodule)
      ((isRationalRep_rationalWeylRep n l).tprod (isRationalRep_rationalWeylRep n m)).differential
    Nonempty ((weylModuleOfShape ℂ n l.detShiftShape).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n m.detShiftShape).toSubmodule ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆
      (glIrreducible n fun i ↦ (l.val i : ℂ)) ⊗[ℂ] glIrreducible n fun i ↦ (m.val i : ℂ)) := by
  obtain ⟨e₁⟩ := nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible l
  obtain ⟨e₂⟩ := nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible m
  exact ⟨(isRationalRep_rationalWeylRep n l).tprodLieModuleEquiv
    (isRationalRep_rationalWeylRep n m) e₁ e₂⟩

end TauCeti
