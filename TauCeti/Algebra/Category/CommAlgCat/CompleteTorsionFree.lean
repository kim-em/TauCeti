/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# The category of $`p`-complete, $`p`-torsion-free algebras and reduction modulo divided powers

For a natural number $`p` and a commutative ring $`S`, {forward}`TauCeti.CompleteTorsionFreeAlg` for
$`p` and $`S` is the full subcategory of {name}`CommAlgCat` over $`S` consisting of $`p`-adically
complete, $`p`-torsion-free $`S`-algebras (those $`B` satisfying {name}`IsAdicComplete` for the
ideal {name}`Ideal.span` of $`\{p\}` in $`B` and {name}`IsSMulRegular` for $`B` and the image of
$`p` in $`B`). Sending $`B` to $`B / \operatorname{factorialDvdPowIdeal}(B)` defines a functor
{forward}`TauCeti.factorialDvdPowQuotient` of $`p` and $`S`, from
{forward}`TauCeti.CompleteTorsionFreeAlg` of $`p` and $`S` to {name}`CommAlgCat` over
$`S / \mathfrak{d}(S)`, and composing with {name}`CommAlgCat.restrictScalars` along a ring
homomorphism $`r` from $`R` to
$`S / \mathfrak{d}(S)` gives {forward}`TauCeti.factorialDvdPowReduction` of $`p` and $`r`, a functor
from {forward}`TauCeti.CompleteTorsionFreeAlg` (CompleteTorsionFreeAlg) of $`p` and $`S` to
{name}`CommAlgCat` over $`R`.

## Main definitions

* {forward}`TauCeti.CompleteTorsionFreeAlg` for $`p` and $`S`: the full subcategory of
  $`p`-complete, $`p`-torsion-free $`S`-algebras.
* {forward}`TauCeti.factorialDvdPowQuotient` for $`p` and $`S`: the functor
  $`B \mapsto B / \mathfrak{d}(B)` into {name}`CommAlgCat` over $`S / \mathfrak{d}(S)`.
* {forward}`TauCeti.factorialDvdPowReduction` for $`p` and $`r`: the composite with
  {name}`CommAlgCat.restrictScalars` along $`r`.

## Main results

* {forward}`TauCeti.isSMulRegular_completeTorsionFreeAlg`: objects of
  {forward}`TauCeti.CompleteTorsionFreeAlg` (CompleteTorsionFreeAlg) for $`p` and $`S` are
  $`p`-torsion-free.
* {forward}`TauCeti.factorialDvdPowQuotient_map_mk`,
  {forward}`TauCeti.factorialDvdPowReduction_def`: characterising equations for the quotient and
  reduction functors.

## Provenance

Adapted and generalized from [src/Lib/PadicComparison/Crystalline/ComparisonMap.lean][ComparisonMap]
of grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[ComparisonMap]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/ComparisonMap.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open CategoryTheory

universe u

namespace TauCeti

/-- The full subcategory of {lean}`CommAlgCat.{u} S` consisting of {lean}`p`-adically complete,
{lean}`p`-torsion-free {lean}`S`-algebras. -/
abbrev CompleteTorsionFreeAlg (p : ℕ) (S : Type u) [CommRing S] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun B : CommAlgCat.{u} S ↦
    IsAdicComplete (Ideal.span {(p : B)}) B ∧ IsSMulRegular B (p : B)

instance (p : ℕ) {S : Type u} [CommRing S] (B : CompleteTorsionFreeAlg p S) :
    IsAdicComplete (Ideal.span {(p : B.obj)}) B.obj :=
  B.property.left

/-- Every object of {lean}`CompleteTorsionFreeAlg p S` is {lean}`p`-torsion-free. -/
theorem isSMulRegular_completeTorsionFreeAlg (p : ℕ) {S : Type u} [CommRing S]
    (B : CompleteTorsionFreeAlg p S) : IsSMulRegular B.obj (p : B.obj) :=
  B.property.right

/-- The quotient $`B / \operatorname{factorialDvdPowIdeal}(B)` as an
{lean}`S ⧸ factorialDvdPowIdeal S`-algebra, functorial on {lean}`CompleteTorsionFreeAlg p S`. -/
@[expose] noncomputable def factorialDvdPowQuotient (p : ℕ) (S : Type u) [CommRing S] :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S) where
  obj B :=
    @CommAlgCat.of (S ⧸ factorialDvdPowIdeal S) _ (B.obj ⧸ factorialDvdPowIdeal B.obj) _
      (factorialDvdPowQuotientAlgebra S B.obj)
  map {B B'} f :=
    letI := factorialDvdPowQuotientAlgebra S B.obj
    letI := factorialDvdPowQuotientAlgebra S B'.obj
    CommAlgCat.ofHom
      { toRingHom := Ideal.quotientMap (factorialDvdPowIdeal B'.obj) f.hom.hom.toRingHom
          (factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom)
        commutes' := fun c ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
          simp only [RingHom.toFun_eq_coe, factorialDvdPowQuotientAlgebra_algebraMap_mk,
            Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] }
  map_id B := by
    let := factorialDvdPowQuotientAlgebra S B.obj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp {X Y Z} f g := by
    let := factorialDvdPowQuotientAlgebra S X.obj
    let := factorialDvdPowQuotientAlgebra S Z.obj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- On cosets, {lean}`(factorialDvdPowQuotient p S).map f` applies {lean}`f.hom.hom` and reduces
modulo {name}`factorialDvdPowIdeal`. -/
@[simp]
theorem factorialDvdPowQuotient_map_mk {p : ℕ} {S : Type u} [CommRing S]
    {B B' : CompleteTorsionFreeAlg p S} (f : B ⟶ B') (b : B.obj) :
    ((factorialDvdPowQuotient p S).map f).hom
        (Ideal.Quotient.mk (factorialDvdPowIdeal B.obj) b) =
      Ideal.Quotient.mk (factorialDvdPowIdeal B'.obj) (f.hom.hom b) :=
  Ideal.quotientMap_mk (H := factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom) (x := b)

/-- Reduction modulo {name}`factorialDvdPowIdeal`, viewed as a functor into {lean}`CommAlgCat R` via
a ring homomorphism {lean}`r : R →+* S ⧸ factorialDvdPowIdeal S`. -/
noncomputable def factorialDvdPowReduction (p : ℕ) {S R : Type u} [CommRing S] [CommRing R]
    (r : R →+* S ⧸ factorialDvdPowIdeal S) :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} R :=
  factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars r

/-- {lean}`factorialDvdPowReduction p r` is the composite of {lean}`factorialDvdPowQuotient p S`
with {lean}`CommAlgCat.restrictScalars r`. -/
theorem factorialDvdPowReduction_def (p : ℕ) {S R : Type u} [CommRing S] [CommRing R]
    (r : R →+* S ⧸ factorialDvdPowIdeal S) :
    factorialDvdPowReduction p r =
      factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars r := by
  rfl

end TauCeti
