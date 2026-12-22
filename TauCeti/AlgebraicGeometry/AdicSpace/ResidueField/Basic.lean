/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.Valuation.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue field of a point of the valuation spectrum

*Wedhorn, _Adic Spaces_ (arXiv:1910.05934v1), §2.4.*

A point $`v \in \operatorname{Spv}(A)` determines a valuation
{name}`TauCeti.ValuationSpectrum.valuation` of $`v` on $`A`, but not one on a field. This file makes
it one. The support of $`v` is prime, so $`A / \operatorname{supp}(v)` is a domain;
{name}`TauCeti.ValuationSpectrum.valuation` of $`v` kills the support by construction, so it
descends there as {forward}`TauCeti.ValuationSpectrum.quotientValuation` of $`v`; and on the
quotient it has trivial support, which is exactly the hypothesis needed to extend it along
$`A / \operatorname{supp}(v) \to \kappa(v)`, where $`\kappa(v)` is Mathlib's
{name}`Ideal.ResidueField` of the prime ideal $`\operatorname{supp}(v)`. The result,
{forward}`TauCeti.ValuationSpectrum.residueFieldValuation` of $`v`, is a valuation on that *residue
field*, valued in the same {name}`ValuativeRel.ValueGroupWithZero` as
{name}`TauCeti.ValuationSpectrum.valuation` of $`v`. Both steps are the general construction
{name}`Valuation.residueFieldValuation`, applied to {name}`TauCeti.ValuationSpectrum.valuation` of
$`v` and the ideal $`\operatorname{supp}(v)`.

Note that $`v` itself is not a function: $`\operatorname{Spv}(A)` is a structure, and each of the
three valuations here has to be named. This is the factorisation the structure presheaf is read
through — a section is evaluated at $`v` by its image in the residue field, and the condition
cutting out $`\mathcal{O}_X^+` is $`\operatorname{residueFieldValuation}(v)` of that image being
$`\le 1`.

## Main definitions

* {forward}`TauCeti.ValuationSpectrum.residueRing`: the quotient $`A / \operatorname{supp}(v)`, a
  domain.
* {forward}`TauCeti.ValuationSpectrum.quotientValuation`: the valuation of $`v` pushed to
  $`A / \operatorname{supp}(v)`.
* {forward}`TauCeti.ValuationSpectrum.residueFieldValuation`: the extension of the quotient
  valuation to $`\kappa(v) = \operatorname{ResidueField}(\operatorname{supp}(v))`. The residue field
  itself is Mathlib's, not a new type: the support is prime, and {name}`Ideal.ResidueField` is the
  canonical $`\kappa` of a prime ideal, with the fraction-ring (of $`A / \operatorname{supp}(v)` in
  $`\kappa(v)`) instance this extension needs.

## Main results

* {forward}`TauCeti.ValuationSpectrum.quotientValuation_ne_zero`: on the residue ring the valuation
  has trivial support. Passing to the quotient is what arranges this, and it is what
  {name}`Valuation.extendToLocalization` requires.
* {forward}`TauCeti.ValuationSpectrum.quotientValuation_comap_quotientMk` and
  {forward}`TauCeti.ValuationSpectrum.residueFieldValuation_algebraMap`: the two characteristic
  equations, saying each valuation restricts to the previous one along the canonical map.
* {forward}`TauCeti.ValuationSpectrum.residueFieldValuation_mk'`: the value of a fraction,
  $`\operatorname{residueFieldValuation}(v)(\operatorname{mk'}(x, s)) = \operatorname{quotientValuation}(v)(x) / \operatorname{quotientValuation}(v)(s)`.
  With the previous lemma this computes the residue-field valuation on every element, since every
  element of a fraction field is a fraction, and neither needs the definition unfolded.
* {forward}`TauCeti.ValuationSpectrum.residueFieldValuation_comap_algebraMap`: the residue-field
  valuation restricts to the valuation of $`v` along $`A \to \kappa(v)`, so a point is the pullback
  of its residue-field valuation.
* {forward}`TauCeti.ValuationSpectrum.comap_algebraMap_residueField_ofValuation`: the point of
  $`\operatorname{Spv}(\kappa(v))` given by the residue-field valuation pulls back to $`v`.
* {forward}`TauCeti.ValuationSpectrum.comap_algebraMap_residueField_injective`: pulling back along
  $`A \to \kappa(\mathfrak{p})` is injective on valuation spectra.
* {forward}`TauCeti.ValuationSpectrum.mem_range_comap_algebraMap_residueField_iff`: the points of
  $`\operatorname{Spv}(A)` coming from $`\operatorname{Spv}(\kappa(\mathfrak{p}))` are exactly those
  with support $`\mathfrak{p}`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §2.4.

## Provenance

Adapted from [github.com/CBirkbeck/AINTLIB][AINTLIB] @
[37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c][AINTLIB-37bbdae], Apache-2.0, file
[projects/AdicSpaces/Adic
spaces/CompletedResidueField.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/CompletedResidueField.lean):
the declarations {forward (full := TauCeti.ValuationSpectrum.residueRing)}`residueRing`,
{forward (full := TauCeti.ValuationSpectrum.quotientValuation)}`quotientValuation`,
{forward (full := TauCeti.ValuationSpectrum.quotientValuation_ne_zero)}`quotientValuation_ne_zero`
and {forward (full := TauCeti.ValuationSpectrum.residueFieldValuation)}`residueFieldValuation`,
restated against TauCeti's own valuation-spectrum API.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

public section

namespace TauCeti

namespace ValuationSpectrum

variable {A : Type*} [CommRing A]

/-- The *residue ring* {lean}`A ⧸ supp v` of a point of the valuation spectrum. -/
abbrev residueRing (v : Spv A) := A ⧸ v.supp

/-- The valuation induced on the residue ring {lean}`A ⧸ supp v`. The canonical valuation of
{lean}`v` has {lean}`supp v` in its kernel — that is
{name}`TauCeti.ValuationSpectrum.supp_eq_valuation_supp` — so it descends to the quotient. -/
noncomputable def quotientValuation (v : Spv A) :
    Valuation (residueRing v) (@ValuativeRel.ValueGroupWithZero A _ v.toValuativeRel) :=
  v.valuation.onQuot (le_of_eq v.supp_eq_valuation_supp)

/-- *On the residue ring the valuation has trivial support*: a nonzero class has nonzero
valuation. This is what passing to {lean}`A ⧸ supp v` buys, and it is the hypothesis
{name}`Valuation.extendToLocalization` needs in order to reach the fraction field. -/
theorem quotientValuation_ne_zero (v : Spv A) {s : residueRing v} (hs : s ≠ 0) :
    quotientValuation v s ≠ 0 :=
  v.valuation.onQuot_ne_zero v.supp_eq_valuation_supp hs

/-- The *residue-field valuation* of a point: the quotient valuation extended along
$`A / \operatorname{supp}(v) \to \kappa(v)`. Its value group is
{name}`ValuativeRel.ValueGroupWithZero`, the one {lean}`v.valuation` already takes values in. -/
noncomputable def residueFieldValuation (v : Spv A) :
    Valuation (v.supp.ResidueField) (@ValuativeRel.ValueGroupWithZero A _ v.toValuativeRel) :=
  v.valuation.residueFieldValuation v.supp_eq_valuation_supp

/-- *The residue-ring valuation restricts to the valuation of {lean}`v`* along
{lean}`A → A ⧸ supp v`: the descent changes nothing on elements of {lean}`A`. This is the
characteristic property of {name}`TauCeti.ValuationSpectrum.quotientValuation`, and the way to
compute with it without unfolding {name}`Valuation.onQuot`. -/
@[simp]
theorem quotientValuation_comap_quotientMk (v : Spv A) :
    (quotientValuation v).comap (Ideal.Quotient.mk v.supp) = v.valuation := by
  simpa only [quotientValuation] using
    v.valuation.onQuot_comap_eq (le_of_eq v.supp_eq_valuation_supp)

/-- *The residue-field valuation restricts to the residue-ring valuation* along
$`A / \operatorname{supp}(v) \to \operatorname{Frac}(A / \operatorname{supp}(v))`. This is the
characteristic property of {name}`TauCeti.ValuationSpectrum.residueFieldValuation`. -/
@[simp]
theorem residueFieldValuation_algebraMap (v : Spv A) (x : residueRing v) :
    residueFieldValuation v (algebraMap (residueRing v) (v.supp.ResidueField) x)
      = quotientValuation v x :=
  v.valuation.residueFieldValuation_algebraMap_quotient v.supp_eq_valuation_supp x

/-- *The residue-field valuation on a fraction*:
{lean}`residueFieldValuation v (IsLocalization.mk' _ x s)` is
{lean}`quotientValuation v x / quotientValuation v s`. The two sides live at different stages — the
argument is a fraction of the residue field, the values are of the quotient-ring valuation.

With {name}`TauCeti.ValuationSpectrum.residueFieldValuation_algebraMap` this computes the valuation
of every element of $`\kappa(v)`, since every element of a fraction field is such a fraction. -/
theorem residueFieldValuation_mk' (v : Spv A) (x : residueRing v)
    (s : (nonZeroDivisors (residueRing v))) :
    residueFieldValuation v (IsLocalization.mk' (v.supp.ResidueField) x s)
      = quotientValuation v x / quotientValuation v s :=
  v.valuation.residueFieldValuation_mk' v.supp_eq_valuation_supp x s

/-- *The residue-field valuation restricts to the valuation of {lean}`v`* along $`A \to \kappa(v)`.
With {name}`TauCeti.ValuationSpectrum.ofValuation_valuation` this says that a point is the pullback
of its residue-field valuation. -/
@[simp]
theorem residueFieldValuation_comap_algebraMap (v : Spv A) :
    (residueFieldValuation v).comap (algebraMap A v.supp.ResidueField) = v.valuation :=
  v.valuation.residueFieldValuation_comap_algebraMap v.supp_eq_valuation_supp

/-- *A point is the pullback of its residue-field valuation.* The point of
$`\operatorname{Spv}(\kappa(v))` given by {lean}`residueFieldValuation v` pulls back to {lean}`v`
along $`A \to \kappa(v)`. -/
theorem comap_algebraMap_residueField_ofValuation (v : Spv A) :
    comap (algebraMap A v.supp.ResidueField) (ofValuation (residueFieldValuation v)) = v := by
  rw [comap_ofValuation, residueFieldValuation_comap_algebraMap, ofValuation_valuation]

/-- Pulling back along $`A \to \kappa(\mathfrak{p})` is injective on valuation spectra, since
$`A \to \kappa(\mathfrak{p})` is a surjection followed by a localization. -/
theorem comap_algebraMap_residueField_injective (p : Ideal A) [p.IsPrime] :
    Function.Injective (comap (algebraMap A p.ResidueField)) := by
  rw [IsScalarTower.algebraMap_eq A (A ⧸ p), comap_comp]
  exact (comap_injective Ideal.Quotient.mk_surjective).comp
    (localization_comap_injective (nonZeroDivisors (A ⧸ p)) p.ResidueField)

/-- *The points of $`\operatorname{Spv}(\kappa(\mathfrak{p}))` inside {lean}`Spv A`.* A point
{lean}`v` of {lean}`Spv A` is the pullback of a point of the valuation spectrum of the residue field
$`\kappa(\mathfrak{p})` exactly when its support is $`\mathfrak{p}`. -/
theorem mem_range_comap_algebraMap_residueField_iff (p : Ideal A) [p.IsPrime] (v : Spv A) :
    v ∈ Set.range (comap (algebraMap A p.ResidueField)) ↔ v.supp = p := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [supp_comap, Ideal.eq_bot_of_prime w.supp, ← RingHom.ker_eq_comap_bot,
      Ideal.ker_algebraMap_residueField]
  · rintro rfl
    exact ⟨ofValuation (residueFieldValuation v), comap_algebraMap_residueField_ofValuation v⟩

end ValuationSpectrum

end TauCeti
