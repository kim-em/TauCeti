/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Conjugation
public import TauCeti.NumberTheory.GaloisRepresentation.FromU1
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation action on characters that come from $`U(1)`

Let $`E` be a CM field and $`c` a ring automorphism of the algebraic closure
({name}`AlgebraicClosure`) of $`E` extending $`\operatorname{complexConj}(E)`, acting on
$`G_E` = {name}`Field.absoluteGaloisGroup` of $`E` by conjugation
$`g \mapsto g^c = c \circ g \circ c^{-1}` ({name}`RingEquiv.algAutCongr` applied to
the toRingEquiv of $`\operatorname{complexConj}(E)`, $`c` and $`hc`).

For any character $`\chi`, a monoid homomorphism from $`G_E` to $`C`, that comes from $`U(1)`
({name}`TauCeti.GaloisRep.IsFromU1` for $`S`, $`I` and χ), every $`g \in G_E` represents
$`\operatorname{Art}_E(x)` for some finite idele $`x`
({name}`TauCeti.ClassFieldTheory.surjective_finiteIdeleArtinMap`), and $`g^c` then represents
$`\operatorname{Art}_E(\operatorname{star}(x))`
({name}`TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star_of_mk_eq`). Consequently:

* {forward}`TauCeti.GaloisRep.IsFromU1.apply_mul_apply_algAutCongr_eq_one`:
  $`\chi(g) \cdot \chi(g^c) = 1` for every $`g \in G_E` (valid for any commutative monoid $`C`);
* {forward}`TauCeti.GaloisRep.IsFromU1.apply_algAutCongr`: $`\chi(g^c) = (\chi(g))^{-1}` for every
  $`g \in G_E` (for any division commutative monoid $`C`);
* {forward}`TauCeti.GaloisRep.IsFromU1.apply_algAutCongr_inv`: $`\chi((g^c)^{-1}) = \chi(g)` for
  every $`g \in G_E` (valid for any commutative monoid $`C`), showing that $`\chi` is invariant
  under $`g \mapsto (g^c)^{-1}`.

## Provenance

The conjugation identity $`\chi((g^c)^{-1}) = \chi(g)` follows the source's lemma for the
identity-or-conjugate-inverse case of IsFromU1 in
[grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean][CMSplittingCharacters] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`,
commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). The proofs here use Tau Ceti's
{name (full := TauCeti.ClassFieldTheory.surjective_finiteIdeleArtinMap)}`surjective_finiteIdeleArtinMap`,
{name (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star_of_mk_eq)}`finiteIdeleArtinMap_star_of_mk_eq`,
and
{name (full := TauCeti.GaloisRep.IsFromU1.apply_mul_apply_eq_one_of_star)}`IsFromU1.apply_mul_apply_eq_one_of_star`.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §5.

[CMSplittingCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti.ClassFieldTheory

namespace TauCeti.GaloisRep.IsFromU1

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- *Conjugation product identity for a character coming from $`U(1)`.* For any ring automorphism
{lean}`c` of {lean}`AlgebraicClosure E` restricting to {lean}`complexConj E` and every $`g \in G_E`,
$`\chi(g) \cdot \chi(g^c) = 1`. -/
theorem apply_mul_apply_algAutCongr_eq_one {C : Type*} [CommMonoid C]
    {S I : Set (HeightOneSpectrum (𝓞 E))} {χ : Field.absoluteGaloisGroup E →* C}
    (h : IsFromU1 S I χ)
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (g : Field.absoluteGaloisGroup E) :
    χ g * χ (RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g) = 1 := by
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap E (g : Field.absoluteGaloisGroupAbelianization E)
  exact h.apply_mul_apply_eq_one_of_star hx.symm (finiteIdeleArtinMap_star_of_mk_eq hc hx.symm)

/-- *Conjugation inversion law for a character coming from $`U(1)`.* For any division commutative
monoid {lean}`C`, any ring automorphism {lean}`c` of {lean}`AlgebraicClosure E` restricting to
{lean}`complexConj E`, and every $`g \in G_E`, $`\chi(g^c) = (\chi(g))^{-1}`. -/
theorem apply_algAutCongr {C : Type*} [DivisionCommMonoid C]
    {S I : Set (HeightOneSpectrum (𝓞 E))} {χ : Field.absoluteGaloisGroup E →* C}
    (h : IsFromU1 S I χ)
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (g : Field.absoluteGaloisGroup E) :
    χ (RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g) = (χ g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (h.apply_mul_apply_algAutCongr_eq_one hc g)

/-- *Conjugate-inverse invariance for a character coming from $`U(1)`.* For any commutative monoid
{lean}`C`, any ring automorphism {lean}`c` of {lean}`AlgebraicClosure E` restricting to
{lean}`complexConj E`, and every $`g \in G_E`, $`\chi((g^c)^{-1}) = \chi(g)`. -/
theorem apply_algAutCongr_inv {C : Type*} [CommMonoid C]
    {S I : Set (HeightOneSpectrum (𝓞 E))} {χ : Field.absoluteGaloisGroup E →* C}
    (h : IsFromU1 S I χ)
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (g : Field.absoluteGaloisGroup E) :
    χ ((RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g)⁻¹) = χ g := by
  let g' : Field.absoluteGaloisGroup E := RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g
  exact (left_inv_eq_right_inv (h.apply_mul_apply_algAutCongr_eq_one hc g)
    (by rw [← map_mul χ g' g'⁻¹, mul_inv_cancel, map_one])).symm

end TauCeti.GaloisRep.IsFromU1
