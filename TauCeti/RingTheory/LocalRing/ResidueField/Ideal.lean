/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.LocalRing.Localization
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Spectrum.Prime.Point
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality and local-ring identifications for prime residue fields

For ring maps $`f : R \to S` and $`g : S \to T` and primes $`P`, $`Q`, $`Q'` of $`R`, $`S`, $`T`
lying over one another, the maps $`\kappa(P) \to \kappa(Q) \to \kappa(Q')` of Mathlib's
{name}`Ideal.ResidueField.map` compose to the map $`\kappa(P) \to \kappa(Q')` induced by
$`g \circ f`. Thus residue fields are preserved along a composite when they are preserved along each
step, as for a tower of étale neighbourhoods that do not extend the residue field at a point. At
maximal ideals, the residue field map is bijective exactly when the map of quotients is. Any
localization $`S` of $`R` at a prime $`P` has residue field $`\kappa(P)`.

For a local ring $`R`, localizing at $`\operatorname{maximalIdeal}(R)` inverts only units,
identifying the prime residue field {name}`Ideal.ResidueField` of $`\operatorname{maximalIdeal}(R)`
with {name}`IsLocalRing.ResidueField` of $`R` as an $`R`-algebra
({forward}`TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv`). Transporting field-valued points
along this equivalence relates $`R`-algebra maps from $`S` to {name}`IsLocalRing.ResidueField` of
$`R` to primes $`\mathfrak{q}` of $`S` lying over $`\operatorname{maximalIdeal}(R)` whose
residue-field map $`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` is surjective or bijective.

At a minimal prime $`p` of a reduced ring, the local ring $`R_p` is already a field, so it maps
isomorphically onto the residue field $`\kappa(p)`: the residue field of a generic point of a
reduced scheme is its local ring.

## Main definitions and results

* {forward}`Ideal.ResidueField.map_comp_map`: the residue field maps of $`f` and $`g` compose to
  that of $`g \circ f`.
* {forward}`Ideal.ResidueField.map_bijective_of_comap`: if an $`R`-algebra retraction
  $`\tau` from $`S` to $`R` pulls a prime $`P` of $`R` back to $`\mathfrak{q}`, then
  $`\kappa(P) \to \kappa(\mathfrak{q})` is bijective.
* {forward}`Ideal.ResidueField.map_bijective_iff_quotientMap_bijective`: at maximal ideals,
  $`\kappa(P) \to \kappa(Q)` is bijective exactly when $`R / P \to S / Q` is.
* {forward}`Ideal.residueFieldAlgEquivOfIsLocalization`: for a localization $`S` of $`R` at a prime
  $`P`, canonical $`R`-algebra equivalence between {name}`Ideal.ResidueField` of $`P` and
  {name}`IsLocalRing.ResidueField` of $`S`.
* {forward}`TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv`: canonical $`R`-algebra
  equivalence between {name}`Ideal.ResidueField` of $`\operatorname{maximalIdeal}(R)` and
  {name}`IsLocalRing.ResidueField` of $`R`.
* {forward}`AlgHom.residueFieldMap_bijective_of_ker_eq`: a prime cut out by an $`R`-algebra map to
  {name}`IsLocalRing.ResidueField` of $`R` has bijective residue-field map over $`\mathfrak{m}_R`.
* {forward}`TauCeti.IsLocalRing.exists_algHom_residueField_ker_eq`: every prime $`\mathfrak{q}` over
  $`\mathfrak{m}_R` with $`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` surjective is the kernel
  of an $`R`-algebra map from $`S` to {name}`IsLocalRing.ResidueField` of $`R`.
* {forward}`Ideal.bijective_algebraMap_residueField_of_mem_minimalPrimes`: at a minimal prime $`p`
  with $`R_p` reduced, for instance a minimal prime of a reduced ring, $`R_p \to \kappa(p)` is
  bijective.
* {forward}`Ideal.map_algebraMap_residueField_eq_top_iff`: an ideal $`I` extends to the unit ideal
  of $`\kappa(p)` iff $`I \not\subseteq p`.
-/

public section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The residue field maps $`\kappa(P) \to \kappa(Q)` along {lean}`f` and
$`\kappa(Q) \to \kappa(Q')` along {lean}`g` compose to the residue field map
$`\kappa(P) \to \kappa(Q')` along $`g \circ f`. -/
theorem Ideal.ResidueField.map_comp_map (P : Ideal R) (Q : Ideal S) (Q' : Ideal T) [P.IsPrime]
    [Q.IsPrime] [Q'.IsPrime] (f : R →+* S) (g : S →+* T) (hf : P = Q.comap f)
    (hg : Q = Q'.comap g) :
    (Ideal.ResidueField.map Q Q' g hg).comp (Ideal.ResidueField.map P Q f hf) =
      Ideal.ResidueField.map P Q' (g.comp f) (by rw [hf, hg, Ideal.comap_comap]) :=
  Ideal.ResidueField.ringHom_ext <| RingHom.ext fun r ↦ by
    simp [Ideal.ResidueField.map_algebraMap]

/-- If an {lean}`R`-algebra retraction {lean}`τ : S →ₐ[R] R` pulls a prime {lean}`P` of {lean}`R`
back to a prime {lean}`𝔮` of {lean}`S`, then {lean}`𝔮` lies over {lean}`P` and the induced map
$`\kappa(P) \to \kappa(\mathfrak{q})` on residue fields is bijective. -/
theorem Ideal.ResidueField.map_bijective_of_comap {P : Ideal R} [P.IsPrime] [Algebra R S]
    {τ : S →ₐ[R] R} {𝔮 : Ideal S} [𝔮.IsPrime] (hτ : P.comap τ = 𝔮)
    (h𝔮 : 𝔮.comap (algebraMap R S) = P := by
      rw [← hτ, Ideal.comap_comap]
      simpa [RingHom.ext_iff] using congrArg P.comap τ.comp_algebraMap) :
    Function.Bijective (Ideal.ResidueField.map P 𝔮 (algebraMap R S) h𝔮.symm) := by
  have hker : RingHom.ker ((Algebra.ofId R P.ResidueField).comp τ : S →+* P.ResidueField) = 𝔮 := by
    ext s
    simp [← hτ, RingHom.mem_ker]
  subst hker
  exact ((Algebra.ofId R P.ResidueField).comp τ).residueFieldMap_bijective

/-- At maximal ideals {lean}`P` of {lean}`R` and {lean}`Q` of {lean}`S` with {lean}`Q` over
{lean}`P` along {lean}`f`, the residue field map $`\kappa(P) \to \kappa(Q)` is bijective exactly
when $`R / P \to S / Q` is: at a maximal ideal, the quotient is already the residue field. -/
theorem Ideal.ResidueField.map_bijective_iff_quotientMap_bijective (P : Ideal R) (Q : Ideal S)
    [P.IsMaximal] [Q.IsMaximal] (f : R →+* S) (hf : P = Q.comap f) :
    Function.Bijective (Ideal.ResidueField.map P Q f hf) ↔
      Function.Bijective (Ideal.quotientMap Q f hf.le) := by
  have hcomp : Ideal.ResidueField.map P Q f hf ∘ algebraMap (R ⧸ P) P.ResidueField =
      algebraMap (S ⧸ Q) Q.ResidueField ∘ Ideal.quotientMap Q f hf.le := by
    ext r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp [Ideal.quotientMap_mk]
  rw [← Function.Bijective.of_comp_iff _ P.bijective_algebraMap_quotient_residueField, hcomp,
    Function.Bijective.of_comp_iff' Q.bijective_algebraMap_quotient_residueField]

section IsLocalization

variable (P : Ideal R) [P.IsPrime] (S) [Algebra R S] [IsLocalization.AtPrime S P]
  [IsLocalRing S]

/-- For a localization {lean}`S` of {lean}`R` at a prime {lean}`P`, the residue field $`\kappa(P)`
is canonically {lean}`R`-isomorphic to the residue field of the local ring {lean}`S`, because
{lean}`S` and $`R_P` are canonically isomorphic {lean}`R`-algebras. -/
noncomputable def Ideal.residueFieldAlgEquivOfIsLocalization :
    P.ResidueField ≃ₐ[R] IsLocalRing.ResidueField S :=
  IsLocalRing.ResidueField.mapAlgEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) S)

/-- {name}`Ideal.residueFieldAlgEquivOfIsLocalization` sends the image of $`r : R` in $`\kappa(P)`
to the residue of its image in {lean}`S`. -/
theorem Ideal.residueFieldAlgEquivOfIsLocalization_algebraMap (r : R) :
    P.residueFieldAlgEquivOfIsLocalization S (algebraMap R P.ResidueField r) =
      IsLocalRing.residue S (algebraMap R S r) := by
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply R S (IsLocalRing.ResidueField S),
    IsLocalRing.ResidueField.algebraMap_eq]

/-- The inverse of {name}`Ideal.residueFieldAlgEquivOfIsLocalization` sends the residue of the image
of $`r : R` in {lean}`S` to the image of {lean}`r` in $`\kappa(P)`. -/
@[simp]
theorem Ideal.residueFieldAlgEquivOfIsLocalization_symm_residue (r : R) :
    (P.residueFieldAlgEquivOfIsLocalization S).symm (IsLocalRing.residue S (algebraMap R S r)) =
      algebraMap R P.ResidueField r := by
  rw [AlgEquiv.symm_apply_eq, Ideal.residueFieldAlgEquivOfIsLocalization_algebraMap]

end IsLocalization

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

section Equiv

variable (R) [_root_.IsLocalRing R]

/-- For a local ring {lean}`R`, the prime residue field {lean}`(maximalIdeal R).ResidueField` at the
maximal ideal is canonically {lean}`R`-isomorphic to {lean}`IsLocalRing.ResidueField R`, because
localizing {lean}`R` at {lean}`maximalIdeal R` inverts only units. -/
noncomputable def maximalIdealResidueFieldAlgEquiv :
    (maximalIdeal R).ResidueField ≃ₐ[R] ResidueField R :=
  (ResidueField.mapAlgEquiv (algEquivLocalizationAtMaximalIdeal R R)).symm

/-- {name}`maximalIdealResidueFieldAlgEquiv` sends the residue of {lean}`x` in the localization at
{lean}`maximalIdeal R` to the residue of its preimage in {lean}`R`. -/
@[simp]
theorem maximalIdealResidueFieldAlgEquiv_residue (x : Localization.AtPrime (maximalIdeal R)) :
    maximalIdealResidueFieldAlgEquiv R (residue _ x) =
      residue R ((algEquivLocalizationAtMaximalIdeal R R).symm x) := by
  rfl

/-- {name}`maximalIdealResidueFieldAlgEquiv` sends the image of $`r : R` in
{lean}`(maximalIdeal R).ResidueField` to {lean}`residue R r`. -/
theorem maximalIdealResidueFieldAlgEquiv_algebraMap (r : R) :
    maximalIdealResidueFieldAlgEquiv R (algebraMap R (maximalIdeal R).ResidueField r) =
      residue R r := by
  simp

/-- The inverse of {name}`maximalIdealResidueFieldAlgEquiv` sends {lean}`residue R r` to the image
of {lean}`r` in {lean}`(maximalIdeal R).ResidueField`. -/
@[simp]
theorem maximalIdealResidueFieldAlgEquiv_symm_residue (r : R) :
    (maximalIdealResidueFieldAlgEquiv R).symm (residue R r) =
      algebraMap R (maximalIdeal R).ResidueField r := by
  simp [maximalIdealResidueFieldAlgEquiv,
    IsScalarTower.algebraMap_apply R (Localization.AtPrime (maximalIdeal R))
      (maximalIdeal R).ResidueField]

end Equiv

/-- A prime {lean}`𝔮` of {lean}`S` over $`\mathfrak{m}_R` with
$`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` surjective is the kernel of an {lean}`R`-algebra
map {lean}`S →ₐ[R] ResidueField R`. -/
theorem exists_algHom_residueField_ker_eq [_root_.IsLocalRing R] [Algebra R S] {𝔮 : Ideal S}
    [𝔮.IsPrime] (h𝔮 : 𝔮.comap (algebraMap R S) = maximalIdeal R)
    (hκ : Function.Surjective
      (Ideal.ResidueField.map (maximalIdeal R) 𝔮 (algebraMap R S) h𝔮.symm)) :
    ∃ ψ : S →ₐ[R] ResidueField R, RingHom.ker (ψ : S →+* ResidueField R) = 𝔮 := by
  let f := Ideal.ResidueField.mapₐ (maximalIdeal R) 𝔮 (Algebra.ofId R S) h𝔮.symm
  let e : (maximalIdeal R).ResidueField ≃ₐ[R] 𝔮.ResidueField :=
    AlgEquiv.ofBijective f ⟨f.toRingHom.injective, hκ⟩
  let embedding : 𝔮.ResidueField →ₐ[R] ResidueField R :=
    (maximalIdealResidueFieldAlgEquiv R).toAlgHom.comp e.symm.toAlgHom
  exact ⟨embedding.comp (IsScalarTower.toAlgHom R S 𝔮.ResidueField),
    Ideal.ker_residueEmbedding_comp 𝔮 embedding⟩

end TauCeti.IsLocalRing

/-- If {lean}`𝔮` is the kernel of an {lean}`R`-algebra map
{lean}`(ψ : S →ₐ[R] IsLocalRing.ResidueField R)`, then the induced map
$`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` on residue fields is bijective. -/
theorem AlgHom.residueFieldMap_bijective_of_ker_eq [IsLocalRing R] [Algebra R S]
    (ψ : S →ₐ[R] IsLocalRing.ResidueField R) {𝔮 : Ideal S} [𝔮.IsPrime]
    (hker : RingHom.ker (ψ : S →+* IsLocalRing.ResidueField R) = 𝔮)
    (h𝔮 : 𝔮.comap (algebraMap R S) = IsLocalRing.maximalIdeal R :=
      hker ▸ ψ.comap_ker_residueField) :
    Function.Bijective
      (Ideal.ResidueField.map (IsLocalRing.maximalIdeal R) 𝔮 (algebraMap R S) h𝔮.symm) := by
  let ψ' : S →ₐ[R] (IsLocalRing.maximalIdeal R).ResidueField :=
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toAlgHom.comp ψ
  have hker' : RingHom.ker (ψ' : S →+* (IsLocalRing.maximalIdeal R).ResidueField) = 𝔮 := by
    rw [← hker]
    ext s
    simp [ψ', RingHom.mem_ker]
  subst hker'
  exact ψ'.residueFieldMap_bijective

/-- At a minimal prime {lean}`p` of a ring {lean}`R` whose local ring $`R_p` is reduced, for
instance a minimal prime of a reduced ring, $`R_p` is a field, so the residue map
$`R_p \to \kappa(p)` is bijective. -/
theorem Ideal.bijective_algebraMap_residueField_of_mem_minimalPrimes (p : Ideal R) [p.IsPrime]
    [IsReduced (Localization.AtPrime p)] (hp : p ∈ minimalPrimes R) :
    Function.Bijective (algebraMap (Localization.AtPrime p) p.ResidueField) := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization _ hp _
  have hm := IsLocalRing.isField_iff_maximalIdeal_eq.mp
    (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime p))
  rw [IsLocalRing.ResidueField.algebraMap_eq]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, IsLocalRing.residue_surjective⟩
  rw [IsLocalRing.residue_eq_zero_iff, hm] at hx
  exact Ideal.mem_bot.mp hx

/-- The extension of an ideal {lean}`I` to the residue field $`\kappa(p)` of a prime {lean}`p` is
the unit ideal iff {lean}`I` is not contained in {lean}`p`. -/
theorem Ideal.map_algebraMap_residueField_eq_top_iff (I p : Ideal R) [p.IsPrime] :
    I.map (algebraMap R p.ResidueField) = ⊤ ↔ ¬ I ≤ p := by
  have h := Ideal.map_eq_bot_iff_le_ker (I := I) (algebraMap R p.ResidueField)
  rw [Ideal.ker_algebraMap_residueField] at h
  rw [← h]
  rcases Ideal.eq_bot_or_top (I.map (algebraMap R p.ResidueField)) with h' | h' <;> simp [h']
