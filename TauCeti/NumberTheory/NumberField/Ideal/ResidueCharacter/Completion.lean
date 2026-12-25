/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.Circle
public import TauCeti.NumberTheory.NumberField.Ideal.ResidueCharacter.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue characters on the integers of adic completions

{forward}`IsDedekindDomain.HeightOneSpectrum.mulCharEquivResidueFieldUnitsHom` identifies the
complex characters of a residue field $`\mathcal{O} K / v` with the circle-valued characters of the
units of the residue field of the completion at $`v`, through the canonical
{name (full := IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers)}`HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers`
and {name}`MulChar.mulEquivToCircleValuedHom`. It evaluates in both directions
({forward (full := IsDedekindDomain.HeightOneSpectrum.coe_mulCharEquivResidueFieldUnitsHom_apply)}`coe_mulCharEquivResidueFieldUnitsHom_apply`,
{forward (full := IsDedekindDomain.HeightOneSpectrum.mulCharEquivResidueFieldUnitsHom_symm_apply_coe)}`mulCharEquivResidueFieldUnitsHom_symm_apply_coe`)
and preserves triviality on $`r`-torsion
({forward (full := IsDedekindDomain.HeightOneSpectrum.mulCharEquivResidueFieldUnitsHom_apply_eq_one_of_pow_eq_one)}`mulCharEquivResidueFieldUnitsHom_apply_eq_one_of_pow_eq_one`).

{forward}`Ideal.exists_residueCharacterFamily_on_adicCompletionIntegers` gives circle-valued
characters of the completed residue unit groups with prescribed order, support and triviality on
roots of unity. It transports {name}`Ideal.exists_residueCharacterFamily` by this equivalence.

## References

* The local order and triviality conditions follow the choice
  [New.Data.chiMLocal][ChosenPlaces-156] in
  [New/Derivatives/Field/ChosenPlaces.lean][ChosenPlaces] of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
  PBC) at commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1].

[ChosenPlaces]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ChosenPlaces-156]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean#L156
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The complex characters of the residue field $`\mathcal{O} K / v` are the circle-valued
characters of the units of the residue field of the completion at {lean}`v`. -/
noncomputable def mulCharEquivResidueFieldUnitsHom :
    MulChar (𝓞 K ⧸ v.asIdeal) ℂ ≃*
      ((IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ →* Circle) :=
  (MulChar.mulEquivToCircleValuedHom isMulTorsion_of_finite).trans
    (MulEquiv.monoidHomCongrLeft (N := Circle)
      (Units.mapEquiv (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv))

/-- The transported character takes the value of {lean}`χ` at the corresponding residue class. -/
@[simp]
theorem coe_mulCharEquivResidueFieldUnitsHom_apply (χ : MulChar (𝓞 K ⧸ v.asIdeal) ℂ)
    (u : (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ) :
    (v.mulCharEquivResidueFieldUnitsHom χ u : ℂ) =
      χ ((Units.mapEquiv
        (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv).symm u) := by
  simp only [mulCharEquivResidueFieldUnitsHom, MulEquiv.trans_apply,
    MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    MulChar.coe_mulEquivToCircleValuedHom_apply]
  rfl

/-- The character of $`\mathcal{O} K / v` transported back from {lean}`ψ` takes, at a residue unit
{lean}`u`, the value of {lean}`ψ` at the corresponding unit of the residue field of the completion.
-/
@[simp]
theorem mulCharEquivResidueFieldUnitsHom_symm_apply_coe
    (ψ : (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ →* Circle)
    (u : (𝓞 K ⧸ v.asIdeal)ˣ) :
    v.mulCharEquivResidueFieldUnitsHom.symm ψ (u : 𝓞 K ⧸ v.asIdeal) =
      (ψ (Units.mapEquiv (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv u) :
        ℂ) := by
  have h := v.coe_mulCharEquivResidueFieldUnitsHom_apply
    (v.mulCharEquivResidueFieldUnitsHom.symm ψ)
    (Units.mapEquiv (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv u)
  rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply] at h
  exact h.symm

/-- If {lean}`χ` is trivial on the {lean}`r`-torsion of $`(\mathcal{O} K / v)^x`, its transport is
trivial on the {lean}`r`-torsion of the units of the residue field of the completion. -/
theorem mulCharEquivResidueFieldUnitsHom_apply_eq_one_of_pow_eq_one
    (χ : MulChar (𝓞 K ⧸ v.asIdeal) ℂ) {r : ℕ}
    (hχ : ∀ u : (𝓞 K ⧸ v.asIdeal)ˣ, u ^ r = 1 → χ u = 1)
    {u : (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ} (hu : u ^ r = 1) :
    v.mulCharEquivResidueFieldUnitsHom χ u = 1 := by
  let e : (𝓞 K ⧸ v.asIdeal)ˣ ≃* (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ :=
    Units.mapEquiv (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv
  apply Circle.coe_eq_one.mp
  rw [coe_mulCharEquivResidueFieldUnitsHom_apply]
  exact hχ (e.symm u) (by rw [← map_pow, hu, map_one])

end IsDedekindDomain.HeightOneSpectrum

namespace Ideal

/-- Suppose {lean}`I` contains the rational integer {lean}`M` and $`r \cdot m` divides $`p - 1` for
every prime divisor $`p` of {lean}`M`. The completed residue groups then admit circle-valued
characters of order {lean}`m` at the primes containing {lean}`I`, trivial elsewhere, and trivial on
every {lean}`r`-torsion unit. -/
theorem exists_residueCharacterFamily_on_adicCompletionIntegers
    {K : Type*} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) {M r m : ℕ} (hM : (M : 𝓞 K) ∈ I)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → r * m ∣ p - 1) :
    ∃ ω : (v : HeightOneSpectrum (𝓞 K)) →
        (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ →* Circle,
      (∀ v, I ≤ v.asIdeal → orderOf (ω v) = m) ∧
      (∀ v, ¬ I ≤ v.asIdeal → ω v = 1) ∧
      ∀ v (u : (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ),
        u ^ r = 1 → ω v u = 1 := by
  obtain ⟨χ, horder, hsupport, htor⟩ := I.exists_residueCharacterFamily hM h
  refine ⟨fun v ↦ v.mulCharEquivResidueFieldUnitsHom (χ v), ?_, ?_, ?_⟩
  · exact fun v hv ↦ (MulEquiv.orderOf_eq _ (χ v)).trans (horder v hv)
  · intro v hv
    simp only [hsupport v hv, map_one]
  · exact fun v _ hu ↦ v.mulCharEquivResidueFieldUnitsHom_apply_eq_one_of_pow_eq_one _ (htor v) hu

end Ideal
