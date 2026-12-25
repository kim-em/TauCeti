/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.NumberField.Ideal.ResidueCharacter.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue characters at the auxiliary places

Let $`D` be admissible data, $`E` its cyclotomic host and
{forward_lean (ns := TauCeti.OneSidedBound.AdmissibleData)}`πM` the stored quadratic norm witness of
the principal level $`p_0 p_1`. The auxiliary places are the finite places of $`E` containing the
conjugate of {forward_lean (ns := TauCeti.OneSidedBound.AdmissibleData)}`πM`
({name}`TauCeti.OneSidedBound.AdmissibleData.auxiliaryPrimePlaces`). Because $`p_0` and $`p_1` are
$`1` modulo $`q_2^2` and $`q_1` divides $`q_2`, each auxiliary residue field carries a character of
order $`q_2` that is trivial on its $`q_1`-torsion. This file fixes one such family $`\omega`,
principal at the other finite places.

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar`: the residue characters
  $`\omega`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.completedAuxiliaryResidueChar`: $`\omega_w` read on
  the units of the residue field of the completion at $`w`, as a circle-valued character.

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.orderOf_auxiliaryResidueChar`: $`\omega` has order
  $`q_2` at every auxiliary place, and
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar_of_notMem)}`auxiliaryResidueChar_of_notMem`:
  it is principal elsewhere.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar_pow_q₂`: $`\omega^q_2 = 1` at
  every place.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one`:
  $`\omega` is trivial on the $`q_1`-torsion of every residue field.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.completedAuxiliaryResidueChar_pow_ne_one_iff`:
  $`\omega_w^j \ne 1` exactly when $`w` is an auxiliary place and $`q_2 \nmid j`.
* The same order, support, $`q_2`-power and $`q_1`-torsion statements for
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.completedAuxiliaryResidueChar)}`completedAuxiliaryResidueChar`,
  transported by {name}`IsDedekindDomain.HeightOneSpectrum.mulCharEquivResidueFieldUnitsHom`.

## Provenance

* The characters follow the source's local residue character, the source's lemma computing the order
  of that character, the source's lemma that the character is trivial on elements whose $`q_1`-th
  power is one (triviality on $`q_1`-torsion) and the source's lemma that an integer power of the
  character times a power of it is trivial in
  [New/Derivatives/Field/ChosenPlaces.lean][ChosenPlaces] of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit [72fead1][grhlean-72fead1]
  (Apache 2.0, Copyright 2026 Anthropic, PBC), restated on the auxiliary places of the actual host.
* @sqrt-of-2, [Tau Ceti PR #48634](https://github.com/TauCetiProject/TauCeti/pull/48634):
  earlier formalization of these residue characters, whose approach is followed here.

[ChosenPlaces]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open Ideal IsDedekindDomain NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The principal level $`p_0 p_1` lies in the ideal of the auxiliary level factor. -/
private theorem natCast_level_mem_span :
    ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ span {D.auxiliaryLevelFactor} :=
  mem_span_singleton.mpr ⟨_, by rw [Nat.cast_mul, ← D.auxiliaryLevelFactor_mul]⟩

/-- Every rational prime {lean}`p` dividing the principal level $`p_0 p_1` has
$`q_1 q_2 \mid p - 1`: it is $`1` modulo $`q_2^2`, and $`q_1` divides $`q_2`. -/
private theorem q₁_mul_q₂_dvd_sub_one {p : ℕ} (hp : p.Prime) (hpM : p ∣ D.p₀ * D.p₁) :
    P.q₁ (22 * D.e) * P.q₂ (22 * D.e) ∣ p - 1 := by
  have hq : P.q₁ (22 * D.e) * P.q₂ (22 * D.e) ∣ P.q₂ (22 * D.e) ^ 2 := by
    rw [sq]
    exact Nat.mul_dvd_mul_right ((dvd_mul_right _ _).trans (P.q₁_mul_d_dvd_q₂ _)) _
  refine hq.trans ?_
  rcases hp.dvd_mul.mp hpM with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp D.prime_p₀).mp h]
    exact (Nat.modEq_iff_dvd' D.prime_p₀.one_le).mp D.p₀_modEq.symm
  · rw [(Nat.prime_dvd_prime_iff_eq hp D.prime_p₁).mp h]
    exact (Nat.modEq_iff_dvd' D.prime_p₁.one_le).mp D.p₁_modEq.symm

private theorem exists_auxiliaryResidueChar :
    ∃ ω : (v : HeightOneSpectrum (𝓞 E)) → MulChar (𝓞 E ⧸ v.asIdeal) ℂ,
      (∀ v, span {D.auxiliaryLevelFactor} ≤ v.asIdeal → orderOf (ω v) = P.q₂ (22 * D.e)) ∧
      (∀ v, ¬ span {D.auxiliaryLevelFactor} ≤ v.asIdeal → ω v = 1) ∧
      ∀ v (u : (𝓞 E ⧸ v.asIdeal)ˣ), u ^ P.q₁ (22 * D.e) = 1 → ω v u = 1 :=
  exists_residueCharacterFamily (span {D.auxiliaryLevelFactor}) D.natCast_level_mem_span
    fun _ hp hpM ↦ D.q₁_mul_q₂_dvd_sub_one hp hpM

/-- The residue characters $`\omega`: a fixed family of complex residue characters of order $`q_2`
at the auxiliary places, principal at the other finite places of the host, and trivial on the
$`q_1`-torsion of every residue field. -/
def auxiliaryResidueChar (w : HeightOneSpectrum (𝓞 E)) : MulChar (𝓞 E ⧸ w.asIdeal) ℂ :=
  D.exists_auxiliaryResidueChar.choose w

/-- At an auxiliary place, $`\omega` has order $`q_2`. -/
theorem orderOf_auxiliaryResidueChar {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) : orderOf (D.auxiliaryResidueChar w) = P.q₂ (22 * D.e) :=
  D.exists_auxiliaryResidueChar.choose_spec.1 w
    ((span_singleton_le_iff_mem _).mpr (D.mem_auxiliaryPrimePlaces_iff.mp hw))

/-- Away from the auxiliary places, $`\omega` is principal. -/
@[simp]
theorem auxiliaryResidueChar_of_notMem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ D.auxiliaryPrimePlaces) : D.auxiliaryResidueChar w = 1 :=
  D.exists_auxiliaryResidueChar.choose_spec.2.1 w fun h ↦
    hw (D.mem_auxiliaryPrimePlaces_iff.mpr ((span_singleton_le_iff_mem _).mp h))

/-- $`\omega` is trivial on every unit of a residue field whose $`q_1`th power is $`1`, for example
the reductions of the $`q_1`th roots of unity of the host. -/
theorem auxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one (w : HeightOneSpectrum (𝓞 E))
    {u : (𝓞 E ⧸ w.asIdeal)ˣ} (hu : u ^ P.q₁ (22 * D.e) = 1) : D.auxiliaryResidueChar w u = 1 :=
  D.exists_auxiliaryResidueChar.choose_spec.2.2 w u hu

/-- $`\omega^q_2` is principal at every finite place. -/
theorem auxiliaryResidueChar_pow_q₂ (w : HeightOneSpectrum (𝓞 E)) :
    D.auxiliaryResidueChar w ^ P.q₂ (22 * D.e) = 1 := by
  by_cases hw : w ∈ D.auxiliaryPrimePlaces
  · rw [← orderOf_auxiliaryResidueChar D hw, pow_orderOf_eq_one]
  · rw [D.auxiliaryResidueChar_of_notMem hw, one_pow]

/-- The residue character $`\omega_w`, read on the residue field of the completion at {lean}`w` and
restricted to its units, as a circle-valued character. -/
def completedAuxiliaryResidueChar (w : HeightOneSpectrum (𝓞 E)) :
    (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ →* Circle :=
  w.mulCharEquivResidueFieldUnitsHom (D.auxiliaryResidueChar w)

/-- $`\omega_w` read on the completion is the transport of $`\omega_w` by
{name}`HeightOneSpectrum.mulCharEquivResidueFieldUnitsHom`. -/
theorem completedAuxiliaryResidueChar_def (w : HeightOneSpectrum (𝓞 E)) :
    D.completedAuxiliaryResidueChar w =
      w.mulCharEquivResidueFieldUnitsHom (D.auxiliaryResidueChar w) := (rfl)

/-- At an auxiliary place, $`\omega_w` read on the completion has order $`q_2`. -/
theorem orderOf_completedAuxiliaryResidueChar {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) :
    orderOf (D.completedAuxiliaryResidueChar w) = P.q₂ (22 * D.e) :=
  (MulEquiv.orderOf_eq _ _).trans (D.orderOf_auxiliaryResidueChar hw)

/-- Away from the auxiliary places, $`\omega_w` read on the completion is trivial. -/
@[simp]
theorem completedAuxiliaryResidueChar_of_notMem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ D.auxiliaryPrimePlaces) : D.completedAuxiliaryResidueChar w = 1 := by
  rw [completedAuxiliaryResidueChar_def, D.auxiliaryResidueChar_of_notMem hw, map_one]

/-- $`\omega_w^j`, read on the completion, is nontrivial exactly at the auxiliary places, for the
exponents {lean}`j` not divisible by $`q_2`. -/
theorem completedAuxiliaryResidueChar_pow_ne_one_iff (w : HeightOneSpectrum (𝓞 E)) (j : ℕ) :
    D.completedAuxiliaryResidueChar w ^ j ≠ 1 ↔
      w ∈ D.auxiliaryPrimePlaces ∧ ¬ P.q₂ (22 * D.e) ∣ j := by
  by_cases hw : w ∈ D.auxiliaryPrimePlaces
  · rw [← D.orderOf_completedAuxiliaryResidueChar hw, orderOf_dvd_iff_pow_eq_one]
    exact (and_iff_right hw).symm
  · simp [hw]

/-- $`\omega_w^{q_2}`, read on the completion, is trivial at every finite place. -/
theorem completedAuxiliaryResidueChar_pow_q₂ (w : HeightOneSpectrum (𝓞 E)) :
    D.completedAuxiliaryResidueChar w ^ P.q₂ (22 * D.e) = 1 := by
  rw [completedAuxiliaryResidueChar_def, ← map_pow, D.auxiliaryResidueChar_pow_q₂, map_one]

/-- $`\omega_w` read on the completion takes the value of $`\omega_w` at the corresponding residue
class. -/
@[simp]
theorem coe_completedAuxiliaryResidueChar_apply (w : HeightOneSpectrum (𝓞 E))
    (r : (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ) :
    (D.completedAuxiliaryResidueChar w r : ℂ) = D.auxiliaryResidueChar w
      ((Units.mapEquiv (w.residueFieldEquivAdicCompletionIntegers (K := E)).toMulEquiv).symm r) :=
  w.coe_mulCharEquivResidueFieldUnitsHom_apply _ r

/-- $`\omega_w`, read on the completion, is trivial on the $`q_1`-torsion of the residue field. -/
theorem completedAuxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one
    (w : HeightOneSpectrum (𝓞 E))
    {r : (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ} (hr : r ^ P.q₁ (22 * D.e) = 1) :
    D.completedAuxiliaryResidueChar w r = 1 :=
  w.mulCharEquivResidueFieldUnitsHom_apply_eq_one_of_pow_eq_one _
    (fun _ ↦ D.auxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one w) hr

end TauCeti.OneSidedBound.AdmissibleData
