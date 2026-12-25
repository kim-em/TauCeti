/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.NumberTheory.LocalField.Haar.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.RamificationInertia.Inertia
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized additive Haar measure and character on adic completions of Dedekind domains

Let $`R` be a Dedekind domain with fraction field $`K` and let $`v` be a height-one prime of $`R`
with finite residue field $`R` modulo the ideal {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal`
of $`v`. Then the completion {name}`IsDedekindDomain.HeightOneSpectrum.adicCompletion` of $`K` at
$`v` is a nonarchimedean local field whose residue field has cardinality {name}`Ideal.absNorm` of
the ideal {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v`. This module specializes
{module}`TauCeti.NumberTheory.LocalField.Haar.Basic` to the completion
{name}`IsDedekindDomain.HeightOneSpectrum.adicCompletion` of $`K` at $`v`, with no global
number-field hypotheses:

* the normalized additive Haar measure {name}`TauCeti.localAddHaar` on the completion
  {name}`IsDedekindDomain.HeightOneSpectrum.adicCompletion` of $`K` at $`v` assigns mass one to the
  integers {name}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers` of the completion of
  $`K` at $`v`;
* when $`R` has finite quotients ({name}`Ring.HasFiniteQuotients` $`R`, as holds for the ring of
  integers of a number field), {name}`MeasureTheory.distribHaarChar` of
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletion)}`adicCompletion` of $`K` at $`v`
  at $`a` coincides with the pinned norm $`\|a\|_+` of
  {module}`Mathlib.NumberTheory.NumberField.Completion.FinitePlace`;
* any uniformizer $`\varpi` of
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletion)}`adicCompletion` of $`K` at $`v`
  has distributive Haar character the inverse of {name}`Ideal.absNorm` of the ideal
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v`, as an element of
  $`\mathbb{R}_{\ge 0}`;
* when the ideal {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v` lies over a nonzero
  ideal $`p` of a base Dedekind domain $`A` (in particular {forward_lean}`Ideal.span {(p : ℤ)}` over
  $`\mathbb{Z}`), a uniformizer has character the inverse of {name}`Ideal.absNorm` $`p` (in
  $`\mathbb{R}_{\ge 0}`) raised to the inertia degree {name}`Ideal.inertiaDeg` of the ideal
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v` over $`A` (respectively the inverse of
  $`p` (in $`\mathbb{R}_{\ge 0}`) raised to the inertia degree {name}`Ideal.inertiaDeg` of the ideal
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v` over $`\mathbb{Z}`).

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.localAddHaar_adicCompletionIntegers`: the normalized
  additive Haar measure gives
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers)}`adicCompletionIntegers`
  of $`K` at $`v` mass one.
* {forward}`IsDedekindDomain.HeightOneSpectrum.distribHaarChar_adicCompletion_eq_nnnorm`:
  identification of {name}`MeasureTheory.distribHaarChar` of
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletion)}`adicCompletion` of $`K` at $`v`
  at $`a` with $`\|a\|_+`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.distribHaarChar_adicCompletion_of_isUniformizer`: a
  uniformizer of
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletion)}`adicCompletion` of $`K` at $`v`
  has character the inverse of {name}`Ideal.absNorm` of
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v`, as an element of
  $`\mathbb{R}_{\ge 0}`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.distribHaarChar_adicCompletion_of_isUniformizer_of_liesOver`
  and
  {forward (full := IsDedekindDomain.HeightOneSpectrum.distribHaarChar_adicCompletion_of_isUniformizer_of_liesOver_span)}`distribHaarChar_adicCompletion_of_isUniformizer_of_liesOver_span`:
  inertia-degree forms of the uniformizer character.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The normalized additive Haar measure on {lean}`v.adicCompletion K` gives the local integer ring
{lean}`v.adicCompletionIntegers K` mass one. -/
@[simp, grind =]
theorem localAddHaar_adicCompletionIntegers [Finite (R ⧸ v.asIdeal)]
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    localAddHaar (v.adicCompletion K)
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = 1 := by
  rw [v.coe_adicCompletionIntegers_eq_integer, localAddHaar_integer]

/-- *Adic completion Haar character equals pinned {name}`NNNorm.nnNorm`.* When {lean}`R` has finite
quotients, the distributive Haar character of {lean}`(a : (v.adicCompletion K)ˣ)` coincides with
$`\|a\|_+` for the pinned norm using {lean}`Ideal.absNorm v.asIdeal`. -/
@[simp, grind =]
theorem distribHaarChar_adicCompletion_eq_nnnorm [Ring.HasFiniteQuotients R]
    (a : (v.adicCompletion K)ˣ) :
    distribHaarChar (v.adicCompletion K) a = ‖(a : v.adicCompletion K)‖₊ := by
  rw [distribHaarChar_eq_normalizedAbsoluteValue a,
    v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm]

/-- Any uniformizer {lean}`ϖ` of {lean}`v.adicCompletion K` has distributive Haar character
{lean}`(Ideal.absNorm v.asIdeal : ℝ≥0)⁻¹`. -/
theorem distribHaarChar_adicCompletion_of_isUniformizer [Finite (R ⧸ v.asIdeal)]
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : IsUniformizer (v.adicCompletion K) ϖ) :
    distribHaarChar (v.adicCompletion K) ϖ = (Ideal.absNorm v.asIdeal : ℝ≥0)⁻¹ := by
  rw [distribHaarChar_of_isUniformizer hϖ, v.natCard_residueField_adicCompletion_eq_absNorm]

/-- If {lean}`v.asIdeal` lies over a nonzero ideal {lean}`p` of a Dedekind domain {lean}`A`, then
any uniformizer {lean}`ϖ` of {lean}`v.adicCompletion K` has distributive Haar character
$`\operatorname{absNorm}(p)^{-f}`, where $`f` = {lean}`v.asIdeal.inertiaDeg A`. -/
theorem distribHaarChar_adicCompletion_of_isUniformizer_of_liesOver
    {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A R] [Finite (R ⧸ v.asIdeal)]
    {p : Ideal A} (hp : p ≠ ⊥) [v.asIdeal.LiesOver p] {ϖ : (v.adicCompletion K)ˣ}
    (hϖ : IsUniformizer (v.adicCompletion K) ϖ) :
    distribHaarChar (v.adicCompletion K) ϖ =
      ((Ideal.absNorm p : ℝ≥0) ^ v.asIdeal.inertiaDeg A)⁻¹ := by
  rw [v.distribHaarChar_adicCompletion_of_isUniformizer hϖ,
    ← Ideal.absNorm_pow_inertiaDeg_of_finite p v.asIdeal hp v.ne_bot, Nat.cast_pow]

/-- If {lean}`v.asIdeal` lies over {lean}`Ideal.span {(p : ℤ)}`, then any uniformizer {lean}`ϖ` of
{lean}`v.adicCompletion K` has distributive Haar character $`p^{-f}`, where
$`f` = {lean}`v.asIdeal.inertiaDeg ℤ`. -/
theorem distribHaarChar_adicCompletion_of_isUniformizer_of_liesOver_span
    [Finite (R ⧸ v.asIdeal)] (p : ℕ) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : IsUniformizer (v.adicCompletion K) ϖ) :
    distribHaarChar (v.adicCompletion K) ϖ = ((p : ℝ≥0) ^ v.asIdeal.inertiaDeg ℤ)⁻¹ := by
  simpa using v.distribHaarChar_adicCompletion_of_isUniformizer_of_liesOver
    (Ideal.ne_bot_of_finite_quotient_of_liesOver (Ideal.span {(p : ℤ)}) v.asIdeal) hϖ

/-- Sanity check: when `v.asIdeal` lies over `(p)` with inertia degree `f > 1`, a uniformizer of
`v.adicCompletion K` has distributive Haar character strictly smaller than `p⁻¹`. -/
example [Finite (R ⧸ v.asIdeal)] (p : ℕ) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hf : 1 < v.asIdeal.inertiaDeg ℤ) {ϖ : (v.adicCompletion K)ˣ}
    (hϖ : IsUniformizer (v.adicCompletion K) ϖ) :
    distribHaarChar (v.adicCompletion K) ϖ < (p : ℝ≥0)⁻¹ := by
  rw [v.distribHaarChar_adicCompletion_of_isUniformizer_of_liesOver_span p hϖ]
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    Ideal.isPrime_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)})
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact Ideal.ne_bot_of_finite_quotient_of_liesOver (Ideal.span {((0 : ℕ) : ℤ)}) v.asIdeal
      (by simp)
  have hp1 : p ≠ 1 := by
    rintro rfl
    exact hp_prime.ne_top (by simp)
  have hp1_lt : (1 : ℝ≥0) < p := by
    exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hp0, hp1⟩
  have hp0_lt : (0 : ℝ≥0) < p := zero_lt_one.trans hp1_lt
  exact inv_strictAnti₀ hp0_lt (by simpa using pow_lt_pow_right₀ hp1_lt hf)

end IsDedekindDomain.HeightOneSpectrum
