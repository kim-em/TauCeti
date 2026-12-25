/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.Scattered.SentenceSplits
public import TauCeti.ModelTheory.RelationalConfiguration.Sentence.Spectrum
import TauCeti.ModelTheory.Counting.Scattered.AnalyticSplits
import TauCeti.ModelTheory.Counting.Scattered.Thin
import scripts.DocRoles

set_option doc.verso true

/-!
# Sentence spectra, single-sentence splits, and scatteredness

This module specializes the configuration-level sentence-spectrum and split results of
{module}`TauCeti.ModelTheory.RelationalConfiguration.Sentence.Spectrum` to
{name}`TauCeti.BFScattered` and {name}`TauCeti.ConcentratedAtBFLevels`:

1. *Sentence-spectrum characterization on $`\mathbb{N}`.* In a countable relational vocabulary, a
   Borel set $`K` on $`\mathbb{N}` is back-and-forth scattered if and only if every countable
   sequence $`(\theta_n)_{n \in \mathbb{N}}` of $`L_{\omega_1\omega}` sentences
   ({name}`FirstOrder.Language.Sentenceω`) realizes only countably many truth sequences on $`K`
   ({forward (full := TauCeti.bfScattered_iff_countable_image_sentenceTheory)}`bfScattered_iff_countable_image_sentenceTheory`).
2. *Single-sentence splits.* In a countable relational vocabulary, if a Borel set on $`\mathbb{N}`
   has the property that every $`L_{\omega_1\omega}` sentence cut has a side meeting at most
   countably many isomorphism classes, then it is back-and-forth scattered
   ({forward (full := TauCeti.bfScattered_of_measurableSet_of_sentence_splits)}`bfScattered_of_measurableSet_of_sentence_splits`)
   and concentrated
   ({forward (full := TauCeti.concentratedAtBFLevels_of_measurableSet_of_sentence_splits)}`concentratedAtBFLevels_of_measurableSet_of_sentence_splits`);
   for $`L_{\omega_1\omega}` model classes on $`\mathbb{N}`, concentration at all countable
   back-and-forth levels is equivalent to every single-sentence cut having a side with at most
   countably many models up to isomorphism
   ({forward (full := TauCeti.concentratedAtBFLevels_modelsOf_iff_forall_countable_quotient_isoSetoidOn)}`concentratedAtBFLevels_modelsOf_iff_forall_countable_quotient_isoSetoidOn`).

## Main results

* {forward}`TauCeti.bfScattered_iff_countable_image_sentenceTheory`: sentence-spectrum
  characterization of Borel scattered sets on $`\mathbb{N}`.
* {forward}`TauCeti.bfScattered_of_measurableSet_of_sentence_splits`,
  {forward}`TauCeti.concentratedAtBFLevels_of_measurableSet_of_sentence_splits`, and
  {forward}`TauCeti.concentratedAtBFLevels_modelsOf_iff_forall_countable_quotient_isoSetoidOn`:
  scatteredness and concentration from single-sentence countable splits.

## References

* E. G. K. López-Escobar, _An interpolation theorem for denumerably long formulas_, Fundamenta
  Mathematicae *57* (1965), 253–272.
* M. Morley, _The number of countable models_, Journal of Symbolic Logic *35* (1970), 14–18.
* D. Marker, _Lectures on Infinitary Model Theory_, Lecture Notes in Logic 46, Cambridge University
  Press, 2016, Chapters 4–5.
* S. Gao, _Invariant Descriptive Set Theory_, Chapman & Hall/CRC, 2009, Chapters 5 and 11.
* A. Montalbán, _Computable Structure Theory: Beyond the Arithmetic_, Cambridge University Press,
  2021, Part 2, Chapter XII.
-/

public section

universe u v

open FirstOrder FirstOrder.Language MeasureTheory Set

namespace TauCeti

open RelationalConfiguration

/-! ### Sentence-spectrum characterization of Borel scattered sets on $`\mathbb{N}` -/

section ThinSpectrum

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

/-- *Sentence-spectrum characterization of Borel scattered sets.* In a countable relational
vocabulary, a Borel set {lean}`K` of configurations on $`\mathbb{N}` is back-and-forth scattered if
and only if every countable sequence of $`L_{\omega_1\omega}` sentences realizes only countably many
truth sequences on {lean}`K`. -/
theorem bfScattered_iff_countable_image_sentenceTheory {K : Set (RelationalConfiguration L ℕ)}
    (hK : MeasurableSet K) :
    BFScattered K ↔ ∀ θ : ℕ → L.Sentenceω, (sentenceTheory θ '' K).Countable :=
  ⟨fun h => (isThinOn_iff_countable_image_sentenceTheory hK).1 h.isThinOn,
    fun h => BFScattered.of_isThinOn hK (isThinOn_of_forall_countable_image_sentenceTheory h)⟩

end ThinSpectrum

/-! ### Single-sentence countable splits -/

section Splits

variable {L : Language.{u, v}} [L.IsRelational]

/-- On $`\mathbb{N}`, any Borel set whose every $`L_{\omega_1\omega}` sentence cut has a side
meeting only countably many isomorphism classes is back-and-forth scattered. -/
theorem bfScattered_of_measurableSet_of_sentence_splits [∀ n, Countable (L.Relations n)]
    {K : Set (RelationalConfiguration L ℕ)} (hK : MeasurableSet K)
    (hsplit : ∀ θ : L.Sentenceω,
      (Quotient.mk (isoSetoid L ℕ) '' (K ∩ modelsOf θ)).Countable ∨
        (Quotient.mk (isoSetoid L ℕ) '' (K \ modelsOf θ)).Countable) :
    BFScattered K :=
  BFScattered.of_isThinOn hK (isThinOn_of_sentence_splits hsplit)

/-- On $`\mathbb{N}`, any Borel set whose every $`L_{\omega_1\omega}` sentence cut has a side
meeting only countably many isomorphism classes is concentrated at all countable back-and-forth
levels. -/
theorem concentratedAtBFLevels_of_measurableSet_of_sentence_splits [∀ n, Countable (L.Relations n)]
    {K : Set (RelationalConfiguration L ℕ)} (hK : MeasurableSet K)
    (hsplit : ∀ θ : L.Sentenceω,
      (Quotient.mk (isoSetoid L ℕ) '' (K ∩ modelsOf θ)).Countable ∨
        (Quotient.mk (isoSetoid L ℕ) '' (K \ modelsOf θ)).Countable) :
    ConcentratedAtBFLevels K :=
  concentratedAtBFLevels_of_bfScattered_of_sentence_splits
    (bfScattered_of_measurableSet_of_sentence_splits hK hsplit) hsplit

/-- *Sentence-cut characterization of concentrated $`L_{\omega_1\omega}` model classes on
$`\mathbb{N}`.* In a countable relational vocabulary, {lean}`modelsOf (V := ℕ) φ` is concentrated at
all countable back-and-forth levels if and only if for every $`L_{\omega_1\omega}` sentence
$`\theta` either $`\varphi \sqcap \theta` or $`\varphi \sqcap \lnot\theta` has only countably many
models on $`\mathbb{N}` up to isomorphism. -/
theorem concentratedAtBFLevels_modelsOf_iff_forall_countable_quotient_isoSetoidOn
    [∀ n, Countable (L.Relations n)] {φ : L.Sentenceω} :
    ConcentratedAtBFLevels (modelsOf (V := ℕ) φ) ↔
      ∀ θ : L.Sentenceω,
        Countable (Quotient (isoSetoidOn ℕ (φ ⊓ θ))) ∨
          Countable (Quotient (isoSetoidOn ℕ (φ ⊓ θ.not))) := by
  refine ⟨fun hφ θ => hφ.countable_quotient_isoSetoidOn_inf_or_inf_not θ, fun hsplit => ?_⟩
  exact concentratedAtBFLevels_of_measurableSet_of_sentence_splits (measurableSet_modelsOf φ)
    fun θ => (countable_quotient_isoSetoidOn_inf_or_inf_not_iff φ θ).1 (hsplit θ)

end Splits

end TauCeti
