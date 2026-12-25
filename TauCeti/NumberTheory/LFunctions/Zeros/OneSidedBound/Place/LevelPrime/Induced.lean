/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Galois
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The places $`\Sigma_N`: conjugates of the primes induced at the level prime

Fix an embedding $`\iota`, a ring homomorphism from $`\mathbb{C}` to $`F`, into a normed division
ring over $`\mathbb{Q}_N`, $`N` the level prime. For a cyclotomic place label $`\tau \in \Phi`, the
induced prime $`w_{\tau}` of the host $`E` consists of the integers $`x` with
$`\|\iota (\tau x)\| < 1`. The set $`\Sigma_N := \{\operatorname{conj}(w_{\tau}) : \tau \in \Phi\}`
collects their complex conjugates.

Since $`N` splits completely in $`E`, the Galois group acts simply transitively on the primes above
$`N`, so $`\tau \mapsto w_{\tau}` is a bijection from the complex embeddings of $`E` onto those
primes. The embeddings are the labels of $`\Phi` and their conjugates, and conjugating an embedding
conjugates its prime. Hence $`\Sigma_N` contains one prime of each conjugate pair above $`N`.

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.conjInducedLevelPlaces`: the set $`\Sigma_N`.

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.liesOver_of_mem_conjInducedLevelPlaces`,
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.absNorm_eq_of_mem_conjInducedLevelPlaces)}`absNorm_eq_of_mem_conjInducedLevelPlaces`
  and
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.valued_levelPrime_eq_exp_neg_one_of_mem_conjInducedLevelPlaces)}`valued_levelPrime_eq_exp_neg_one_of_mem_conjInducedLevelPlaces`:
  every place of $`\Sigma_N` lies above $`N`, has residue field with $`N` elements, and has $`N` as
  uniformiser.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.liesOver_iff_mem_conjInducedLevelPlaces_or_conjPlace_mem`
  and
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.conjPlace_notMem_conjInducedLevelPlaces)}`conjPlace_notMem_conjInducedLevelPlaces`:
  a place lies above $`N` iff it or its conjugate lies in $`\Sigma_N`, and $`\Sigma_N` contains no
  conjugate pair.

## References

The definition and results follow the source's definition
[New.Data.nonInducedPlaces][SetupAtLevel-34] and the source's instance
[New.Data.isSplitLevel\_nonInducedPlaces][SetupAtLevel-48] in
[grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean][SetupAtLevel] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC).

[SetupAtLevel]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean
[SetupAtLevel-34]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean#L34
[SetupAtLevel-48]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean#L48
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

open HeightOneSpectrum

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
  {F : Type*} [NormedDivisionRing F] [Fact D.N.Prime] [NormedAlgebra ℚ_[D.N] F]

local notation "E" => P.hostField (22 * D.e)

/-- The places $`\Sigma_N = \{\operatorname{conj}(w_{\tau}) : \tau \in \Phi\}`: the complex
conjugates of the primes above the level prime {name}`N` induced by {lean}`ι` at the cyclotomic
place labels. -/
def conjInducedLevelPlaces (ι : ℂ →+* F) : Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  exact Finset.univ.image fun u ↦ (P.hostPadicPrime (22 * D.e) D.N ι u).conjPlace

variable {D}

/-- A place lies in $`\Sigma_N` exactly when it is the conjugate of an induced prime. -/
@[simp]
theorem mem_conjInducedLevelPlaces_iff {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ D.conjInducedLevelPlaces ι ↔ ∃ u, (P.hostPadicPrime (22 * D.e) D.N ι u).conjPlace = w := by
  classical
  simp [conjInducedLevelPlaces]

/-- The conjugate of an induced prime is the prime of the conjugate embedding. -/
theorem conjPlace_hostPadicPrime (ι : ℂ →+* F) (u : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (P.hostPadicPrime (22 * D.e) D.N ι u).conjPlace =
      (ι.comp (ComplexEmbedding.conjugate (P.hostEmbedding (22 * D.e) u))).padicPrime D.N := by
  let : FiniteDimensional ℚ E := (P.instNumberFieldHostField _).to_finiteDimensional
  let : Algebra.IsIntegral ℚ E := Algebra.IsIntegral.of_finite ℚ E
  -- `IsConj.eq`: the conjugate embedding is the embedding precomposed with `complexConj E`.
  have hconj : ComplexEmbedding.conjugate (P.hostEmbedding (22 * D.e) u : E →+* ℂ) =
      (P.hostEmbedding (22 * D.e) u : E →+* ℂ).comp (complexConj E : E →+* E) :=
    RingHom.ext fun x ↦ ((isConj_complexConj E _).eq x).symm
  rw [hconj, ← RingHom.comp_assoc,
    RingHom.padicPrime_comp_complexConj, Parameters.hostPadicPrime_def, AlgHom.toRingHom_eq_coe]

/-- *Every place of $`\Sigma_N` lies above {name}`N`.* -/
theorem liesOver_of_mem_conjInducedLevelPlaces {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.conjInducedLevelPlaces ι) : w.asIdeal.LiesOver (span {(D.N : ℤ)}) := by
  obtain ⟨u, rfl⟩ := mem_conjInducedLevelPlaces_iff.mp hw
  rw [conjPlace_hostPadicPrime]
  infer_instance

/-- *Every place of $`\Sigma_N` has residue field with {name}`N` elements.* -/
theorem absNorm_eq_of_mem_conjInducedLevelPlaces {ι : ℂ →+* F}
    {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.conjInducedLevelPlaces ι) : absNorm w.asIdeal = D.N := by
  have := liesOver_of_mem_conjInducedLevelPlaces hw
  exact w.asIdeal.absNorm_eq_of_ncard_primesOver_eq_finrank D.ncard_primesOver_levelPrime

/-- *{name}`N` is a uniformiser at every place of $`\Sigma_N`.* -/
theorem valued_levelPrime_eq_exp_neg_one_of_mem_conjInducedLevelPlaces
    {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.conjInducedLevelPlaces ι) :
    Valued.v (D.N : w.adicCompletion E) = WithZero.exp (-1) := by
  have := liesOver_of_mem_conjInducedLevelPlaces hw
  exact D.valued_levelPrime_eq_exp_neg_one w

/-- The induced prime of a label is not the conjugate of the induced prime of a label. -/
theorem hostPadicPrime_ne_conjPlace (ι : ℂ →+* F) (u u' : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    P.hostPadicPrime (22 * D.e) D.N ι u ≠ (P.hostPadicPrime (22 * D.e) D.N ι u').conjPlace := by
  intro h
  rw [conjPlace_hostPadicPrime, Parameters.hostPadicPrime_def] at h
  have := congrArg (P.hostEmbeddingSign (22 * D.e))
    (ι.padicPrime_comp_injective D.ncard_primesOver_levelPrime h)
  simp only [AlgHom.toRingHom_eq_coe, Parameters.hostEmbeddingSign_conjugate,
    Parameters.hostEmbeddingSign_hostEmbedding] at this
  exact absurd this (by decide)

/-- *$`\Sigma_N` contains no conjugate pair.* -/
theorem conjPlace_notMem_conjInducedLevelPlaces {ι : ℂ →+* F}
    {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.conjInducedLevelPlaces ι) : w.conjPlace ∉ D.conjInducedLevelPlaces ι := by
  obtain ⟨u, rfl⟩ := mem_conjInducedLevelPlaces_iff.mp hw
  rintro hw'
  obtain ⟨u', hu'⟩ := mem_conjInducedLevelPlaces_iff.mp hw'
  rw [conjPlace_conjPlace] at hu'
  exact hostPadicPrime_ne_conjPlace ι u' u (by rw [← hu', conjPlace_conjPlace])

/-- *A place lies above {name}`N` iff it or its conjugate lies in $`\Sigma_N`.* -/
theorem liesOver_iff_mem_conjInducedLevelPlaces_or_conjPlace_mem (ι : ℂ →+* F)
    (w : HeightOneSpectrum (𝓞 E)) :
    w.asIdeal.LiesOver (span {(D.N : ℤ)}) ↔
      w ∈ D.conjInducedLevelPlaces ι ∨ w.conjPlace ∈ D.conjInducedLevelPlaces ι := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · obtain ⟨τ, rfl⟩ := ι.exists_padicPrime_comp_eq (p := D.N) w
    rcases Int.units_eq_one_or (P.hostEmbeddingSign (22 * D.e) τ) with h | h
    · refine Or.inr (mem_conjInducedLevelPlaces_iff.mpr
      ⟨P.hostPlaceEquiv (22 * D.e) (InfinitePlace.mk τ), ?_⟩)
      conv_rhs => rw [P.eq_hostEmbedding_of_hostEmbeddingSign_eq_one _ τ h]
      rw [Parameters.hostPadicPrime_def, AlgHom.toRingHom_eq_coe]
    · refine Or.inl (mem_conjInducedLevelPlaces_iff.mpr
      ⟨P.hostPlaceEquiv (22 * D.e) (InfinitePlace.mk τ), ?_⟩)
      rw [conjPlace_hostPadicPrime]
      conv_rhs => rw [P.eq_conjugate_hostEmbedding_of_hostEmbeddingSign_eq_neg_one _ τ h]
  · rintro (hw | hw)
    · exact liesOver_of_mem_conjInducedLevelPlaces hw
    · obtain ⟨u, hu⟩ := mem_conjInducedLevelPlaces_iff.mp hw
      rw [← conjPlace_conjPlace w, ← hu, conjPlace_conjPlace, Parameters.hostPadicPrime_def]
      infer_instance

end TauCeti.OneSidedBound.AdmissibleData
