/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
import scripts.DocRoles

set_option doc.verso true

/-!
# Places inducing a marked set, and the Hecke scaling exponents

Fix a prime $`p` and a $`p`-adic embedding $`\iota` of $`\mathbb{C}`, so that every cyclotomic label
$`\sigma` induces a prime $`w_{\sigma}` of the host above $`p`
({name}`TauCeti.OneSidedBound.Parameters.hostPadicPrime`). For a finite set $`\Lambda` of primes of
the host, $`\Phi(\Lambda)` is the set of labels $`\sigma` with $`w_{\sigma} \in \Lambda`. The
scaling exponent of a prime $`\mathfrak{l}` is
$`A_{\mathfrak{l}} = a \cdot \#\{\tau \in \Phi_a \mid w_{\tau} = \mathfrak{l}\}`, with
$`a = x \cdot b`; summed over $`\Lambda` it is $`a` times the number of a-places in
$`\Phi(\Lambda)`.

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.placesInducing`: the labels $`\Phi(\Lambda)`
  inducing a prime of $`\Lambda`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.heckeScalingExponent`: the exponent
  $`A_{\mathfrak{l}}`.

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.sum_heckeScalingExponent`:
  $`\sum_{\mathfrak{l} \in \Lambda} A_{\mathfrak{l}}` is $`a` times the number of a-places in
  $`\Phi(\Lambda)`.

## Provenance

The definitions follow the formal proof in the folder grh of
{url}`https://github.com/lsernau/grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]: the source's placesInducing (here
{forward}`TauCeti.OneSidedBound.AdmissibleData.placesInducing`), the source's heckeScalingExponent
(here {forward}`TauCeti.OneSidedBound.AdmissibleData.heckeScalingExponent`) and the source's
[sum\_heckeScalingExponent][MarkedPrimes-94] (here
{forward}`TauCeti.OneSidedBound.AdmissibleData.sum_heckeScalingExponent`) in
[New/UpperBound/Divisibility/MarkedPrimes.lean][MarkedPrimes].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[MarkedPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
[MarkedPrimes-94]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L94
-/

public noncomputable section

open Finset IsDedekindDomain
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  {F : Type*} [NormedDivisionRing F]

local notation "E" => P.hostField (22 * D.e)

open Classical in
/-- The labels $`\Phi(\Lambda)` whose induced prime at {lean}`ι` lies in {lean}`Λ`. -/
def placesInducing (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Finset (ZMod (P.q₁ (22 * D.e)))ˣ :=
  univ.filter fun σ ↦ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ

open Classical in
/-- $`\Phi(\Lambda)` is the filter of all labels by membership of their induced prime in {lean}`Λ`.
-/
theorem placesInducing_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) :
    D.placesInducing p ι Λ = univ.filter fun σ ↦ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ :=
  (rfl)

/-- A label lies in $`\Phi(\Lambda)` exactly when its induced prime lies in {lean}`Λ`. -/
@[simp] theorem mem_placesInducing {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {ι : ℂ →+* F} {Λ : Finset (HeightOneSpectrum (𝓞 E))} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ} :
    σ ∈ D.placesInducing p ι Λ ↔ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ := by
  simp [placesInducing_def]

open Classical in
/-- The scaling exponent
$`A_{\mathfrak{l}} = a \cdot \#\{\tau \in \Phi_a \mid w_{\tau} = \mathfrak{l}\}` of a prime
$`\mathfrak{l}`, with $`a = x \cdot b`. -/
def heckeScalingExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (l : HeightOneSpectrum (𝓞 E)) : ℕ :=
  x * D.b * #{τ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι τ = l}

open Classical in
/-- $`A_{\mathfrak{l}}` is $`x \cdot b` times the number of a-places inducing $`\mathfrak{l}`. -/
theorem heckeScalingExponent_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (l : HeightOneSpectrum (𝓞 E)) : D.heckeScalingExponent p ι l =
      x * D.b * #{τ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι τ = l} :=
  (rfl)

open Classical in
/-- The exponents $`A_{\mathfrak{l}}` over $`\mathfrak{l} \in \Lambda` add up to $`a` times the
number of a-places in $`\Phi(\Lambda)`. -/
theorem sum_heckeScalingExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (Λ : Finset (HeightOneSpectrum (𝓞 E))) :
    ∑ l ∈ Λ, D.heckeScalingExponent p ι l = x * D.b * #(D.aPlaces ∩ D.placesInducing p ι Λ) := by
  simp only [heckeScalingExponent_def, ← mul_sum, placesInducing_def, inter_filter, inter_univ]
  exact congrArg _ (sum_card_fiberwise_eq_card_filter D.aPlaces Λ (P.hostPadicPrime (22 * D.e) p ι))

end TauCeti.OneSidedBound.AdmissibleData
