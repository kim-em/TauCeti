/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Idele class characters from a local character

Let $`R` be a Dedekind domain with fraction field $`K`, $`\mathbb{A}_{K,f}^x` its finite ideles, and
$`T` a set of finite places such that the principal ideles $`K^x` and the ideles $`U^T` that are
units off $`T` generate $`\mathbb{A}_{K,f}^x` (such $`T` exist for a finite class group, by
{name}`IsDedekindDomain.FiniteAdeleRing.exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top`).
A continuous character $`\psi` of $`\mathbb{A}_{K,f}^x` trivial on the principal ideles in $`U^T`
agrees on $`U^T` with a continuous character of $`\mathbb{A}_{K,f}^x` trivial on $`K^x`; for
instance $`\psi(a) = \chi(a_v)`.

## Main results

* {forward}`TauCeti.exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits`:
  the idele class character agreeing with $`\psi` on $`U^T`.
* {forward}`TauCeti.exists_continuous_ideleClassCharacter_of_local`: the case
  $`\psi(a) = \chi(a_v)`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §1.

## Provenance

{forward}`TauCeti.exists_continuous_ideleClassCharacter_of_local` is adapted from
[New.Selmer.exists\_ideleClassChar\_of\_local][AuxiliaryPrimes-188] in
[grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean][AuxiliaryPrimes] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), restated for a Dedekind domain and generalized to a character $`\psi` of the finite ideles.

[AuxiliaryPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean
[AuxiliaryPrimes-188]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean#L188
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {T : Set (HeightOneSpectrum R)} {C : Type*} [Monoid C] [TopologicalSpace C]
  [ContinuousMul C]

/-- *Idele class characters agreeing with a character on $`U^T`.* If the ideles that are units off
{lean}`T` and $`K^x` generate the finite ideles, a character {lean}`ψ` that is continuous on $`U^T`
and trivial on the principal ideles in $`U^T` agrees on $`U^T` with a continuous character $`\theta`
that is trivial on $`K^x`. -/
theorem exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits
    (hT : sIntegralUnits R K T ⊔ (unitEmbedding R K).range = ⊤)
    {ψ : (FiniteAdeleRing R K)ˣ →* C}
    (hψ : ContinuousOn ψ (sIntegralUnits R K T : Set (FiniteAdeleRing R K)ˣ))
    (hψT : ∀ x : Kˣ, unitEmbedding R K x ∈ sIntegralUnits R K T → ψ (unitEmbedding R K x) = 1) :
    ∃ θ : (FiniteAdeleRing R K)ˣ →* C, Continuous θ ∧
      (∀ x : Kˣ, θ (unitEmbedding R K x) = 1) ∧ ∀ a ∈ sIntegralUnits R K T, θ a = ψ a := by
  obtain ⟨θ, ⟨hθ, hθK⟩, -⟩ := MonoidHom.existsUnique_extend_of_sup_eq_top
    (ψ.comp (sIntegralUnits R K T).subtype) hT (by rintro ⟨-, ha⟩ ⟨x, rfl⟩; exact hψT x ha)
  have hθT (a : (FiniteAdeleRing R K)ˣ) (ha : a ∈ sIntegralUnits R K T) : θ a = ψ a :=
    DFunLike.congr_fun hθ ⟨a, ha⟩
  -- `θ = ψ` on the open subgroup `U^T`, so `θ` is continuous at `1`
  have hcont : ContinuousOn θ (sIntegralUnits R K T : Set (FiniteAdeleRing R K)ˣ) :=
    hψ.congr fun a ha ↦ hθT a ha
  refine ⟨θ, continuous_of_continuousAt_one θ (hcont.continuousAt
    ((TauCeti.isOpen_sIntegralUnits R K T).mem_nhds (one_mem _))), fun x ↦ hθK ⟨x, rfl⟩, hθT⟩

/-- *Idele class characters from a local character.* Under the hypothesis of
{name}`exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits`, a continuous character {lean}`χ`
of $`K_v^x` trivial on the $`x \in K^x` whose principal idele is a unit off {lean}`T` gives a
continuous character $`\theta` trivial on $`K^x` with $`\theta a = \chi (a_v)` for every idele $`a`
that is a unit off {lean}`T`. -/
theorem exists_continuous_ideleClassCharacter_of_local
    (hT : sIntegralUnits R K T ⊔ (unitEmbedding R K).range = ⊤) {v : HeightOneSpectrum R}
    {χ : (v.adicCompletion K)ˣ →* C} (hχ : Continuous χ)
    (hχT : ∀ x : Kˣ, unitEmbedding R K x ∈ sIntegralUnits R K T →
      χ (unitsProj K v (unitEmbedding R K x)) = 1) :
    ∃ θ : (FiniteAdeleRing R K)ˣ →* C, Continuous θ ∧
      (∀ x : Kˣ, θ (unitEmbedding R K x) = 1) ∧
      ∀ a ∈ sIntegralUnits R K T, θ a = χ (unitsProj K v a) :=
  exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits (ψ := χ.comp (unitsProj K v)) hT
    (hχ.comp (continuous_unitsProj (K := K) v)).continuousOn hχT

end TauCeti
