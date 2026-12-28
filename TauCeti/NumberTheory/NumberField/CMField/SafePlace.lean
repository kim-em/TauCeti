/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

set_option doc.verso true

/-!
# Safe places of a CM field

Let $`E` be a CM field, $`K_0 \subseteq E` a CM subfield (an imaginary quadratic field in the
applications), $`\mathfrak{N}` an ideal of $`\mathcal{O}_E` and $`\beta_0 \in \mathcal{O}_{K_0}`.
A finite place $`w` of $`E` is *safe* for $`\mathfrak{N}` and $`\beta_0`
({forward}`TauCeti.IsSafePlace`) if the place $`u` of $`K_0` below $`w` contains $`\beta_0 - b`
for some $`b \in \mathbb{Z}` with $`\beta_0 - b` coprime to its conjugate,
$`\mathfrak{N} \not\subseteq w`, and $`\mathfrak{N}` lies in no place above
$`\operatorname{conj}(u)`. Following grh-lean ([IsSplitPrimeToDisc][HD-185]), we say that $`u` is
*split prime to the discriminant* when it satisfies the first condition, which is the field
{forward}`TauCeti.IsSafePlace.exists_sub_intCast_mem`.

Since $`\beta_0 - b` and its conjugate are coprime, they do not both lie in $`u`, so
$`u \ne \operatorname{conj}(u)`. Hence a safe place $`w` is split,
$`\operatorname{conj}(w) \ne w`, and $`\mathfrak{N} \not\subseteq \operatorname{conj}(w)` as
$`\operatorname{conj}(w)` lies over $`\operatorname{conj}(u)`. These are the places at which the
Hecke elements $`\tau_{w,j}` (tauHecke, in
{module -checked}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau`)
are formed.

Let $`\beta_0 + \operatorname{conj}(\beta_0) = 1`, and let $`d \in \mathbb{Z}` be divisible by
$`\beta_0 - \operatorname{conj}(\beta_0)`, as when
$`(\beta_0 - \operatorname{conj}(\beta_0))^2 = -d` (for $`\beta_0 = (1 + \sqrt{-d}) / 2`). Then
every finite place of $`E` of prime absolute norm not containing $`d` satisfies the first
condition: modulo such a place $`\beta_0` is congruent to an integer multiple $`c d` of $`d`, and
$`\beta_0 - c d` is coprime to its conjugate
({name}`NumberField.IsCMField.isCoprime_sub_intCast_mul_ringOfIntegersComplexConj`). Such a
$`d \ne 0` always exists, so if moreover $`\mathfrak{N} \ne \bot`, all but finitely many finite
places of prime absolute norm are safe.

## Main definitions

* {forward}`TauCeti.IsSafePlace`: safe places.

## Main results

* {forward}`TauCeti.IsSafePlace.conjPlace_under_ne`: the place of $`K_0` below a safe place is
  split.
* {forward}`TauCeti.IsSafePlace.conjPlace_ne`, {forward}`TauCeti.IsSafePlace.not_le_conjPlace`: a
  safe place is split, and $`\mathfrak{N} \not\subseteq \operatorname{conj}(w)`.
* {forward}`TauCeti.exists_sub_intCast_mem_of_prime_absNorm`: a place of prime norm not containing
  $`d` lies over a place split prime to the discriminant, the first field of
  {forward}`TauCeti.IsSafePlace`.
* {forward}`TauCeti.IsSafePlace.of_prime_absNorm`: such a place $`w` is safe once
  $`\mathfrak{N} \not\subseteq w` and $`\mathfrak{N}` lies in no place above the conjugate of the
  place of $`K_0` below $`w`.
* {forward}`TauCeti.finite_setOf_prime_absNorm_and_not_isSafePlace`: if
  $`\beta_0 + \operatorname{conj}(\beta_0) = 1` and $`\mathfrak{N} \ne \bot`, all but finitely many
  places of prime norm are safe.

## Attribution

Adapted from [New.Variety.IsSafe][HD-372], [New.Variety.SafePlace][HD-379] and
[New.GaloisRep.IsSplitPrimeToDisc][HD-185] in [src/Lib/Shimura/HeckeTower/HeckeData.lean][HD] of
the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][RH-commit]), which descends from grh-lean (https://github.com/lsernau/grh-lean).

{forward}`TauCeti.exists_sub_intCast_mem_of_prime_absNorm` is adapted and generalized from
[New.GaloisRep.isSplitPrimeToDisc\_below\_of\_prime\_norm][SR-219] (its coprimality step is
{name}`NumberField.IsCMField.isCoprime_sub_intCast_mul_ringOfIntegersComplexConj` in
{module}`TauCeti.NumberTheory.NumberField.CMField.Basic`), and
{forward}`TauCeti.finite_setOf_prime_absNorm_and_not_isSafePlace` follows its combination with
[New.GaloisRep.isSafe\_of\_notMem\_image\_below][SR-579] in the proof of
[New.GaloisRep.exists\_padicRep\_of\_cuspidal\_type\_at\_embedding][SR-682]. All three are in
[src/Lib/GaloisRep/Main/SeedRepresentation.lean][SR] of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead102f663d5c7a407964a13dc0cf9d977207][GRH-commit],
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, file
  [src/Lib/GaloisRep/Main/SeedRepresentation.lean][SR]
  ([New.GaloisRep.isSplitPrimeToDisc\_below\_of\_prime\_norm][SR-219],
  [New.GaloisRep.isSafe\_of\_notMem\_image\_below][SR-579]).

[HD]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
[HD-185]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean#L185
[HD-372]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean#L372
[HD-379]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean#L379
[RH-commit]: https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[SR]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SeedRepresentation.lean
[SR-219]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SeedRepresentation.lean#L219
[SR-579]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SeedRepresentation.lean#L579
[SR-682]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SeedRepresentation.lean#L682
[GRH-commit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

namespace TauCeti

/-- A finite place {lean}`w` of {lean}`E` is *safe* for an ideal {lean}`𝔑` of {lean}`𝓞 E` and
$`\beta_0 \in \mathcal{O} K_0` if the place $`u` of {lean}`K₀` below {lean}`w` contains
$`\beta_0 - b` for some $`b \in \mathbb{Z}` with $`\beta_0 - b` coprime to its conjugate,
{lean}`¬ 𝔑 ≤ w.asIdeal`, and {lean}`𝔑` lies in no place of {lean}`E` above
$`\operatorname{conj}(u)`. -/
structure IsSafePlace [IsCMField K₀] (β₀ : 𝓞 K₀) (𝔑 : Ideal (𝓞 E))
    (w : HeightOneSpectrum (𝓞 E)) : Prop where
  exists_sub_intCast_mem : ∃ b : ℤ, β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal ∧
    IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b))
  not_le : ¬ 𝔑 ≤ w.asIdeal
  not_le_of_under_eq : ∀ v : HeightOneSpectrum (𝓞 E),
    v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal

namespace IsSafePlace

variable [IsCMField K₀] {β₀ : 𝓞 K₀} {𝔑 : Ideal (𝓞 E)} {w : HeightOneSpectrum (𝓞 E)}

omit [NumberField E] [IsCMField E] in
/-- The place of {lean}`K₀` below a safe place is split. -/
theorem conjPlace_under_ne (hs : IsSafePlace β₀ 𝔑 w) :
    (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀) := by
  obtain ⟨b, hb, hcop⟩ := hs.exists_sub_intCast_mem
  intro h
  -- `β₀ - b` and its conjugate are coprime, but both lie in the prime `u = conj u`
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop hb
    (((w.under (𝓞 K₀)).ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq h _).2 hb)

/-- A safe place is split: $`\operatorname{conj}(w) \ne w`. -/
theorem conjPlace_ne (hs : IsSafePlace β₀ 𝔑 w) : w.conjPlace ≠ w :=
  conjPlace_ne_of_liesOver (u := w.under (𝓞 K₀)) hs.conjPlace_under_ne

/-- At a safe place {lean}`w`, the ideal {lean}`𝔑` is not contained in $`\operatorname{conj}(w)`,
which lies over the conjugate of the place below {lean}`w`. -/
theorem not_le_conjPlace (hs : IsSafePlace β₀ 𝔑 w) : ¬ 𝔑 ≤ w.conjPlace.asIdeal :=
  hs.not_le_of_under_eq _ (under_eq_iff_liesOver.2 inferInstance)

end IsSafePlace

omit [IsCMField E] in
/-- *Places of prime norm lie over places split prime to the discriminant.* Let
$`\beta_0 \in \mathcal{O} K_0` with $`\beta_0 + \operatorname{conj}(\beta_0) = 1`, and let
$`d \in \mathbb{Z}` be divisible by $`\beta_0 - \operatorname{conj}(\beta_0)`. If a finite place
{lean}`w` of {lean}`E` has prime absolute norm and $`d \notin w`, the place $`u` of {lean}`K₀` below
{lean}`w` contains $`\beta_0 - b` for some $`b \in \mathbb{Z}` with $`\beta_0 - b` coprime to its
conjugate: this is {name}`TauCeti.IsSafePlace.exists_sub_intCast_mem`. -/
theorem exists_sub_intCast_mem_of_prime_absNorm [IsCMField K₀] {β₀ : 𝓞 K₀} {d : ℤ}
    (hβ : β₀ + ringOfIntegersComplexConj K₀ β₀ = 1)
    (hdvd : β₀ - ringOfIntegersComplexConj K₀ β₀ ∣ (d : 𝓞 K₀)) {w : HeightOneSpectrum (𝓞 E)}
    (hq : (Ideal.absNorm w.asIdeal).Prime) (hd : (d : 𝓞 E) ∉ w.asIdeal) :
    ∃ b : ℤ, β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal ∧
      IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b)) := by
  -- Modulo `w`, `β₀ ≡ c d` for some `c ∈ ℤ`, as `w` has prime norm and `d ∉ w`.
  obtain ⟨c, hc⟩ := Ideal.exists_sub_intCast_mul_mem_of_prime_absNorm hq hd
    (algebraMap (𝓞 K₀) (𝓞 E) β₀)
  refine ⟨c * d, Ideal.mem_comap.mpr ?_,
    isCoprime_sub_intCast_mul_ringOfIntegersComplexConj hβ hdvd c⟩
  simpa using hc

omit [IsCMField E] in
/-- A finite place {lean}`w` of {lean}`E` of prime absolute norm with $`d \notin w` is safe for
{lean}`𝔑` and {lean}`β₀`, where $`\beta_0 + \operatorname{conj}(\beta_0) = 1` and
$`\beta_0 - \operatorname{conj}(\beta_0)` divides $`d \in \mathbb{Z}`, as soon as
{lean}`¬ 𝔑 ≤ w.asIdeal` and {lean}`𝔑` lies in no place above the conjugate of the place of
{lean}`K₀` below {lean}`w`. -/
theorem IsSafePlace.of_prime_absNorm [IsCMField K₀] {β₀ : 𝓞 K₀} {d : ℤ} {𝔑 : Ideal (𝓞 E)}
    (hβ : β₀ + ringOfIntegersComplexConj K₀ β₀ = 1)
    (hdvd : β₀ - ringOfIntegersComplexConj K₀ β₀ ∣ (d : 𝓞 K₀)) {w : HeightOneSpectrum (𝓞 E)}
    (hq : (Ideal.absNorm w.asIdeal).Prime) (hd : (d : 𝓞 E) ∉ w.asIdeal) (hw : ¬ 𝔑 ≤ w.asIdeal)
    (hconj : ∀ v : HeightOneSpectrum (𝓞 E),
      v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal) :
    IsSafePlace β₀ 𝔑 w :=
  ⟨exists_sub_intCast_mem_of_prime_absNorm hβ hdvd hq hd, hw, hconj⟩

omit [IsCMField E] in
/-- *Almost all places of prime norm are safe.* Let $`\beta_0 \in \mathcal{O} K_0` with
$`\beta_0 + \operatorname{conj}(\beta_0) = 1`, and let $`\mathfrak{N} \ne \bot`. Then only finitely
many finite places of {lean}`E` of prime absolute norm are not safe for {lean}`𝔑` and {lean}`β₀`. -/
theorem finite_setOf_prime_absNorm_and_not_isSafePlace [IsCMField K₀] {β₀ : 𝓞 K₀}
    {𝔑 : Ideal (𝓞 E)} (hβ : β₀ + ringOfIntegersComplexConj K₀ β₀ = 1) (h𝔑 : 𝔑 ≠ ⊥) :
    {w : HeightOneSpectrum (𝓞 E) |
      (Ideal.absNorm w.asIdeal).Prime ∧ ¬ IsSafePlace β₀ 𝔑 w}.Finite := by
  -- `β₀ - conj β₀ ≠ 0`: otherwise `2 β₀ = 1`, but `2` is not a unit in `𝓞 K₀`.
  have hs : β₀ - ringOfIntegersComplexConj K₀ β₀ ≠ 0 := fun hs ↦ by
    have h2 := IsUnit.of_mul_eq_one (a := ((2 : ℕ) : 𝓞 K₀)) β₀ (by
      push_cast; linear_combination hβ + hs)
    exact absurd (isUnit_natCast_iff_eq_one.mp h2) (by norm_num)
  -- A nonzero integer `d` divisible by `β₀ - conj β₀`: the norm of the ideal it generates.
  obtain ⟨d, hd, hdvd⟩ : ∃ d : ℤ, d ≠ 0 ∧ β₀ - ringOfIntegersComplexConj K₀ β₀ ∣ (d : 𝓞 K₀) :=
    ⟨Ideal.absNorm (Ideal.span {β₀ - ringOfIntegersComplexConj K₀ β₀}), by simpa using hs,
      by rw [Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)⟩
  have : Finite {v : HeightOneSpectrum (𝓞 E) // 𝔑 ≤ v.asIdeal} :=
    Ideal.finite_heightOneSpectrum_le h𝔑
  have hN : {v : HeightOneSpectrum (𝓞 E) | 𝔑 ≤ v.asIdeal}.Finite := Set.toFinite _
  -- Outside the places containing `d` or `𝔑`, and those above the conjugate of the place of `K₀`
  -- below a place containing `𝔑`, every place of prime norm is safe.
  refine (((finite_setOf_mem_asIdeal (Int.cast_ne_zero.mpr hd)).union hN).union
    (primesAbove_finite (𝓞 K₀) (𝓞 E) ((hN.image (under (𝓞 K₀))).image conjPlace))).subset
    fun w ⟨hq, hw⟩ ↦ ?_
  by_contra hmem
  simp only [Set.mem_union, not_or] at hmem
  refine hw (IsSafePlace.of_prime_absNorm hβ hdvd hq hmem.1.1 hmem.1.2 fun v hv hvN ↦ hmem.2 ?_)
  exact (mem_primesAbove_iff ..).mpr ⟨_, ⟨v, hvN, rfl⟩, by rw [hv, conjPlace_conjPlace]⟩

end TauCeti
