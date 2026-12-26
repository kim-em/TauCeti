/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.Torsion.IsomorphismCriterion
import scripts.DocRoles

set_option doc.verso true

/-!
# Recovering an isomorphism from its reduction and its localization

Let $`R` be a commutative ring, $`\pi \in R`, and $`A` a localization of $`R` away from $`\pi`,
such as {name}`Localization.Away` at $`\pi`. A linear map $`f : M \to N` of $`R`-modules has two
shadows: its reduction
$`\operatorname{lTensor}(f, R / (\pi)) : R / (\pi) \otimes M \to R / (\pi) \otimes N` modulo $`\pi`,
and its localization {name}`LinearMap.lTensor` of $`f` by $`A`, a map $`A \otimes M \to A \otimes N`
away from $`\pi`. If $`\pi` is regular on $`M` and on $`N`, then $`f` is an isomorphism as soon as
its reduction is injective and its localization is an isomorphism. No finiteness or completeness
hypothesis is needed.

Regularity of $`\pi` holds for flat modules when $`\pi` is a nonzerodivisor of $`R`, for instance a
nonzero element of a domain. This gives the lemma of Fargues and Scholze: a map of flat
$`\mathbb{Z}_{\mathcal{l}}`-modules that is injective modulo $`\mathcal{l}` and an isomorphism after
inverting $`\mathcal{l}` is an isomorphism. In geometric Satake it compares the coordinate ring of
an integral model of a group with that of another integral model having the same generic fibre.

Neither test can be dropped. Multiplication by a nonunit $`\pi` on $`R` becomes an isomorphism after
inverting $`\pi` but vanishes modulo $`\pi`; the inclusion
$`\mathbb{Z}_{\mathcal{l}} \to \mathbb{Q}_{\mathcal{l}}` of flat $`\mathbb{Z}_{\mathcal{l}}`-modules
is also an isomorphism after inverting $`\mathcal{l}`, but is not surjective, and its reduction
modulo $`\mathcal{l}` is not injective. Both are checked in
{module -checked}`TauCeti.Examples.RingTheory.Localization.Away.LinearMap`.

## Main results

* {forward}`LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away`: if $`\pi`
  is regular on $`M` and $`N`, $`\operatorname{lTensor}(f, R / (\pi))` is injective and
  {name}`LinearMap.lTensor` of $`f` by $`A` is bijective, then $`f` is bijective;
  {forward}`LinearMap.bijective_iff_injective_lTensor_quotient_and_bijective_lTensor_away` is the
  resulting characterisation.
* {forward}`LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away_of_flat`:
  the same for flat modules and a nonzerodivisor $`\pi`.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  Lemma VI.11.3.
-/

public section

open Function TensorProduct

namespace LinearMap

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {π : R} [IsLocalization.Away π A] {f : M →ₗ[R] N}

variable (A) in
/-- *Integral recovery of an isomorphism.* Let {lean}`π` be regular on {lean}`M` and on {lean}`N`.
If the reduction $`R / (\pi) \otimes M \to R / (\pi) \otimes N` of {lean}`f` is injective and its
localization $`A \otimes M \to A \otimes N` away from {lean}`π` is bijective, then {lean}`f` is
bijective. -/
theorem bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away
    (hM : IsSMulRegular M π) (hN : IsSMulRegular N π)
    (h₀ : Injective (f.lTensor (R ⧸ Ideal.span {π}))) (h₁ : Bijective (f.lTensor A)) :
    Bijective f := by
  rw [← baseChange_eq_lTensor, ← coe_restrictScalars R,
    IsLocalization.restrictScalars_baseChange_eq_map (.powers π) A f] at h₁
  refine (TauCeti.bijective_iff_injective_quotSMulTop_map _ _ hM hN h₁).2 ?_
  -- Reduction modulo `π` is `f.lTensor (R ⧸ (π))` up to the isomorphisms `equivQuotTensor`.
  have h := congr(⇑$(QuotSMulTop.equivQuotTensor_naturality π f))
  simp only [coe_comp, LinearEquiv.coe_toLinearMap] at h
  exact (QuotSMulTop.equivQuotTensor π N).injective.of_comp_iff _ |>.mp
    (h ▸ h₀.comp (QuotSMulTop.equivQuotTensor π M).injective)

variable (A) in
/-- For {lean}`π` regular on {lean}`M` and on {lean}`N`, a linear map $`f : M \to N` is bijective
exactly when its reduction modulo {lean}`π` is injective and its localization away from {lean}`π` is
bijective. -/
theorem bijective_iff_injective_lTensor_quotient_and_bijective_lTensor_away
    (hM : IsSMulRegular M π) (hN : IsSMulRegular N π) :
    Bijective f ↔ Injective (f.lTensor (R ⧸ Ideal.span {π})) ∧ Bijective (f.lTensor A) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away
    A hM hN h.1 h.2⟩
  let e := LinearEquiv.ofBijective f hf
  exact ⟨(e.lTensor (R ⧸ Ideal.span {π})).injective, (e.lTensor A).bijective⟩

variable (A) in
/-- *Integral recovery for flat modules* (Fargues–Scholze, Lemma VI.11.3). Let {lean}`π` be a
nonzerodivisor of {lean}`R`, for instance a nonzero element of a domain, and let $`f : M \to N` be a
linear map of flat {lean}`R`-modules. If the reduction of {lean}`f` modulo {lean}`π` is injective
and its localization away from {lean}`π` is bijective, then {lean}`f` is bijective. -/
theorem bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away_of_flat
    [Module.Flat R M] [Module.Flat R N] (hπ : π ∈ nonZeroDivisors R)
    (h₀ : Injective (f.lTensor (R ⧸ Ideal.span {π}))) (h₁ : Bijective (f.lTensor A)) :
    Bijective f :=
  bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away A
    (Module.Flat.isSMulRegular_of_nonZeroDivisors hπ)
    (Module.Flat.isSMulRegular_of_nonZeroDivisors hπ) h₀ h₁

end LinearMap
