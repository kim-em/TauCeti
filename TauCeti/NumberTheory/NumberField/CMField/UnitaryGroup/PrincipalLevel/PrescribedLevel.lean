/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Support

import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal levels with prescribed prime divisors inside an open subgroup

Let $`E` be a CM field, $`H \le G_f` an open subgroup containing
$`K_0 \cap \operatorname{supportedOn}(S^c)` for a set $`S` of finite places, and $`B` a finite set
of finite places meeting $`\{w, \operatorname{conjPlace}(w)\}` for every $`w \in S` (this forces
$`S` to be finite). For any $`N_0 \in \mathcal{O} E` we construct a multiple $`\mathfrak{N} = N_0 y`
of $`N_0`, lying in exactly the primes that contain $`N_0` or belong to $`B`, such that the unitary
level $`\operatorname{principalUnitaryLevel}(E, \iota, \operatorname{span}\{\mathfrak{N}\})` lies in
$`H`. Hence $`u \in H` whenever $`(u^T)^{-1}` lies in the similitude level
$`\operatorname{similitudePrincipalLevel}(E, \iota, \operatorname{span}\{\mathfrak{N}\})`.

The modulus $`M` of the principal unitary level inside $`H` is taken in $`\mathbb{N}`, so that
complex conjugation fixes it, and congruence modulo $`M` at $`w` gives it at
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.FinitePlace")}`IsDedekindDomain.HeightOneSpectrum.conjPlace`
of $`w`.

## Main results

* {forward}`TauCeti.exists_principalUnitaryLevel_le`:
  $`\operatorname{principalUnitaryLevel}(E, \iota, \operatorname{span}\{\mathfrak{N}\}) \le H`.
* {forward}`TauCeti.exists_prescribed_modulus_for_inverseTranspose`: $`u \in H` whenever
  $`(u^T)^{-1} \in \operatorname{similitudePrincipalLevel}(E, \iota, \operatorname{span}\{\mathfrak{N}\})`.

## References

* weiwensangsang, _principal levels with prescribed prime divisors inside open subgroups_
  (closed TauCeti PR #54325), the source of this file.
* https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/CuspidalTypes.lean
  (the source's lemma on unitary levels under the inverse transpose); Apache 2.0, Copyright 2026
  Anthropic, PBC.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- *Principal levels with prescribed prime divisors inside an open subgroup.* If $`H \le G_f` is
open and contains $`K_0 \cap \operatorname{supportedOn}(S^c)`, and the finite set {lean}`B` meets
$`\{w, \operatorname{conjPlace}(w)\}` for every $`w \in S`, then some multiple $`\mathfrak{N}` of
{lean}`N₀`, lying in exactly the primes that contain {lean}`N₀` or belong to {lean}`B`, has
$`\operatorname{principalUnitaryLevel}(E, \iota, \operatorname{span}\{\mathfrak{N}\}) \le H`. -/
theorem exists_principalUnitaryLevel_le {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι)))
    {S : Set (HeightOneSpectrum (𝓞 E))} {B : Finset (HeightOneSpectrum (𝓞 E))}
    (hS : integralAdelicUnitaryGroup E ι ⊓ finiteAdelicUnitaryGroup.supportedOn E ι Sᶜ ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ w.conjPlace ∈ B) (N₀ : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E, N₀ ∣ 𝔑 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), 𝔑 ∈ w.asIdeal ↔ N₀ ∈ w.asIdeal ∨ w ∈ B) ∧
      principalUnitaryLevel E ι (Ideal.span {𝔑}) ≤ H := by
  obtain ⟨M, hM, hM_le⟩ := (hasBasis_nhds_one_principalUnitaryLevel_natCast E ι).mem_iff.mp
    (hH.mem_nhds H.one_mem)
  obtain ⟨y, -, hy_mem, hy_val⟩ := exists_ne_zero_mem_iff_mem_finset_and_intValuation_le
    (B := B) (fun _ _ ↦ isOfFinOrder_of_finite _) (Nat.cast_ne_zero.mpr hM : (M : 𝓞 E) ≠ 0)
  refine ⟨N₀ * y, dvd_mul_right N₀ y, fun w ↦ by rw [w.isPrime.mul_mem_iff_mem_or_mem, hy_mem],
    fun u hu ↦ ?_⟩
  have hu_y : u ∈ principalUnitaryLevel E ι (Ideal.span {y}) := principalUnitaryLevel_mono E ι
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left y N₀)) hu
  have hA := Function.Involutive.preimage_union_preimage conjPlace_conjPlace
    (B : Set (HeightOneSpectrum (𝓞 E)))
  have hcut_compl : finiteAdelicUnitaryGroup.cut E ι ((B : Set _) ∪ conjPlace ⁻¹' B)ᶜ
      (by rw [Set.preimage_compl, hA]) u ∈ H :=
    hS (Subgroup.mem_inf.mpr ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hu_y),
      finiteAdelicUnitaryGroup.supportedOn_mono (Set.compl_subset_compl.mpr fun v hvS ↦
        (Set.mem_union _ _ _).mpr ((hB v hvS).imp id Set.mem_preimage.mpr))
        (finiteAdelicUnitaryGroup.cut_mem_supportedOn _ _)⟩)
  refine finiteAdelicUnitaryGroup.cut_mul_cut_compl hA u ▸ H.mul_mem (hM_le
    (finiteAdelicUnitaryGroup.cut_mem_principalUnitaryLevel (fun w hw k _ h ↦ ?_) hu_y)) hcut_compl
  simp only [Ideal.span_singleton_le_iff_mem, ← intValuation_le_pow_iff_mem,
    intValuation_conjPlace_natCast, or_self] at h ⊢
  exact (hy_val w hw).trans h

/-- The form of {name}`exists_principalUnitaryLevel_le` with the conclusion that $`u \in H` whenever
$`(u^T)^{-1} \in \operatorname{similitudePrincipalLevel}(E, \iota, \operatorname{span}\{\mathfrak{N}\})`.
-/
theorem exists_prescribed_modulus_for_inverseTranspose
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι)))
    {S : Set (HeightOneSpectrum (𝓞 E))} {B : Finset (HeightOneSpectrum (𝓞 E))}
    (hS : integralAdelicUnitaryGroup E ι ⊓ finiteAdelicUnitaryGroup.supportedOn E ι Sᶜ ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ w.conjPlace ∈ B) (N₀ : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E, N₀ ∣ 𝔑 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), 𝔑 ∈ w.asIdeal ↔ N₀ ∈ w.asIdeal ∨ w ∈ B) ∧
      ∀ u : finiteAdelicUnitaryGroup E ι,
        GeneralLinearGroup.inverseTranspose (u : GL ι 𝔸ᶠ[E]) ∈
          similitudePrincipalLevel E ι (Ideal.span {𝔑}) → u ∈ H := by
  obtain ⟨𝔑, h𝔑, hmem, hle⟩ := exists_principalUnitaryLevel_le hH hS hB N₀
  exact ⟨𝔑, h𝔑, hmem, fun u hu ↦ hle (by simpa using (mem_similitudePrincipalLevel_iff.mp hu).2)⟩

end TauCeti
