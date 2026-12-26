/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Localization.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Ratio
import TauCeti.RingTheory.Multiplicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Modular approximation divisibility and ratio clearing over discrete valuation rings

Discrete-valuation-ring toolkit for preserving divisibility and proportionality under
submonoid-linear endomorphisms with modular approximations, and for clearing a nonzero DVR
denominator from a ratio relation, used for Fontaine's fixed-ratio theorem over $`B_{\max}` and
$`B_{\mathrm{dR}}^+`.

## Main results

* {forward}`RingHom.sum_mul_dvd_sum_mul_of_forall_pow_dvd`,
  {forward}`RingHom.map_eq_mul_of_forall_pow_dvd`: submonoid-linear endomorphisms preserving
  uniformizer-power divisibility preserve DVR divisibility and proportionality under modular
  approximation.
* {forward}`Irreducible.exists_pow_smul_eq_smul_of_mul_eq`: DVR ratio clearing producing
  $`\varpi^r \cdot b = w \cdot b'` along an injective $`W`-algebra homomorphism $`j` from $`B` to
  $`L`.
* {forward}`Irreducible.exists_pow_smul_eq_smul_of_localization_ratio`: ratio descent from a
  localization $`B` of $`A` to a DVR $`W` when $`\alpha` and $`W` are integral over a field $`F`,
  $`z` is coprime to $`\varpi`, $`A` is $`z`-adically separated, and $`A` has jointly separating,
  $`\alpha`-ratio-preserving coordinates $`\operatorname{coord}(i) : A \to S_B` into a
  $`z`-saturated set $`S_B` with eventual constant-term decompositions
  $`\varpi^m \cdot x = w + z \cdot u`.

## References

* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque 223 (1994), 59–111.
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Crystalline/FixedRatios.lean][FixedRatios] (the source's lemma that
chart extensions to $`B^+` preserve divisibility, the source's lemma that extended chart coordinates
preserve proportionality, the source's period ratio-clearing lemma over the Witt vectors of
$`\mathbb{F}_q`, and the source's period ratio-descent lemma for charts), generalized to arbitrary
semirings, rings, and discrete valuation rings.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FixedRatios]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/FixedRatios.lean
-/

public section

namespace RingHom

section DVRAccess

variable {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- For a homomorphism {lean}`i : B →+* D` into a DVR {lean}`D` with uniformizer {lean}`ξ`, an
additive map {lean}`f : B →+ B` linear over a submonoid {lean}`T` and preserving
$`\xi^m`-divisibility of {lean}`i`-images satisfies
{lean}`∑ l ∈ s, a l * i (y l) ∣ ∑ l ∈ s, a l * i (f (y l))` whenever each $`a(l)` is approximated by
$`i '' T` modulo every power of {lean}`ξ`. -/
theorem sum_mul_dvd_sum_mul_of_forall_pow_dvd {B ι : Type*} [Semiring B] (i : B →+* D) {ξ : D}
    (hξ : Irreducible ξ) (T : Submonoid B) (f : B →+ B)
    (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    (hf_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → ξ ^ m ∣ i (f x))
    (s : Finset ι) (a : ι → D) (ha : ∀ m : ℕ, ∀ l ∈ s, ∃ t ∈ T, ξ ^ m ∣ i t - a l) (y : ι → B) :
    ∑ l ∈ s, a l * i (y l) ∣ ∑ l ∈ s, a l * i (f (y l)) := by
  refine hξ.dvd_iff_forall_pow_dvd.mpr fun m hm ↦ ?_
  have hex : ∀ l : ι, ∃ t : B, l ∈ s → t ∈ T ∧ ξ ^ m ∣ i t - a l := fun l ↦ by
    by_cases hl : l ∈ s
    · obtain ⟨t, htT, ht⟩ := ha m l hl; exact ⟨t, fun _ ↦ ⟨htT, ht⟩⟩
    · exact ⟨1, fun h ↦ absurd h hl⟩
  choose t ht using hex
  have h_iff (z : ι → B) : ξ ^ m ∣ i (∑ l ∈ s, t l * z l) ↔ ξ ^ m ∣ ∑ l ∈ s, a l * i (z l) := by
    have h_sub_eq : i (∑ l ∈ s, t l * z l) - ∑ l ∈ s, a l * i (z l) =
        ∑ l ∈ s, (i (t l) - a l) * i (z l) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, sub_mul]
    have h_sub : ξ ^ m ∣ i (∑ l ∈ s, t l * z l) - ∑ l ∈ s, a l * i (z l) := by
      rw [h_sub_eq]
      exact Finset.dvd_sum fun l hl ↦ (ht l hl).right.mul_right _
    exact dvd_iff_dvd_of_dvd_sub h_sub
  have hf_sum : f (∑ l ∈ s, t l * y l) = ∑ l ∈ s, t l * f (y l) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l hl ↦ hf _ (ht l hl).left (y l)
  exact (h_iff fun l ↦ f (y l)).mp <| hf_sum ▸ hf_dvd m _ ((h_iff y).mpr hm)

/-- Under the hypotheses of {name}`sum_mul_dvd_sum_mul_of_forall_pow_dvd`, if $`a : D` is
approximated by $`i '' T` modulo every power of {lean}`ξ` and {lean}`i x = a * i y`, then
{lean}`i (f x) = a * i (f y)`. -/
theorem map_eq_mul_of_forall_pow_dvd {B : Type*} [Ring B] (i : B →+* D) {ξ : D}
    (hξ : Irreducible ξ) (T : Submonoid B) (f : B →+ B)
    (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    (hf_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → ξ ^ m ∣ i (f x))
    {a : D} (ha : ∀ m : ℕ, ∃ t ∈ T, ξ ^ m ∣ i t - a) {x y : B} (hxy : i x = a * i y) :
    i (f x) = a * i (f y) := by
  let coeff : Bool → D := fun b ↦ if b then 1 else a
  let val : Bool → B := fun b ↦ if b then x else -y
  have hdvd := sum_mul_dvd_sum_mul_of_forall_pow_dvd i hξ T f hf hf_dvd
    Finset.univ coeff (fun m b _ ↦ by
      cases b
      · simpa [coeff] using ha m
      · exact ⟨1, T.one_mem, by simp [coeff]⟩) val
  have hlhs : ∑ b : Bool, coeff b * i (val b) = i x - a * i y := by
    simp [coeff, val, sub_eq_add_neg]
  have hrhs : ∑ b : Bool, coeff b * i (f (val b)) = i (f x) - a * i (f y) := by
    simp [coeff, val, sub_eq_add_neg]
  have hsub : i x - a * i y ∣ i (f x) - a * i (f y) := by rwa [hlhs, hrhs] at hdvd
  rw [hxy, sub_self, zero_dvd_iff, sub_eq_zero] at hsub
  exact hsub

end DVRAccess

end RingHom

namespace Irreducible

/-- Over a DVR {lean}`W` with uniformizer {lean}`ϖ`, if {lean}`j : B →ₐ[W] L` is an injective
{lean}`W`-algebra homomorphism with {lean}`j b = α * j b'`,
{lean}`α * algebraMap W L w₁ = algebraMap W L w₀`, and $`w_1 \ne 0`, then
$`\varpi^r \cdot b = w \cdot b'` for some $`r : \mathbb{N}` and $`w : W`. -/
theorem exists_pow_smul_eq_smul_of_mul_eq {W B L : Type*}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Semiring B] [Semiring L]
    [Algebra W B] [Algebra W L] {ϖ : W} (hϖ : Irreducible ϖ)
    {j : B →ₐ[W] L} (hj : Function.Injective j) {b b' : B} {α : L} {w₀ w₁ : W}
    (hw₁ : w₁ ≠ 0) (hab : j b = α * j b')
    (h_mul : α * algebraMap W L w₁ = algebraMap W L w₀) :
    ∃ (r : ℕ) (w : W), ϖ ^ r • b = w • b' := by
  obtain ⟨r, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw₁ hϖ
  refine ⟨r, ↑u⁻¹ * w₀, ?_⟩
  have h := congrArg ((↑u⁻¹ : W) • ·) (hj.smul_eq_smul_of_mul_eq hab h_mul)
  simpa [smul_smul, ← mul_assoc] using h

/-- *Algebraic ratio descent from a localization to a discrete valuation ring.* Let {lean}`B` be a
localization of {lean}`A` embedding into an integral domain {lean}`L` over a field {lean}`F`, with
{lean}`W` a DVR whose uniformizer {lean}`ϖ` is coprime in {lean}`A` to {lean}`z` and whose image in
{lean}`L` is integral over {lean}`F`. Suppose {lean}`A` is {lean}`z`-adically separated and admits
separating coordinates $`\operatorname{coord}(i) : A \to S_B` into a {lean}`z`-saturated subset
{lean}`S_B` whose elements eventually decompose as
$`\varpi^m \cdot x = \operatorname{algebraMap}_{W,A}(w) + z \cdot u`. If $`\alpha : L` is integral
over {lean}`F`, $`\operatorname{coord}(i)` preserves {lean}`α`-ratios, $`b' \ne 0`, and
{lean}`algebraMap B L b = α * algebraMap B L b'`, then $`\varpi^r \cdot b = w \cdot b'` for some
$`r : \mathbb{N}` and $`w : W`. -/
theorem exists_pow_smul_eq_smul_of_localization_ratio {F W A B L ι : Type*}
    [Field F] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CommRing A] [Algebra F A] [Algebra W A]
    [CommRing B] [Algebra A B] [Algebra W B] {M : Submonoid A} [IsLocalization M B]
    [CommRing L] [IsDomain L] [Algebra F L] [Algebra A L] [Algebra B L] [Algebra W L]
    [IsScalarTower F A L] [IsScalarTower A B L] [IsScalarTower W A L] [IsScalarTower W B L]
    [FaithfulSMul A L] [FaithfulSMul B L]
    {ϖ : W} (hϖ : Irreducible ϖ) (hW_int : ∀ w : W, IsIntegral F (algebraMap W L w))
    {z : A} (hcop : IsCoprime z (algebraMap W A ϖ))
    (hz_sep : ∀ x : A, (∀ n : ℕ, z ^ n ∣ x) → x = 0)
    {S_B : Set A} (hSB_sat : ∀ (n : ℕ) (x : A), z ^ n ≠ 0 → z ^ n * x ∈ S_B → x ∈ S_B)
    (hSB_dec : ∀ x ∈ S_B, ∀ᶠ m : ℕ in Filter.atTop,
      ∃ (w : W) (u : A), ϖ ^ m • x = algebraMap W A w + z * u)
    {α : L} (hα : IsIntegral F α)
    (coord : ι → A → A) (hcoord_mem : ∀ i x, coord i x ∈ S_B)
    (hcoord_sep : ∀ x : A, (∀ i, coord i x = 0) → x = 0)
    (hcoord_ratio : ∀ i {x y : A}, algebraMap A L x = α * algebraMap A L y →
      algebraMap A L (coord i x) = α * algebraMap A L (coord i y))
    {b b' : B} (hb' : b' ≠ 0) (hab : algebraMap B L b = α * algebraMap B L b') :
    ∃ (r : ℕ) (w : W), ϖ ^ r • b = w • b' := by
  obtain ⟨B₀, B₁, d, hB₀, hB₁⟩ := IsLocalization.surj₂ M B b b'
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hb' <| by
    rw [h0, map_zero, (IsLocalization.map_units B d).mul_left_eq_zero] at hB₁; exact hB₁
  have hB01 : algebraMap A L B₀ = α * algebraMap A L B₁ := by
    rw [IsScalarTower.algebraMap_apply A B L B₀, IsScalarTower.algebraMap_apply A B L B₁,
      ← hB₀, ← hB₁, map_mul, map_mul, hab, mul_assoc]
  obtain ⟨i, hi⟩ : ∃ i, coord i B₁ ≠ 0 :=
    by_contra fun h ↦ hB₁_ne (hcoord_sep B₁ (by simpa using h))
  obtain ⟨n, γ₀, γ₁, hγ₀, hγ₁, h_not_dvd⟩ :=
    TauCeti.exists_eq_pow_mul_and_eq_pow_mul_and_not_and_dvd (z := z) (x := coord i B₀)
      (y := coord i B₁) fun h ↦ hi (hz_sep _ fun k ↦ (h k).right)
  have hzn : z ^ n ≠ 0 := left_ne_zero_of_mul (hγ₁.symm.trans_ne hi)
  have hγ : algebraMap A L γ₀ = α * algebraMap A L γ₁ := by
    have hc := hcoord_ratio i hB01
    rw [hγ₀, hγ₁, map_mul, map_mul, mul_left_comm] at hc
    exact mul_left_cancel₀ (by simpa using (FaithfulSMul.algebraMap_injective A L).ne hzn) hc
  obtain ⟨k, ⟨w₀, u₀, hu₀⟩, ⟨w₁, u₁, hu₁⟩⟩ :=
    ((hSB_dec γ₀ (hSB_sat n γ₀ hzn (hγ₀ ▸ hcoord_mem i B₀))).and
      (hSB_dec γ₁ (hSB_sat n γ₁ hzn (hγ₁ ▸ hcoord_mem i B₁)))).exists
  have hu₀' : algebraMap W A (ϖ ^ k) * γ₀ = algebraMap W A w₀ + z * u₀ := by
    simpa [Algebra.smul_def] using hu₀
  have hu₁' : algebraMap W A (ϖ ^ k) * γ₁ = algebraMap W A w₁ + z * u₁ := by
    simpa [Algebra.smul_def] using hu₁
  have hw₁_ne : algebraMap W A w₁ ≠ 0 := IsIntegral.ne_zero_of_isIntegral_of_mul_eq_add_mul
    (K := F) hα (by simpa [IsScalarTower.algebraMap_apply W A L] using hW_int w₀)
    (by rw [map_pow]; exact hcop.pow_right) h_not_dvd hγ hu₀' hu₁'
  have h_aw : α * algebraMap W L w₁ = algebraMap W L w₀ :=
    IsIntegral.mul_eq_of_isIntegral_of_mul_eq_add_mul (K := F) hα (hW_int w₀) (hW_int w₁)
      (fun hu ↦ h_not_dvd ⟨hu.dvd, hu.dvd⟩) hγ
      (by simpa only [map_add, ← IsScalarTower.algebraMap_apply W A L] using
        congrArg (algebraMap A L) hu₀')
      (by simpa only [map_add, ← IsScalarTower.algebraMap_apply W A L] using
        congrArg (algebraMap A L) hu₁')
  exact hϖ.exists_pow_smul_eq_smul_of_mul_eq (j := IsScalarTower.toAlgHom W B L)
    (FaithfulSMul.algebraMap_injective B L) (fun h0 ↦ hw₁_ne (by rw [h0, map_zero]))
    (by simpa only [IsScalarTower.coe_toAlgHom'] using hab) h_aw

end Irreducible
