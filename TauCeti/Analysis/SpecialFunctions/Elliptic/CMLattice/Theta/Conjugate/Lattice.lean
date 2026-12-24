/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois conjugates of CM lattices

Let $`(L, t, a_1)` be a CM lattice for $`\omega = (1 + \sqrt{-}d) / 2`, $`d \equiv 7 \pmod 8`
({name}`PeriodPair.IsCMLattice`), and let $`\sigma` be a field automorphism of $`\mathbb{C}`. Every
lattice $`L'` with $`g_2(L') = \sigma(g_2(L))` and $`g_3(L') = \sigma(g_3(L))` is the lattice of a
CM lattice $`(L', t', \sigma a_1)`. No condition on the restriction of $`\sigma` to
$`K = \mathbb{Q}(\sqrt{-}d)` is needed.

## Main results

* {forward}`PeriodPair.IsCMLattice.of_isNormalizedPointed_map`: every normalised pointed lattice
  $`(L', t', \sigma a_1)` is a CM lattice.
* {forward}`PeriodPair.IsCMLattice.exists_of_g₂_g₃`: the statement above.
* {forward}`PeriodPair.IsCMLattice.exists_galConjugate`: such a CM lattice $`(L', t', \sigma a_1)`
  exists.
* {forward}`PeriodPair.IsCMLattice.leftOrder_eq_of_galConjugate`: Galois-conjugate CM lattices have
  the same multiplier ring {name}`Submodule.leftOrder`.

## Proof

A normalised pointed lattice $`(L', t', \sigma a_1)` exists by
{name}`PeriodPair.IsNormalizedPointed.exists_of_g₂_g₃`. Ring endomorphisms of $`\mathbb{C}` map
$`\omega` and $`\operatorname{conj}(\omega) = 1 - \omega`, the roots of $`X^2 - X + (d + 1) / 4`,
into $`\{\omega, \operatorname{conj}(\omega)\}` ({name}`PeriodPair.map_eq_cmOmega_or_eq_conj`). For
$`b` in this set, multiplication by $`b` maps $`\Lambda` into itself, so it is an isogeny from $`L`
to $`L`. Transporting the isogeny to $`L'` ({name}`PeriodPair.IsCMLattice.conjugate_mul_mem`) shows
that $`\sigma b \Lambda' \subseteq \Lambda'`. If $`\sigma b t' \in \Lambda'`, then
$`b t \in \Lambda` ({name}`PeriodPair.IsCMLattice.mul_mem_of_conjugate_mul_mem`), which is false
since $`t` is a CM point. So $`t'` is a CM point of $`L'`.

## References

* The statements and proofs follow
  [New.CMLattice.exists_galConjugate_of_g₂_g₃][ConjugateCurve-354] and the source's existence
  theorem for Galois conjugate CM lattices in [Lib/CM/ConjugateCurve.lean][ConjugateCurve]
  of grh-lean (https://github.com/lsernau/grh-lean, at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC).

[ConjugateCurve]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/ConjugateCurve.lean
[ConjugateCurve-354]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/ConjugateCurve.lean#L354
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open TauCeti

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t a₁ : ℂ}

/-- *Galois conjugates of CM lattices.* Let $`(L, t, a_1)` be a CM lattice for $`d \equiv 7 \pmod 8`
and let {lean}`σ` be a field automorphism of $`\mathbb{C}`. Every normalised pointed lattice
{lean}`(L', t', σ a₁)` is a CM lattice. -/
theorem of_isNormalizedPointed_map {t' : ℂ} (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (h' : L'.IsNormalizedPointed t' (σ a₁)) : L'.IsCMLattice d t' (σ a₁) := by
  -- For `c ∈ {ω, conj(ω)}`, transport the isogeny `z ↦ σ⁻¹(c) z` of `L` to `L'`.
  have key {c : ℂ} (hc : c = cmOmega d ∨ c = (starRingEnd ℂ) (cmOmega d)) :
      (∀ {l}, l ∈ L'.lattice → c * l ∈ L'.lattice) ∧ c * t' ∉ L'.lattice := by
    have hb := map_eq_cmOmega_or_eq_conj (σ.symm : ℂ →+* ℂ) hc
    obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (a := σ.symm c) fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      exact hC.isCMPoint.mul_mem hb hl
    refine ⟨fun hl ↦ ?_, fun h ↦ hC.isCMPoint.mul_notMem hb
      (hC.mul_mem_of_conjugate_mul_mem hC hd hN σ h' h' (by simpa using h))⟩
    simpa using hC.conjugate_mul_mem hC hd hN σ h' h' hl
  exact ⟨h', (key (.inl rfl)).1, h'.two_mul_mem, (key (.inl rfl)).2, (key (.inr rfl)).2⟩

/-- Let $`(L, t, a_1)` be a CM lattice for $`d \equiv 7 \pmod 8` and let {lean}`σ` be a field
automorphism of $`\mathbb{C}`. Every lattice {lean}`L'` with $`g_2(L') = \sigma(g_2(L))` and
$`g_3(L') = \sigma(g_3(L))` is the lattice of a CM lattice $`(L', t', \sigma a_1)`. -/
theorem exists_of_g₂_g₃ (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ)
    (hg₂ : L'.g₂ = σ L.g₂) (hg₃ : L'.g₃ = σ L.g₃) : ∃ t', L'.IsCMLattice d t' (σ a₁) :=
  (hC.isNormalizedPointed.exists_of_g₂_g₃ (σ : ℂ →+* ℂ) hg₂ hg₃).imp fun _ h' ↦
    hC.of_isNormalizedPointed_map hd σ h'

/-- *Existence of Galois conjugate CM lattices.* For a CM lattice $`(L, t, a_1)` with
$`d \equiv 7 \pmod 8` and a field automorphism {lean}`σ` of $`\mathbb{C}`, there is a CM lattice
$`(L', t', \sigma a_1)` with $`g_2(L') = \sigma(g_2(L))` and $`g_3(L') = \sigma(g_3(L))`. -/
theorem exists_galConjugate (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) :
    ∃ (L' : PeriodPair) (t' : ℂ), L'.IsCMLattice d t' (σ a₁) ∧
      L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  obtain ⟨L', -, -, hg₂, hg₃⟩ := hC.isNormalizedPointed.exists_galConjugate (σ : ℂ →+* ℂ)
  obtain ⟨t', h'⟩ := hC.exists_of_g₂_g₃ hd σ hg₂ hg₃
  exact ⟨L', t', h', hg₂, hg₃⟩

/-- For a CM lattice $`(L, t, a_1)` with $`d \equiv 7 \pmod 8` and a normalised pointed lattice
{lean}`(L', t', σ a₁)` for a field automorphism {lean}`σ` of $`\mathbb{C}`, every multiplier of
{lean}`L.lattice` is a multiplier of {lean}`L'.lattice`. -/
private theorem leftOrder_le_of_galConjugate {t' : ℂ} (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (h' : L'.IsNormalizedPointed t' (σ a₁)) :
    L.lattice.leftOrder ≤ L'.lattice.leftOrder := by
  intro a ha
  have hmem : σ.symm a ∈ L.lattice.leftOrder :=
    L.map_mem_leftOrder_lattice (σ := (σ.symm : ℂ →+* ℂ)) ha
  refine Submodule.mem_leftOrder_iff.mpr fun l hl ↦ ?_
  obtain ⟨deg, hdeg⟩ := ZLattice.exists_isIsogeny L.lattice (a := σ.symm a)
    (Set.smul_set_subset_iff.mpr fun _ hl ↦ Submodule.mem_leftOrder_iff.mp hmem _ hl)
  simpa only [RingEquiv.apply_symm_apply] using
    hC.conjugate_mul_mem hC hd hdeg σ h' h' hl

/-- For a CM lattice $`(L, t, a_1)` with $`d \equiv 7 \pmod 8` and a normalised pointed lattice
{lean}`(L', t', σ a₁)` for a field automorphism {lean}`σ` of $`\mathbb{C}`, the two lattices have
the same multiplier ring {name}`Submodule.leftOrder`. -/
theorem leftOrder_eq_of_galConjugate {t' : ℂ} (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (h' : L'.IsNormalizedPointed t' (σ a₁)) :
    L.lattice.leftOrder = L'.lattice.leftOrder := by
  have hC' : L'.IsCMLattice d t' (σ a₁) := hC.of_isNormalizedPointed_map hd σ h'
  have hnp : L.IsNormalizedPointed t (σ.symm (σ a₁)) := by simpa using hC.isNormalizedPointed
  exact le_antisymm (hC.leftOrder_le_of_galConjugate hd σ h')
    (hC'.leftOrder_le_of_galConjugate hd σ.symm hnp)

end PeriodPair.IsCMLattice
