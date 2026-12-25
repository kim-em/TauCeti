/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.Algebra.Group.Hom.SplittingTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting characters of rank $`k`

For a splitting character $`\upsilon` of a CM field $`E`, a Hecke character $`\chi` is _splitting of
rank $`k`_ when it agrees with $`\upsilon^k` on the ideles fixed by conjugation. This holds exactly
when $`\chi = \nu(\cdot / \operatorname{conj}(\cdot)) \cdot \upsilon^{-k}` for a unique automorphic
character $`\nu` of the norm-one torus $`U(1)`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplittingOfRank` applied to χ, υ and k:
  $`\chi` agrees with $`\upsilon^k` on the ideles fixed by conjugation.

## Main results

* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.isSplittingOfRank_iff_of_sq`: if $`\upsilon`
  squares to one on the ideles fixed by conjugation, $`\chi` is splitting of rank $`k` iff
  $`\chi = \operatorname{ofNormOneHom}(\nu) \cdot {\upsilon^{-1}}^k` for exactly one $`\nu`; this
  applies to a splitting character $`\upsilon`
  ({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.isSplittingOfRank_iff`).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean][SplittingCharacters]: the source's
splitting-character predicate IsSplitting and its characterization lemma for that predicate.

## References

* M. Harris, S. S. Kudla and W. J. Sweet, _Theta dichotomy for unitary groups_, J. Amer. Math. Soc.
  9 (1996), §1.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SplittingCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- A Hecke character {lean}`χ` of a CM field is *splitting of rank {lean}`k`* relative to {lean}`υ`
when it agrees with $`\upsilon^k` on the ideles fixed by conjugation. For a splitting character
{lean}`υ`, whose restriction there is the quadratic character of $`E / E^+`, this is the condition
of Harris, Kudla and Sweet. -/
def IsSplittingOfRank (χ υ : HeckeCharacter E) (k : ℕ) : Prop :=
  ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x →
    χ (QuotientGroup.mk x) = υ (QuotientGroup.mk x) ^ k

/-- Unfolding {name}`IsSplittingOfRank`. -/
theorem isSplittingOfRank_iff {χ υ : HeckeCharacter E} {k : ℕ} :
    χ.IsSplittingOfRank υ k ↔ ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x →
      χ (QuotientGroup.mk x) = υ (QuotientGroup.mk x) ^ k :=
  Iff.rfl

/-- *Splitting characters of rank {lean}`k`.* If {lean}`υ` squares to one on the ideles fixed by
conjugation, a Hecke character {lean}`χ` is splitting of rank {lean}`k` relative to {lean}`υ` if and
only if $`\chi = \nu(\cdot / \operatorname{conj}(\cdot)) \cdot \upsilon^{-k}` for exactly one
automorphic character $`\nu` of the norm-one torus. -/
theorem isSplittingOfRank_iff_of_sq {υ : HeckeCharacter E}
    (hυ : ∀ x : IdeleGroup (𝓞 E) E, complexConj E • x = x → υ (QuotientGroup.mk x) ^ 2 = 1)
    (χ : HeckeCharacter E) (k : ℕ) :
    χ.IsSplittingOfRank υ k ↔ ∃! ν, ofNormOneHom ν * υ⁻¹ ^ k = χ := by
  -- Restriction to the ideles fixed by conjugation; it cuts out the range of `ofNormOneHom`.
  let res : HeckeCharacter E →* ({x : IdeleGroup (𝓞 E) E // complexConj E • x = x} → ℂˣ) :=
    { toFun := fun ψ x ↦ ψ (QuotientGroup.mk x.val)
      map_one' := rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ mul_apply _ _ _ }
  have hres {a b : {x : IdeleGroup (𝓞 E) E // complexConj E • x = x} → ℂˣ} :
      a = b ↔ ∀ x hx, a ⟨x, hx⟩ = b ⟨x, hx⟩ :=
    funext_iff.trans Subtype.forall
  rw [MonoidHom.existsUnique_mul_inv_pow_eq_iff_map_eq_map_pow _
    (ofNormOneHom_injective (E := E)) res
    (fun ψ ↦ mem_range_ofNormOneHom_iff.trans (hres (a := res ψ) (b := 1)).symm)
    (funext fun x ↦ hυ x.val x.property)]
  exact (hres (a := res χ) (b := res υ ^ k)).symm

/-- *Splitting characters of rank {lean}`k`.* For a splitting character {lean}`υ`, a Hecke character
{lean}`χ` is splitting of rank {lean}`k` if and only if
$`\chi = \nu(\cdot / \operatorname{conj}(\cdot)) \cdot \upsilon^{-k}` for exactly one automorphic
character $`\nu` of the norm-one torus. -/
theorem IsSplitting.isSplittingOfRank_iff {Φ : CMType E} {υ : HeckeCharacter E}
    (hυ : υ.IsSplitting Φ) (χ : HeckeCharacter E) (k : ℕ) :
    χ.IsSplittingOfRank υ k ↔ ∃! ν, ofNormOneHom ν * υ⁻¹ ^ k = χ := by
  refine isSplittingOfRank_iff_of_sq (fun x hx ↦ ?_) χ k
  -- Conjugation inverts `υ` and fixes `x`, so `υ` squares to one at `x`.
  have h := hυ.apply_conj (QuotientGroup.mk x)
  rw [ideleClass_smul_mk, hx] at h
  exact (pow_two _).trans (mul_eq_one_iff_eq_inv.mpr h)


end TauCeti.GlobalNumberFields.HeckeCharacter
