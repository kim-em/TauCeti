/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic
public import TauCeti.RingTheory.Valuation.CofinalIdeal.Greatest
import scripts.DocRoles

set_option doc.verso true

/-!
# The subspace $`\operatorname{Spv}(A, I)` of the valuation spectrum

*Wedhorn, _Adic Spaces_ (arXiv:1910.05934v1), §7.1.1.* For an ideal $`I` satisfying the
standing hypothesis of §7.1 — that $`I` has the same radical as some finitely generated ideal —
Wedhorn carves out of the valuation spectrum the set

```
Spv (A, I) = { v ∈ Spv A : cΓ_v(I) = Γ_v }
```

of points whose ideal-indexed characteristic subgroup is everything.

Points of the valuation spectrum {name}`TauCeti.ValuationSpectrum` of $`A` are _classes_ of
valuations, so a condition on valuations cuts out a subset only if it is class-invariant. That is
Lemma 7.4's role, recorded as
{name}`Valuation.characteristicSubgroupOfIdeal_eq_top_congr_of_isEquiv`. No quotient eliminator is
needed: {name (full := TauCeti.ValuationSpectrum.valuation)}`ValuationSpectrum.valuation` picks a
canonical representative of each point and
{name (full := TauCeti.ValuationSpectrum.ofValuation_valuation)}`ofValuation_valuation` says the
choice round-trips, so the set is defined directly by that representative and
{forward (full := TauCeti.ValuationSpectrum.mem_spvOfIdeal_ofValuation)}`mem_spvOfIdeal_ofValuation`
transfers the test to any other.

## Relation to the AINTLIB formalisation

The AINTLIB adic-spaces development ([aintlib-adic-spaces][AINTLIB], revision
[37bbdaeb9][AINTLIB-commit], [projects/AdicSpaces/Adic spaces/SpvAI.lean][AINTLIB-SpvAI]) already
formalises this space, as [Spv.IsInSpvAI][AINTLIB-SpvAI-91], but by the _other_ clause of
Lemma 7.4:

$$`(\forall a \in I,\ \operatorname{Valuation.CofinalValue}(v, a)) \lor \operatorname{Valuation.IsMicrobial}(v)`

Taking clause (ii) as the definition sidesteps $`c\Gamma_v(I)` entirely, so that development needs
neither Lemma 7.2 nor Definition 7.3. This file instead takes clause (i),
$`c\Gamma_v(I) = \Gamma_v`, as Wedhorn does in §7.1.1, and recovers the disjunctive form as a
theorem:
{forward (full := TauCeti.ValuationSpectrum.mem_spvOfIdeal_iff_forall_cofinalValue_or_characteristicSubgroup_eq_top)}`mem_spvOfIdeal_iff_forall_cofinalValue_or_characteristicSubgroup_eq_top`
is essentially AINTLIB's definition, proved rather than assumed. The two routes agree by Lemma 7.4.

## Main definitions

* {forward}`TauCeti.ValuationSpectrum.spvOfIdeal` : the subset $`\operatorname{Spv}(A, I)` of the
  valuation spectrum {name}`TauCeti.ValuationSpectrum` of $`A`.

## Main results

* {forward (full := TauCeti.ValuationSpectrum.mem_spvOfIdeal_iff_forall_cofinalValue_or_characteristicSubgroup_eq_top)}`mem_spvOfIdeal_iff_forall_cofinalValue_or_characteristicSubgroup_eq_top`:
  *Lemma 7.4* at the level of {name}`TauCeti.ValuationSpectrum` — the criterion in the form a
  consumer can actually check.
* {forward}`TauCeti.ValuationSpectrum.mem_spvOfIdeal_top_iff` : $`\operatorname{Spv}(A, A)`
  consists of the points with full characteristic group.
* {forward}`TauCeti.ValuationSpectrum.mem_range_trivialSection_of_mem_spvOfIdeal_top` : a point of
  $`\operatorname{Spv}(A, A)` whose values are all at most $`1` is a trivial valuation.
* {forward}`TauCeti.ValuationSpectrum.mem_spvOfIdeal_iff` : membership unfolded through the
  canonical valuation, and {forward}`TauCeti.ValuationSpectrum.mem_spvOfIdeal_ofValuation` :
  membership tested on an arbitrary representative, which is what makes the definition usable.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, §7.1.1 and Lemma 7.4

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB-commit]: https://github.com/CBirkbeck/AINTLIB/commit/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB-SpvAI]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpvAI.lean
[AINTLIB-SpvAI-91]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpvAI.lean#L91
-/

public section

namespace TauCeti.ValuationSpectrum

open Valuation MonoidWithZeroHom

variable {A : Type*} [CommRing A]

/-- *Wedhorn §7.1.1.* The subspace $`\operatorname{Spv}(A, I)` of the valuation spectrum: the points
whose ideal-indexed characteristic subgroup $`c\Gamma_v(I)` is the whole value group. The hypothesis
{lean}`hfg` is Wedhorn's standing assumption for §7.1, that {lean}`I` shares a radical with a
finitely generated ideal; it is what makes $`c\Gamma_v(I)` well posed. -/
def spvOfIdeal (I : Ideal A) (hfg : ∃ J : Ideal A, J.FG ∧ I.radical = J.radical) :
    Set (Spv A) :=
  {v | characteristicSubgroupOfIdeal v.valuation I hfg = ⊤}

-- Not `@[simp]`: its right-hand side rewrites the left-hand side of the `@[simp]` lemma
-- `mem_spvOfIdeal_ofValuation` below, leaving that sibling outside simp-normal form, which
-- `simpNF` rejects.
/-- Membership in $`\operatorname{Spv}(A, I)`, unfolded through the canonical valuation of the
point. The usable form is {forward}`mem_spvOfIdeal_ofValuation`, which tests an arbitrary
representative. -/
theorem mem_spvOfIdeal_iff {I : Ideal A} {hfg : ∃ J : Ideal A, J.FG ∧ I.radical = J.radical}
    {v : Spv A} :
    v ∈ spvOfIdeal I hfg ↔ characteristicSubgroupOfIdeal v.valuation I hfg = ⊤ :=
  Iff.rfl

/-- *Membership is testable on any representative.* The defining condition is stated through
the canonical valuation of a point, but any valuation representing that point gives the same
answer. -/
@[simp]
theorem mem_spvOfIdeal_ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation A Γ₀) (I : Ideal A)
    (hfg : ∃ J : Ideal A, J.FG ∧ I.radical = J.radical) :
    ofValuation w ∈ spvOfIdeal I hfg ↔ characteristicSubgroupOfIdeal w I hfg = ⊤ :=
  characteristicSubgroupOfIdeal_eq_top_congr_of_isEquiv (isEquiv_valuation_ofValuation w) hfg

/-- *The criterion, in checkable form (Wedhorn Lemma 7.4).* A point lies in
$`\operatorname{Spv}(A, I)` exactly when every element of {lean}`I` has cofinal value, or the
characteristic subgroup is already everything. Stated at the level of {lean}`Spv A`, so consumers
need not reach for {name}`characteristicSubgroupOfIdeal`. -/
theorem mem_spvOfIdeal_iff_forall_cofinalValue_or_characteristicSubgroup_eq_top {I : Ideal A}
    {hfg : ∃ J : Ideal A, J.FG ∧ I.radical = J.radical} {v : Spv A} :
    v ∈ spvOfIdeal I hfg ↔
      (∀ a ∈ I, CofinalValue v.valuation a) ∨ characteristicSubgroup v.valuation = ⊤ :=
  characteristicSubgroupOfIdeal_eq_top_iff hfg

/-- *The points of $`\operatorname{Spv}(A, A)`* are those whose characteristic subgroup is the whole
value group. The cofinal alternative of Lemma 7.4 cannot hold for the unit ideal, as $`v(1) = 1` is
not cofinal. -/
theorem mem_spvOfIdeal_top_iff {hfg : ∃ J : Ideal A, J.FG ∧ (⊤ : Ideal A).radical = J.radical}
    {v : Spv A} : v ∈ spvOfIdeal ⊤ hfg ↔ characteristicSubgroup v.valuation = ⊤ :=
  mem_spvOfIdeal_iff_forall_cofinalValue_or_characteristicSubgroup_eq_top.trans
    (or_iff_right fun h ↦
      not_cofinalValueFor_one _ ⊤ (cofinalValueFor_top_iff.mpr (h 1 Submodule.mem_top)))

/-- A point of $`\operatorname{Spv}(A, A)` whose values are all at most $`1` is trivial. Its
characteristic group is everything, so each nonzero value lies between $`g^{-1}` and $`g` for an
attained value $`1 \le g`; since $`g \le 1` as well, $`g = 1` and the value is $`1`. -/
theorem mem_range_trivialSection_of_mem_spvOfIdeal_top {v : Spv A}
    {hfg : ∃ J : Ideal A, J.FG ∧ (⊤ : Ideal A).radical = J.radical} (hv : v ∈ spvOfIdeal ⊤ hfg)
    (h1 : ∀ a : A, v.toValuativeRel.vle a 1) : v ∈ Set.range trivialSection := by
  have hfull := Valuation.hasFullCharacteristicGroup_iff_characteristicSubgroup_eq_top.mpr
    (mem_spvOfIdeal_top_iff.mp hv)
  refine (mem_range_trivialSection_iff v).mpr fun a ↦ ?_
  simp only [← valuation_le_iff, map_zero, map_one] at h1 ⊢
  rcases eq_or_ne (v.valuation a) 0 with h0 | h0
  · exact Or.inl h0.le
  refine Or.inr ⟨?_, h1 a⟩
  have hpos : 0 < v.valuation.restrict a := pos_iff_ne_zero.mpr fun h ↦
    h0 (v.valuation.restrict_eq_zero_iff.mp h)
  obtain ⟨b, hinv, hle⟩ := Valuation.hasFullCharacteristicGroup_iff.mp hfull _ hpos
  have hb : v.valuation.restrict b ≤ 1 := by
    simpa using v.valuation.restrict_le_iff.mpr ((h1 b).trans_eq (map_one v.valuation).symm)
  have ha : v.valuation.restrict 1 ≤ v.valuation.restrict a := by
    rw [map_one]
    exact ((one_le_inv₀ (hpos.trans_le hle)).mpr hb).trans hinv
  simpa using v.valuation.restrict_le_iff.mp ha

end TauCeti.ValuationSpectrum
