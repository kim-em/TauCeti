/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.NormalSubgroup.StableChiefSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Chief series of nilpotent groups with operators are central

Let a monoid $`\Gamma` act by endomorphisms on a group $`G`. A *central $`\Gamma`-series* of $`G` is
a chain of $`\Gamma`-stable normal subgroups $`1 = G_0 < G_1 < \cdots < G_n = G` with each
$`G_{i+1} / G_i` central in $`G / G_i`. This file shows that when $`G` is nilpotent, for instance a
finite $`p`-group, the maximal central $`\Gamma`-series are exactly the $`\Gamma`-chief series
{name}`TauCeti.StableChiefSeries` Γ G, and that their factors are abelian and have no
$`\Gamma`-stable subgroups other than the trivial ones. For $`p`-groups the factors moreover have
exponent dividing $`p`; see {module -checked}`TauCeti.GroupTheory.PGroup.StableChiefSeries`.

The key point is that a covering $`x \lessdot y` in the lattice of $`\Gamma`-stable normal subgroups
of a nilpotent group is central, $`[y, \top] \le x`: otherwise $`x \sqcup [y, \top] = y`, which
nilpotency forbids ({name}`TauCeti.le_of_le_commutator_sup`). Centrality makes every subgroup
between $`x` and $`y` normal.

## Main results

* {forward}`TauCeti.StableNormalSubgroup.commutator_le_of_covBy`: a covering $`x \lessdot y` of
  $`\Gamma`-stable normal subgroups of a nilpotent group has central factor.
* {forward}`TauCeti.StableNormalSubgroup.covBy_iff`: in a nilpotent group, $`x \lessdot y` exactly
  when $`x < y`, the factor is central, and no $`\Gamma`-stable subgroup lies strictly between $`x`
  and $`y`.
* {forward}`TauCeti.StableNormalSubgroup.isMulCommutative_factor_of_covBy`,
  {forward}`TauCeti.StableNormalSubgroup.eq_bot_or_eq_top_of_covBy`: the factor of a covering is
  abelian and has no $`\Gamma`-stable subgroups other than $`\bot` and $`\top`.

## References

* N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod $`p` Galois
  representations over global fields*, Invent. Math. 228 (2022), Appendix A, before Lemma A.3.
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti.StableNormalSubgroup

variable {Γ G : Type*} [Monoid Γ] [Group G] [MulDistribMulAction Γ G] [Group.IsNilpotent G]
  {x y : StableNormalSubgroup Γ G}

/-- *A covering of {lean}`Γ`-stable normal subgroups of a nilpotent group is central*: if
$`x \lessdot y` among the {lean}`Γ`-stable normal subgroups of a nilpotent group {lean}`G`, then
$`[y, \top] \le x`, so $`y / x` is central in $`G / x`. -/
theorem commutator_le_of_covBy (h : x ⋖ y) :
    ⁅(y : Subgroup G), ⊤⁆ ≤ (x : Subgroup G) := by
  let c : StableNormalSubgroup Γ G := ⟨_, commutator_top_mem_stableNormalSubgroups y⟩ ⊔ x
  have hcy : c ≤ y := sup_le (Subtype.coe_le_coe.mp (commutator_le_left _ _)) h.le
  rcases h.eq_or_eq le_sup_right hcy with hc | hc
  · exact (le_sup_left : _ ≤ (c : Subgroup G)).trans (Subtype.coe_le_coe.mpr hc.le)
  · exact absurd
      (le_of_le_commutator_sup (N := (x : Subgroup G)) (Subtype.coe_le_coe.mpr hc.ge))
      (not_le_of_gt (Subtype.coe_lt_coe.mpr h.lt))

/-- In a nilpotent group, a {lean}`Γ`-stable subgroup between the two ends of a covering
{lean}`x ⋖ y` of {lean}`Γ`-stable normal subgroups is one of them. It need not be assumed normal: it
contains $`[y, \top]`. -/
theorem eq_or_eq_of_covBy (h : x ⋖ y) {H : Subgroup G}
    (hxH : (x : Subgroup G) ≤ H) (hHy : H ≤ y) (hH : ∀ γ : Γ, ∀ a ∈ H, γ • a ∈ H) :
    H = x ∨ H = y := by
  have hn : H.Normal := commutator_top_right_le_iff.mp
    ((commutator_mono_left hHy).trans ((commutator_le_of_covBy h).trans hxH))
  let K : StableNormalSubgroup Γ G := ⟨H, mem_stableNormalSubgroups.mpr ⟨hn, hH⟩⟩
  exact (h.eq_or_eq (c := K) (Subtype.coe_le_coe.mp hxH) (Subtype.coe_le_coe.mp hHy)).imp
    (congrArg Subtype.val) (congrArg Subtype.val)

/-- *Coverings are the maximal central steps.* In a nilpotent group, a {lean}`Γ`-stable normal
subgroup {lean}`x` is covered by {lean}`y` among the {lean}`Γ`-stable normal subgroups exactly when
$`x < y`, the factor $`y / x` is central in $`G / x`, and no {lean}`Γ`-stable subgroup lies strictly
between {lean}`x` and {lean}`y`. Hence the {lean}`Γ`-chief series from $`\bot` to $`\top` are the
maximal central {lean}`Γ`-series. -/
theorem covBy_iff :
    x ⋖ y ↔ x < y ∧ ⁅(y : Subgroup G), ⊤⁆ ≤ (x : Subgroup G) ∧
      ∀ H : Subgroup G, (x : Subgroup G) ≤ H → H ≤ y → (∀ γ : Γ, ∀ a ∈ H, γ • a ∈ H) →
        H = x ∨ H = y :=
  ⟨fun h ↦ ⟨h.lt, commutator_le_of_covBy h, fun _ ↦ eq_or_eq_of_covBy h⟩,
    fun ⟨hlt, _, hH⟩ ↦ covBy_iff_lt_and_eq_or_eq.mpr ⟨hlt, fun z hxz hzy ↦
      (hH z hxz hzy fun γ _ ↦ z.smul_mem γ).imp Subtype.ext Subtype.ext⟩⟩

/-- The factor of a covering of {lean}`Γ`-stable normal subgroups of a nilpotent group is abelian.
-/
theorem isMulCommutative_factor_of_covBy (h : x ⋖ y) :
    IsMulCommutative (x.Factor y) :=
  ⟨⟨fun q r ↦ QuotientGroup.induction_on q fun a ↦ QuotientGroup.induction_on r fun b ↦
    (QuotientGroup.commute_mk_iff.mpr <| mem_subgroupOf.mpr <| by
      have hab := map_commutatorElement (y : Subgroup G).subtype a b
      rw [coe_subtype] at hab
      rw [hab]
      exact commutator_le_of_covBy h (commutator_mem_commutator a.property (mem_top b))).eq⟩⟩

/-- *The factor of a covering is {lean}`Γ`-simple.* In a nilpotent group, the factor $`y / x` of a
covering {lean}`x ⋖ y` of {lean}`Γ`-stable normal subgroups has no {lean}`Γ`-stable subgroups other
than $`\bot` and $`\top`. -/
theorem eq_bot_or_eq_top_of_covBy (h : x ⋖ y)
    {H : Subgroup (x.Factor y)} (hH : ∀ γ : Γ, ∀ q ∈ H, γ • q ∈ H) : H = ⊥ ∨ H = ⊤ := by
  -- Pull `H` back to a `Γ`-stable subgroup of `G` between `x` and `y`.
  let K : Subgroup G := (H.comap (QuotientGroup.mk' _)).map (y : Subgroup G).subtype
  have hxK : (x : Subgroup G) ≤ K := fun a ha ↦ by
    refine ⟨⟨a, Subtype.coe_le_coe.mpr h.le ha⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr (mem_subgroupOf.mpr ha)]
    exact H.one_mem
  have hK : ∀ γ : Γ, ∀ a ∈ K, γ • a ∈ K := by
    rintro γ _ ⟨b, hb, rfl⟩
    exact ⟨γ • b, hH γ _ hb, rfl⟩
  rcases eq_or_eq_of_covBy h hxK (map_subtype_le _) hK with hKx | hKy
  · refine Or.inl (eq_bot_iff.mpr fun q hq ↦ ?_)
    induction q using QuotientGroup.induction_on with | H b =>
    have hb : (b : G) ∈ K := ⟨b, hq, rfl⟩
    rw [hKx] at hb
    exact (mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr (mem_subgroupOf.mpr hb)))
  · refine Or.inr (eq_top_iff.mpr fun q _ ↦ ?_)
    induction q using QuotientGroup.induction_on with | H b =>
    have hb : (b : G) ∈ K := hKy.ge b.property
    obtain ⟨b', hb', hbb'⟩ := hb
    rwa [Subtype.ext hbb'] at hb'

end TauCeti.StableNormalSubgroup
