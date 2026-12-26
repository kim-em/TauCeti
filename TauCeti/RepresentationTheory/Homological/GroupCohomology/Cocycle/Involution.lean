/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import scripts.DocRoles

set_option doc.verso true

/-!
# Involutions, even and odd $`1`-cocycles, and coboundaries

When a map $`\sigma : G \to G` preserves the action of $`G` on an additive commutative group $`M`
($`\forall g, \forall x \in M, \sigma(g) \cdot x = g \cdot x`), $`1`-coboundaries are
$`\sigma`-even. This file records the resulting algebraic properties of $`\sigma`-even
($`c(\sigma(g)) = c(g)`) and $`\sigma`-odd ($`c(\sigma(g)) = -c(g)`) $`1`-coboundaries:

* The lemmas
  {name (scope := "TauCeti.Algebra.Group.Pi.Lemmas")}`Function.Involutive.add_self_comp_apply_eq`
  and
  {name (scope := "TauCeti.Algebra.Group.Pi.Lemmas")}`Function.Involutive.sub_self_comp_apply_eq_neg`
  (in {module -checked}`TauCeti.Algebra.Group.Pi.Lemmas`): for an involution $`\sigma`,
  $`c + c \circ \sigma` is $`\sigma`-even and $`c - c \circ \sigma` is $`\sigma`-odd.
* {forward (full := groupCohomology.IsCoboundary₁.add_self_comp_eq)}`IsCoboundary₁.add_self_comp_eq`,
  {forward (full := groupCohomology.IsCoboundary₁.sub_self_comp_eq_zero)}`IsCoboundary₁.sub_self_comp_eq_zero`:
  a $`1`-coboundary takes the same value at two elements acting alike
  ({name (full := groupCohomology.IsCoboundary₁.apply_eq_of_forall_smul_eq)}`IsCoboundary₁.apply_eq_of_forall_smul_eq`),
  so it is $`\sigma`-even when $`\sigma` preserves the $`G`-action and its odd part vanishes.
* {forward (full := groupCohomology.IsCoboundary₁.two_nsmul_apply_eq_zero)}`IsCoboundary₁.two_nsmul_apply_eq_zero`,
  {forward (full := groupCohomology.IsCoboundary₁.eq_zero_of_isSMulRegular)}`IsCoboundary₁.eq_zero_of_isSMulRegular`,
  {forward (full := groupCohomology.two_nsmul_sub_eq_zero_of_isCoboundary₁_sub)}`two_nsmul_sub_eq_zero_of_isCoboundary₁_sub`,
  {forward (full := groupCohomology.eq_of_apply_eq_neg_of_isCoboundary₁_sub)}`eq_of_apply_eq_neg_of_isCoboundary₁_sub`:
  odd $`1`-coboundaries are $`2`-torsion, so two $`\sigma`-odd functions differing by a
  $`1`-coboundary coincide when $`2` acts regularly on $`M`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/Congruences/FirstOrder/TateTwistCocycles.lean][TateTwistCocycles] (the source's lemma
New.Selmer.add\_conjGal\_mem\_evenClasses, the source's lemma
New.Selmer.apply\_withConjInv\_false\_eq\_neg) and
[grh/src/New/Congruences/FirstOrder/EvenClasses.lean][EvenClasses] (the source's definition
New.Selmer.evenClasses, the source's definition New.Selmer.withConjInv), generalized to arbitrary
{name (full := groupCohomology.IsCoboundary₁)}`IsCoboundary₁`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TateTwistCocycles]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/TateTwistCocycles.lean
[EvenClasses]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/EvenClasses.lean
-/

public section

namespace groupCohomology

section Coboundary

variable {G M : Type*} [AddCommGroup M] [SMul G M]

/-- When {lean}`σ` preserves the {lean}`G`-action on {lean}`M`, the even part $`c + c \circ \sigma`
of a $`1`-coboundary is $`2 \cdot c`. -/
theorem IsCoboundary₁.add_self_comp_eq {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hσ : ∀ (g : G) (x : M), σ g • x = g • x) : c + c ∘ σ = 2 • c := by
  ext g
  simp [hc.apply_eq_of_forall_smul_eq (hσ g), two_nsmul]

/-- When {lean}`σ` preserves the {lean}`G`-action on {lean}`M`, the odd part $`c - c \circ \sigma`
of a $`1`-coboundary vanishes identically. -/
theorem IsCoboundary₁.sub_self_comp_eq_zero {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hσ : ∀ (g : G) (x : M), σ g • x = g • x) : c - c ∘ σ = 0 := by
  ext g
  simp [hc.apply_eq_of_forall_smul_eq (hσ g)]

/-- If a $`1`-coboundary {lean}`c` satisfies {lean}`c g' = -c g` for an element {lean}`g'` acting
like {lean}`g` on {lean}`M`, then {lean}`2 • c g = 0`. -/
theorem IsCoboundary₁.two_nsmul_apply_eq_zero {c : G → M} (hc : IsCoboundary₁ c) {g g' : G}
    (h : ∀ x : M, g' • x = g • x) (hneg : c g' = -c g) : 2 • c g = 0 := by
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.2 ((hc.apply_eq_of_forall_smul_eq h).symm.trans hneg)

/-- If $`2` acts regularly on {lean}`M`, then every {lean}`σ`-odd $`1`-coboundary for a
{lean}`σ`-invariant action vanishes identically. -/
theorem IsCoboundary₁.eq_zero_of_isSMulRegular {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hreg : IsSMulRegular M (2 : ℕ)) (hσ : ∀ (g : G) (x : M), σ g • x = g • x)
    (hodd : ∀ g, c (σ g) = -c g) : c = 0 := by
  ext g
  have h := hc.two_nsmul_apply_eq_zero (hσ g) (hodd g)
  rw [← smul_zero (2 : ℕ)] at h
  exact hreg h

/-- If {lean}`c₁ g' = -c₁ g`, {lean}`c₂ g' = -c₂ g`, {lean}`g'` acts like {lean}`g` on {lean}`M`,
and $`c_1 - c_2` is a $`1`-coboundary, then {lean}`2 • (c₁ g - c₂ g) = 0`. -/
theorem two_nsmul_sub_eq_zero_of_isCoboundary₁_sub {c₁ c₂ : G → M} {g g' : G}
    (h : ∀ x : M, g' • x = g • x) (hc₁ : c₁ g' = -c₁ g) (hc₂ : c₂ g' = -c₂ g)
    (hdiff : IsCoboundary₁ (c₁ - c₂)) : 2 • (c₁ g - c₂ g) = 0 :=
  hdiff.two_nsmul_apply_eq_zero h (by simp only [Pi.sub_apply, hc₁, hc₂, neg_sub_neg, neg_sub])

/-- If $`2` acts regularly on {lean}`M`, then two {lean}`σ`-odd functions differing by a
$`1`-coboundary for a {lean}`σ`-invariant action are equal. -/
theorem eq_of_apply_eq_neg_of_isCoboundary₁_sub {c₁ c₂ : G → M} {σ : G → G}
    (hreg : IsSMulRegular M (2 : ℕ)) (hσ : ∀ (g : G) (x : M), σ g • x = g • x)
    (hc₁ : ∀ g, c₁ (σ g) = -c₁ g) (hc₂ : ∀ g, c₂ (σ g) = -c₂ g)
    (hdiff : IsCoboundary₁ (c₁ - c₂)) : c₁ = c₂ :=
  sub_eq_zero.1 <| hdiff.eq_zero_of_isSMulRegular hreg hσ fun g ↦ by
    simp only [Pi.sub_apply, hc₁ g, hc₂ g, neg_sub_neg, neg_sub]

end Coboundary

end groupCohomology
