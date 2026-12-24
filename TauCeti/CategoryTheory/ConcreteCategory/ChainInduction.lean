/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Order.Preorder.Chain

import TauCeti.CategoryTheory.Thin
import TauCeti.Order.Zorn
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity and surjectivity by downward Zorn induction

Let $`\pi : G \longrightarrow K` be a natural transformation between functors from a preorder
$`\alpha` to a concrete category, such as {forward_lean}`Type u` or
{name (scope := "Mathlib.Algebra.Category.Grp.Basic")}`AddCommGrpCat`. Suppose that every nonempty
chain $`c` of $`\alpha` has an upper bound $`t` at which the functors behave like a filtered colimit
along $`c`: two elements of a stage of $`c` with equal images at $`t` already have equal images at a
later stage of $`c` (for $`G` in the injective half, for $`K` in the surjective half), and, in the
surjective half, every element of $`G(t)` comes from a stage of $`c`. Then, by
{name}`TauCeti.strong_decreasing_induction_gt`:

* every $`\pi_a` is injective, provided that two elements of $`G(a)` with the same image under
  $`\pi_a` are equal as soon as their images in $`G(b)` agree for every $`b > a`;
* every $`\pi_a` is surjective, provided that an element of $`K(a)` lifts along $`\pi_a` as
  soon as its image in $`K(b)` lifts along $`\pi_b` for every $`b > a`.

Injectivity or surjectivity of every $`\pi_b` with $`b > a` alone does not suffice as the step.

## Main results

* {forward}`CategoryTheory.NatTrans.app_injective_of_isChain`: the injective half.
* {forward}`CategoryTheory.NatTrans.app_surjective_of_isChain`: the surjective half.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), the source's injectivity lemma (for maps with trivial kernel) and the source's surjectivity
lemma (via existence of lifts) in
[src/Lib/Cohomology/Etale/ProperFunctors.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/Cohomology/Etale/ProperFunctors.lean),
stated there for abelian groups.

Ports the approach of @weiwensangsang,
[Tau Ceti PR #47828](https://github.com/TauCetiProject/TauCeti/pull/47828).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace CategoryTheory.NatTrans

open TauCeti

variable {α : Type*} [Preorder α] {C : Type*} [Category* C] {FC : C → C → Type*}
  {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
  {G K : α ⥤ C} (π : G ⟶ K)

/-- Downward induction, injective half. Suppose every nonempty chain $`c` has an upper bound $`t`
such that any two elements of $`G(z)` ($`z \in c`) with equal images in $`G(t)` already have
equal images in some $`G(b)` with $`b \in c` and $`z \le b`. If any two elements of
{lean}`G.obj a` with the same image under {lean}`π.app a` and equal images in $`G(b)` for all
$`b > a` are equal, then every {lean}`π.app a` is injective. -/
theorem app_injective_of_isChain
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        ∀ z (hz : z ∈ c) (x y : ToType (G.obj z)),
          G.map (homOfLE (ht z hz)) x = G.map (homOfLE (ht z hz)) y →
          ∃ b ∈ c, ∃ hzb : z ≤ b, G.map (homOfLE hzb) x = G.map (homOfLE hzb) y)
    (h_step : ∀ (a : α) (x y : ToType (G.obj a)), π.app a x = π.app a y →
      (∀ (b : α) (hab : a < b), G.map (homOfLE hab.le) x = G.map (homOfLE hab.le) y) → x = y)
    (a : α) : Function.Injective (π.app a) := by
  intro x y hxy
  refine h_step a x y hxy fun b hab ↦ ?_
  refine strong_decreasing_induction_gt
    (P := fun b ↦ ∀ h : a < b, G.map (homOfLE h.le) x = G.map (homOfLE h.le) y) ?_ ?_ hab hab
  · rintro c hc hch ⟨z, hz⟩
    obtain ⟨t, ht, heq⟩ := h_colim c hch ⟨z, hz⟩
    have haz := (hc hz).1
    have hat := haz.trans_le (ht z hz)
    refine ⟨t, ⟨hat, fun h ↦ ?_⟩, ht⟩
    obtain ⟨d, hd, _, hd'⟩ := heq z hz (G.map (homOfLE haz.le) x) (G.map (homOfLE haz.le) y)
      (by simpa only [G.map_map_apply _ _ (homOfLE hat.le)] using h hat)
    exact (hc hd).2 fun had ↦ by simpa only [G.map_map_apply _ _ (homOfLE had.le)] using hd'
  · intro m ham hm _
    refine h_step m _ _ (by simp only [naturality_apply, hxy]) fun b hmb ↦ ?_
    simpa only [G.map_map_apply _ _ (homOfLE (ham.trans hmb).le)] using
      hm b hmb (ham.trans hmb)

/-- Downward induction, surjective half. Suppose every nonempty chain $`c` has an upper bound $`t`
such that every element of $`G(t)` comes from some $`G(b)` with $`b \in c`, and any two elements
of $`K(b)` ($`b \in c`) with equal images in $`K(t)` already have equal images in some $`K(d)`
with $`d \in c` and $`b \le d`. If every $`y \in K(a)` whose images in $`K(b)` lift along
$`\pi_b` for all $`b > a` itself lifts along {lean}`π.app a`, then every {lean}`π.app a` is
surjective. -/
theorem app_surjective_of_isChain
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        (∀ x₀ : ToType (G.obj t), ∃ b, ∃ hb : b ∈ c, ∃ x, G.map (homOfLE (ht b hb)) x = x₀) ∧
        ∀ b (hb : b ∈ c) (y y' : ToType (K.obj b)),
          K.map (homOfLE (ht b hb)) y = K.map (homOfLE (ht b hb)) y' →
          ∃ d ∈ c, ∃ hbd : b ≤ d, K.map (homOfLE hbd) y = K.map (homOfLE hbd) y')
    (h_step : ∀ (a : α) (y : ToType (K.obj a)),
      (∀ (b : α) (hab : a < b), ∃ x, π.app b x = K.map (homOfLE hab.le) y) →
      ∃ x, π.app a x = y)
    (a : α) : Function.Surjective (π.app a) := by
  refine fun y ↦ h_step a y fun b hab ↦ ?_
  refine strong_decreasing_induction_gt
    (P := fun b ↦ ∀ h : a < b, ∃ x, π.app b x = K.map (homOfLE h.le) y) ?_ ?_ hab hab
  · rintro c hc hch ⟨z, hz⟩
    obtain ⟨t, ht, hsurj, heq⟩ := h_colim c hch ⟨z, hz⟩
    have hat := (hc hz).1.trans_le (ht z hz)
    refine ⟨t, ⟨hat, fun hlift ↦ ?_⟩, ht⟩
    obtain ⟨x₀, hx₀⟩ := hlift hat
    obtain ⟨b, hb, x, rfl⟩ := hsurj x₀
    have hab := (hc hb).1.le
    obtain ⟨d, hd, hbd, h⟩ := heq b hb (π.app b x) (K.map (homOfLE hab) y)
      (by simpa only [naturality_apply, K.map_map_apply _ _ (homOfLE (hab.trans (ht b hb)))]
        using hx₀)
    exact (hc hd).2 fun _ ↦ ⟨G.map (homOfLE hbd) x,
      by simpa only [naturality_apply, K.map_map_apply _ _ (homOfLE (hab.trans hbd))] using h⟩
  · intro m ham hm _
    refine h_step m _ fun b hmb ↦ ?_
    obtain ⟨x, hx⟩ := hm b hmb (ham.trans hmb)
    exact ⟨x, by rw [hx, K.map_map_apply _ _ (homOfLE (ham.trans hmb).le)]⟩

end CategoryTheory.NatTrans
