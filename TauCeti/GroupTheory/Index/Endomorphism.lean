/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Index comparisons under injective endomorphisms

Let $`G` be a group, $`H` a subgroup of finite index, and $`f` (a monoid homomorphism from $`G` to
$`G`) an injective endomorphism mapping $`H` into itself. Comparing the two subgroup chains
$`f(H) \le H \le G` and $`f(H) \le f(G) \le G` shows that $`f(H)` has the same index in $`H` as
$`f(G)` has in $`G`: since $`f` is injective, $`[G : f(H)] = [G : H] \cdot [G : f(G)]`, while
$`[G : f(H)] = [H : f(H)] \cdot [G : H]`, and the finite nonzero factor $`[G : H]` cancels.
Equivalently, if $`g` (a monoid homomorphism from $`H` to $`H`) is the restriction of $`f` to $`H`,
the coset spaces $`H / \operatorname{range}(g)` and $`G / \operatorname{range}(f)` have the same
{name}`Nat.card` and one is finite exactly when the other is.

Applied to additive groups, this compares principal quotients and matrix cokernels over a
finite-index subring with those over the ambient ring whenever multiplication or the matrix map is
injective on the ambient module.

## Main results

* {forward}`Subgroup.relIndex_map_eq_index_range`,
  {forward}`AddSubgroup.relIndex_map_eq_index_range`: for an injective endomorphism $`f` stabilizing
  a finite-index subgroup $`H`, $`[H : f(H)] = [G : \operatorname{range}(f)]`.
* {forward}`Subgroup.index_range_eq_of_comp_subtype`,
  {forward}`Subgroup.finite_quotient_range_iff_of_comp_subtype`,
  {forward}`Subgroup.natCard_quotient_range_eq_of_comp_subtype` (and additive forms): comparing the
  range of a restricted endomorphism $`g` (a monoid homomorphism from $`H` to $`H`) with that of
  $`f` (a monoid homomorphism from $`G` to $`G`).
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H : Subgroup G)

/-- *Index invariance under an injective endomorphism.* If {lean}`f : G →* G` is injective and maps
a finite-index subgroup {lean}`H` into itself, then the index of $`f(H)` inside {lean}`H` equals the
index of $`f(G)` inside {lean}`G`. Both are $`0` when the quotients are infinite. -/
@[to_additive
/-- *Index invariance under an injective additive endomorphism.* If `f : G →+ G` is injective and
maps a finite-index additive subgroup `H` into itself, then the index of `f(H)` inside `H` equals
the index of `f(G)` inside `G`. Both are `0` when the quotients are infinite. -/]
theorem relIndex_map_eq_index_range [H.FiniteIndex] {f : G →* G} (hf : Function.Injective f)
    (hH : H.map f ≤ H) : (H.map f).relIndex H = f.range.index := by
  have hmul : (H.map f).relIndex H * H.index = f.range.index * H.index := by
    rw [relIndex_mul_index hH, H.index_map_of_injective hf, mul_comm]
  exact mul_right_cancel₀ H.index_ne_zero hmul

variable {H}

/-- If {lean}`g : H →* H` agrees with {lean}`f : G →* G` along {lean}`H.subtype`, the range of
{lean}`g` is the preimage in {lean}`H` of {lean}`H.map f`. -/
@[to_additive
/-- If `g : H →+ H` agrees with `f : G →+ G` along `H.subtype`, the range of `g` is the preimage in
`H` of `H.map f`. -/]
theorem range_eq_subgroupOf_map {g : H →* H} {f : G →* G}
    (hgf : f.comp H.subtype = H.subtype.comp g) :
    g.range = (H.map f).subgroupOf H := by
  ext y
  have hval (x : H) : f x = g x := DFunLike.congr_fun hgf x
  simp only [MonoidHom.mem_range, mem_subgroupOf, mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, hval x⟩
  · rintro ⟨z, hz, hzy⟩
    exact ⟨⟨z, hz⟩, Subtype.ext ((hval ⟨z, hz⟩).symm.trans hzy)⟩

/-- If an injective endomorphism {lean}`f : G →* G` restricts to {lean}`g : H →* H` on a
finite-index subgroup {lean}`H`, then {lean}`g.range` inside {lean}`H` and {lean}`f.range` inside
{lean}`G` have the same index. -/
@[to_additive
/-- If an injective endomorphism `f : G →+ G` restricts to `g : H →+ H` on a finite-index additive
subgroup `H`, then `g.range` inside `H` and `f.range` inside `G` have the same index. -/]
theorem index_range_eq_of_comp_subtype [H.FiniteIndex] {g : H →* H} {f : G →* G}
    (hf : Function.Injective f) (hgf : f.comp H.subtype = H.subtype.comp g) :
    g.range.index = f.range.index := by
  have hmap : H.map f ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    have hval : f x = g ⟨x, hx⟩ := DFunLike.congr_fun hgf ⟨x, hx⟩
    exact hval ▸ (g ⟨x, hx⟩).property
  rw [range_eq_subgroupOf_map hgf, ← relIndex, H.relIndex_map_eq_index_range hf hmap]

/-- Under an injective endomorphism {lean}`f` restricting to {lean}`g` on a finite-index subgroup
{lean}`H`, {lean}`g.range` has finite index in {lean}`H` if and only if {lean}`f.range` has finite
index in {lean}`G`. -/
@[to_additive
/-- Under an injective endomorphism `f` restricting to `g` on a finite-index additive subgroup `H`,
`g.range` has finite index in `H` if and only if `f.range` has finite index in `G`. -/]
theorem finiteIndex_range_iff_of_comp_subtype [H.FiniteIndex] {g : H →* H} {f : G →* G}
    (hf : Function.Injective f) (hgf : f.comp H.subtype = H.subtype.comp g) :
    g.range.FiniteIndex ↔ f.range.FiniteIndex := by
  rw [finiteIndex_iff, finiteIndex_iff, index_range_eq_of_comp_subtype hf hgf]

/-- Under an injective endomorphism {lean}`f` restricting to {lean}`g` on a finite-index subgroup
{lean}`H`, the coset space {lean}`H ⧸ g.range` is finite if and only if {lean}`G ⧸ f.range` is
finite. -/
@[to_additive
/-- Under an injective endomorphism `f` restricting to `g` on a finite-index additive subgroup `H`,
the quotient `H ⧸ g.range` is finite if and only if `G ⧸ f.range` is finite. -/]
theorem finite_quotient_range_iff_of_comp_subtype [H.FiniteIndex] {g : H →* H} {f : G →* G}
    (hf : Function.Injective f) (hgf : f.comp H.subtype = H.subtype.comp g) :
    Finite (H ⧸ g.range) ↔ Finite (G ⧸ f.range) := by
  rw [← finiteIndex_iff_finite_quotient, ← finiteIndex_iff_finite_quotient,
    finiteIndex_range_iff_of_comp_subtype hf hgf]

/-- Under an injective endomorphism {lean}`f` restricting to {lean}`g` on a finite-index subgroup
{lean}`H`, the coset spaces {lean}`H ⧸ g.range` and {lean}`G ⧸ f.range` have the same cardinality
($`0` when infinite). -/
@[to_additive
/-- Under an injective endomorphism `f` restricting to `g` on a finite-index additive subgroup `H`,
the quotients `H ⧸ g.range` and `G ⧸ f.range` have the same cardinality (`0` when infinite). -/]
theorem natCard_quotient_range_eq_of_comp_subtype [H.FiniteIndex] {g : H →* H} {f : G →* G}
    (hf : Function.Injective f) (hgf : f.comp H.subtype = H.subtype.comp g) :
    Nat.card (H ⧸ g.range) = Nat.card (G ⧸ f.range) := by
  simpa only [index] using index_range_eq_of_comp_subtype hf hgf

end Subgroup
