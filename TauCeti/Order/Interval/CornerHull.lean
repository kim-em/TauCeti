/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Basic
public import TauCeti.Order.Interval.Set.UnorderedInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# Corner hulls of binary operations on intervals

For a binary operation $`op : \alpha \to \beta \to \gamma` and two nonempty closed intervals
$`X = [a, b]` and $`Y = [c, d]`, the _corner hull_ {forward}`TauCeti.cornerHull`
$`\operatorname{op}`, $`X`, $`Y` is the least interval containing the four corner values
$`\operatorname{op}(a, c)`, $`\operatorname{op}(b, c)`, $`\operatorname{op}(b, d)` and
$`\operatorname{op}(a, d)`. It is what endpoint arithmetic computes for the operation
$`\operatorname{op}`.

The corner hull of $`\operatorname{op}` is exactly the image {name}`Set.image2` of
$`\operatorname{op}`, $`X` and $`Y` as soon as each partial map $`(op \cdot y)` and $`(op x \cdot)`
sends the interval onto the closed interval between its values at the two endpoints. The two
inclusions hold under weaker, separate hypotheses: every value lies in the corner hull when the
partial maps send intervals into the intervals between their endpoint values, and the corner hull
consists of values when three edges of the rectangle $`X \times Y` are sent onto the intervals
between their corner values.

## Main definitions

* {forward}`TauCeti.cornerHull` $`\operatorname{op}`, $`X`, $`Y`: the least interval containing the
  four corner values of $`\operatorname{op}` on $`X` and $`Y`.

## Main results

* {forward}`TauCeti.cornerHull_le_iff`: the corner hull is contained in an interval exactly when the
  four corner values are.
* {forward}`TauCeti.cornerHull_pure_pure`: the corner hull of $`\operatorname{op}` on the point
  intervals of $`a` and $`b` is the point interval of $`\operatorname{op}(a, b)`.
* {forward}`TauCeti.image2_subset_cornerHull`, {forward}`TauCeti.cornerHull_subset_image2`: the two
  inclusions between the corner hull and the set of values $`\operatorname{op}(x, y)`.
* {forward}`TauCeti.coe_cornerHull_eq_image2`: the corner hull of $`\operatorname{op}` is the set of
  values $`\operatorname{op}(x, y)` when the partial maps of $`\operatorname{op}` send intervals
  onto intervals between their endpoint values.

## References

* S. M. Rump, _Verification methods: rigorous results using floating-point arithmetic_,
  Acta Numerica 19 (2010), 287–449, equation (5.4), p. 310.
* J.-M. Muller et al., _Handbook of Floating-Point Arithmetic_, 2nd ed., Birkhäuser, 2018,
  Definition 12.2 and equation (12.1), p. 454.
-/

public section

open Set
open scoped Interval

namespace TauCeti

variable {α β γ : Type*}

section Lattice

variable [LE α] [LE β] [Lattice γ]

/-- The least interval containing the four corner values {lean}`op X.fst Y.fst`,
{lean}`op X.snd Y.fst`, {lean}`op X.snd Y.snd` and {lean}`op X.fst Y.snd` of a binary operation
{lean}`op` on two intervals {lean}`X` and {lean}`Y`, listed along the boundary of the rectangle
$`X \times Y`. -/
def cornerHull (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β) :
    NonemptyInterval γ :=
  .pure (op X.fst Y.fst) ⊔ .pure (op X.snd Y.fst) ⊔
    (.pure (op X.snd Y.snd) ⊔ .pure (op X.fst Y.snd))

variable (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β)

/-- The lower endpoint of the corner hull is the infimum of the corner values. -/
@[simp]
theorem cornerHull_fst : (cornerHull op X Y).fst =
    op X.fst Y.fst ⊓ op X.snd Y.fst ⊓ (op X.snd Y.snd ⊓ op X.fst Y.snd) := by
  simp [cornerHull]

/-- The upper endpoint of the corner hull is the supremum of the corner values. -/
@[simp]
theorem cornerHull_snd : (cornerHull op X Y).snd =
    op X.fst Y.fst ⊔ op X.snd Y.fst ⊔ (op X.snd Y.snd ⊔ op X.fst Y.snd) := by
  simp [cornerHull]

/-- A point lies in the corner hull exactly when it lies between the infimum and the supremum of
the corner values. -/
@[simp]
theorem mem_cornerHull_iff {z : γ} : z ∈ cornerHull op X Y ↔
    op X.fst Y.fst ⊓ op X.snd Y.fst ⊓ (op X.snd Y.snd ⊓ op X.fst Y.snd) ≤ z ∧
      z ≤ op X.fst Y.fst ⊔ op X.snd Y.fst ⊔ (op X.snd Y.snd ⊔ op X.fst Y.snd) := by
  rw [NonemptyInterval.mem_def, cornerHull_fst, cornerHull_snd]

/-- The corner hull is the least interval containing the four corner values: it is contained in
an interval {lean}`Z` exactly when all four corner values lie in {lean}`Z`. -/
theorem cornerHull_le_iff {Z : NonemptyInterval γ} : cornerHull op X Y ≤ Z ↔
    op X.fst Y.fst ∈ Z ∧ op X.snd Y.fst ∈ Z ∧ op X.snd Y.snd ∈ Z ∧ op X.fst Y.snd ∈ Z := by
  simp only [NonemptyInterval.le_def, NonemptyInterval.mem_def, cornerHull_fst, cornerHull_snd,
    le_inf_iff, sup_le_iff]
  tauto

end Lattice

section Preorder

variable [Preorder α] [Preorder β]

section Lattice

variable [Lattice γ] (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β)

/-- Every value $`\operatorname{op}(x, y)`, $`x \in X`, $`y \in Y`, lies in the corner hull as soon
as for every $`y \in Y` the map $`(op \cdot y)` sends {lean}`X` into the closed interval between its
values at the endpoints of {lean}`X`, and the maps {lean}`(op X.fst ·)` and {lean}`(op X.snd ·)`
send {lean}`Y` into the closed intervals between their values at the endpoints of {lean}`Y`. -/
theorem image2_subset_cornerHull
    (h : ∀ y ∈ Y, (op · y) '' (X : Set α) ⊆ [[op X.fst y, op X.snd y]])
    (hfst : (op X.fst ·) '' (Y : Set β) ⊆ [[op X.fst Y.fst, op X.fst Y.snd]])
    (hsnd : (op X.snd ·) '' (Y : Set β) ⊆ [[op X.snd Y.fst, op X.snd Y.snd]]) :
    image2 op (X : Set α) Y ⊆ cornerHull op X Y := by
  -- Every value `op x y` lies between `op X.fst y` and `op X.snd y`, which lie between corner
  -- values.
  refine image2_subset_iff.2 fun x hx y hy ↦ ?_
  have hxy := mem_Icc.1 (h y hy (mem_image_of_mem _ hx))
  have h₁ := mem_Icc.1 (hfst (mem_image_of_mem _ hy))
  have h₂ := mem_Icc.1 (hsnd (mem_image_of_mem _ hy))
  rw [SetLike.mem_coe, mem_cornerHull_iff]
  refine ⟨le_trans ?_ ((inf_le_inf h₁.1 h₂.1).trans hxy.1),
    hxy.2.trans ((sup_le_sup h₁.2 h₂.2).trans ?_)⟩ <;> exact le_of_eq (by ac_rfl)

/-- The corner hull of {lean}`op` on two point intervals is the point interval of the value of
{lean}`op`. -/
@[simp]
theorem cornerHull_pure_pure (a : α) (b : β) :
    cornerHull op (NonemptyInterval.pure a) (NonemptyInterval.pure b) =
      NonemptyInterval.pure (op a b) := by
  ext <;> simp

end Lattice

section LinearOrder

variable [LinearOrder γ] (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β)

/-- The corner hull consists of values $`\operatorname{op}(x, y)`, $`x \in X`, $`y \in Y`, as soon
as three edges of the rectangle $`X \times Y` are sent onto the closed intervals between their
corner values: the edge {lean}`(X : Set α) ×ˢ ({Y.fst} : Set β)` by {lean}`(op · Y.fst)`, the edge
{lean}`({X.snd} : Set α) ×ˢ (Y : Set β)` by {lean}`(op X.snd ·)` and the edge
{lean}`(X : Set α) ×ˢ ({Y.snd} : Set β)` by {lean}`(op · Y.snd)`. -/
theorem cornerHull_subset_image2
    (h₁ : [[op X.fst Y.fst, op X.snd Y.fst]] ⊆ (op · Y.fst) '' (X : Set α))
    (h₂ : [[op X.snd Y.fst, op X.snd Y.snd]] ⊆ (op X.snd ·) '' (Y : Set β))
    (h₃ : [[op X.snd Y.snd, op X.fst Y.snd]] ⊆ (op · Y.snd) '' (X : Set α)) :
    (cornerHull op X Y : Set γ) ⊆ image2 op (X : Set α) Y := by
  -- Walk the boundary of the rectangle `X × Y` through the corners `(X.fst, Y.fst)`,
  -- `(X.snd, Y.fst)`, `(X.snd, Y.snd)` and `(X.fst, Y.snd)`: the closed intervals between
  -- consecutive corner values cover the hull, and each is contained in the image of an edge.
  have hY₁ : Y.fst ∈ Y := NonemptyInterval.mem_def.2 ⟨le_rfl, Y.fst_le_snd⟩
  have hY₂ : Y.snd ∈ Y := NonemptyInterval.mem_def.2 ⟨Y.fst_le_snd, le_rfl⟩
  have hX₂ : X.snd ∈ X := NonemptyInterval.mem_def.2 ⟨X.fst_le_snd, le_rfl⟩
  rw [NonemptyInterval.coe_def (cornerHull op X Y), cornerHull_fst, cornerHull_snd]
  refine (uIcc_union_uIcc_union_uIcc _ _ _ _).ge.trans ?_
  exact union_subset (union_subset (h₁.trans (image_subset_image2_left hY₁))
    (h₂.trans (image_subset_image2_right hX₂))) (h₃.trans (image_subset_image2_left hY₂))

/-- The corner hull of {lean}`op` on {lean}`X` and {lean}`Y` is the set of values
$`\operatorname{op}(x, y)`, $`x \in X`, $`y \in Y`, as soon as for every $`y \in Y` the map
$`(op \cdot y)` sends {lean}`X` onto the closed interval between its values at the endpoints of
{lean}`X`, and for every $`x \in X` the map $`(op x \cdot)` sends {lean}`Y` onto the closed interval
between its values at the endpoints of {lean}`Y`. -/
theorem coe_cornerHull_eq_image2
    (h₁ : ∀ y ∈ Y, (op · y) '' (X : Set α) = [[op X.fst y, op X.snd y]])
    (h₂ : ∀ x ∈ X, (op x ·) '' (Y : Set β) = [[op x Y.fst, op x Y.snd]]) :
    (cornerHull op X Y : Set γ) = image2 op (X : Set α) Y := by
  have hX₁ : X.fst ∈ X := NonemptyInterval.mem_def.2 ⟨le_rfl, X.fst_le_snd⟩
  have hX₂ : X.snd ∈ X := NonemptyInterval.mem_def.2 ⟨X.fst_le_snd, le_rfl⟩
  have hY₁ : Y.fst ∈ Y := NonemptyInterval.mem_def.2 ⟨le_rfl, Y.fst_le_snd⟩
  have hY₂ : Y.snd ∈ Y := NonemptyInterval.mem_def.2 ⟨Y.fst_le_snd, le_rfl⟩
  refine (cornerHull_subset_image2 op X Y (h₁ _ hY₁).ge (h₂ _ hX₂).ge ?_).antisymm
    (image2_subset_cornerHull op X Y (fun y hy ↦ (h₁ y hy).le) (h₂ _ hX₁).le (h₂ _ hX₂).le)
  rw [uIcc_comm, h₁ _ hY₂]

end LinearOrder

end Preorder

end TauCeti
