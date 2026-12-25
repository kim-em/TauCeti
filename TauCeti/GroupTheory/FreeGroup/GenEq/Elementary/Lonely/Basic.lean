/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.GenEq.DeleteItems
public import TauCeti.GroupTheory.FreeGroup.GenEq.Surgery
public import TauCeti.GroupTheory.FreeGroup.GenEq.Tied
import TauCeti.Algebra.Group.Basic
import TauCeti.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Fin.VecNotation
import scripts.DocRoles

set_option doc.verso true

/-!
# Removal of a lonely base

In the removal of a _lonely_ base $`\mu` of a generalised equation $`\Omega`
(Kharlampovich–Myasnikov, §5.1, ET4), no other variable base contains an item of $`\mu` and every
boundary inside $`\mu` is $`\mu`-tied. Write $`b(i)` for the boundary chosen by
{name}`TauCeti.GenEq.tiedBoundary` for $`i`. In a formally consistent $`\Omega`, the ties match the
items of $`\mu` with consecutive nonempty segments of $`\Delta(\mu)`. Without formal consistency two
end-points can be tied to the same boundary, giving an empty segment. For an item carrying a
constant base, {forward}`TauCeti.GenEq.IsLonely` requires the two tied boundaries to be adjacent, so
the segment consists of one item.

ET4 removes the bases $`\mu` and $`\Delta(\mu)` together with the section $`\sigma(\mu)` and its
items. It moves each constant base of an item of $`\mu` to the matching item of $`\Delta(\mu)`, with
the same letter when $`\varepsilon(\mu) = \varepsilon(\Delta\mu)` and with the inverse letter
otherwise.

The _matched word_ of an item $`h_k` of $`\mu` ({name}`TauCeti.GenEq.tiedSegment`) is the word of
the segment of $`\Delta(\mu)` between the boundaries $`b(k)` and $`b(k + 1)`, taken from the smaller
to the larger one and inverted when $`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`.

Suppose $`\Omega` is formally consistent. The equations of $`\mu` and $`\Delta(\mu)` identify $`h_k`
with its matched word, which is $`h[b(k), b(k + 1)]` when
$`\varepsilon(\mu) = \varepsilon(\Delta\mu)` and the formal inverse $`h[b(k + 1), b(k)]^{-1}`
otherwise. Write $`\Omega'` for {name}`TauCeti.GenEq.removeLonely` applied to $`\Omega`, $`\mu` and
$`h`. The substitution $`\pi` sending each item of $`\mu` to its matched word and every other item
to itself maps the points of $`\Omega'^*` bijectively onto the points of $`\Omega^*` in every
$`F(A)`-group ({forward}`TauCeti.GenEq.bijOn_wordMap_removeLonely`). Thus it induces an
$`F(A)`-isomorphism $`F_{R(\Omega)} \to F_{R(\Omega')}` ({forward}`TauCeti.GenEq.removeLonelyHom`,
{forward}`TauCeti.GenEq.removeLonelyHom_bijective`).

Under a solution, the boundaries tied to the two end-points of a constant item are adjacent
({name}`TauCeti.GenEq.Solution.adjacent_of_mem_constBases`). So the last condition of
{forward}`TauCeti.GenEq.IsLonely`, which the source does not state, holds as soon as $`\Omega` has a
solution ({forward}`TauCeti.GenEq.Solution.isLonely`).

The source deletes "the boundaries $`\alpha(\mu) + 1, \ldots, \beta(\mu) - 1`", which would leave
one free item in place of $`\sigma(\mu)`, gives $`\pi` only for the items after the first, with a
misprinted last index and without the inverse, and keeps the letter of a moved constant base. With
one item left, $`\pi` is not surjective; the uses of ET4 in the source remove the whole section
$`\sigma(\mu)`, as is done here. We also require $`\Delta(\mu) \ne \mu`: a base which is its own
dual has no segment of another base to which its items could be sent. Finally the source moves a
constant base of an item of $`\mu` to the matching place of $`\Delta(\mu)` without asking that this
place be a single item; formal consistency guarantees it only for items strictly inside $`\mu`, so
it is part of {forward}`TauCeti.GenEq.IsLonely`.

The transfer of solutions along ET4 is developed in
{module -checked}`TauCeti.GroupTheory.FreeGroup.GenEq.Elementary.Lonely.Solution`.

## Main definitions

* {forward}`TauCeti.GenEq.IsLonely`: a lonely base.
* {forward}`TauCeti.GenEq.dualItem` selects the item starting at the minimum of the two assigned
  boundaries ({forward}`TauCeti.GenEq.val_dualItem`). If both are the last boundary, it returns the
  original item ({forward}`TauCeti.GenEq.dualItem_of_not_lt`).
* {forward}`TauCeti.GenEq.moveConstBases` moves the constant bases of $`\mu` to the items selected
  this way.
* {forward}`TauCeti.GenEq.removeLonely`: the generalised equation obtained by removing a lonely
  base.
* {forward}`TauCeti.GenEq.removeLonelyWord`: the substitution $`\pi` of the items.
* {forward}`TauCeti.GenEq.removeLonelyHom`: the $`F(A)`-homomorphism
  $`F_{R(\Omega)} \to F_{R(\Omega')}` it induces.

## Main results

* {forward}`TauCeti.GenEq.Solution.isLonely`: if $`\Omega` has a solution, the source's conditions
  for ET4 together with $`\Delta(\mu) \ne \mu` imply that $`\mu` is lonely.
* {forward}`TauCeti.GenEq.equations_subset_union_moveConstBases`,
  {forward}`TauCeti.GenEq.equations_moveConstBases_subset_union`: moving constant bases changes only
  the coefficient equations of the moved bases.
* {forward}`TauCeti.GenEq.mapsTo_wordMap_removeLonely`,
  {forward}`TauCeti.GenEq.bijOn_wordMap_removeLonely`: if $`\Omega` is formally consistent, $`\pi`
  maps the points of $`\Omega'^*` bijectively onto the points of $`\Omega^*`, in every
  $`F(A)`-group; the inverse restricts a point to the items outside $`\mu`
  ({forward}`TauCeti.GenEq.mem_V_moveConstBases`, {forward}`TauCeti.GenEq.comp_mem_V_removeLonely`,
  {forward}`TauCeti.GenEq.wordMap_removeLonelyWord_comp`).
* {forward}`TauCeti.GenEq.removeLonelyHom_bijective`: if $`\Omega` is formally consistent, $`\pi`
  induces an $`F(A)`-isomorphism of coordinate groups.

The examples at the end of the file treat the equation $`h_0 = h_1`: removing its lonely base leaves
one item without equations, whose coordinate group is not that of a point. They also show that
formal consistency does not imply the condition on constant items in
{forward}`TauCeti.GenEq.IsLonely`.

## References

* O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra 290
  (2005), §5.1, ET4.
* O. Kharlampovich, A. Myasnikov, _Effective JSJ decompositions_, Contemp. Math. 378 (2005),
  §5.1, ET4.
-/

public section

namespace TauCeti

namespace GenEq

open GroupAlgGeom

variable {A : Type*} (Ω : GenEq A)

/-- A variable base {lean}`μ` is lonely (ET4) when it is not its own dual, no other variable base
contains an item of {lean}`μ`, every boundary inside {lean}`μ` is {lean}`μ`-tied, and the two
end-points of every item of {lean}`μ` carrying a constant base are tied to adjacent boundaries, so
that the item is matched with a single item of $`\Delta(\mu)`. For an item strictly inside {lean}`μ`
the last condition is part of formal consistency; for the first and the last item of {lean}`μ` it is
not. -/
structure IsLonely (μ : Fin Ω.numBases) : Prop where
  dual_ne : Ω.dual μ ≠ μ
  disjoint : ∀ ν, ν ≠ μ → Disjoint (Ω.baseItems ν) (Ω.baseItems μ)
  tied : ∀ p, Ω.Crosses p μ → ∃ q, (p, μ, q) ∈ Ω.connections
  adjacent_of_mem_constBases : ∀ b ∈ Ω.constBases, b.1 ∈ Ω.baseItems μ → ∀ q q',
    Ω.IsTiedTo μ b.1.castSucc q → Ω.IsTiedTo μ b.1.succ q' →
      (q : ℕ) + 1 = q' ∨ (q' : ℕ) + 1 = q

/-- Loneliness as a conjunction of its four conditions. -/
theorem isLonely_iff {μ : Fin Ω.numBases} : Ω.IsLonely μ ↔ Ω.dual μ ≠ μ ∧
    (∀ ν, ν ≠ μ → Disjoint (Ω.baseItems ν) (Ω.baseItems μ)) ∧
      (∀ p, Ω.Crosses p μ → ∃ q, (p, μ, q) ∈ Ω.connections) ∧
      ∀ b ∈ Ω.constBases, b.1 ∈ Ω.baseItems μ → ∀ q q',
        Ω.IsTiedTo μ b.1.castSucc q → Ω.IsTiedTo μ b.1.succ q' →
          (q : ℕ) + 1 = q' ∨ (q' : ℕ) + 1 = q :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

variable {Ω} in
/-- If {lean}`Ω` has a solution, a base which is not its own dual, meets no other variable base and
has all its inner boundaries tied is lonely: a constant item of it carries a word of one letter, so
it is matched with a single item of the dual base
({name}`TauCeti.GenEq.Solution.adjacent_of_mem_constBases`). -/
theorem Solution.isLonely (U : Ω.Solution) {μ : Fin Ω.numBases} (hd : Ω.dual μ ≠ μ)
    (hdisj : ∀ ν, ν ≠ μ → Disjoint (Ω.baseItems ν) (Ω.baseItems μ))
    (ht : ∀ p, Ω.Crosses p μ → ∃ q, (p, μ, q) ∈ Ω.connections) : Ω.IsLonely μ where
  dual_ne := hd
  disjoint := hdisj
  tied := ht
  adjacent_of_mem_constBases _ hb _ _ _ hq hq' := U.adjacent_of_mem_constBases hb hq hq'

/-! ### Ties at the boundaries of a lonely base -/

section Ties

variable {Ω} {μ : Fin Ω.numBases} (h : Ω.IsLonely μ)

include h

/-- Every boundary of a lonely base is tied: the inner boundaries by boundary connections, the
end-points to the corresponding end-points of the dual base. -/
theorem IsLonely.isTiedTo_tiedBoundary {p : Fin (Ω.numItems + 1)} (h₁ : Ω.left μ ≤ p)
    (h₂ : p ≤ Ω.right μ) : Ω.IsTiedTo μ p (Ω.tiedBoundary μ p) := by
  rcases h₁.eq_or_lt with rfl | h₁
  · exact isTiedTo_left.isTiedTo_tiedBoundary
  rcases h₂.eq_or_lt with rfl | h₂
  · exact isTiedTo_right.isTiedTo_tiedBoundary
  obtain ⟨q, hq⟩ := h.tied p (Ω.crosses_iff.2 ⟨h₁, h₂⟩)
  exact (isTiedTo_of_mem_connections hq).isTiedTo_tiedBoundary

variable {k : Fin Ω.numItems}

/-- The left end-point of an item of a lonely base {lean}`μ` is tied. -/
theorem IsLonely.isTiedTo_castSucc (hk : k ∈ Ω.baseItems μ) :
    Ω.IsTiedTo μ k.castSucc (Ω.tiedBoundary μ k.castSucc) :=
  h.isTiedTo_tiedBoundary (left_le_castSucc_of_mem_baseItems hk)
    (k.castSucc_lt_succ.le.trans (succ_le_right_of_mem_baseItems hk))

/-- The right end-point of an item of a lonely base {lean}`μ` is tied. -/
theorem IsLonely.isTiedTo_succ (hk : k ∈ Ω.baseItems μ) :
    Ω.IsTiedTo μ k.succ (Ω.tiedBoundary μ k.succ) :=
  h.isTiedTo_tiedBoundary ((left_le_castSucc_of_mem_baseItems hk).trans k.castSucc_lt_succ.le)
    (succ_le_right_of_mem_baseItems hk)

end Ties

/-! ### Moving the constant bases -/

section MoveConstBases

variable (μ : Fin Ω.numBases)

/-- The item starting at the minimum of the boundaries assigned by {lean}`Ω.tiedBoundary μ` to the
end-points of {lean}`k`. If that minimum is the last boundary, return {lean}`k` instead.

When both end-points are tied, the minimum lies strictly before the end of $`\Delta(\mu)`
({name}`TauCeti.GenEq.min_tiedBoundary_lt_right_dual`). For a nonempty matched segment, this selects
its first item in increasing boundary order. If the tied boundaries coincide, the segment is
empty and this selects the item starting at their common boundary. -/
def dualItem (k : Fin Ω.numItems) : Fin Ω.numItems :=
  if h : min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) < Ω.numItems then
    ⟨min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ), h⟩
  else k

section DualItem

variable {Ω μ} {k : Fin Ω.numItems}

/-- When the minimum of the two assigned boundaries starts an item, it is the index of
{lean}`Ω.dualItem μ k`. -/
theorem val_dualItem
    (hlt : min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) < Ω.numItems) :
    (Ω.dualItem μ k : ℕ) = min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) := by
  rw [dualItem, dite_eq_left hlt]

/-- If the minimum of the assigned boundaries is the last boundary, no item starts there and
{lean}`Ω.dualItem μ k` returns {lean}`k`. -/
theorem dualItem_of_not_lt
    (h : ¬ min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ) < Ω.numItems) :
    Ω.dualItem μ k = k :=
  dite_eq_right h

end DualItem

open Classical in
-- Reducible, so that the items, bases and boundary connections of the result are reducibly those
-- of `Ω`.
/-- Move each constant base on an item $`k` of {lean}`μ` to {name}`TauCeti.GenEq.dualItem` of
{lean}`Ω`, {lean}`μ` and $`k`, with the same letter when
$`\varepsilon(\mu) = \varepsilon(\Delta\mu)` and the inverse letter otherwise. -/
noncomputable abbrev moveConstBases : GenEq A :=
  { Ω with
    constBases := Ω.constBases.image fun b =>
      if b.1 ∈ Ω.baseItems μ then
        (Ω.dualItem μ b.1, (b.2.1, if Ω.sign μ = Ω.sign (Ω.dual μ) then b.2.2 else !b.2.2))
      else b }

/-- Moving constant bases keeps the words $`h[i, j]^{\pm 1}`, which only depend on the items. -/
@[simp]
theorem segment_moveConstBases (i j : ℕ) (s : Bool) :
    (Ω.moveConstBases μ).segment i j s = Ω.segment i j s := by
  cases s <;> simp only [segment_false, segment_true]

/-- Moving constant bases keeps the basic equations. -/
@[simp]
theorem basicEquation_moveConstBases (ν : Fin Ω.numBases) :
    (Ω.moveConstBases μ).basicEquation ν = Ω.basicEquation ν :=
  Prod.ext (by simp) (by simp)

/-- Moving constant bases keeps the coefficient equation $`h_k = a` of a pair $`(k, a)`, which only
depends on the pair. -/
@[simp]
theorem coeffEquation_moveConstBases (b : Fin Ω.numItems × (A × Bool)) :
    (Ω.moveConstBases μ).coeffEquation b = Ω.coeffEquation b :=
  Prod.ext (by simp) (by simp)

/-- Moving constant bases keeps the boundary equations. -/
@[simp]
theorem boundaryEquation_moveConstBases
    (c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)) :
    (Ω.moveConstBases μ).boundaryEquation c = Ω.boundaryEquation c := by
  refine Prod.ext (by simp) ?_
  by_cases hs : Ω.sign c.2.1 = Ω.sign (Ω.dual c.2.1) <;>
    simp [boundaryEquation_snd_of_sign_eq, boundaryEquation_snd_of_sign_ne, hs]

/-- The constant bases after moving those of {lean}`μ` are the constant bases of {lean}`Ω` on items
outside {lean}`μ` and the constant bases on items $`k` of {lean}`μ` moved to
{name}`TauCeti.GenEq.dualItem` of {lean}`Ω`, {lean}`μ` and $`k`, with their letter inverted when
$`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`. -/
theorem mem_constBases_moveConstBases {b : Fin Ω.numItems × (A × Bool)} :
    b ∈ (Ω.moveConstBases μ).constBases ↔ (b ∈ Ω.constBases ∧ b.1 ∉ Ω.baseItems μ) ∨
      ∃ b' ∈ Ω.constBases, b'.1 ∈ Ω.baseItems μ ∧ (Ω.dualItem μ b'.1,
        (b'.2.1, if Ω.sign μ = Ω.sign (Ω.dual μ) then b'.2.2 else !b'.2.2)) = b := by
  classical
  grind

/-- A constant base of an item outside {lean}`μ` is not moved. -/
theorem mem_constBases_moveConstBases_of_notMem {b : Fin Ω.numItems × (A × Bool)}
    (hb : b ∈ Ω.constBases) (hk : b.1 ∉ Ω.baseItems μ) : b ∈ (Ω.moveConstBases μ).constBases :=
  (Ω.mem_constBases_moveConstBases μ).2 (.inl ⟨hb, hk⟩)

/-- A constant base of an item $`k` of {lean}`μ` is moved to the item {name}`TauCeti.GenEq.dualItem`
of {lean}`Ω`, {lean}`μ` and $`k`, with its letter inverted when
$`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`. -/
theorem mem_constBases_moveConstBases_of_mem {b : Fin Ω.numItems × (A × Bool)}
    (hb : b ∈ Ω.constBases) (hk : b.1 ∈ Ω.baseItems μ) :
    (Ω.dualItem μ b.1, (b.2.1, if Ω.sign μ = Ω.sign (Ω.dual μ) then b.2.2 else !b.2.2)) ∈
      (Ω.moveConstBases μ).constBases :=
  (Ω.mem_constBases_moveConstBases μ).2 (.inr ⟨b, hb, hk, rfl⟩)

/-- Every equation of {lean}`Ω` is an equation of {lean}`Ω` with the constant bases of {lean}`μ`
moved, or the coefficient equation of a constant base of an item of {lean}`μ`. -/
theorem equations_subset_union_moveConstBases :
    Ω.equations ⊆ (Ω.moveConstBases μ).equations ∪
      Ω.coeffEquation '' {b | b ∈ Ω.constBases ∧ b.1 ∈ Ω.baseItems μ} := by
  refine (Ω.forall_mem_equations (P := (· ∈ _))).2 ⟨fun ν => ?_, fun b hb => ?_, fun c hc => ?_⟩
  · exact Or.inl (basicEquation_moveConstBases Ω μ ν ▸
      (Ω.moveConstBases μ).basicEquation_mem_equations ν)
  · by_cases hk : b.1 ∈ Ω.baseItems μ
    · exact Or.inr ⟨b, ⟨hb, hk⟩, rfl⟩
    · exact Or.inl (coeffEquation_moveConstBases Ω μ b ▸
        (Ω.moveConstBases μ).coeffEquation_mem_equations
          (Ω.mem_constBases_moveConstBases_of_notMem μ hb hk))
  · exact Or.inl (boundaryEquation_moveConstBases Ω μ c ▸
      (Ω.moveConstBases μ).boundaryEquation_mem_equations hc)

/-- Every equation of {lean}`Ω` with the constant bases of {lean}`μ` moved is an equation of
{lean}`Ω`, or the coefficient equation of a moved constant base. -/
theorem equations_moveConstBases_subset_union :
    (Ω.moveConstBases μ).equations ⊆ Ω.equations ∪ Ω.coeffEquation ''
      ((fun b => (Ω.dualItem μ b.1,
        (b.2.1, if Ω.sign μ = Ω.sign (Ω.dual μ) then b.2.2 else !b.2.2))) ''
          {b | b ∈ Ω.constBases ∧ b.1 ∈ Ω.baseItems μ}) := by
  refine ((Ω.moveConstBases μ).forall_mem_equations (P := (· ∈ _))).2
    ⟨fun ν => ?_, fun b hb => ?_, fun c hc => ?_⟩
  · exact Or.inl ((basicEquation_moveConstBases Ω μ ν).symm ▸ Ω.basicEquation_mem_equations ν)
  · rw [coeffEquation_moveConstBases]
    rcases (Ω.mem_constBases_moveConstBases μ).1 hb with ⟨hb, -⟩ | ⟨b', hb', hk, rfl⟩
    · exact Or.inl (Ω.coeffEquation_mem_equations hb)
    · exact Or.inr ⟨_, ⟨b', ⟨hb', hk⟩, rfl⟩, rfl⟩
  · exact Or.inl ((boundaryEquation_moveConstBases Ω μ c).symm ▸
      Ω.boundaryEquation_mem_equations hc)

variable {Ω μ} (h : Ω.IsLonely μ)

include h

/-- For an item of a lonely base {lean}`μ`, the item starting at the minimum of its tied boundaries
lies in $`\Delta(\mu)` and hence outside {lean}`μ`, even when the matched segment is empty. -/
private theorem dualItem_notMem {k : Fin Ω.numItems} (hk : k ∈ Ω.baseItems μ) :
    Ω.dualItem μ k ∉ Ω.baseItems μ := by
  have h₁ := h.isTiedTo_castSucc hk
  have h₂ := h.isTiedTo_succ hk
  have hlt := min_tiedBoundary_lt_right_dual h₁ h₂
  refine Finset.disjoint_left.1 (h.disjoint _ h.dual_ne) (Ω.mem_baseItems.2 ?_)
  rw [val_dualItem (hlt.trans_le (Ω.right (Ω.dual μ)).is_le)]
  exact ⟨left_dual_le_min_tiedBoundary h₁ h₂, hlt⟩

/-- After the constant bases of {lean}`μ` are moved, no constant base lies on an item of {lean}`μ`.
-/
private theorem notMem_baseItems_of_mem_constBases {b : Fin Ω.numItems × (A × Bool)}
    (hb : b ∈ (Ω.moveConstBases μ).constBases) : b.1 ∉ Ω.baseItems μ := by
  rcases (Ω.mem_constBases_moveConstBases μ).1 hb with ⟨-, hk⟩ | ⟨b', -, hk, rfl⟩
  · exact hk
  · exact dualItem_notMem h hk

/-- The two end-points of a constant item of {lean}`μ` are tied to the end-points of a single item:
its matched word is the item {name}`TauCeti.GenEq.dualItem` of {lean}`Ω`, {lean}`μ` and $`k`,
formally inverted when $`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`. -/
private theorem tiedSegment_of_mem_constBases {b : Fin Ω.numItems × (A × Bool)}
    (hb : b ∈ Ω.constBases) (hk : b.1 ∈ Ω.baseItems μ) :
    Ω.tiedSegment μ b.1 =
      [(Sum.inl (Ω.dualItem μ b.1), decide (Ω.sign μ = Ω.sign (Ω.dual μ)))] := by
  have h₁ := h.isTiedTo_castSucc hk
  have h₂ := h.isTiedTo_succ hk
  have hadj := h.adjacent_of_mem_constBases b hb hk _ _ h₁ h₂
  have hmax : max (Ω.tiedBoundary μ b.1.castSucc : ℕ) (Ω.tiedBoundary μ b.1.succ) =
      min (Ω.tiedBoundary μ b.1.castSucc : ℕ) (Ω.tiedBoundary μ b.1.succ) + 1 := by
    lia
  have hlt := (min_tiedBoundary_lt_right_dual h₁ h₂).trans_le (Ω.right (Ω.dual μ)).is_le
  rw [tiedSegment_def, hmax, ← val_dualItem hlt]
  exact Ω.segment_succ _ _

end MoveConstBases

/-! ### Removing the base pair and substituting matched words -/

section Removal

variable {Ω} {μ : Fin Ω.numBases}

/-- After the bases $`\mu, \Delta(\mu)` are removed, no variable base meets the items of a lonely
base {lean}`μ`. -/
theorem IsLonely.disjoint_baseItems_removePair (h : Ω.IsLonely μ)
    (ν : Fin ((Ω.moveConstBases μ).removePair μ).numBases) :
    Disjoint (((Ω.moveConstBases μ).removePair μ).baseItems ν) (Ω.baseItems μ) := by
  have hν : ({μ, Ω.dual μ} : Finset _)ᶜ.orderEmbOfFin rfl ν ≠ μ := fun hν =>
    Finset.mem_compl.1 (Finset.orderEmbOfFin_mem ({μ, Ω.dual μ} : Finset _)ᶜ rfl ν)
      (Finset.mem_insert.2 (Or.inl hν))
  refine Finset.disjoint_left.2 fun k hk => Finset.disjoint_left.1 (h.disjoint _ hν) ?_
  exact Ω.mem_baseItems.2 (((Ω.moveConstBases μ).removePair μ).mem_baseItems.1 hk)

variable (Ω μ) (h : Ω.IsLonely μ)

-- Reducible, so that the items of the result are reducibly those of `Ω` outside `μ`.
/-- Remove a lonely base {lean}`μ` (ET4): move the constant bases of the items of {lean}`μ` to the
matching items of $`\Delta(\mu)`, remove the bases {lean}`μ` and $`\Delta(\mu)` with the connections
through them, and delete the items of {lean}`μ`. -/
noncomputable abbrev removeLonely : GenEq A :=
  ((Ω.moveConstBases μ).removePair μ).deleteItems (Ω.baseItems μ) h.disjoint_baseItems_removePair

/-- The word in the items of {lean}`Ω.removeLonely μ h` to which ET4 sends the item {lean}`k` of
{lean}`Ω`: the segment of $`\Delta(\mu)` between the boundaries tied to the end-points of {lean}`k`,
inverted when $`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`, if {lean}`k` is an item of {lean}`μ`;
the item {lean}`k` itself otherwise. -/
noncomputable def removeLonelyList (k : Fin Ω.numItems) :
    List ((Fin (Ω.removeLonely μ h).numItems ⊕ A) × Bool) :=
  if k ∈ Ω.baseItems μ then
    (Ω.removeLonely μ h).segment
      ((Ω.baseItems μ).collapse
        (min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ)))
      ((Ω.baseItems μ).collapse
        (max (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ)))
      (decide (Ω.sign μ = Ω.sign (Ω.dual μ)))
  else
    (Ω.removeLonely μ h).segment ((Ω.baseItems μ).collapse k)
      ((Ω.baseItems μ).collapse k + 1) true

/-- The substitution $`\pi` of ET4, as a tuple of elements of $`F(A)[h']`. -/
noncomputable def removeLonelyWord (k : Fin Ω.numItems) :
    GX (FreeGroup A) (Fin (Ω.removeLonely μ h).numItems) :=
  EqIneqSystem.toGX _ FreeGroup.of (FreeGroup.mk (Ω.removeLonelyList μ h k))

variable {Ω μ}

/-- An item outside a lonely base is sent by $`\pi` to the corresponding item of the result. -/
theorem removeLonelyList_of_notMem {k : Fin (Ω.baseItems μ)ᶜ.card} :
    Ω.removeLonelyList μ h ((Ω.baseItems μ)ᶜ.orderEmbOfFin rfl k) = [(Sum.inl k, true)] := by
  rw [removeLonelyList, ite_eq_right (Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ rfl k)),
    Finset.collapse_orderEmbOfFin]
  exact (Ω.removeLonely μ h).segment_succ k true

/-- A segment of the result between the renumbered boundaries {lean}`i` and {lean}`j` of
$`\Delta(\mu)`, read in the items of {lean}`Ω`, is the segment of {lean}`Ω` between {lean}`i` and
{lean}`j`: $`\Delta(\mu)` contains no item of {lean}`μ`. -/
theorem restoreWord_segment_removeLonely {i j : ℕ} (hi : (Ω.left (Ω.dual μ) : ℕ) ≤ i)
    (hj : j ≤ Ω.right (Ω.dual μ)) (s : Bool) :
    restoreWord (Ω.baseItems μ) ((Ω.removeLonely μ h).segment ((Ω.baseItems μ).collapse i)
      ((Ω.baseItems μ).collapse j) s) = Ω.segment i j s := by
  have hS : Disjoint (((Ω.moveConstBases μ).removePair μ).sectionItems i j) (Ω.baseItems μ) :=
    (h.disjoint _ h.dual_ne).mono_left fun _ hl => Ω.sectionItems_subset_baseItems hi hj
      (Ω.mem_sectionItems.2 (((Ω.moveConstBases μ).removePair μ).mem_sectionItems.1 hl))
  simpa only [segment_removeBases, segment_moveConstBases] using
    restoreWord_segment_deleteItems h.disjoint_baseItems_removePair hS s

/-- The basic equation of a base {lean}`ν` of the result, read in the items of {lean}`Ω`, is the
basic equation of the base of {lean}`Ω` that {lean}`ν` renumbers. -/
@[simp]
theorem restoreEquation_basicEquation_removeLonely (ν : Fin (Ω.removeLonely μ h).numBases) :
    restoreEquation (Ω.baseItems μ) ((Ω.removeLonely μ h).basicEquation ν) =
      Ω.basicEquation (({μ, Ω.dual μ} : Finset (Fin Ω.numBases))ᶜ.orderEmbOfFin rfl ν) := by
  simp [restoreEquation_basicEquation_deleteItems h.disjoint_baseItems_removePair]

variable {k : Fin Ω.numItems}

/-- An item {lean}`k` of a lonely base {lean}`μ` is sent by $`\pi` to the segment of the result that
replaces the segment of $`\Delta(\mu)` between the boundaries tied to the end-points of {lean}`k`,
formally inverted when $`\varepsilon(\mu) \ne \varepsilon(\Delta\mu)`. -/
theorem removeLonelyList_of_mem (hk : k ∈ Ω.baseItems μ) :
    Ω.removeLonelyList μ h k = (Ω.removeLonely μ h).segment
      ((Ω.baseItems μ).collapse (min (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ)))
      ((Ω.baseItems μ).collapse (max (Ω.tiedBoundary μ k.castSucc : ℕ) (Ω.tiedBoundary μ k.succ)))
      (decide (Ω.sign μ = Ω.sign (Ω.dual μ))) := by
  rw [removeLonelyList, ite_eq_left hk]

/-- An item of a lonely base {lean}`μ` is sent by $`\pi` to its matched word, read in the items of
{lean}`Ω`. -/
theorem restoreWord_removeLonelyList_of_mem (hk : k ∈ Ω.baseItems μ) :
    restoreWord (Ω.baseItems μ) (Ω.removeLonelyList μ h k) = Ω.tiedSegment μ k := by
  rw [removeLonelyList_of_mem h hk, tiedSegment_def]
  exact restoreWord_segment_removeLonely h
    (left_dual_le_min_tiedBoundary (h.isTiedTo_castSucc hk) (h.isTiedTo_succ hk))
    (max_tiedBoundary_le_right_dual (h.isTiedTo_castSucc hk) (h.isTiedTo_succ hk)) _

end Removal

variable {Ω} {μ : Fin Ω.numBases}

/-! ### Evaluating words at an assignment of the items -/

section Eval

variable {H : Type*} [Group H] (ι : FreeGroup A →* H)

/-- The value of a word in the items {lean}`Fin n` and the letters of {lean}`A` at an assignment
{lean}`v` of the items in an $`F(A)`-group. -/
private def evalWord {n : ℕ} (v : Fin n → H) (w : List ((Fin n ⊕ A) × Bool)) : H :=
  FreeGroup.lift (Sum.elim v (ι ∘ FreeGroup.of)) (FreeGroup.mk w)

private theorem evalWord_restoreWord {n : ℕ} (S : Finset (Fin n)) (v : Fin n → H)
    (w : List ((Fin Sᶜ.card ⊕ A) × Bool)) :
    evalWord ι v (restoreWord S w) = evalWord ι (v ∘ Sᶜ.orderEmbOfFin rfl) w := by
  rw [evalWord, evalWord, mk_restoreWord, ← EqIneqSystem.eval_eq_lift,
    EqIneqSystem.eval_map_sumMap, EqIneqSystem.eval_eq_lift]

variable (Ω) in
/-- The value of the prefix $`h[0, i]` at {lean}`v`. -/
private def prefixVal (v : Fin Ω.numItems → H) (i : ℕ) : H :=
  evalWord ι v (Ω.segment 0 i true)

private theorem evalWord_segment_true (v : Fin Ω.numItems → H) {i j : ℕ} (hij : i ≤ j) :
    evalWord ι v (Ω.segment i j true) = (prefixVal Ω ι v i)⁻¹ * prefixVal Ω ι v j := by
  unfold prefixVal evalWord
  rw [Ω.lift_mk_segment_eq_mul _ (Nat.zero_le i) hij, inv_mul_cancel_left]

private theorem evalWord_segment (v : Fin Ω.numItems → H) {i j : ℕ} (hij : i ≤ j) (s : Bool) :
    evalWord ι v (Ω.segment i j s) = cond s ((prefixVal Ω ι v i)⁻¹ * prefixVal Ω ι v j)
      ((prefixVal Ω ι v i)⁻¹ * prefixVal Ω ι v j)⁻¹ := by
  rw [← evalWord_segment_true ι v hij]
  exact Ω.lift_mk_segment _ i j s

/-- The value of an item is the quotient of the values of the prefixes ending at its two
end-points. -/
private theorem apply_eq_prefixVal (v : Fin Ω.numItems → H) (k : Fin Ω.numItems) :
    v k = (prefixVal Ω ι v k)⁻¹ * prefixVal Ω ι v (k + 1) := by
  rw [← evalWord_segment_true ι v (Nat.le_succ _)]
  exact (Ω.lift_mk_segment_add_one (Sum.elim v (ι ∘ FreeGroup.of)) k.isLt).symm

/-! ### The defect of a tie and the equations of the base pair -/

variable (Ω μ) in
/-- The defect of the tie at a boundary {lean}`p` of {lean}`μ`: the value of $`h[0, p]` divided by
the value of $`h[0, b(p)]`. The equations of {lean}`μ` and $`\Delta(\mu)` say that it is constant on
the boundaries of {lean}`μ`. -/
private def tiedDefect (v : Fin Ω.numItems → H) (p : Fin (Ω.numItems + 1)) : H :=
  prefixVal Ω ι v p * (prefixVal Ω ι v (Ω.tiedBoundary μ p))⁻¹

/-- The basic equation of {lean}`μ` holds exactly when the defect of the tie is the same at the two
end-points of {lean}`μ`. -/
private theorem basicEquation_iff (v : Fin Ω.numItems → H) :
    evalWord ι v (Ω.basicEquation μ).1 = evalWord ι v (Ω.basicEquation μ).2 ↔
      tiedDefect Ω μ ι v (Ω.right μ) = tiedDefect Ω μ ι v (Ω.left μ) := by
  rw [basicEquation_fst, basicEquation_snd,
    evalWord_segment ι v (Fin.le_def.1 (Ω.left_lt_right μ).le),
    evalWord_segment ι v (Fin.le_def.1 (Ω.left_lt_right (Ω.dual μ)).le),
    tiedDefect, tiedDefect, tiedBoundary_left, tiedBoundary_right]
  cases Ω.sign μ <;> cases Ω.sign (Ω.dual μ) <;>
    simp [inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv, eq_comm]

/-- If the defect of the tie is constant on the boundaries of {lean}`μ`, the basic equations of
{lean}`μ` and $`\Delta(\mu)` hold. -/
private theorem basicEquation_eq_of_tiedDefect (v : Fin Ω.numItems → H)
    (hC : ∀ p : Fin (Ω.numItems + 1), Ω.left μ ≤ p → p ≤ Ω.right μ →
      tiedDefect Ω μ ι v p = tiedDefect Ω μ ι v (Ω.left μ)) {ν : Fin Ω.numBases}
    (hν : ν ∈ ({μ, Ω.dual μ} : Finset (Fin Ω.numBases))) :
    evalWord ι v (Ω.basicEquation ν).1 = evalWord ι v (Ω.basicEquation ν).2 := by
  have hr := (basicEquation_iff ι v).2 (hC _ (Ω.left_lt_right μ).le le_rfl)
  rcases Finset.mem_insert.1 hν with rfl | hν
  · exact hr
  · rw [Finset.mem_singleton.1 hν, basicEquation_dual]
    exact hr.symm

/-- The boundary equation for the chosen tie at {lean}`p` holds exactly when the defect is the
same at {lean}`p` and at the initial boundary of {lean}`μ`. -/
private theorem boundaryEquation_iff (v : Fin Ω.numItems → H) {p q : Fin (Ω.numItems + 1)}
    (hc : (p, μ, q) ∈ Ω.connections) (hq : Ω.tiedBoundary μ p = q) :
    evalWord ι v (Ω.boundaryEquation (p, μ, q)).1 = evalWord ι v (Ω.boundaryEquation (p, μ, q)).2 ↔
      tiedDefect Ω μ ι v p = tiedDefect Ω μ ι v (Ω.left μ) := by
  obtain ⟨hp₁, -, hq₁, hq₂⟩ := Ω.bounds_of_mem_connections _ hc
  rw [boundaryEquation_fst, evalWord_segment ι v (Fin.le_def.1 hp₁.le)]
  by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ)
  · rw [boundaryEquation_snd_of_sign_eq (c := (p, μ, q)) Ω hs,
      evalWord_segment ι v (Fin.le_def.1 hq₁.le)]
    simp [tiedDefect, hq, hs, inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv]
  · rw [boundaryEquation_snd_of_sign_ne (c := (p, μ, q)) Ω hs,
      evalWord_segment ι v (Fin.le_def.1 hq₂.le)]
    simp [tiedDefect, hq, hs, inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv]

/-- At a point of $`\Omega^*` the defect of the tie is constant on the boundaries of {lean}`μ`. -/
private theorem tiedDefect_eq_of_mem_V (h : Ω.IsLonely μ) {v : Fin Ω.numItems → H}
    (hv : v ∈ V ι Ω.toSystem)
    {p : Fin (Ω.numItems + 1)} (h₁ : Ω.left μ ≤ p) (h₂ : p ≤ Ω.right μ) :
    tiedDefect Ω μ ι v p = tiedDefect Ω μ ι v (Ω.left μ) := by
  rw [mem_V_toSystem_iff] at hv
  rcases h₁.eq_or_lt with rfl | h₁
  · rfl
  rcases h₂.eq_or_lt with rfl | h₂
  · exact (basicEquation_iff ι v).1 (hv _ (Ω.basicEquation_mem_equations μ))
  have hc := (isTiedTo_iff_mem_connections h₁.ne' h₂.ne).1
    (h.isTiedTo_tiedBoundary h₁.le h₂.le)
  exact (boundaryEquation_iff ι v hc rfl).1 (hv _ (Ω.boundaryEquation_mem_equations hc))

variable (hΩ : Ω.IsFormallyConsistent)

include hΩ

/-- If the defect of the tie is constant on the boundaries of {lean}`μ`, the boundary equations of
the connections through {lean}`μ` and $`\Delta(\mu)` hold. -/
private theorem boundaryEquation_eq_of_tiedDefect (v : Fin Ω.numItems → H)
    (hC : ∀ p : Fin (Ω.numItems + 1), Ω.left μ ≤ p → p ≤ Ω.right μ →
      tiedDefect Ω μ ι v p = tiedDefect Ω μ ι v (Ω.left μ))
    {c : Fin (Ω.numItems + 1) × Fin Ω.numBases × Fin (Ω.numItems + 1)} (hc : c ∈ Ω.connections)
    (hν : c.2.1 ∈ ({μ, Ω.dual μ} : Finset (Fin Ω.numBases))) :
    evalWord ι v (Ω.boundaryEquation c).1 = evalWord ι v (Ω.boundaryEquation c).2 := by
  obtain ⟨p, ν, q⟩ := c
  rcases Finset.mem_insert.1 hν with rfl | hν
  · obtain ⟨hp₁, hp₂, -, -⟩ := Ω.bounds_of_mem_connections _ hc
    have hq := hΩ.tiedBoundary_eq (isTiedTo_of_mem_connections hc)
    exact (boundaryEquation_iff ι v hc hq).2 (hC p hp₁.le hp₂.le)
  · obtain rfl := Finset.mem_singleton.1 hν
    have hc' : (q, μ, p) ∈ Ω.connections := by
      simpa [Ω.dual_involutive μ] using Ω.dual_mem_connections _ hc
    obtain ⟨hq₁, hq₂, hp₁, hp₂⟩ := Ω.bounds_of_mem_connections _ hc'
    have hb := basicEquation_eq_of_tiedDefect ι v hC (Finset.mem_insert_self _ _)
    have hp := hΩ.tiedBoundary_eq (isTiedTo_of_mem_connections hc')
    exact (Ω.lift_mk_boundaryEquation_dual_iff _ hq₁.le hq₂.le hp₁.le hp₂.le hb).2
      ((boundaryEquation_iff ι v hc' hp).2 (hC q hq₁.le hq₂.le))

/-! ### Matched item values and constancy of the defect -/

variable (h : Ω.IsLonely μ)

include h

private theorem evalWord_tiedSegment (v : Fin Ω.numItems → H) {k : Fin Ω.numItems}
    (hk : k ∈ Ω.baseItems μ) : evalWord ι v (Ω.tiedSegment μ k) =
      (prefixVal Ω ι v (Ω.tiedBoundary μ k.castSucc))⁻¹ *
        prefixVal Ω ι v (Ω.tiedBoundary μ k.succ) := by
  have h₁ := h.isTiedTo_castSucc hk
  have h₂ := h.isTiedTo_succ hk
  by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ)
  · rw [hΩ.tiedSegment_of_sign_eq h₁ h₂ hs, evalWord_segment ι v
      (Fin.lt_def.1 (hΩ.tiedBoundary_castSucc_lt_succ_of_sign_eq h₁ h₂ hs)).le]
    simp
  · rw [hΩ.tiedSegment_of_sign_ne h₁ h₂ hs, evalWord_segment ι v
      (Fin.lt_def.1 (hΩ.tiedBoundary_succ_lt_castSucc_of_sign_ne h₁ h₂ hs)).le]
    simp

/-- An item of {lean}`μ` takes the value of its matched word exactly when the defect of the tie is
the same at its two end-points. -/
private theorem eq_evalWord_tiedSegment_iff (v : Fin Ω.numItems → H) {k : Fin Ω.numItems}
    (hk : k ∈ Ω.baseItems μ) : v k = evalWord ι v (Ω.tiedSegment μ k) ↔
      tiedDefect Ω μ ι v k.succ = tiedDefect Ω μ ι v k.castSucc := by
  rw [evalWord_tiedSegment ι hΩ h v hk, apply_eq_prefixVal ι v k,
    inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv]
  rfl

/-- Matching the item values is equivalent to constancy of the defect on the whole base. -/
private theorem forall_eq_evalWord_tiedSegment_iff (v : Fin Ω.numItems → H) :
    (∀ k ∈ Ω.baseItems μ, v k = evalWord ι v (Ω.tiedSegment μ k)) ↔
      ∀ p : Fin (Ω.numItems + 1), Ω.left μ ≤ p → p ≤ Ω.right μ →
        tiedDefect Ω μ ι v p = tiedDefect Ω μ ι v (Ω.left μ) := by
  constructor
  · intro hI
    exact base_induction rfl fun k hk ih =>
      ((eq_evalWord_tiedSegment_iff ι hΩ h v hk).1 (hI k hk)).trans ih
  · intro hC k hk
    have h₁ := left_le_castSucc_of_mem_baseItems hk
    have h₂ := succ_le_right_of_mem_baseItems hk
    exact (eq_evalWord_tiedSegment_iff ι hΩ h v hk).2 <|
      (hC _ (h₁.trans k.castSucc_lt_succ.le) h₂).trans
        (hC _ h₁ (k.castSucc_lt_succ.le.trans h₂)).symm

/-- At a point of $`\Omega^*` every item of {lean}`μ` takes the value of its matched word. -/
private theorem eq_evalWord_tiedSegment_of_mem_V {v : Fin Ω.numItems → H}
    (hv : v ∈ V ι Ω.toSystem) {k : Fin Ω.numItems} (hk : k ∈ Ω.baseItems μ) :
    v k = evalWord ι v (Ω.tiedSegment μ k) :=
  (forall_eq_evalWord_tiedSegment_iff ι hΩ h v).2 (fun _ => tiedDefect_eq_of_mem_V ι h hv) k hk

end Eval

/-! ### The substitution $`\pi` -/

section Substitution

variable (h : Ω.IsLonely μ) {H : Type*} [Group H] (ι : FreeGroup A →* H)

include h in
/-- When a constant item takes the value of its matched word, its coefficient equation holds
exactly when the coefficient equation of the moved constant base holds. -/
private theorem coeffEquation_eq_iff (v : Fin Ω.numItems → H)
    {b : Fin Ω.numItems × (A × Bool)} (hb : b ∈ Ω.constBases) (hk : b.1 ∈ Ω.baseItems μ)
    (hI : v b.1 = evalWord ι v (Ω.tiedSegment μ b.1)) :
    evalWord ι v (Ω.coeffEquation b).1 = evalWord ι v (Ω.coeffEquation b).2 ↔
      evalWord ι v (Ω.coeffEquation (Ω.dualItem μ b.1,
        (b.2.1, if Ω.sign μ = Ω.sign (Ω.dual μ) then b.2.2 else !b.2.2))).1 =
      evalWord ι v (Ω.coeffEquation (Ω.dualItem μ b.1,
        (b.2.1, if Ω.sign μ = Ω.sign (Ω.dual μ) then b.2.2 else !b.2.2))).2 := by
  simp only [evalWord, coeffEquation_fst, coeffEquation_snd, FreeGroup.lift_mk_singleton,
    Bool.cond_true, Sum.elim_inl, Sum.elim_inr]
  rw [hI, tiedSegment_of_mem_constBases h hb hk, evalWord, FreeGroup.lift_mk_singleton,
    Sum.elim_inl]
  by_cases hs : Ω.sign μ = Ω.sign (Ω.dual μ) <;> cases b.2.2 <;> simp [hs, inv_eq_iff_eq_inv]

/-- At an assignment {lean}`v` of the items of the result in an $`F(A)`-group, $`\pi` sends the item
{lean}`k` of {lean}`Ω` to the value of the word {lean}`Ω.removeLonelyList μ h k` at {lean}`v`. -/
theorem wordMap_removeLonelyWord_apply (v : Fin (Ω.removeLonely μ h).numItems → H)
    (k : Fin Ω.numItems) : wordMap ι (Ω.removeLonelyWord μ h) v k =
      FreeGroup.lift (Sum.elim v (ι ∘ FreeGroup.of)) (FreeGroup.mk (Ω.removeLonelyList μ h k)) := by
  rw [wordMap_apply, removeLonelyWord, EqIneqSystem.eval_toGX, EqIneqSystem.eval_eq_lift]

/-- $`\pi` sends an item outside {lean}`μ` to the corresponding item of the result. -/
theorem wordMap_removeLonelyWord_orderEmbOfFin (v : Fin (Ω.removeLonely μ h).numItems → H)
    (j : Fin (Ω.baseItems μ)ᶜ.card) :
    wordMap ι (Ω.removeLonelyWord μ h) v ((Ω.baseItems μ)ᶜ.orderEmbOfFin rfl j) = v j := by
  rw [wordMap_removeLonelyWord_apply, removeLonelyList_of_notMem, FreeGroup.lift_mk_singleton]
  rfl

private theorem wordMap_removeLonelyWord_comp_of_mem (v : Fin Ω.numItems → H) {k : Fin Ω.numItems}
    (hk : k ∈ Ω.baseItems μ) :
    wordMap ι (Ω.removeLonelyWord μ h) (v ∘ (Ω.baseItems μ)ᶜ.orderEmbOfFin rfl) k =
      evalWord ι v (Ω.tiedSegment μ k) := by
  rw [wordMap_removeLonelyWord_apply, ← evalWord, ← evalWord_restoreWord,
    restoreWord_removeLonelyList_of_mem h hk]

private theorem wordMap_removeLonelyWord_comp_of_notMem (v : Fin Ω.numItems → H)
    {k : Fin Ω.numItems} (hk : k ∉ Ω.baseItems μ) :
    wordMap ι (Ω.removeLonelyWord μ h) (v ∘ (Ω.baseItems μ)ᶜ.orderEmbOfFin rfl) k = v k := by
  have := wordMap_removeLonelyWord_orderEmbOfFin h ι (v ∘ (Ω.baseItems μ)ᶜ.orderEmbOfFin rfl)
    ⟨(Ω.baseItems μ).collapse k, Finset.collapse_lt_card hk⟩
  simpa only [Function.comp_apply, Finset.orderEmbOfFin_collapse hk] using this

/-- Restricting an assignment of the items of {lean}`Ω` to the items outside {lean}`μ` gives a point
of $`\Omega'^*` exactly when the equations of {lean}`Ω` without $`\mu, \Delta(\mu)` and with the
constant bases moved hold. -/
private theorem comp_mem_V_iff (v : Fin Ω.numItems → H) :
    v ∘ (Ω.baseItems μ)ᶜ.orderEmbOfFin rfl ∈ V ι (Ω.removeLonely μ h).toSystem ↔
      ∀ e ∈ ((Ω.moveConstBases μ).removePair μ).equations,
        evalWord ι v e.1 = evalWord ι v e.2 := by
  rw [mem_V_toSystem_iff]
  constructor
  · intro hv e he
    rcases equations_subset_union_deleteItems h.disjoint_baseItems_removePair he with
      ⟨e', he', rfl⟩ | ⟨b, ⟨hb, hk⟩, rfl⟩
    · simp only [restoreEquation_fst, restoreEquation_snd, evalWord_restoreWord]
      exact hv e' he'
    · exact absurd hk (notMem_baseItems_of_mem_constBases h hb)
  · intro hv e' he'
    have := hv _ (image_equations_deleteItems_subset h.disjoint_baseItems_removePair ⟨e', he', rfl⟩)
    simp only [restoreEquation_fst, restoreEquation_snd, evalWord_restoreWord] at this
    exact this

end Substitution

/-! ### The bijection on group solutions -/

section GroupSolutions

variable (h : Ω.IsLonely μ) (hΩ : Ω.IsFormallyConsistent)
variable {H : Type*} [Group H] (ι : FreeGroup A →* H)

include h hΩ

/-- *ET4 on group solutions.* If {lean}`Ω` is formally consistent, the substitution $`\pi` maps the
points of $`\Omega'^*` to points of $`\Omega^*` in every $`F(A)`-group, where $`\Omega'` is
{lean}`Ω` with a lonely base removed. -/
theorem mapsTo_wordMap_removeLonely :
    Set.MapsTo (wordMap ι (Ω.removeLonelyWord μ h)) (V ι (Ω.removeLonely μ h).toSystem)
      (V ι Ω.toSystem) := by
  intro v' hv'
  set v := wordMap ι (Ω.removeLonelyWord μ h) v'
  have hcomp : v ∘ (Ω.baseItems μ)ᶜ.orderEmbOfFin rfl = v' :=
    funext (wordMap_removeLonelyWord_orderEmbOfFin h ι v')
  -- The items of `μ` take the values of their matched words, by definition of `π`.
  have hI : ∀ k ∈ Ω.baseItems μ, v k = evalWord ι v (Ω.tiedSegment μ k) := fun k hk => by
    have := wordMap_removeLonelyWord_comp_of_mem h ι v hk
    rwa [hcomp] at this
  have hC := (forall_eq_evalWord_tiedSegment_iff ι hΩ h v).1 hI
  have hv := (comp_mem_V_iff h ι v).1 (hcomp ▸ hv')
  refine Ω.mem_V_toSystem_iff.2 fun e he => ?_
  rcases Ω.equations_subset_union_moveConstBases μ he with he | ⟨b, ⟨hb, hk⟩, rfl⟩
  · rcases equations_subset_union_removeBases _ he with he | ⟨ν, hν, rfl⟩ | ⟨c, ⟨hc, hν⟩, rfl⟩
    · exact hv e he
    · rw [basicEquation_moveConstBases]
      exact basicEquation_eq_of_tiedDefect ι v hC hν
    · rw [boundaryEquation_moveConstBases]
      exact boundaryEquation_eq_of_tiedDefect ι hΩ v hC hc hν
  · refine (coeffEquation_eq_iff h ι v hb hk (hI _ hk)).2 ?_
    simpa only [coeffEquation_removeBases, coeffEquation_moveConstBases] using
      hv _ (((Ω.moveConstBases μ).removePair μ).coeffEquation_mem_equations
        (Ω.mem_constBases_moveConstBases_of_mem μ hb hk))

section Restrict

variable {ι} {v : Fin Ω.numItems → H}

/-- If {lean}`Ω` is formally consistent, a point of $`\Omega^*` in an $`F(A)`-group remains a point
after the constant bases of the items of the lonely base {lean}`μ` are moved to the matching items
of $`\Delta(\mu)`. -/
theorem mem_V_moveConstBases (hv : v ∈ V ι Ω.toSystem) :
    v ∈ V ι (Ω.moveConstBases μ).toSystem := by
  have hI := fun k (hk : k ∈ Ω.baseItems μ) => eq_evalWord_tiedSegment_of_mem_V ι hΩ h hv hk
  rw [mem_V_toSystem_iff] at hv ⊢
  intro e he
  rcases Ω.equations_moveConstBases_subset_union μ he with he | ⟨_, ⟨b, ⟨hb, hk⟩, rfl⟩, rfl⟩
  · exact hv e he
  · exact (coeffEquation_eq_iff h ι v hb hk (hI _ hk)).1 (hv _ (Ω.coeffEquation_mem_equations hb))

/-- If {lean}`Ω` is formally consistent, the restriction of a point of $`\Omega^*` in an
$`F(A)`-group to the items outside {lean}`μ` is a point of $`\Omega'^*`, where $`\Omega'` is
{lean}`Ω` with a lonely base removed. -/
theorem comp_mem_V_removeLonely (hv : v ∈ V ι Ω.toSystem) :
    v ∘ (Ω.baseItems μ)ᶜ.orderEmbOfFin rfl ∈ V ι (Ω.removeLonely μ h).toSystem :=
  (comp_mem_V_iff h ι v).2 fun e he => (mem_V_toSystem_iff _).1
    (V_toSystem_subset_removeBases _ ι (mem_V_moveConstBases h hΩ hv)) e he

/-- If {lean}`Ω` is formally consistent, $`\pi` sends the restriction of a point of $`\Omega^*` in
an $`F(A)`-group to the items outside the lonely base {lean}`μ` back to the point. -/
theorem wordMap_removeLonelyWord_comp (hv : v ∈ V ι Ω.toSystem) :
    wordMap ι (Ω.removeLonelyWord μ h) (v ∘ (Ω.baseItems μ)ᶜ.orderEmbOfFin rfl) = v := by
  funext k
  by_cases hk : k ∈ Ω.baseItems μ
  · rw [wordMap_removeLonelyWord_comp_of_mem h ι v hk,
      ← eq_evalWord_tiedSegment_of_mem_V ι hΩ h hv hk]
  · exact wordMap_removeLonelyWord_comp_of_notMem h ι v hk

end Restrict

/-- *ET4 on group solutions.* If {lean}`Ω` is formally consistent, every point of $`\Omega^*` in an
$`F(A)`-group is the image under $`\pi` of exactly one point of $`\Omega'^*`, where $`\Omega'` is
{lean}`Ω` with a lonely base removed. -/
theorem bijOn_wordMap_removeLonely :
    Set.BijOn (wordMap ι (Ω.removeLonelyWord μ h)) (V ι (Ω.removeLonely μ h).toSystem)
      (V ι Ω.toSystem) := by
  refine ⟨mapsTo_wordMap_removeLonely h hΩ ι, fun v₁ _ v₂ _ he => funext fun j => ?_,
    fun v hv => ⟨_, comp_mem_V_removeLonely h hΩ hv, wordMap_removeLonelyWord_comp h hΩ hv⟩⟩
  rw [← wordMap_removeLonelyWord_orderEmbOfFin h ι v₁ j, he,
    wordMap_removeLonelyWord_orderEmbOfFin]

end GroupSolutions

/-! ### The induced isomorphism of coordinate groups -/

open Monoid.Coprod

section CoordinateGroups

variable (h : Ω.IsLonely μ) (hΩ : Ω.IsFormallyConsistent)

/-- *ET4 on coordinate groups.* The $`F(A)`-homomorphism $`\pi : F_{R(\Omega)} \to F_{R(\Omega')}`,
where $`\Omega'` is {lean}`Ω` with a lonely base removed. -/
noncomputable def removeLonelyHom : GHom (CoordGroup.coeff (.id (FreeGroup A)) Ω.toSystem)
    (CoordGroup.coeff (.id (FreeGroup A)) (Ω.removeLonely μ h).toSystem) :=
  CoordGroup.homOfMapsToWordMap _ _ _ _ (mapsTo_wordMap_removeLonely h hΩ _)

/-- The homomorphism of ET4 sends each item to its word. -/
theorem removeLonelyHom_inr_of (k : Fin Ω.numItems) :
    removeLonelyHom h hΩ ((inr (FreeGroup.of k) : GX (FreeGroup A) (Fin Ω.numItems)) :
      Ω.coordGroup) = (Ω.removeLonelyWord μ h k : (Ω.removeLonely μ h).coordGroup) := by
  rw [removeLonelyHom, CoordGroup.homOfMapsToWordMap_mk, eval_inr_of]

/-- *ET4 on coordinate groups.* The homomorphism $`\pi : F_{R(\Omega)} \to F_{R(\Omega')}` is an
isomorphism. -/
theorem removeLonelyHom_bijective : Function.Bijective (removeLonelyHom h hΩ) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
  · -- An equation vanishing on `Ω′*` after substituting `π` vanishes on `Ω*`, since every point of
    -- `Ω*` is the image of a point of `Ω′*`.
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
    rw [removeLonelyHom, CoordGroup.homOfMapsToWordMap_mk, QuotientGroup.eq_one_iff,
      mem_Rad] at hx
    refine (QuotientGroup.eq_one_iff _).2 (mem_Rad.2 fun v hv => ?_)
    obtain ⟨v', hv', rfl⟩ := (bijOn_wordMap_removeLonely h hΩ _).surjOn hv
    rw [← hx v' hv', ← MonoidHom.comp_apply, eval_comp_eval]
  · -- Every item of `Ω′` is the image under `π` of an item of `Ω` outside `μ`.
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective y
    have hw : wordMap inl (fun j => inr (FreeGroup.of ((Ω.baseItems μ)ᶜ.orderEmbOfFin rfl j)))
        (Ω.removeLonelyWord μ h) = fun j => inr (FreeGroup.of j) := by
      funext j
      rw [wordMap_apply, eval_inr_of, removeLonelyWord, removeLonelyList_of_notMem,
        ← FreeGroup.of, EqIneqSystem.toGX_of_inl]
    refine ⟨((eval inl fun j => inr (FreeGroup.of ((Ω.baseItems μ)ᶜ.orderEmbOfFin rfl j))) t :
      GX (FreeGroup A) (Fin Ω.numItems)), ?_⟩
    rw [removeLonelyHom, CoordGroup.homOfMapsToWordMap_mk, ← MonoidHom.comp_apply,
      eval_comp_eval, hw, eval_inl_inr_of, MonoidHom.id_apply]

end CoordinateGroups

/-! ### Examples -/

/-- The generalised equation $`h_0 = h_1` over $`F(a, b)`: two items and the dual bases
$`\mu = [0, 1]`, $`\Delta(\mu) = [1, 2]`. -/
private abbrev equalItems : GenEq (Fin 2) where
  numItems := 2
  numBases := 2
  left := ![0, 1]
  right := ![1, 2]
  left_lt_right := by decide
  sign := fun _ => true
  dual := ![1, 0]
  dual_involutive := by unfold Function.Involutive; decide
  constBases := ∅
  connections := ∅
  bounds_of_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)
  dual_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)

/-- For the item outside `μ = [0, 1]`, boundary `1` is tied to `2` and the untied boundary
`2` maps to itself. Both assignments are the last boundary, so `dualItem` returns the item. -/
example : equalItems.dualItem 0 1 = 1 := by
  apply dualItem_of_not_lt
  have hleft : (1 : Fin equalItems.numItems).castSucc = equalItems.right 0 := by decide
  have hright : (1 : Fin equalItems.numItems).succ = 2 := by decide
  have h₂ : ¬ ∃ q, equalItems.IsTiedTo 0 2 q := by decide
  rw [hleft, hright, tiedBoundary_right, tiedBoundary_of_not_exists h₂]
  decide

/-- The base $`\mu = [0, 1]` of $`h_0 = h_1` is lonely. -/
private theorem isLonely_equalItems : equalItems.IsLonely 0 where
  dual_ne := by decide
  disjoint ν hν := Finset.disjoint_left.2 fun k hk hk' => by
    rw [mem_baseItems] at hk hk'
    revert ν k
    decide
  tied p hp := absurd (equalItems.crosses_iff.1 hp) (by revert p; decide)
  adjacent_of_mem_constBases b hb := absurd hb (Finset.notMem_empty b)

/-- The base $`\mu = [0, 1]` of $`h_0 = h_1` consists of the item $`h_0`. -/
private theorem baseItems_equalItems : equalItems.baseItems 0 = {0} := by
  ext k
  rw [mem_baseItems, Finset.mem_singleton]
  revert k
  decide

/-- Removing the lonely base $`\mu` of $`h_0 = h_1` together with its item leaves one item. -/
private theorem numItems_removeLonely_equalItems :
    (equalItems.removeLonely 0 isLonely_equalItems).numItems = 1 := by
  simp [baseItems_equalItems, Finset.card_compl]

/-- Removing the lonely base `μ` of `h₀ = h₁` leaves no variable base. -/
example : (equalItems.removeLonely 0 isLonely_equalItems).numBases = 0 := by decide

/-- Removing the lonely base of $`h_0 = h_1` retains the free assignment of the remaining item: the
result imposes no equation, so every assignment is a point, in every $`F(a, b)`-group. By
{name}`TauCeti.GenEq.bijOn_wordMap_removeLonely` the points of $`h_0 = h_1` are then the pairs
$`(x, x)`. -/
private theorem V_removeLonely_equalItems {H : Type*} [Group H] (ι : FreeGroup (Fin 2) →* H) :
    V ι (equalItems.removeLonely 0 isLonely_equalItems).toSystem = Set.univ := by
  refine Set.eq_univ_of_forall fun v => (mem_V_toSystem_iff _).2 ?_
  refine (forall_mem_equations _).2 ⟨fun ν => absurd ν.is_lt (by decide +revert), fun b hb => ?_,
    fun c hc => ?_⟩
  · rw [mem_constBases_deleteItems] at hb
    simp at hb
  · obtain ⟨c', hc', -⟩ := (mem_connections_deleteItems _).1 hc
    exact absurd ((mem_connections_removeBases _).1 hc') (Finset.notMem_empty _)

/-- The coordinate group of `h₀ = h₁` with its lonely base removed is not the coordinate group of
a point: its item is not a constant. -/
example (g : FreeGroup (Fin 2)) :
    ((inr (FreeGroup.of ⟨0, numItems_removeLonely_equalItems.symm ▸ one_pos⟩) :
      GX (FreeGroup (Fin 2)) (Fin (equalItems.removeLonely 0 isLonely_equalItems).numItems)) :
        (equalItems.removeLonely 0 isLonely_equalItems).coordGroup) ≠
      CoordGroup.coeff _ _ g := by
  intro hg
  have hV := V_removeLonely_equalItems (MonoidHom.id (FreeGroup (Fin 2)))
  have h₁ := congrArg (CoordGroup.evalGHom (fun _ => 1) (hV ▸ Set.mem_univ _)) hg
  have h₂ := congrArg (CoordGroup.evalGHom (fun _ => FreeGroup.of 0) (hV ▸ Set.mem_univ _)) hg
  simp only [CoordGroup.coeff_apply, CoordGroup.evalGHom_mk, eval_inr_of, eval_inl] at h₁ h₂
  exact FreeGroup.of_ne_one (0 : Fin 2) (h₂.trans h₁.symm)

/-- The generalised equation $`h_0 = h_1h_2`, $`h_0 = a` over $`F(a, b)`: the dual bases
$`\mu = [0, 1]` and $`\Delta(\mu) = [1, 3]` and a constant base on the item of $`\mu`. -/
private abbrev constEndItem : GenEq (Fin 2) where
  numItems := 3
  numBases := 2
  left := ![0, 1]
  right := ![1, 3]
  left_lt_right := by decide
  sign := fun _ => true
  dual := ![1, 0]
  dual_involutive := by unfold Function.Involutive; decide
  constBases := {(0, (0, true))}
  connections := ∅
  bounds_of_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)
  dual_mem_connections := fun _ hc => absurd hc (Finset.notMem_empty _)

/-- `h₀ = h₁h₂`, `h₀ = a` is formally consistent, and `μ = [0, 1]` meets no other variable base and
has no inner boundary: formal consistency only constrains constant items between two boundary
connections. -/
example : constEndItem.IsFormallyConsistent ∧ constEndItem.dual 0 ≠ 0 ∧
    Disjoint (constEndItem.baseItems 1) (constEndItem.baseItems 0) ∧
    ∀ p, ¬ constEndItem.Crosses p 0 := by
  refine ⟨by decide, by decide, Finset.disjoint_left.2 fun k hk hk' => ?_,
    fun p hp => absurd (constEndItem.crosses_iff.1 hp) (by revert p; decide)⟩
  rw [mem_baseItems] at hk hk'
  revert k
  decide

/-- The base `μ = [0, 1]` of `h₀ = h₁h₂`, `h₀ = a` is not lonely: its constant item is matched with
the two items `h₁h₂`, on which the constant base cannot be moved. -/
example : ¬ constEndItem.IsLonely 0 := fun h => by
  have := h.adjacent_of_mem_constBases (0, (0, true)) (Finset.mem_singleton_self _)
    (by rw [mem_baseItems]; decide) 1 3 (isTiedTo_left_iff.2 (by decide))
    (isTiedTo_right_iff.2 (by decide))
  revert this
  decide

end GenEq

end TauCeti
