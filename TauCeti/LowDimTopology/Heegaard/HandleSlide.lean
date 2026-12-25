/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove
import TauCeti.GroupTheory.Perm.InsertCopies
import TauCeti.GroupTheory.Perm.SumCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Handle slides of a Heegaard diagram

A handle slide of the $`\alpha`-curve $`\alpha_1` over the $`\alpha`-curve $`\alpha_2` is specified
by an embedded arc $`\delta` from $`\alpha_1` to $`\alpha_2` meeting no other $`\alpha`-curve. The
slide replaces $`\alpha_1` by the band sum $`\alpha_1'` of $`\alpha_1` with a parallel copy of
$`\alpha_2` along $`\delta`, and keeps $`\alpha_2`. This file performs the slide on the incidence
data {name}`TauCeti.HeegaardRegionSystem` ({forward}`TauCeti.HeegaardRegionSystem.handleSlide`),
when the interior of $`\delta` lies in one region $`R` and one of the two pieces into which
$`\delta` cuts $`R` is bounded by a single $`\beta`-arc: the situation of the nice handle slides of
Ozsváth, Stipsicz and Szabó, where $`R` is a square.

*The data of the slide.* The arc $`\delta` leaves the $`\alpha_1`-arc starting at a point $`a`,
which has $`R` on its left, and reaches the $`\alpha_2`-arc starting at a point $`c`, which has $`R`
on its right, so that along $`R` the two curves are oriented the same way. The region $`D` on the
other side of the $`\alpha_1`-arc is where the band opens after the slide. The piece of $`R` beyond
$`\delta` in the direction of the two curves is bounded by the rest of the two arcs and by the
$`\beta`-arc from {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext a`
to {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext c`, which crosses
both curves positively ({forward}`TauCeti.HeegaardRegionSystem.IsHandleSlideArc`). When that
$`\beta`-arc runs from
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext c` to
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext a` instead, the same
construction applies to the diagram with the $`\beta`-curves reversed,
{name (scope := "TauCeti.LowDimTopology.Heegaard.Reverse.Beta")}`TauCeti.HeegaardRegionSystem.reverseBeta`,
in which it crosses both curves positively. When the curves $`\alpha_1` and $`\alpha_2` are oriented
oppositely along $`R`, the orientation of $`\alpha_2` alone is reversed first: that slide is
{name (scope := "TauCeti.LowDimTopology.Heegaard.HandleSlide.Opposite")}`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`,
in {module -checked}`TauCeti.LowDimTopology.Heegaard.HandleSlide.Opposite`.

*The new diagram.* The copy of $`\alpha_2` runs alongside $`\alpha_2` on the side of $`R`, so every
intersection point $`q` of $`\alpha_2` has a copy {forward_lean}`Sum.inr q` on $`\alpha_1'` and on
the $`\beta`-curve of $`q`. The new $`\alpha_1'` runs from $`a` along the band to the copy of $`c`,
backwards along the copy of $`\alpha_2` to the copy of
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext c`, and back along
the band to {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext a`
({forward}`TauCeti.HeegaardRegionSystem.handleSlideAlphaNext`). Along a $`\beta`-curve the copy of
$`q` comes just before $`q` when the crossing at $`q` is positive and just after it otherwise
({forward}`TauCeti.HeegaardRegionSystem.handleSlideBetaNext`). The regions are relabelled by
$`\operatorname{Region} \oplus \{q \mid \alpha(q) = \alpha_2\}`:

* the thin strip between the $`\alpha_2`-arc starting at $`q` and its copy is
  {forward_lean}`Sum.inr q`, except that the strip along the $`\alpha_2`-arc starting at $`c` is
  joined through the band to $`D`, which keeps its label;
* $`\delta` cuts $`R` into the piece containing the corners of $`R` at $`a` and at the copy of $`c`,
  which keeps the label {forward_lean}`Sum.inl R`, and the piece cut off by the $`\beta`-arc, a
  bigon with corners at
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext a` and at the copy
  of {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsHandleSlideArc)}`alphaNext c`, which takes
  the free label {forward_lean}`Sum.inr c`;
* every other region keeps its label.

So, when $`R \ne D`, $`D` gains the four corners of the strip along $`c` (when $`R = D` the common
region gains these four and loses the two corners passed to {forward_lean}`Sum.inr c`), and the
pieces of $`R` are the two bigons $`B_u` and $`B_d` of Ozsváth, Stipsicz and Szabó when $`R` is a
square.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.IsHandleSlideArc`: the incidence conditions on the arcs
  $`a` and $`c` that specify a handle slide.
* {forward}`TauCeti.HeegaardRegionSystem.handleSlide`: the diagram after the handle slide.
* {forward}`TauCeti.HeegaardRegionSystem.handleSlideAlphaNext`,
  {forward}`TauCeti.HeegaardRegionSystem.handleSlideBetaNext`: the successors along the new curves.
* {forward}`TauCeti.HeegaardRegionSystem.handleSlideAlphaLeft`,
  {forward}`TauCeti.HeegaardRegionSystem.handleSlideAlphaRight`,
  {forward}`TauCeti.HeegaardRegionSystem.handleSlideBetaLeft`,
  {forward}`TauCeti.HeegaardRegionSystem.handleSlideBetaRight`: the regions on the two sides of the
  new arcs.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. *231* (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and the proof of Theorem 3.8 (the regions after a nice
  handle slide, Figure 9).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Construction

variable [DecidableEq Point] (a c : Point)

/-- The region to the right of the $`\alpha`-arc starting at {lean}`p` after the handle slide along
the arcs starting at {lean}`a` and {lean}`c`: for {lean}`p` on the curve $`\alpha_2` of {lean}`c` it
is the strip between that arc and its copy, which for $`p = c` is joined to the region $`D` to the
right of the arc starting at {lean}`a`; for other {lean}`p` it is the old region. -/
def handleSlideRightRegion (p : Point) : Region ⊕ {q // H.alpha q = H.alpha c} :=
  if h : H.alpha p = H.alpha c then
    if p = c then Sum.inl (H.alphaRight a) else Sum.inr ⟨p, h⟩
  else Sum.inl (H.alphaRight p)

variable {a c} in
@[simp]
theorem handleSlideRightRegion_of_alpha_ne {p : Point} (hp : H.alpha p ≠ H.alpha c) :
    H.handleSlideRightRegion a c p = Sum.inl (H.alphaRight p) := by
  simp [handleSlideRightRegion, hp]

@[simp]
theorem handleSlideRightRegion_self :
    H.handleSlideRightRegion a c c = Sum.inl (H.alphaRight a) := by
  simp [handleSlideRightRegion]

variable {a c} in
@[simp]
theorem handleSlideRightRegion_of_ne {p : Point} (hp : H.alpha p = H.alpha c) (hpc : p ≠ c) :
    H.handleSlideRightRegion a c p = Sum.inr ⟨p, hp⟩ := by
  simp [handleSlideRightRegion, hp, hpc]

/-- The successor along the $`\alpha`-curves after the handle slide: {lean}`a` is followed by the
copy of {lean}`c`, the copies are traversed backwards along $`\alpha_2`, and the copy of
{forward_lean}`alphaNext c` is followed by {forward_lean}`alphaNext a`. -/
def handleSlideAlphaNext : Equiv.Perm (Point ⊕ {q // H.alpha q = H.alpha c}) :=
  Equiv.Perm.sumCongr H.alphaNext
      ((H.alphaNext⁻¹ : Equiv.Perm Point).subtypePerm fun _ => by simp) *
    Equiv.swap (Sum.inl a) (Sum.inr ⟨H.alphaNext c, by simp⟩)

/-- The successor of {lean}`a` along $`\alpha_1'` is the copy of {lean}`c`. -/
@[simp]
theorem handleSlideAlphaNext_inl_self :
    H.handleSlideAlphaNext a c (Sum.inl a) = Sum.inr ⟨c, rfl⟩ := by
  simp [handleSlideAlphaNext]

/-- The successor of the copy of {forward_lean}`alphaNext c` along $`\alpha_1'` is
{forward_lean}`alphaNext a`. -/
@[simp]
theorem handleSlideAlphaNext_inr_alphaNext :
    H.handleSlideAlphaNext a c (Sum.inr ⟨H.alphaNext c, by simp⟩) = Sum.inl (H.alphaNext a) := by
  simp [handleSlideAlphaNext]

variable {a c} in
/-- Every other old point is followed by its old successor. -/
@[simp]
theorem handleSlideAlphaNext_inl_of_ne {p : Point} (hp : p ≠ a) :
    H.handleSlideAlphaNext a c (Sum.inl p) = Sum.inl (H.alphaNext p) := by
  simp [handleSlideAlphaNext, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hp)]

variable {a c} in
/-- Every other copy is followed by the copy of the old predecessor along $`\alpha_2`. -/
@[simp]
theorem handleSlideAlphaNext_inr_of_ne {q : {q // H.alpha q = H.alpha c}}
    (hq : q.val ≠ H.alphaNext c) :
    H.handleSlideAlphaNext a c (Sum.inr q) =
      Sum.inr ⟨H.alphaNext.symm q, by simp [q.property]⟩ := by
  have hq' : q ≠ ⟨H.alphaNext c, by simp⟩ := fun h => hq (by rw [h])
  simp [handleSlideAlphaNext, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl
    (Sum.inr_injective.ne hq')]

/-- The predecessor of the copy of {lean}`c` along $`\alpha_1'` is {lean}`a`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inr_self :
    (H.handleSlideAlphaNext a c).symm (Sum.inr ⟨c, rfl⟩) = Sum.inl a := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inl_self]

/-- The predecessor of {forward_lean}`alphaNext a` along $`\alpha_1'` is the copy of
{forward_lean}`alphaNext c`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inl_alphaNext :
    (H.handleSlideAlphaNext a c).symm (Sum.inl (H.alphaNext a)) =
      Sum.inr ⟨H.alphaNext c, by simp⟩ := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inr_alphaNext]

variable {a c} in
/-- Every other old point has its old predecessor. -/
@[simp]
theorem handleSlideAlphaNext_symm_inl_of_ne {p : Point} (hp : p ≠ H.alphaNext a) :
    (H.handleSlideAlphaNext a c).symm (Sum.inl p) = Sum.inl (H.alphaNext.symm p) := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inl_of_ne, Equiv.apply_symm_apply]
  rintro rfl
  simp at hp

variable {a c} in
/-- Every other copy has as predecessor the copy of its old successor along $`\alpha_2`. -/
@[simp]
theorem handleSlideAlphaNext_symm_inr_of_ne {q : {q // H.alpha q = H.alpha c}} (hq : q.val ≠ c) :
    (H.handleSlideAlphaNext a c).symm (Sum.inr q) =
      Sum.inr ⟨H.alphaNext q, by simp [q.property]⟩ := by
  rw [Equiv.symm_apply_eq, handleSlideAlphaNext_inr_of_ne]
  · simp
  · simpa using hq

/-- The successor along $`\alpha_1'` stays on the curves: the copies lie on $`\alpha_1'`. -/
theorem sumElim_handleSlideAlphaNext (x : Point ⊕ {q // H.alpha q = H.alpha c}) :
    Sum.elim H.alpha (fun _ => H.alpha a) (H.handleSlideAlphaNext a c x) =
      Sum.elim H.alpha (fun _ => H.alpha a) x := by
  rcases x with p | q
  · by_cases hp : p = a
    · subst hp
      simp
    · simp [hp]
  · by_cases hq : q.val = H.alphaNext c
    · obtain ⟨q, hq'⟩ := q
      subst hq
      simp
    · simp [hq]

end Construction

section Beta

variable (c : Point)

/-- The successor along the $`\beta`-curves after the handle slide: the copy of a point $`q` of
$`\alpha_2` comes just before $`q` when the crossing at $`q` is positive and just after it
otherwise. -/
noncomputable def handleSlideBetaNext : Equiv.Perm (Point ⊕ {q // H.alpha q = H.alpha c}) :=
  H.betaNext.insertCopies (fun q => H.alpha q = H.alpha c) H.IsPositiveCrossing

variable {c}

/-- At a negative crossing on $`\alpha_2`, the copy follows the old point along the $`\beta`-curve.
-/
@[simp]
theorem handleSlideBetaNext_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaNext c (Sum.inl p) = Sum.inr ⟨p, hp⟩ :=
  Equiv.Perm.insertCopies_inl_of_not_before (p := p) hp hn

/-- At a positive crossing on $`\alpha_2`, the copy is followed by the old point along the
$`\beta`-curve. -/
@[simp]
theorem handleSlideBetaNext_inr_of_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) : H.handleSlideBetaNext c (Sum.inr q) = Sum.inl q.val :=
  Equiv.Perm.insertCopies_inr_of_before hq

/-- Away from the negative crossings on $`\alpha_2`, an old point is followed along its
$`\beta`-curve by the copy of its old successor when that successor is a positive crossing on
$`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_inl_eq_inr {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p))
    (hτ : H.alpha (H.betaNext p) = H.alpha c) (hτp : H.IsPositiveCrossing (H.betaNext p)) :
    H.handleSlideBetaNext c (Sum.inl p) = Sum.inr ⟨H.betaNext p, hτ⟩ :=
  Equiv.Perm.insertCopies_inl_eq_inr hp hτ hτp

/-- Away from the negative crossings on $`\alpha_2`, an old point is followed along its
$`\beta`-curve by its old successor unless that successor is a positive crossing on $`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_inl_eq_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p))
    (hτ : ¬(H.alpha (H.betaNext p) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext p))) :
    H.handleSlideBetaNext c (Sum.inl p) = Sum.inl (H.betaNext p) :=
  Equiv.Perm.insertCopies_inl_eq_inl hp hτ

/-- At a negative crossing on $`\alpha_2`, the copy is followed along the $`\beta`-curve by the copy
of the old successor when that successor is a positive crossing on $`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_inr_eq_inr {q : {q // H.alpha q = H.alpha c}}
    (hq : ¬H.IsPositiveCrossing q) (hτ : H.alpha (H.betaNext q) = H.alpha c)
    (hτp : H.IsPositiveCrossing (H.betaNext q)) :
    H.handleSlideBetaNext c (Sum.inr q) = Sum.inr ⟨H.betaNext q, hτ⟩ :=
  Equiv.Perm.insertCopies_inr_eq_inr hq hτ hτp

/-- At a negative crossing on $`\alpha_2`, the copy is followed along the $`\beta`-curve by the old
successor unless that successor is a positive crossing on $`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_inr_eq_inl
    {q : {q // H.alpha q = H.alpha c}} (hq : ¬H.IsPositiveCrossing q)
    (hτ : ¬(H.alpha (H.betaNext q) = H.alpha c ∧ H.IsPositiveCrossing (H.betaNext q))) :
    H.handleSlideBetaNext c (Sum.inr q) = Sum.inl (H.betaNext q) :=
  Equiv.Perm.insertCopies_inr_eq_inl hq hτ

/-- At a positive crossing on $`\alpha_2`, the copy precedes the old point along the $`\beta`-curve.
-/
@[simp]
theorem handleSlideBetaNext_symm_inl_of_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hpos : H.IsPositiveCrossing p) :
    (H.handleSlideBetaNext c).symm (Sum.inl p) = Sum.inr ⟨p, hp⟩ :=
  Equiv.Perm.insertCopies_symm_inl_of_before (p := p) hp hpos

/-- At a negative crossing on $`\alpha_2`, the old point precedes the copy along the $`\beta`-curve.
-/
@[simp]
theorem handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing
    {q : {q // H.alpha q = H.alpha c}} (hq : ¬H.IsPositiveCrossing q) :
    (H.handleSlideBetaNext c).symm (Sum.inr q) = Sum.inl q.val :=
  Equiv.Perm.insertCopies_symm_inr_of_not_before hq

/-- The predecessor along its $`\beta`-curve of an old point other than a positive crossing on
$`\alpha_2` is the copy of its old predecessor when that is a negative crossing on $`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_eq_inr {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p))
    (hτ : H.alpha (H.betaNext.symm p) = H.alpha c)
    (hτn : ¬H.IsPositiveCrossing (H.betaNext.symm p)) :
    (H.handleSlideBetaNext c).symm (Sum.inl p) = Sum.inr ⟨H.betaNext.symm p, hτ⟩ :=
  Equiv.Perm.insertCopies_symm_inl_eq_inr hp hτ hτn

/-- The predecessor along its $`\beta`-curve of an old point other than a positive crossing on
$`\alpha_2` is its old predecessor unless that is a negative crossing on $`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_symm_inl_eq_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p))
    (hτ : ¬(H.alpha (H.betaNext.symm p) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm p))) :
    (H.handleSlideBetaNext c).symm (Sum.inl p) = Sum.inl (H.betaNext.symm p) :=
  Equiv.Perm.insertCopies_symm_inl_eq_inl hp hτ

/-- The predecessor along its $`\beta`-curve of the copy of a positive crossing on $`\alpha_2` is
the copy of the old predecessor when that is a negative crossing on $`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_eq_inr
    {q : {q // H.alpha q = H.alpha c}} (hq : H.IsPositiveCrossing q)
    (hτ : H.alpha (H.betaNext.symm q) = H.alpha c)
    (hτn : ¬H.IsPositiveCrossing (H.betaNext.symm q)) :
    (H.handleSlideBetaNext c).symm (Sum.inr q) = Sum.inr ⟨H.betaNext.symm q, hτ⟩ :=
  Equiv.Perm.insertCopies_symm_inr_eq_inr hq hτ hτn

/-- The predecessor along its $`\beta`-curve of the copy of a positive crossing on $`\alpha_2` is
the old predecessor unless that is a negative crossing on $`\alpha_2`. -/
@[simp]
theorem handleSlideBetaNext_symm_inr_eq_inl
    {q : {q // H.alpha q = H.alpha c}} (hq : H.IsPositiveCrossing q)
    (hτ : ¬(H.alpha (H.betaNext.symm q) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm q))) :
    (H.handleSlideBetaNext c).symm (Sum.inr q) = Sum.inl (H.betaNext.symm q) :=
  Equiv.Perm.insertCopies_symm_inr_eq_inl hq hτ

/-- The copies lie on the $`\beta`-curves of their points. -/
theorem sumElim_handleSlideBetaNext (x : Point ⊕ {q // H.alpha q = H.alpha c}) :
    Sum.elim H.beta (H.beta ∘ Subtype.val) (H.handleSlideBetaNext c x) =
      Sum.elim H.beta (H.beta ∘ Subtype.val) x :=
  Equiv.Perm.sumElim_insertCopies H.beta_betaNext x

/-- The successor along the $`\beta`-curves after the handle slide is one cycle on every new
$`\beta`-curve. -/
theorem handleSlideBetaNext_isCycleOn (j : Fin n) :
    (H.handleSlideBetaNext c).IsCycleOn
      {x | Sum.elim H.beta (H.beta ∘ Subtype.val) x = j} :=
  Equiv.Perm.isCycleOn_insertCopies_fiber H.betaNext_isCycleOn j

end Beta

section Arc

variable (a c : Point)

/-- *A handle slide arc.* The arc $`\delta` leaves the $`\alpha`-arc starting at {lean}`a` on its
left, into the region $`R`, and reaches the $`\alpha`-arc starting at {lean}`c`, on another
$`\alpha`-curve $`\alpha_2`, which has $`R` on its right. The piece of $`R` beyond $`\delta`, in the
direction of the two curves, is bounded by the rest of these two arcs and by the $`\beta`-arc from
{forward_lean}`alphaNext a` to {forward_lean}`alphaNext c`, which crosses both curves positively. -/
@[mk_iff]
structure IsHandleSlideArc : Prop where
  /-- The arc joins two different $`\alpha`-curves. -/
  alpha_ne : H.alpha a ≠ H.alpha c
  /-- The region $`R` to the left of the $`\alpha`-arc starting at {lean}`a` is to the right of the
  $`\alpha`-arc starting at {lean}`c`. -/
  alphaRight_eq_alphaLeft : H.alphaRight c = H.alphaLeft a
  /-- The $`\beta`-arc bounding the piece of $`R` beyond the arc crosses $`\alpha_1` positively. -/
  isPositiveCrossing_start : H.IsPositiveCrossing (H.alphaNext a)
  /-- That $`\beta`-arc runs from the end of the $`\alpha`-arc starting at {lean}`a` to the end of
  the $`\alpha`-arc starting at {lean}`c`. -/
  betaNext_alphaNext : H.betaNext (H.alphaNext a) = H.alphaNext c
  /-- That $`\beta`-arc crosses $`\alpha_2` positively. -/
  isPositiveCrossing_end : H.IsPositiveCrossing (H.alphaNext c)

namespace IsHandleSlideArc

variable {H} {a c} (h : H.IsHandleSlideArc a c)
include h

/-- The end of the $`\alpha`-arc starting at {lean}`a` is not on $`\alpha_2`. -/
theorem alpha_alphaNext_ne : H.alpha (H.alphaNext a) ≠ H.alpha c := by
  simpa using h.alpha_ne

/-- A point of $`\alpha_2` is not the end of the $`\alpha`-arc starting at {lean}`a`. -/
theorem ne_alphaNext {p : Point} (hp : H.alpha p = H.alpha c) :
    p ≠ H.alphaNext a := by
  rintro rfl
  exact h.alpha_alphaNext_ne hp

/-- The $`\beta`-arc starting at the end of the $`\alpha`-arc starting at {lean}`a` is the one
ending at the end of the $`\alpha`-arc starting at {lean}`c`. -/
theorem betaNext_symm_eq_iff {p : Point} :
    H.betaNext.symm p = H.alphaNext a ↔ p = H.alphaNext c := by
  rw [Equiv.symm_apply_eq, h.betaNext_alphaNext, eq_comm]

end IsHandleSlideArc

end Arc

section Construction

variable [DecidableEq Point] (a c : Point)

/-- The successor along the $`\alpha`-curves after the handle slide is one cycle on every new
$`\alpha`-curve: the band joins the cycle of $`\alpha_1` to the cycle of the copies of $`\alpha_2`.
-/
theorem handleSlideAlphaNext_isCycleOn (i : Fin n) :
    (H.handleSlideAlphaNext a c).IsCycleOn
      {x | Sum.elim H.alpha (fun _ => H.alpha a) x = i} := by
  have := H.pointFintype
  refine Equiv.Perm.isCycleOn_sumCongr_mul_swap_fiber H.alphaNext_isCycleOn (fun q q' => ?_) a _ i
  rw [Equiv.Perm.sameCycle_subtypePerm, Equiv.Perm.sameCycle_inv]
  exact (H.alphaNext_isCycleOn _).2 q.property q'.property

/-- The regions to the left of the $`\alpha`-arcs after the handle slide: the old regions along the
old arcs, the region to the right of the parallel $`\alpha_2`-arc along the copy of an arc of
$`\alpha_2`, and the bigon {lean}`Sum.inr c` cut off from $`R` along the arc of $`\alpha_1'` from
the copy of {forward_lean}`alphaNext c` to {forward_lean}`alphaNext a`. -/
def handleSlideAlphaLeft : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim (fun p => Sum.inl (H.alphaLeft p)) fun q =>
    if q.val = H.alphaNext c then Sum.inr ⟨c, rfl⟩
    else Sum.inl (H.alphaRight (H.alphaNext.symm q))

/-- The regions to the right of the $`\alpha`-arcs after the handle slide: the strips along the arcs
of $`\alpha_2` and along their copies, and the old regions along the other old arcs. -/
def handleSlideAlphaRight : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim (H.handleSlideRightRegion a c) fun q => H.handleSlideRightRegion a c (H.alphaNext.symm q)

open scoped Classical in
/-- The regions to the left of the $`\beta`-arcs after the handle slide. The $`\beta`-arc between a
point of $`\alpha_2` and its copy runs through the strips on the two sides of the point. Every other
$`\beta`-arc is part of an old $`\beta`-arc and has its old regions on its two sides, except that
the bigon {lean}`Sum.inr c` replaces $`R` along the $`\beta`-arc starting at
{forward_lean}`alphaNext a`. -/
noncomputable def handleSlideBetaLeft : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim
    (fun p => if H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p then H.handleSlideRightRegion a c p
      else if p = H.alphaNext a then Sum.inr ⟨c, rfl⟩ else Sum.inl (H.betaLeft p))
    fun q => if H.IsPositiveCrossing q then H.handleSlideRightRegion a c (H.alphaNext.symm q)
      else Sum.inl (H.betaLeft q)

open scoped Classical in
/-- The regions to the right of the $`\beta`-arcs after the handle slide: the strips along the
$`\beta`-arc between a point of $`\alpha_2` and its copy, and the old region along every other
$`\beta`-arc. -/
noncomputable def handleSlideBetaRight : Point ⊕ {q // H.alpha q = H.alpha c} →
    Region ⊕ {q // H.alpha q = H.alpha c} :=
  Sum.elim
    (fun p => if H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p then
        H.handleSlideRightRegion a c (H.alphaNext.symm p)
      else Sum.inl (H.betaRight p))
    fun q => if H.IsPositiveCrossing q then H.handleSlideRightRegion a c q
      else Sum.inl (H.betaRight q)

@[simp]
theorem handleSlideAlphaLeft_inl (p : Point) :
    H.handleSlideAlphaLeft c (Sum.inl p) = Sum.inl (H.alphaLeft p) :=
  (rfl)

/-- The bigon cut off from $`R` lies to the left of the arc of $`\alpha_1'` from the copy of
{forward_lean}`alphaNext c`. -/
@[simp]
theorem handleSlideAlphaLeft_inr_alphaNext :
    H.handleSlideAlphaLeft c (Sum.inr ⟨H.alphaNext c, by simp⟩) = Sum.inr ⟨c, rfl⟩ := by
  simp [handleSlideAlphaLeft]

variable {c} in
@[simp]
theorem handleSlideAlphaLeft_inr_of_ne {q : {q // H.alpha q = H.alpha c}}
    (hq : q.val ≠ H.alphaNext c) :
    H.handleSlideAlphaLeft c (Sum.inr q) = Sum.inl (H.alphaRight (H.alphaNext.symm q)) := by
  simp [handleSlideAlphaLeft, hq]

@[simp]
theorem handleSlideAlphaRight_inl (p : Point) :
    H.handleSlideAlphaRight a c (Sum.inl p) = H.handleSlideRightRegion a c p :=
  (rfl)

@[simp]
theorem handleSlideAlphaRight_inr (q : {q // H.alpha q = H.alpha c}) :
    H.handleSlideAlphaRight a c (Sum.inr q) =
      H.handleSlideRightRegion a c (H.alphaNext.symm q) :=
  (rfl)

variable {a c}

@[simp]
theorem handleSlideBetaLeft_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaLeft a c (Sum.inl p) = H.handleSlideRightRegion a c p := by
  simp [handleSlideBetaLeft, hp, hn]

@[simp]
theorem handleSlideBetaLeft_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p)) (hpa : p ≠ H.alphaNext a) :
    H.handleSlideBetaLeft a c (Sum.inl p) = Sum.inl (H.betaLeft p) := by
  classical
  simp only [handleSlideBetaLeft, Sum.elim_inl, hp, hpa, ↓reduceIte]

/-- The bigon cut off from $`R` lies to the left of the $`\beta`-arc starting at
{forward_lean}`alphaNext a`. -/
@[simp]
theorem handleSlideBetaLeft_inl_alphaNext (ha : H.alpha a ≠ H.alpha c) :
    H.handleSlideBetaLeft a c (Sum.inl (H.alphaNext a)) = Sum.inr ⟨c, rfl⟩ := by
  simp [handleSlideBetaLeft, ha]

@[simp]
theorem handleSlideBetaLeft_inr_of_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c (Sum.inr q) = H.handleSlideRightRegion a c (H.alphaNext.symm q) := by
  simp [handleSlideBetaLeft, hq]

@[simp]
theorem handleSlideBetaLeft_inr_of_not_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : ¬H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c (Sum.inr q) = Sum.inl (H.betaLeft q) := by
  simp [handleSlideBetaLeft, hq]

@[simp]
theorem handleSlideBetaRight_inl_of_not_isPositiveCrossing {p : Point}
    (hp : H.alpha p = H.alpha c) (hn : ¬H.IsPositiveCrossing p) :
    H.handleSlideBetaRight a c (Sum.inl p) = H.handleSlideRightRegion a c (H.alphaNext.symm p) := by
  simp [handleSlideBetaRight, hp, hn]

@[simp]
theorem handleSlideBetaRight_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p)) :
    H.handleSlideBetaRight a c (Sum.inl p) = Sum.inl (H.betaRight p) := by
  classical
  simp only [handleSlideBetaRight, Sum.elim_inl, hp, ↓reduceIte]

@[simp]
theorem handleSlideBetaRight_inr_of_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaRight a c (Sum.inr q) = H.handleSlideRightRegion a c q := by
  simp [handleSlideBetaRight, hq]

@[simp]
theorem handleSlideBetaRight_inr_of_not_isPositiveCrossing {q : {q // H.alpha q = H.alpha c}}
    (hq : ¬H.IsPositiveCrossing q) :
    H.handleSlideBetaRight a c (Sum.inr q) = Sum.inl (H.betaRight q) := by
  simp [handleSlideBetaRight, hq]

section Labels

variable {H} (h : H.IsHandleSlideArc a c)
include h

/-- The labels on the two sides of the $`\beta`-arc starting at {lean}`y`, when {lean}`y` is an old
point {lean}`u` other than a negative crossing on $`\alpha_2`, or the copy of a negative crossing
{lean}`u` on $`\alpha_2`: the old labels of the $`\beta`-arc starting at {lean}`u`, except along the
$`\beta`-arc starting at {forward_lean}`alphaNext a`. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels
    {y : Point ⊕ {q // H.alpha q = H.alpha c}} {u : Point}
    (hy : (∃ hu : H.alpha u = H.alpha c, ¬H.IsPositiveCrossing u ∧ y = Sum.inr ⟨u, hu⟩) ∨
      (¬(H.alpha u = H.alpha c ∧ ¬H.IsPositiveCrossing u) ∧ y = Sum.inl u)) :
    H.handleSlideBetaLeft a c y =
        (if u = H.alphaNext a then Sum.inr ⟨c, rfl⟩ else Sum.inl (H.betaLeft u)) ∧
      H.handleSlideBetaRight a c y = Sum.inl (H.betaRight u) := by
  rcases hy with ⟨hu, hn, rfl⟩ | ⟨hu, rfl⟩
  · rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing hn,
      H.handleSlideBetaRight_inr_of_not_isPositiveCrossing hn]
    simp [h.ne_alphaNext hu]
  · refine ⟨?_, H.handleSlideBetaRight_inl hu⟩
    by_cases hua : u = H.alphaNext a
    · subst hua
      simp [handleSlideBetaLeft_inl_alphaNext _ h.alpha_ne]
    · simp [hua, H.handleSlideBetaLeft_inl hu hua]

/-- The labels on the two sides of the $`\beta`-arc ending at an old point other than a positive
crossing on $`\alpha_2` after the slide. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels_symm_inl {p : Point}
    (hp : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p)) :
    H.handleSlideBetaLeft a c ((H.handleSlideBetaNext c).symm (Sum.inl p)) =
        (if p = H.alphaNext c then Sum.inr ⟨c, rfl⟩
          else Sum.inl (H.betaLeft (H.betaNext.symm p))) ∧
      H.handleSlideBetaRight a c ((H.handleSlideBetaNext c).symm (Sum.inl p)) =
        Sum.inl (H.betaRight (H.betaNext.symm p)) := by
  simp_rw [← h.betaNext_symm_eq_iff]
  refine h.handleSlideBeta_labels ?_
  by_cases hu : H.alpha (H.betaNext.symm p) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm p)
  · exact Or.inl ⟨hu.1, hu.2,
      H.handleSlideBetaNext_symm_inl_eq_inr hp hu.1 hu.2⟩
  · exact Or.inr ⟨hu, H.handleSlideBetaNext_symm_inl_eq_inl
      hp hu⟩

/-- The labels on the two sides of the $`\beta`-arc ending at the copy of a positive crossing on
$`\alpha_2` after the slide. -/
private theorem IsHandleSlideArc.handleSlideBeta_labels_symm_inr {q : {q // H.alpha q = H.alpha c}}
    (hq : H.IsPositiveCrossing q) :
    H.handleSlideBetaLeft a c ((H.handleSlideBetaNext c).symm (Sum.inr q)) =
        (if q.val = H.alphaNext c then Sum.inr ⟨c, rfl⟩
          else Sum.inl (H.betaLeft (H.betaNext.symm q))) ∧
      H.handleSlideBetaRight a c ((H.handleSlideBetaNext c).symm (Sum.inr q)) =
        Sum.inl (H.betaRight (H.betaNext.symm q)) := by
  simp_rw [← h.betaNext_symm_eq_iff]
  refine h.handleSlideBeta_labels ?_
  by_cases hu : H.alpha (H.betaNext.symm q) = H.alpha c ∧
      ¬H.IsPositiveCrossing (H.betaNext.symm q)
  · exact Or.inl ⟨hu.1, hu.2,
      H.handleSlideBetaNext_symm_inr_eq_inr hq hu.1 hu.2⟩
  · exact Or.inr ⟨hu, H.handleSlideBetaNext_symm_inr_eq_inl
      hq hu⟩

/-- The regions meet consistently at a point of $`\alpha_2` after the slide: its corners on the side
of the copy are strips. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inl_of_alpha_eq {p : Point}
    (hpC : H.alpha p = H.alpha c) :
    IsCrossingCompatible (H.handleSlideAlphaNext a c) (H.handleSlideAlphaLeft c)
      (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext c) (H.handleSlideBetaLeft a c)
      (H.handleSlideBetaRight a c) (Sum.inl p) (Sum.inl p) := by
  rw [isCrossingCompatible_iff]
  have hpa := h.ne_alphaNext hpC
  rw [H.handleSlideAlphaNext_symm_inl_of_ne hpa, handleSlideAlphaLeft_inl,
    handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl, handleSlideAlphaRight_inl]
  by_cases hpos : H.IsPositiveCrossing p
  · left
    rw [H.handleSlideBetaNext_symm_inl_of_isPositiveCrossing hpC hpos,
      H.handleSlideBetaLeft_inl (fun h' => h'.2 hpos) hpa,
      H.handleSlideBetaRight_inl (fun h' => h'.2 hpos),
      H.handleSlideBetaLeft_inr_of_isPositiveCrossing (q := ⟨p, hpC⟩) hpos,
      H.handleSlideBetaRight_inr_of_isPositiveCrossing (q := ⟨p, hpC⟩) hpos]
    obtain ⟨h₁, -, h₃, -⟩ := H.isPositiveCrossing_iff.1 hpos
    exact ⟨by rw [h₁], rfl, by rw [h₃], rfl⟩
  · right
    obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inl (p := p) fun h' => hpos h'.2
    have hpc : p ≠ H.alphaNext c := fun e => hpos (e ▸ h.isPositiveCrossing_end)
    rw [hl, hr, H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing hpC hpos,
      H.handleSlideBetaRight_inl_of_not_isPositiveCrossing hpC hpos]
    obtain ⟨h₁, -, h₃, -⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible p)).resolve_left
      fun h' => hpos (H.isPositiveCrossing_iff.2 h')
    simp only [hpc, ↓reduceIte, h₁, h₃, and_self]

/-- The regions meet consistently at every old point after the slide. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inl (p : Point) :
    IsCrossingCompatible (H.handleSlideAlphaNext a c) (H.handleSlideAlphaLeft c)
      (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext c) (H.handleSlideBetaLeft a c)
      (H.handleSlideBetaRight a c) (Sum.inl p) (Sum.inl p) := by
  by_cases hpC : H.alpha p = H.alpha c
  · exact h.isCrossingCompatible_inl_of_alpha_eq hpC
  rw [isCrossingCompatible_iff]
  have hpC' : ¬(H.alpha p = H.alpha c ∧ H.IsPositiveCrossing p) := fun h' => hpC h'.1
  have hpC'' : ¬(H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p) := fun h' => hpC h'.1
  have hpc : p ≠ H.alphaNext c := fun e => hpC (by simp [e])
  obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inl hpC'
  rw [hl, hr, H.handleSlideBetaRight_inl hpC'']
  simp only [hpc, ↓reduceIte]
  by_cases hpa : p = H.alphaNext a
  · -- The corner of `R` at `alphaNext a` now belongs to the bigon cut off from `R`.
    subst hpa
    left
    rw [handleSlideAlphaNext_symm_inl_alphaNext, handleSlideAlphaLeft_inr_alphaNext,
      handleSlideAlphaRight_inr, handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl,
      handleSlideBetaLeft_inl_alphaNext _ h.alpha_ne, H.handleSlideRightRegion_of_alpha_ne hpC]
    obtain ⟨-, h₂, h₃, h₄⟩ := H.isPositiveCrossing_iff.1 h.isPositiveCrossing_start
    rw [Equiv.symm_apply_apply] at h₂
    simp only [Equiv.symm_apply_apply, handleSlideRightRegion_self, h₂, h₃, h₄, and_self]
  · -- Any other old point keeps its corners.
    rw [H.handleSlideAlphaNext_symm_inl_of_ne hpa, handleSlideAlphaLeft_inl,
      handleSlideAlphaLeft_inl, handleSlideAlphaRight_inl, handleSlideAlphaRight_inl,
      H.handleSlideBetaLeft_inl hpC'' hpa, H.handleSlideRightRegion_of_alpha_ne hpC,
      H.handleSlideRightRegion_of_alpha_ne (by simpa using hpC)]
    simpa only [Sum.inl.injEq] using isCrossingCompatible_iff.1 (H.crossingCompatible p)

/-- The region to the left of the arc of $`\alpha_1'` ending at the copy of a point {lean}`q` of
$`\alpha_2` is the old region to the right of the $`\alpha_2`-arc starting at {lean}`q`. -/
theorem IsHandleSlideArc.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr
    (q : {q // H.alpha q = H.alpha c}) :
    H.handleSlideAlphaLeft c ((H.handleSlideAlphaNext a c).symm (Sum.inr q)) =
      Sum.inl (H.alphaRight q) := by
  obtain ⟨q, hq⟩ := q
  by_cases hqc : q = c
  · subst q
    rw [handleSlideAlphaNext_symm_inr_self, handleSlideAlphaLeft_inl, h.alphaRight_eq_alphaLeft]
  · have hσ : H.alphaNext q ≠ H.alphaNext c := fun e => hqc (H.alphaNext.injective e)
    rw [H.handleSlideAlphaNext_symm_inr_of_ne (q := ⟨q, hq⟩) hqc,
      H.handleSlideAlphaLeft_inr_of_ne hσ, Equiv.symm_apply_apply]

/-- The region to the right of the arc of $`\alpha_1'` ending at the copy of a point {lean}`q` of
$`\alpha_2` is the strip along the $`\alpha_2`-arc starting at {lean}`q`. -/
theorem IsHandleSlideArc.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr
    (q : {q // H.alpha q = H.alpha c}) :
    H.handleSlideAlphaRight a c ((H.handleSlideAlphaNext a c).symm (Sum.inr q)) =
      H.handleSlideRightRegion a c q := by
  obtain ⟨q, hq⟩ := q
  by_cases hqc : q = c
  · subst q
    rw [handleSlideAlphaNext_symm_inr_self, handleSlideAlphaRight_inl,
      H.handleSlideRightRegion_of_alpha_ne h.alpha_ne, handleSlideRightRegion_self]
  · rw [H.handleSlideAlphaNext_symm_inr_of_ne (q := ⟨q, hq⟩) hqc, handleSlideAlphaRight_inr,
      Equiv.symm_apply_apply]

/-- The regions meet consistently at every copy after the slide. The copy runs against $`\alpha_2`,
so a positive crossing of $`\alpha_2` gives a negative crossing of $`\alpha_1'` and conversely. -/
private theorem IsHandleSlideArc.isCrossingCompatible_inr (q : {q // H.alpha q = H.alpha c}) :
    IsCrossingCompatible (H.handleSlideAlphaNext a c) (H.handleSlideAlphaLeft c)
      (H.handleSlideAlphaRight a c) (H.handleSlideBetaNext c) (H.handleSlideBetaLeft a c)
      (H.handleSlideBetaRight a c) (Sum.inr q) (Sum.inr q) := by
  rw [isCrossingCompatible_iff, h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr]
  obtain ⟨q, hqC⟩ := q
  by_cases hpos : H.IsPositiveCrossing q
  · right
    obtain ⟨hl, hr⟩ := h.handleSlideBeta_labels_symm_inr (q := ⟨q, hqC⟩) hpos
    rw [hl, hr, H.handleSlideBetaLeft_inr_of_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideBetaRight_inr_of_isPositiveCrossing (q := ⟨q, hqC⟩) hpos]
    obtain ⟨-, h₂, -, h₄⟩ := H.isPositiveCrossing_iff.1 hpos
    refine ⟨by rw [h₄], rfl, ?_, rfl⟩
    by_cases hqσ : q = H.alphaNext c
    · subst hqσ
      simp only [↓reduceIte]
      exact H.handleSlideAlphaLeft_inr_alphaNext c
    · rw [H.handleSlideAlphaLeft_inr_of_ne (q := ⟨q, hqC⟩) hqσ, h₂]
      simp [hqσ]
  · left
    have hqσ : q ≠ H.alphaNext c := fun e => hpos (e ▸ h.isPositiveCrossing_end)
    obtain ⟨-, h₂, -, h₄⟩ := (isCrossingCompatible_iff.1 (H.crossingCompatible q)).resolve_left
      fun h' => hpos (H.isPositiveCrossing_iff.2 h')
    rw [H.handleSlideBetaNext_symm_inr_of_not_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideBetaLeft_inl_of_not_isPositiveCrossing hqC hpos,
      H.handleSlideBetaRight_inl_of_not_isPositiveCrossing hqC hpos,
      H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideBetaRight_inr_of_not_isPositiveCrossing (q := ⟨q, hqC⟩) hpos,
      H.handleSlideAlphaLeft_inr_of_ne (q := ⟨q, hqC⟩) hqσ, h₂, h₄]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every region of the new diagram lies on a side of an arc: the old regions where they did before,
or where their old side has moved, the strips along the arcs of $`\alpha_2` and the bigon cut off
from $`R` along the arc of $`\alpha_1'` from the copy of {forward_lean}`alphaNext c`. -/
private theorem IsHandleSlideArc.exists_handleSlide_label_eq
    (r : Region ⊕ {q // H.alpha q = H.alpha c}) :
    ∃ x, H.handleSlideAlphaLeft c x = r ∨ H.handleSlideAlphaRight a c x = r ∨
      H.handleSlideBetaLeft a c x = r ∨ H.handleSlideBetaRight a c x = r := by
  rcases r with r | ⟨q, hq⟩
  · rcases H.regionCovered r with ⟨p, hp | hp | hp | hp⟩ | ⟨hE, -⟩
    · exact ⟨Sum.inl p, Or.inl (by rw [handleSlideAlphaLeft_inl, hp])⟩
    · by_cases hpC : H.alpha p = H.alpha c
      · by_cases hpc : p = c
        · subst hpc
          refine ⟨Sum.inl a, Or.inl ?_⟩
          rw [handleSlideAlphaLeft_inl, ← h.alphaRight_eq_alphaLeft, hp]
        · refine ⟨Sum.inr ⟨H.alphaNext p, by simpa using hpC⟩, Or.inl ?_⟩
          rw [H.handleSlideAlphaLeft_inr_of_ne (by simpa using hpc)]
          simp [hp]
      · exact ⟨Sum.inl p, Or.inr (Or.inl (by
          rw [handleSlideAlphaRight_inl, H.handleSlideRightRegion_of_alpha_ne hpC, hp]))⟩
    · by_cases hpC : H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p
      · refine ⟨Sum.inr ⟨p, hpC.1⟩, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [H.handleSlideBetaLeft_inr_of_not_isPositiveCrossing (q := ⟨p, hpC.1⟩) hpC.2, hp]
      by_cases hpa : p = H.alphaNext a
      · subst hpa
        refine ⟨Sum.inl a, Or.inl ?_⟩
        obtain ⟨h₁, -⟩ := H.isPositiveCrossing_iff.1 h.isPositiveCrossing_start
        rw [handleSlideAlphaLeft_inl, ← hp, ← h₁, Equiv.symm_apply_apply]
      · exact ⟨Sum.inl p, Or.inr (Or.inr (Or.inl (by
          rw [H.handleSlideBetaLeft_inl hpC hpa, hp])))⟩
    · by_cases hpC : H.alpha p = H.alpha c ∧ ¬H.IsPositiveCrossing p
      · refine ⟨Sum.inr ⟨p, hpC.1⟩, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [H.handleSlideBetaRight_inr_of_not_isPositiveCrossing (q := ⟨p, hpC.1⟩) hpC.2, hp]
      · exact ⟨Sum.inl p, Or.inr (Or.inr (Or.inr (by
          rw [H.handleSlideBetaRight_inl hpC, hp])))⟩
    · exact (hE.false a).elim
  · by_cases hqc : q = c
    · subst q
      exact ⟨Sum.inr ⟨H.alphaNext c, by simp⟩, Or.inl (H.handleSlideAlphaLeft_inr_alphaNext c)⟩
    · exact ⟨Sum.inl q, Or.inr (Or.inl (by
        rw [handleSlideAlphaRight_inl, H.handleSlideRightRegion_of_ne hq hqc]))⟩

end Labels

variable {H} in
/-- *The handle slide along a handle slide arc.* Slide the $`\alpha`-curve $`\alpha_1` through
{lean}`a` over the $`\alpha`-curve $`\alpha_2` through {lean}`c`, along an arc from the
$`\alpha`-arc starting at {lean}`a` to the $`\alpha`-arc starting at {lean}`c` through the region
$`R` to the left of the first and to the right of the second. The new curve $`\alpha_1'` passes
through the old points of $`\alpha_1` and through the copies {forward_lean}`Sum.inr q` of the points
$`q` of $`\alpha_2`, and $`\alpha_2` and the other curves are unchanged. The strip along the
$`\alpha_2`-arc starting at $`q` is the new region {forward_lean}`Sum.inr q`, except that the strip
along the arc starting at {lean}`c` joins the region $`D` to the right of the $`\alpha`-arc starting
at {lean}`a`; $`R` loses to the band the bigon {lean}`Sum.inr c` beyond the arc. The basepoints stay
in their regions. -/
noncomputable def handleSlide (h : H.IsHandleSlideArc a c) :
    HeegaardRegionSystem n (Point ⊕ {q // H.alpha q = H.alpha c})
      (Region ⊕ {q // H.alpha q = H.alpha c}) Basepoint where
  pointFintype := letI := H.pointFintype; inferInstance
  alpha := Sum.elim H.alpha fun _ => H.alpha a
  beta := Sum.elim H.beta (H.beta ∘ Subtype.val)
  alphaNext := H.handleSlideAlphaNext a c
  alphaNext_isCycleOn := H.handleSlideAlphaNext_isCycleOn a c
  betaNext := H.handleSlideBetaNext c
  betaNext_isCycleOn := H.handleSlideBetaNext_isCycleOn
  alphaLeft := H.handleSlideAlphaLeft c
  alphaRight := H.handleSlideAlphaRight a c
  betaLeft := H.handleSlideBetaLeft a c
  betaRight := H.handleSlideBetaRight a c
  regionNonempty := ⟨Sum.inl (H.alphaLeft a)⟩
  crossingCompatible
    | Sum.inl p => h.isCrossingCompatible_inl p
    | Sum.inr q => h.isCrossingCompatible_inr q
  regionCovered r := Or.inl (h.exists_handleSlide_label_eq r)
  basepoint := Sum.inl ∘ H.basepoint

variable {H} (h : H.IsHandleSlideArc a c)

/-- The copies of the points of $`\alpha_2` lie on $`\alpha_1'`. -/
@[simp]
theorem handleSlide_alpha : (H.handleSlide h).alpha = Sum.elim H.alpha fun _ => H.alpha a :=
  (rfl)

/-- The copy of a point lies on its $`\beta`-curve. -/
@[simp]
theorem handleSlide_beta : (H.handleSlide h).beta = Sum.elim H.beta (H.beta ∘ Subtype.val) :=
  (rfl)

@[simp]
theorem handleSlide_alphaNext : (H.handleSlide h).alphaNext = H.handleSlideAlphaNext a c :=
  (rfl)

@[simp]
theorem handleSlide_betaNext : (H.handleSlide h).betaNext = H.handleSlideBetaNext c :=
  (rfl)

@[simp]
theorem handleSlide_alphaLeft : (H.handleSlide h).alphaLeft = H.handleSlideAlphaLeft c :=
  (rfl)

@[simp]
theorem handleSlide_alphaRight : (H.handleSlide h).alphaRight = H.handleSlideAlphaRight a c :=
  (rfl)

@[simp]
theorem handleSlide_betaLeft : (H.handleSlide h).betaLeft = H.handleSlideBetaLeft a c :=
  (rfl)

@[simp]
theorem handleSlide_betaRight : (H.handleSlide h).betaRight = H.handleSlideBetaRight a c :=
  (rfl)

/-- The basepoints stay in their regions. -/
@[simp]
theorem handleSlide_basepoint : (H.handleSlide h).basepoint = Sum.inl ∘ H.basepoint :=
  (rfl)

end Construction

end HeegaardRegionSystem

end TauCeti
