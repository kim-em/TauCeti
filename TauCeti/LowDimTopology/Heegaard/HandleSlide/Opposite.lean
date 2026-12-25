/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Summand
public import TauCeti.LowDimTopology.Heegaard.Reverse.Summand
import scripts.DocRoles

set_option doc.verso true

/-!
# Handle slides over a curve oriented oppositely along the region of the slide

The handle slide {name}`TauCeti.HeegaardRegionSystem.handleSlide` slides the $`\alpha`-curve
$`\alpha_1` through $`a` over the $`\alpha`-curve $`\alpha_2` along an arc $`\delta` through the
region $`R` to the left of the $`\alpha_1`-arc starting at $`a`, when $`\alpha_2` runs along $`R`
the same way as $`\alpha_1`: the $`\alpha_2`-arc reached by $`\delta` has $`R` on its _right_. This
file performs the slide when $`\alpha_2` runs along $`R` the other way, so that the $`\alpha_2`-arc
reached by $`\delta` has $`R` on its _left_
({forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`).

*Construction.* The orientations of the attaching curves are auxiliary choices, and reversing the
orientation of $`\alpha_2` alone ({name}`TauCeti.HeegaardRegionSystem.reverseAlpha`) turns the
opposite situation into the one of {name}`TauCeti.HeegaardRegionSystem.handleSlide`. So the move is
the handle slide of the diagram
{forward_lean (ns := TauCeti.HeegaardRegionSystem)}`(H : HeegaardRegionSystem n P R B).reverseAlpha {α₂}`,
with the orientation of $`\alpha_2` reversed back afterwards. Its data are a handle slide arc of
that diagram,
{forward_lean (ns := TauCeti.HeegaardRegionSystem)}`((H : HeegaardRegionSystem n P R B).reverseAlpha {H.alpha c}).IsHandleSlideArc a c`,
where $`c` is the start of the reversed $`\alpha_2`-arc reached by $`\delta`. Read in the original
diagram ({forward}`TauCeti.HeegaardRegionSystem.isHandleSlideArc_reverseAlpha_iff`), these data say:

* $`\delta` joins the $`\alpha_1`-arc starting at $`a` to the $`\alpha_2`-arc ending at $`c`, from
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.StronglyAdmissible)}`c₀ = alphaNext⁻¹ c` to
  $`c`, and both arcs have $`R` on their left;
* the piece of $`R` beyond $`\delta`, in the direction of $`\alpha_1`, is bounded by the
  $`\beta`-arc from
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.StronglyAdmissible)}`alphaNext a` to $`c_0`,
  which crosses $`\alpha_1` positively and $`\alpha_2` negatively, that is, positively once the
  $`\beta`-curves are reversed. A crossing on a reversed $`\alpha`-curve is positive exactly when it
  is positive in the diagram with the $`\beta`-curves reversed
  ({forward}`TauCeti.HeegaardRegionSystem.isPositiveCrossing_reverseAlpha_of_mem`).

*The new diagram.* As for {name}`TauCeti.HeegaardRegionSystem.handleSlide`, every intersection point
$`q` of $`\alpha_2` has a copy {forward_lean}`Sum.inr q` on the new curve $`\alpha_1'`, and the
regions are relabelled by $`\mathrm{Region} \oplus \{ q \mid \alpha(q) = \alpha_2 \}`. The curve
$`\alpha_2` keeps its orientation, and $`\alpha_1'` runs from $`a` along the band to the copy of
$`c`, along the copies of $`\alpha_2` in the direction of $`\alpha_2`, and from the copy of $`c_0`
back along the band to
{forward_lean (ns := TauCeti.HeegaardRegionSystem.StronglyAdmissible)}`alphaNext a`
({forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlide_alphaNext_inl_self` and its companions).

*Domains.* Reversing an $`\alpha`-curve changes neither the domains between generators, nor the
periodic domains, nor the Maslov indices, nor niceness, so the transport of domains of the handle
slide of the reversed diagram,
{forward_lean (ns := TauCeti.HeegaardRegionSystem)}`open Classical in ((H : HeegaardRegionSystem n P R B).reverseAlpha {H.alpha c}).handleSlideDomain a c`,
has all the
properties of the transport of {name}`TauCeti.HeegaardRegionSystem.handleSlide`. It keeps the
multiplicities on the old regions, gives the multiplicity of $`R` to the bigon
{forward_lean}`Sum.inr c` cut off from it
({forward}`TauCeti.HeegaardRegionSystem.handleSlideDomain_reverseAlpha_inr_self`), and gives
$`E(R'_q) - \partial E(a)` to the strip {forward_lean}`Sum.inr q` along the $`\alpha_2`-arc ending
at $`q \ne c`, where $`R'_q` is the old region to the _left_ of that arc
({forward}`TauCeti.HeegaardRegionSystem.handleSlideDomain_reverseAlpha_inr_of_ne`). So:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them
  ({forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_oppositeHandleSlide_iff`);
* the periodic domains of the two diagrams correspond
  ({forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlidePeriodicDomainsEquiv`);
* transported domains between old generators keep their Maslov indices
  ({forward}`TauCeti.HeegaardRegionSystem.maslovIndex_oppositeHandleSlide_handleSlideDomain`), for
  Euler characteristic one on the bigon and the strips;
* weak admissibility, and weak and strong admissibility at an old generator, pass to the new
  diagram, and the relative grading of old generators is unchanged
  ({forward}`TauCeti.HeegaardRegionSystem.relativeGrading_oppositeHandleSlide`);
* a nice handle slide whose band opens into a region containing a basepoint takes a nice diagram to
  a nice diagram ({forward}`TauCeti.HeegaardRegionSystem.IsNice.oppositeHandleSlide`): this is the
  opposite-orientation case of Ozsváth–Stipsicz–Szabó, Theorem 3.8, the same-orientation case being
  {name}`TauCeti.HeegaardRegionSystem.IsNice.handleSlide`.

*$`\varepsilon`-classes.* Reversing an $`\alpha`-curve identifies the groups in which the classes
$`\varepsilon(x, y)` live and carries $`\varepsilon(x, y)` to $`\varepsilon(x, y)`
({name}`TauCeti.HeegaardRegionSystem.reverseAlphaCurveHomologyEquiv`). Composing these
identifications with the transport along the handle slide of the reversed diagram
({name}`TauCeti.HeegaardRegionSystem.handleSlideCurveHomology`) gives an injective homomorphism of
curve homology groups ({forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlideCurveHomology`)
carrying $`\varepsilon(x, y)` to the class of the same old generators in the new diagram
({forward}`TauCeti.HeegaardRegionSystem.epsilon_oppositeHandleSlideGenerator`). So the slide
preserves and reflects lying in the same $`\varepsilon`-class
({forward}`TauCeti.HeegaardRegionSystem.epsilonClass_oppositeHandleSlideGenerator_eq_iff`), and
embeds the $`\varepsilon`-classes of the old diagram into those of the new one, compatibly with
their differences
({forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlideEpsilonClassEmbedding`).

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`: the handle slide over a curve
  oriented oppositely along the region of the slide.
* {forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlideGenerator`: an old generator in the new
  diagram.
* {forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlidePeriodicDomainsEquiv`: the periodic
  domains of the two diagrams are identified by transport.
* {forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlideCurveHomology`: the homomorphism of
  curve homology groups.
* {forward}`TauCeti.HeegaardRegionSystem.oppositeHandleSlideEpsilonClassEmbedding`: the embedding of
  $`\varepsilon`-classes.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.isPositiveCrossing_reverseAlpha_of_mem`,
  {forward}`TauCeti.HeegaardRegionSystem.isPositiveCrossing_reverseAlpha_of_notMem`: the sign of a
  crossing after reversing some $`\alpha`-curves.
* {forward}`TauCeti.HeegaardRegionSystem.isHandleSlideArc_reverseAlpha_iff`: the data of the slide,
  read in the original diagram.
* {forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_oppositeHandleSlide_iff`: domains between
  old generators.
* {forward}`TauCeti.HeegaardRegionSystem.mem_periodicDomains_oppositeHandleSlide_iff`: periodic
  domains.
* {forward}`TauCeti.HeegaardRegionSystem.maslovIndex_oppositeHandleSlide_handleSlideDomain` and
  {forward}`TauCeti.HeegaardRegionSystem.periodicMaslovIndices_oppositeHandleSlide`: Maslov indices
  are unchanged.
* {forward}`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.oppositeHandleSlide`,
  {forward}`TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.oppositeHandleSlide` and
  {forward}`TauCeti.HeegaardRegionSystem.StronglyAdmissible.oppositeHandleSlide`: admissibility is
  preserved.
* {forward}`TauCeti.HeegaardRegionSystem.coe_relativeGrading_oppositeHandleSlide` and
  {forward}`TauCeti.HeegaardRegionSystem.relativeGrading_oppositeHandleSlide`: the relative grading
  of old generators is unchanged.
* {forward}`TauCeti.HeegaardRegionSystem.IsNice.oppositeHandleSlide`: nice handle slides preserve
  niceness.
* {forward}`TauCeti.HeegaardRegionSystem.epsilon_oppositeHandleSlideGenerator` and
  {forward}`TauCeti.HeegaardRegionSystem.epsilonClass_oppositeHandleSlideGenerator_eq_iff`: the
  slide transports the classes $`\varepsilon(x, y)`, and preserves and reflects lying in the same
  $`\varepsilon`-class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains),
  §2.4 (the classes $`\varepsilon(x, y)`), §4.2 (admissibility) and §7.3 (handle slide invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. *231* (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and Theorem 3.8 (nice moves preserve niceness).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### Crossings after reversing some $`\alpha`-curves -/

section Crossing

variable {H} {s : Finset (Fin n)} {p : Point}

/-- A crossing on an $`\alpha`-curve which is not reversed keeps its sign. -/
theorem isPositiveCrossing_reverseAlpha_of_notMem (hp : H.alpha p ∉ s) :
    (H.reverseAlpha s).IsPositiveCrossing p ↔ H.IsPositiveCrossing p := by
  simp [isPositiveCrossing_iff, hp]

/-- A crossing on a reversed $`\alpha`-curve is positive exactly when it is positive in the diagram
with the $`\beta`-curves reversed: reversing either curve through a crossing exchanges its two local
orientations. -/
theorem isPositiveCrossing_reverseAlpha_of_mem (hp : H.alpha p ∈ s) :
    (H.reverseAlpha s).IsPositiveCrossing p ↔ H.reverseBeta.IsPositiveCrossing p := by
  have hp' : H.alpha (H.alphaNext p) ∈ s := by simpa using hp
  rw [isPositiveCrossing_reverseBeta_iff]
  simp only [isPositiveCrossing_iff, reverseAlpha_alphaNext_symm_of_mem hp,
    reverseAlpha_alphaLeft_of_mem hp, reverseAlpha_alphaRight_of_mem hp,
    reverseAlpha_alphaLeft_of_mem hp', reverseAlpha_alphaRight_of_mem hp',
    Equiv.symm_apply_apply, reverseAlpha_betaLeft, reverseAlpha_betaRight, reverseAlpha_betaNext]
  tauto

/-- *The data of a handle slide over a curve oriented oppositely.* A handle slide arc of the diagram
with the $`\alpha`-curve of {lean}`c` reversed, from the $`\alpha`-arc starting at {lean}`a` to the
reversed arc starting at {lean}`c`, is, in the original diagram: an arc between two different
$`\alpha`-curves, from the $`\alpha`-arc starting at {lean}`a` to the $`\alpha`-arc ending at
{lean}`c`, which both have the region $`R` on their left; and a $`\beta`-arc from
{forward_lean}`alphaNext a` to the start {forward_lean}`alphaNext⁻¹ c` of the second arc, crossing
the first curve positively and the second one negatively, that is, positively once the
$`\beta`-curves are reversed. -/
theorem isHandleSlideArc_reverseAlpha_iff {a c : Point} :
    (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c ↔
      H.alpha a ≠ H.alpha c ∧ H.alphaLeft (H.alphaNext.symm c) = H.alphaLeft a ∧
        H.IsPositiveCrossing (H.alphaNext a) ∧
          H.betaNext (H.alphaNext a) = H.alphaNext.symm c ∧
            H.reverseBeta.IsPositiveCrossing (H.alphaNext.symm c) := by
  have hc : H.alpha c ∈ ({H.alpha c} : Finset (Fin n)) := Finset.mem_singleton_self _
  have hc' : H.alpha (H.alphaNext.symm c) ∈ ({H.alpha c} : Finset (Fin n)) := by simp
  rw [isHandleSlideArc_iff, reverseAlpha_alpha]
  refine and_congr_right fun hne => ?_
  have ha : H.alpha a ∉ ({H.alpha c} : Finset (Fin n)) := Finset.notMem_singleton.2 hne
  have ha' : H.alpha (H.alphaNext a) ∉ ({H.alpha c} : Finset (Fin n)) := by simpa using ha
  simp only [reverseAlpha_alphaRight_of_mem hc, reverseAlpha_alphaLeft_of_notMem ha,
    reverseAlpha_alphaNext_of_notMem ha, reverseAlpha_alphaNext_of_mem hc, reverseAlpha_betaNext,
    isPositiveCrossing_reverseAlpha_of_notMem ha', isPositiveCrossing_reverseAlpha_of_mem hc']

/-- The curve $`\alpha_1` through {lean}`a` of a handle slide arc of the diagram with $`\alpha_2`
reversed is not the reversed curve $`\alpha_2`. -/
theorem IsHandleSlideArc.alpha_notMem_singleton {a c : Point}
    (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c) :
    H.alpha a ∉ ({H.alpha c} : Finset (Fin n)) := by
  simpa using h.alpha_ne

/-- A point of $`\alpha_2` is not the end of the $`\alpha`-arc starting at {lean}`a`, for a handle
slide arc of the diagram with $`\alpha_2` reversed. -/
theorem IsHandleSlideArc.ne_reverseAlpha_alphaNext {a c : Point}
    (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c) (hp : H.alpha p = H.alpha c) :
    p ≠ (H.reverseAlpha {H.alpha c}).alphaNext a :=
  h.ne_alphaNext (by simpa using hp)

end Crossing

variable [DecidableEq Point] {a c : Point} (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c)

/-! ### The slid curve is not the reversed curve -/

namespace IsHandleSlideArc

variable {H}

/-- The point {lean}`a` of $`\alpha_1'`, in the handle slide of the reversed diagram, is not on
$`\alpha_2`. -/
theorem handleSlide_alpha_inl_notMem_singleton :
    ((H.reverseAlpha {H.alpha c}).handleSlide h).alpha (Sum.inl a) ∉
      ({H.alpha c} : Finset (Fin n)) := by
  rw [handleSlide_alpha, Sum.elim_inl, reverseAlpha_alpha]
  exact h.alpha_notMem_singleton

/-- The copies of the points of $`\alpha_2` lie on $`\alpha_1'`, not on $`\alpha_2`. -/
theorem handleSlide_alpha_inr_notMem_singleton
    (q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) :
    ((H.reverseAlpha {H.alpha c}).handleSlide h).alpha (Sum.inr q) ∉
      ({H.alpha c} : Finset (Fin n)) := by
  rw [handleSlide_alpha, Sum.elim_inr, reverseAlpha_alpha]
  exact h.alpha_notMem_singleton

end IsHandleSlideArc

/-! ### The new diagram -/

/-- *The handle slide over a curve oriented oppositely along the region of the slide.* Slide the
$`\alpha`-curve $`\alpha_1` through {lean}`a` over the $`\alpha`-curve $`\alpha_2` through
{lean}`c`, along an arc from the $`\alpha`-arc starting at {lean}`a` to the $`\alpha`-arc ending at
{lean}`c`, through the region $`R` to the left of both. This is the handle slide of the diagram with
the orientation of $`\alpha_2` reversed, in which the second arc starts at {lean}`c` and has $`R` on
its right, with the orientation of $`\alpha_2` reversed back. The new curve $`\alpha_1'` passes
through the old points of $`\alpha_1` and through the copies {forward_lean}`Sum.inr q` of the points
$`q` of $`\alpha_2`; $`\alpha_2` and the other curves are unchanged. -/
noncomputable def oppositeHandleSlide :
    HeegaardRegionSystem n
      (Point ⊕ {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c})
      (Region ⊕ {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c})
      Basepoint :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlpha {H.alpha c}

theorem oppositeHandleSlide_def :
    H.oppositeHandleSlide h =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlpha {H.alpha c} :=
  (rfl)

/-- Reversing the orientation of $`\alpha_2` in the new diagram gives the handle slide of the
reversed diagram. -/
@[simp]
theorem reverseAlpha_oppositeHandleSlide :
    (H.oppositeHandleSlide h).reverseAlpha {H.alpha c} =
      (H.reverseAlpha {H.alpha c}).handleSlide h :=
  reverseAlpha_reverseAlpha_self _ _

/-- The copies of the points of $`\alpha_2` lie on $`\alpha_1'`. -/
@[simp]
theorem oppositeHandleSlide_alpha :
    (H.oppositeHandleSlide h).alpha = Sum.elim H.alpha fun _ => H.alpha a := by
  simp only [oppositeHandleSlide_def, reverseAlpha_alpha, handleSlide_alpha]

/-- The copy of a point lies on its $`\beta`-curve. -/
@[simp]
theorem oppositeHandleSlide_beta :
    (H.oppositeHandleSlide h).beta = Sum.elim H.beta (H.beta ∘ Subtype.val) := by
  simp only [oppositeHandleSlide_def, reverseAlpha_beta, handleSlide_beta]

/-- The $`\beta`-curves and the regions along them are those of the handle slide of the reversed
diagram. -/
@[simp]
theorem oppositeHandleSlide_betaNext :
    (H.oppositeHandleSlide h).betaNext = (H.reverseAlpha {H.alpha c}).handleSlideBetaNext c := by
  rw [oppositeHandleSlide_def, reverseAlpha_betaNext, handleSlide_betaNext]

@[simp]
theorem oppositeHandleSlide_betaLeft :
    (H.oppositeHandleSlide h).betaLeft = (H.reverseAlpha {H.alpha c}).handleSlideBetaLeft a c := by
  rw [oppositeHandleSlide_def, reverseAlpha_betaLeft, handleSlide_betaLeft]

@[simp]
theorem oppositeHandleSlide_betaRight :
    (H.oppositeHandleSlide h).betaRight =
      (H.reverseAlpha {H.alpha c}).handleSlideBetaRight a c := by
  rw [oppositeHandleSlide_def, reverseAlpha_betaRight, handleSlide_betaRight]

/-- The basepoints stay in their regions. -/
@[simp]
theorem oppositeHandleSlide_basepoint :
    (H.oppositeHandleSlide h).basepoint = Sum.inl ∘ H.basepoint := by
  simp only [oppositeHandleSlide_def, reverseAlpha_basepoint, handleSlide_basepoint]

/-! ### The order of the points along the $`\alpha`-curves -/

/-- The successor of {lean}`a` along $`\alpha_1'` is the copy of {lean}`c`. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inl_self :
    (H.oppositeHandleSlide h).alphaNext (Sum.inl a) = Sum.inr ⟨c, rfl⟩ := by
  rw [oppositeHandleSlide_def,
    reverseAlpha_alphaNext_of_notMem h.handleSlide_alpha_inl_notMem_singleton,
    handleSlide_alphaNext, handleSlideAlphaNext_inl_self]

/-- The successor of the copy of {forward_lean}`alphaNext⁻¹ c` along $`\alpha_1'` is
{forward_lean}`alphaNext a`. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inr_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaNext (Sum.inr ⟨H.alphaNext.symm c, by simp⟩) =
      Sum.inl (H.alphaNext a) := by
  have hc : H.alpha c ∈ ({H.alpha c} : Finset (Fin n)) := Finset.mem_singleton_self _
  -- In the reversed diagram, `alphaNext⁻¹ c` is the successor of `c`.
  have hcopy : (⟨H.alphaNext.symm c, by simp⟩ :
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) =
        ⟨(H.reverseAlpha {H.alpha c}).alphaNext c, by simp⟩ :=
    Subtype.ext (reverseAlpha_alphaNext_of_mem hc).symm
  rw [oppositeHandleSlide_def,
    reverseAlpha_alphaNext_of_notMem (h.handleSlide_alpha_inr_notMem_singleton _),
    handleSlide_alphaNext, hcopy, handleSlideAlphaNext_inr_alphaNext,
    reverseAlpha_alphaNext_of_notMem h.alpha_notMem_singleton]

/-- Along $`\alpha_1'` the copies of the points of $`\alpha_2` follow each other in the direction of
$`\alpha_2`, away from the copy of {forward_lean}`alphaNext⁻¹ c`. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inr_of_ne
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaNext (Sum.inr q) =
      Sum.inr ⟨H.alphaNext q, by simpa using q.property⟩ := by
  have hq' : H.alpha q.val ∈ ({H.alpha c} : Finset (Fin n)) := by simpa using q.property
  have hc : H.alpha c ∈ ({H.alpha c} : Finset (Fin n)) := Finset.mem_singleton_self _
  rw [oppositeHandleSlide_def,
    reverseAlpha_alphaNext_of_notMem (h.handleSlide_alpha_inr_notMem_singleton q),
    handleSlide_alphaNext,
    handleSlideAlphaNext_inr_of_ne _ (by simpa [reverseAlpha_alphaNext_of_mem hc] using hq)]
  simp [reverseAlpha_alphaNext_symm_of_mem hq']

/-- The curve $`\alpha_2`, and every other old curve except $`\alpha_1`, keeps its points in their
order. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inl_of_ne {p : Point} (hp : p ≠ a) :
    (H.oppositeHandleSlide h).alphaNext (Sum.inl p) = Sum.inl (H.alphaNext p) := by
  by_cases hpc : H.alpha p = H.alpha c
  · simp [oppositeHandleSlide_def, h.ne_reverseAlpha_alphaNext hpc, hpc]
  · simp [oppositeHandleSlide_def, hp, hpc]

/-! ### The regions along the $`\alpha`-curves -/

/-- An old $`\alpha`-arc off $`\alpha_2` keeps the region on its left. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inl_of_alpha_ne {p : Point} (hp : H.alpha p ≠ H.alpha c) :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inl p) = Sum.inl (H.alphaLeft p) := by
  simp [oppositeHandleSlide_def, hp]

/-- The $`\alpha_2`-arc ending at {lean}`c` has on its left the region $`D` to the right of the
$`\alpha`-arc starting at {lean}`a`, which the slide joins to the strip along it. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inl_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inl (H.alphaNext.symm c)) =
      Sum.inl (H.alphaRight a) := by
  have hc : H.alpha (H.alphaNext.symm c) = H.alpha c := by simp
  simp [oppositeHandleSlide_def,
    handleSlideAlphaNext_symm_inl_of_ne _ (h.ne_reverseAlpha_alphaNext hc),
    h.alpha_notMem_singleton]

/-- Every other $`\alpha_2`-arc has on its left the strip along it, labelled by its end. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inl_of_alpha_eq {p : Point} (hp : H.alpha p = H.alpha c)
    (hpc : p ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inl p) =
      Sum.inr ⟨H.alphaNext p, by simpa using hp⟩ := by
  have hpc' : H.alphaNext p ≠ c := fun h' => hpc (Equiv.eq_symm_apply _ |>.2 h')
  simp [oppositeHandleSlide_def, h.ne_reverseAlpha_alphaNext hp, hp, hpc']

/-- The bigon cut off from $`R` lies to the left of the arc of $`\alpha_1'` from the copy of
{forward_lean}`alphaNext⁻¹ c`. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inr_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inr ⟨H.alphaNext.symm c, by simp⟩) =
      Sum.inr ⟨c, rfl⟩ := by
  simpa [oppositeHandleSlide_def, reverseAlpha_alphaLeft_of_notMem
    (h.handleSlide_alpha_inr_notMem_singleton _)] using
    (H.reverseAlpha {H.alpha c}).handleSlideAlphaLeft_inr_alphaNext c

/-- Every other arc of $`\alpha_1'` from the copy of a point {lean}`q` of $`\alpha_2` has on its
left the region to the left of the $`\alpha_2`-arc starting at {lean}`q`. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inr_of_ne
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inr q) = Sum.inl (H.alphaLeft q) := by
  have hq' : H.alpha q.val = H.alpha c := by simpa using q.property
  simp [oppositeHandleSlide_def, reverseAlpha_alphaLeft_of_notMem
    (h.handleSlide_alpha_inr_notMem_singleton q), hq, hq']

/-- Every old $`\alpha`-arc keeps the region on its right. -/
@[simp]
theorem oppositeHandleSlide_alphaRight_inl (p : Point) :
    (H.oppositeHandleSlide h).alphaRight (Sum.inl p) = Sum.inl (H.alphaRight p) := by
  by_cases hpc : H.alpha p = H.alpha c
  · simp [oppositeHandleSlide_def, h.ne_reverseAlpha_alphaNext hpc, hpc]
  · simp [oppositeHandleSlide_def, hpc]

/-- The arc of $`\alpha_1'` from the copy of {forward_lean}`alphaNext⁻¹ c` has on its right the
region $`D` to the right of the $`\alpha`-arc starting at {lean}`a`, as on the $`\alpha_2`-arc
ending at {lean}`c`. -/
@[simp]
theorem oppositeHandleSlide_alphaRight_inr_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaRight (Sum.inr ⟨H.alphaNext.symm c, by simp⟩) =
      Sum.inl (H.alphaRight a) := by
  simp [oppositeHandleSlide_def, h.alpha_notMem_singleton]

/-- Every other arc of $`\alpha_1'` from the copy of a point {lean}`q` of $`\alpha_2` has on its
right the strip along the $`\alpha_2`-arc starting at {lean}`q`. -/
@[simp]
theorem oppositeHandleSlide_alphaRight_inr_of_ne
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaRight (Sum.inr q) =
      Sum.inr ⟨H.alphaNext q, by simpa using q.property⟩ := by
  have hq' : H.alpha q.val = H.alpha c := by simpa using q.property
  have hqc : H.alphaNext q ≠ c := fun h' => hq (Equiv.eq_symm_apply _ |>.2 h')
  simp [oppositeHandleSlide_def, reverseAlpha_alphaRight_of_notMem
    (h.handleSlide_alpha_inr_notMem_singleton q), hq', hqc]

/-! ### Generators -/

/-- A generator of the original diagram is a generator of the diagram after the slide, using none
of the copies of the points of $`\alpha_2`. -/
noncomputable def oppositeHandleSlideGenerator (x : H.Generator) :
    (H.oppositeHandleSlide h).Generator :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaGeneratorEquiv {H.alpha c}
    (handleSlideGenerator h (H.reverseAlphaGeneratorEquiv {H.alpha c} x))

@[simp]
theorem oppositeHandleSlideGenerator_fst (x : H.Generator) :
    (H.oppositeHandleSlideGenerator h x).1 = x.1 := by
  simp [oppositeHandleSlideGenerator]

/-- The intersection point of {lean}`H.oppositeHandleSlideGenerator h x` on the $`\alpha`-curve
{lean}`i` is that of {lean}`x`. -/
@[simp]
theorem oppositeHandleSlideGenerator_val (x : H.Generator) (i : Fin n) :
    ((H.oppositeHandleSlideGenerator h x).2 i : Point ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) =
      Sum.inl (x.2 i : Point) := by
  simp [oppositeHandleSlideGenerator]

theorem oppositeHandleSlideGenerator_injective :
    Function.Injective (H.oppositeHandleSlideGenerator h) :=
  (((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaGeneratorEquiv _).injective.comp <|
    (handleSlideGenerator_injective h).comp (H.reverseAlphaGeneratorEquiv _).injective

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem oppositeHandleSlideGenerator_inj {x y : H.Generator} :
    H.oppositeHandleSlideGenerator h x = H.oppositeHandleSlideGenerator h y ↔ x = y :=
  (H.oppositeHandleSlideGenerator_injective h).eq_iff

/-- The $`0`-chain of an old generator in the new diagram is its old $`0`-chain, vanishing at the
copies. -/
@[simp]
theorem generatorChain_oppositeHandleSlideGenerator (x : H.Generator) :
    (H.oppositeHandleSlide h).generatorChain (H.oppositeHandleSlideGenerator h x) =
      Sum.elim (H.generatorChain x) 0 :=
  (((H.reverseAlpha {H.alpha c}).handleSlide h).generatorChain_reverseAlphaGeneratorEquiv _
      _).trans <|
    (generatorChain_handleSlideGenerator h _).trans <| by
      rw [generatorChain_reverseAlphaGeneratorEquiv]

/-! ### Domains and periodic domains -/

variable {H} in
/-- The transport of domains along the slide gives the bigon cut off from $`R` the multiplicity of
$`R`, read in the original diagram. -/
theorem handleSlideDomain_reverseAlpha_inr_self (ha : H.alpha a ≠ H.alpha c) (E : Region → ℤ) :
    (H.reverseAlpha {H.alpha c}).handleSlideDomain a c E (Sum.inr ⟨c, rfl⟩) =
      E (H.alphaLeft a) := by
  rw [handleSlideDomain_inr_self, reverseAlpha_alphaLeft_of_notMem (Finset.notMem_singleton.2 ha)]

variable {H} in
/-- *The transport of domains along the slide*, read in the original diagram: the strip along the
$`\alpha_2`-arc ending at $`q \ne c` carries the old multiplicity to the left of that arc minus the
coefficient of $`\partial E` on the $`\alpha`-arc starting at {lean}`a`. -/
theorem handleSlideDomain_reverseAlpha_inr_of_ne (ha : H.alpha a ≠ H.alpha c) (E : Region → ℤ)
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ c) :
    (H.reverseAlpha {H.alpha c}).handleSlideDomain a c E (Sum.inr q) =
      E (H.alphaLeft (H.alphaNext.symm q)) - H.alphaBoundary E a := by
  have ha' : H.alpha a ∉ ({H.alpha c} : Finset (Fin n)) := by simpa using ha
  have hq' : H.alpha q.val ∈ ({H.alpha c} : Finset (Fin n)) := by simpa using q.property
  rw [handleSlideDomain_inr_of_ne _ _ hq, reverseAlpha_alphaRight_of_mem hq',
    alphaBoundary_reverseAlpha_apply_of_notMem _ ha']

variable {h} {x y : H.Generator}

/-- A transported domain connects the old generators {lean}`x` and {lean}`y` in the new diagram
exactly when it connects them in the old one. -/
theorem isDomainBetween_oppositeHandleSlide_handleSlideDomain_iff {E : Region → ℤ} :
    (H.oppositeHandleSlide h).IsDomainBetween (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y)
        ((H.reverseAlpha {H.alpha c}).handleSlideDomain a c E) ↔
      H.IsDomainBetween x y E :=
  (isDomainBetween_reverseAlpha _ _).trans <|
    (isDomainBetween_handleSlide_handleSlideDomain_iff h).trans <| isDomainBetween_reverseAlpha _ _

/-- A domain of the new diagram connects two old generators exactly when it is the transport of its
restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_oppositeHandleSlide_iff
    {E : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ} :
    (H.oppositeHandleSlide h).IsDomainBetween (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) E ↔
      E = (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (E ∘ Sum.inl) ∧
        H.IsDomainBetween x y (E ∘ Sum.inl) :=
  (isDomainBetween_reverseAlpha _ _).trans <|
    (isDomainBetween_handleSlide_iff h).trans <|
      and_congr_right' <| isDomainBetween_reverseAlpha _ _

/-- The $`\alpha`- and $`\beta`-parts of the boundary of a domain of the new diagram are cycles
exactly when the domain is the transport of its restriction to the old regions and the parts of that
restriction are cycles in the old diagram. -/
theorem arcBoundary_oppositeHandleSlide_eq_zero_iff
    {Q : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ} :
    ((H.oppositeHandleSlide h).alphaArcBoundary ((H.oppositeHandleSlide h).alphaBoundary Q) = 0 ∧
        (H.oppositeHandleSlide h).betaArcBoundary ((H.oppositeHandleSlide h).betaBoundary Q) = 0) ↔
      Q = (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (Q ∘ Sum.inl) ∧
        H.alphaArcBoundary (H.alphaBoundary (Q ∘ Sum.inl)) = 0 ∧
          H.betaArcBoundary (H.betaBoundary (Q ∘ Sum.inl)) = 0 := by
  rw [oppositeHandleSlide_def, alphaArcBoundary_reverseAlpha_alphaBoundary,
    betaBoundary_reverseAlpha, betaArcBoundary_reverseAlpha, arcBoundary_handleSlide_eq_zero_iff h,
    alphaArcBoundary_reverseAlpha_alphaBoundary, betaBoundary_reverseAlpha,
    betaArcBoundary_reverseAlpha]

variable (h) in
/-- The new diagram has the periodic domains of the handle slide of the reversed diagram. -/
@[simp]
theorem periodicDomains_oppositeHandleSlide :
    (H.oppositeHandleSlide h).periodicDomains =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).periodicDomains :=
  periodicDomains_reverseAlpha _ _

/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem handleSlideDomain_mem_periodicDomains_oppositeHandleSlide_iff {Q : Region → ℤ} :
    (H.reverseAlpha {H.alpha c}).handleSlideDomain a c Q ∈
        (H.oppositeHandleSlide h).periodicDomains ↔
      Q ∈ H.periodicDomains := by
  rw [periodicDomains_oppositeHandleSlide, handleSlideDomain_mem_periodicDomains_handleSlide_iff h,
    periodicDomains_reverseAlpha]

/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_oppositeHandleSlide_iff
    {Q : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ} :
    Q ∈ (H.oppositeHandleSlide h).periodicDomains ↔
      Q = (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (Q ∘ Sum.inl) ∧
        Q ∘ Sum.inl ∈ H.periodicDomains := by
  rw [periodicDomains_oppositeHandleSlide, mem_periodicDomains_handleSlide_iff h,
    periodicDomains_reverseAlpha]

variable (h) in
/-- *The periodic domains are unchanged by the slide*: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
noncomputable def oppositeHandleSlidePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.oppositeHandleSlide h).periodicDomains :=
  (AddEquiv.addSubgroupCongr (H.periodicDomains_reverseAlpha {H.alpha c}).symm).trans <|
    (handleSlidePeriodicDomainsEquiv h).trans <|
      AddEquiv.addSubgroupCongr (H.periodicDomains_oppositeHandleSlide h).symm

@[simp]
theorem coe_oppositeHandleSlidePeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (H.oppositeHandleSlidePeriodicDomainsEquiv h Q : Region ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c Q := by
  simp [oppositeHandleSlidePeriodicDomainsEquiv]

@[simp]
theorem coe_oppositeHandleSlidePeriodicDomainsEquiv_symm_apply
    (Q : (H.oppositeHandleSlide h).periodicDomains) :
    ((H.oppositeHandleSlidePeriodicDomainsEquiv h).symm Q : Region → ℤ) =
      (Q : Region ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ) ∘
        Sum.inl := by
  simp [oppositeHandleSlidePeriodicDomainsEquiv]

/-- The slide preserves weak admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem WeaklyAdmissible.oppositeHandleSlide (hH : H.WeaklyAdmissible) :
    (H.oppositeHandleSlide h).WeaklyAdmissible :=
  (weaklyAdmissible_reverseAlpha _ _).2 <|
    WeaklyAdmissible.handleSlide h ((weaklyAdmissible_reverseAlpha H _).2 hH)

/-! ### The classes $`\varepsilon(x, y)` -/

variable (h) in
/-- *Curve homology under the slide.* The new diagram is the handle slide of the diagram with
$`\alpha_2` reversed, with $`\alpha_2` reversed back, so the groups in which the classes
$`\varepsilon` live are related by reversing $`\alpha_2`
({name}`TauCeti.HeegaardRegionSystem.reverseAlphaCurveHomologyEquiv`), the transport along the
handle slide ({name}`TauCeti.HeegaardRegionSystem.handleSlideCurveHomology`), and reversing
$`\alpha_2` back. -/
noncomputable def oppositeHandleSlideCurveHomology :
    H.CurveHomology →+ (H.oppositeHandleSlide h).CurveHomology :=
  ((((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaCurveHomologyEquiv
      {H.alpha c}).toAddMonoidHom.comp (handleSlideCurveHomology h)).comp
    (H.reverseAlphaCurveHomologyEquiv {H.alpha c}).toAddMonoidHom

variable (h) in
/-- The homomorphism sends the class of a cycle to the class of its reading in the new diagram:
reversed along $`\alpha_2`, transported along the slide, and reversed back. -/
@[simp]
theorem oppositeHandleSlideCurveHomology_mk (e : H.arcCycles) :
    H.oppositeHandleSlideCurveHomology h (CurveHomology.mk H e) =
      CurveHomology.mk (H.oppositeHandleSlide h)
        ⟨((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaChain {H.alpha c}
            ((H.reverseAlpha {H.alpha c}).handleSlideChain a c
              (H.reverseAlphaChain {H.alpha c} e)),
          by
            rw [oppositeHandleSlide_def, reverseAlphaChain_mem_arcCycles_reverseAlpha_iff,
              handleSlideChain_mem_arcCycles_handleSlide_iff h,
              reverseAlphaChain_mem_arcCycles_reverseAlpha_iff]
            exact e.property⟩ :=
  -- By definition, the new diagram is the slide of the reversed diagram with `α₂` reversed back.
  (congrArg
      (((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaCurveHomologyEquiv {H.alpha c})
      ((congrArg (handleSlideCurveHomology h) (H.reverseAlphaCurveHomologyEquiv_mk _ e)).trans
        (handleSlideCurveHomology_mk h _))).trans
    (((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaCurveHomologyEquiv_mk _ _)

variable (h) in
/-- *The homomorphism of curve homology groups is injective*, as a composite of two
identifications and the injective transport along the handle slide of the reversed diagram. -/
theorem oppositeHandleSlideCurveHomology_injective :
    Function.Injective (H.oppositeHandleSlideCurveHomology h) :=
  (AddEquiv.injective _).comp ((handleSlideCurveHomology_injective h).comp (AddEquiv.injective _))

variable (h) in
/-- *The slide transports the classes $`\varepsilon`*: the class $`\varepsilon(x, y)` of two old
generators in the new diagram is the image of their class in the old diagram. -/
@[simp]
theorem epsilon_oppositeHandleSlideGenerator (x y : H.Generator) :
    (H.oppositeHandleSlide h).epsilon (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) =
      H.oppositeHandleSlideCurveHomology h (H.epsilon x y) :=
  -- The new diagram and its old generators are, by definition, those of the slide of the reversed
  -- diagram, read with `α₂` reversed back.
  (((H.reverseAlpha {H.alpha c}).handleSlide h).epsilon_reverseAlphaGeneratorEquiv _ _ _).trans <|
    by rw [epsilon_handleSlideGenerator, epsilon_reverseAlphaGeneratorEquiv]; rfl

/-- The slide does not change the $`\varepsilon`-classes of the old generators: two of them lie in
the same class of the new diagram exactly when they lie in the same class of the old one. -/
@[simp]
theorem epsilonClass_oppositeHandleSlideGenerator_eq_iff :
    (H.oppositeHandleSlide h).epsilonClass (H.oppositeHandleSlideGenerator h x) =
        (H.oppositeHandleSlide h).epsilonClass (H.oppositeHandleSlideGenerator h y) ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq (H.oppositeHandleSlideCurveHomology_injective h)
    (H.epsilon_oppositeHandleSlideGenerator h)

variable (h) in
/-- The embedding of the $`\varepsilon`-classes of a diagram into those of the diagram after the
slide, sending the class of $`x` to the class of $`x` in the new diagram. -/
noncomputable def oppositeHandleSlideEpsilonClassEmbedding :
    H.EpsilonClass ↪ (H.oppositeHandleSlide h).EpsilonClass :=
  EpsilonClass.embedding (H.oppositeHandleSlideGenerator h) fun _ _ =>
    H.epsilonClass_oppositeHandleSlideGenerator_eq_iff

variable (h) in
/-- The embedding sends the class of {lean}`x` to the class of {lean}`x` in the new diagram. -/
@[simp]
theorem oppositeHandleSlideEpsilonClassEmbedding_epsilonClass (x : H.Generator) :
    H.oppositeHandleSlideEpsilonClassEmbedding h (H.epsilonClass x) =
      (H.oppositeHandleSlide h).epsilonClass (H.oppositeHandleSlideGenerator h x) :=
  EpsilonClass.embedding_epsilonClass _ _ x

variable (h) in
/-- *The slide transports the differences of $`\varepsilon`-classes*: the difference of the images
of two $`\varepsilon`-classes is the image of their difference in curve homology. -/
@[simp]
theorem EpsilonClass.epsilon_oppositeHandleSlideEpsilonClassEmbedding (d e : H.EpsilonClass) :
    EpsilonClass.epsilon (H.oppositeHandleSlide h) (H.oppositeHandleSlideEpsilonClassEmbedding h d)
        (H.oppositeHandleSlideEpsilonClassEmbedding h e) =
      H.oppositeHandleSlideCurveHomology h (EpsilonClass.epsilon H d e) :=
  EpsilonClass.epsilon_embedding _ (H.epsilon_oppositeHandleSlideGenerator h) d e

/-! ### Maslov indices, admissibility at a generator and niceness -/

variable [DecidableEq Region] [Fintype Point]

/-- *Nice handle slides preserve niceness*, when the two curves run oppositely along the region $`R`
of the slide (the opposite-orientation case of Ozsváth–Stipsicz–Szabó, Theorem 3.8). If the band
opens into a region $`D`, to the right of the $`\alpha`-arc starting at {lean}`a`, containing a
basepoint, the new diagram is nice: the new labels {forward_lean}`Sum.inr q` receive Euler
characteristic one and the old labels {lean}`Sum.inl r` keep $`\chi r`. -/
theorem IsNice.oppositeHandleSlide {χ : Region → ℤ} (hH : H.IsNice χ)
    (hD : ∃ z, H.basepoint z = H.alphaRight a) :
    (H.oppositeHandleSlide h).IsNice (Sum.elim χ 1) := by
  rw [oppositeHandleSlide_def, isNice_reverseAlpha]
  exact IsNice.handleSlide h ((isNice_reverseAlpha _ _).2 hH)
    (by simpa [reverseAlpha_alphaRight_of_notMem h.alpha_notMem_singleton] using hD)

variable [Fintype Region]

variable (h) in
/-- *The Maslov index is unchanged by the slide*: a transported domain between old generators
has the Maslov index of the original domain, for Euler characteristic one on the bigon and the
strips. -/
theorem maslovIndex_oppositeHandleSlide_handleSlideDomain (χ : Region → ℤ) (x y : H.Generator)
    (E : Region → ℤ) :
    (H.oppositeHandleSlide h).maslovIndex (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y)
        ((H.reverseAlpha {H.alpha c}).handleSlideDomain a c E) = H.maslovIndex χ x y E :=
  (DFunLike.congr_fun
      (((H.reverseAlpha {H.alpha c}).handleSlide h).maslovIndex_reverseAlpha _ _ _ _) _).trans <|
    (maslovIndex_handleSlide_handleSlideDomain h χ _ _ E).trans <|
      DFunLike.congr_fun (H.maslovIndex_reverseAlpha _ χ x y) E

variable (h) in
/-- The periodic Maslov indices at an old generator are unchanged by the slide. -/
theorem periodicMaslovIndices_oppositeHandleSlide (χ : Region → ℤ) (x : H.Generator) :
    (H.oppositeHandleSlide h).periodicMaslovIndices (Sum.elim χ 1)
        (H.oppositeHandleSlideGenerator h x) = H.periodicMaslovIndices χ x :=
  (((H.reverseAlpha {H.alpha c}).handleSlide h).periodicMaslovIndices_reverseAlpha _ _ _).trans <|
    (periodicMaslovIndices_handleSlide h χ _).trans <| H.periodicMaslovIndices_reverseAlpha _ χ x

variable {χ : Region → ℤ}

/-- The slide preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.oppositeHandleSlide (hH : H.WeaklyAdmissibleAt χ x) :
    (H.oppositeHandleSlide h).WeaklyAdmissibleAt (Sum.elim χ 1)
      (H.oppositeHandleSlideGenerator h x) :=
  (weaklyAdmissibleAt_reverseAlpha _ _).2 <|
    WeaklyAdmissibleAt.handleSlide h ((weaklyAdmissibleAt_reverseAlpha H _).2 hH)

/-- The slide preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.oppositeHandleSlide (hH : H.StronglyAdmissible χ x) :
    (H.oppositeHandleSlide h).StronglyAdmissible (Sum.elim χ 1)
      (H.oppositeHandleSlideGenerator h x) :=
  (stronglyAdmissible_reverseAlpha _ _).2 <|
    StronglyAdmissible.handleSlide h ((stronglyAdmissible_reverseAlpha H _).2 hH)

/-! ### The relative grading -/

variable [Fintype Basepoint]

variable (h) in
/-- Under the normalization of
{name}`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a
handle slide over a curve oriented oppositely does not change the relative grading of two old
generators, modulo the periodic Maslov indices at the source. -/
theorem coe_relativeGrading_oppositeHandleSlide
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.oppositeHandleSlide h).relativeGrading (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) : ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y := by
  -- Reverse `α₂`, apply the handle slide of the reversed diagram, and reverse `α₂` back.
  have hself' (x' : (H.reverseAlpha {H.alpha c}).Generator) (E : Region → ℤ)
      (hE : (H.reverseAlpha {H.alpha c}).IsDomainBetween x' x' E) :
      (H.reverseAlpha {H.alpha c}).maslovIndex χ x' x' E -
          2 * ∑ z, (E ((H.reverseAlpha {H.alpha c}).basepoint z) : ℚ) ∈
        (H.reverseAlpha {H.alpha c}).periodicMaslovIndices χ x' := by
    obtain ⟨x₁, rfl⟩ := (H.reverseAlphaGeneratorEquiv {H.alpha c}).surjective x'
    rw [maslovIndex_reverseAlpha, periodicMaslovIndices_reverseAlpha, reverseAlpha_basepoint]
    exact hself x₁ E ((H.isDomainBetween_reverseAlpha _).mp hE)
  have hslide := coe_relativeGrading_handleSlide h hself'
    (H.reverseAlphaGeneratorEquiv {H.alpha c} x) (H.reverseAlphaGeneratorEquiv {H.alpha c} y)
  rw [relativeGrading_reverseAlpha, periodicMaslovIndices_reverseAlpha] at hslide
  rwa [← ((H.reverseAlpha {H.alpha c}).handleSlide h).relativeGrading_reverseAlpha {H.alpha c}]
    at hslide

variable (h) in
/-- Under the normalization of
{name}`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a handle
slide over a curve oriented oppositely does not change the relative grading of two old
generators. -/
theorem relativeGrading_oppositeHandleSlide
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0) (y : H.Generator) :
    (H.oppositeHandleSlide h).relativeGrading (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
      (H.oppositeHandleSlideGenerator h y) = H.relativeGrading χ x y :=
  coe_injective_of_forall_maslovIndex_eq_zero hper
    (H.coe_relativeGrading_oppositeHandleSlide h hself x y)

end HeegaardRegionSystem

end TauCeti
