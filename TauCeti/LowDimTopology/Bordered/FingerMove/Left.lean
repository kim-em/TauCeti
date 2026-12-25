/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.FingerMove
public import TauCeti.LowDimTopology.Bordered.Reverse.Beta
import scripts.DocRoles

set_option doc.verso true

/-!
# Finger moves of a bordered diagram across a $`\beta`-arc having the finger on its left

The finger move {name}`TauCeti.BorderedHeegaardRegionSystem.fingerMove` pushes a finger of an
$`\alpha`-segment through the region $`R` to its left and across a $`\beta`-arc having $`R` to its
_right_. Winding an $`\alpha`-curve along a curve dual to it, as in the construction of admissible
and provincially admissible bordered diagrams, pushes such a finger across the $`\beta`-arcs of
consecutive regions, and these arcs may have the region of the finger on either side, depending on
the orientations of their $`\beta`-circles. This file constructs the move across a $`\beta`-arc
having $`R` to its _left_ ({forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`), as
{module -checked}`TauCeti.LowDimTopology.Heegaard.FingerMove.Left` does for closed diagrams.

*Construction.* Reversing the orientations of the $`\beta`-circles
({name}`TauCeti.BorderedHeegaardRegionSystem.reverseBeta`) exchanges the two sides of every
$`\beta`-arc. So the move is the finger move of the reversed diagram, with the orientations of the
$`\beta`-circles reversed back afterwards. Its data are a finger path $`P` of the reversed diagram
({name}`TauCeti.BorderedHeegaardRegionSystem.IsFingerPath` of $`P` for
{name}`TauCeti.BorderedHeegaardRegionSystem.reverseBeta` of $`H`). Read in the original diagram, the
finger crosses the $`\beta`-arc ending at $`\operatorname{betaStart}(P)`, which starts at
$`\operatorname{betaNext}^{-1}(\operatorname{betaStart}(P))`, and the condition that the region of
the finger lies to its left is the first condition of a finger path in the reversed diagram, which
reads
$`\operatorname{alphaLeft}(\operatorname{alphaStart}(P)) = \operatorname{betaLeft}(\operatorname{betaNext}^{-1}(\operatorname{betaStart}(P)))`.
The $`\beta`-sides recorded by the cut sets of $`P` are those of the reversed arcs: the left (right)
side of the reversed arc starting at $`q` is the right (left) side of the original arc ending at
$`q`.

*The new diagram.* As for
{forward_lean (ns := TauCeti.BorderedHeegaardRegionSystem.IsFingerPath)}`fingerMove`, the finger
crosses the $`\beta`-arc in the new points {lean}`Sum.inr 0` and then {lean}`Sum.inr 1` along the
$`\alpha`-curve, the cut-off piece of $`R` is the new region {lean}`Sum.inr 0` and the tip of the
finger is the bigon {lean}`Sum.inr 1`; the arcs, their ends and the pointed matched circle are
unchanged. Along the $`\beta`-circle, however, the new points follow each other in the _opposite_
order: the $`\beta`-arc from $`\operatorname{betaNext}^{-1}(\operatorname{betaStart}(P))` to
$`\operatorname{betaStart}(P)` is cut into arcs through {lean}`Sum.inr 1` and then
{lean}`Sum.inr 0`.

*Corners.* Every crossing is positive in the diagram or in the reversed diagram
({forward}`TauCeti.BorderedHeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`), so at every
crossing $`p` the corner on the left of the outgoing $`\alpha`-segment has a finger move through it
along {forward_lean}`TauCeti.BorderedHeegaardRegionSystem.FingerPath.corner p`:
{forward_lean (ns := TauCeti.BorderedHeegaardRegionSystem.IsFingerPath)}`fingerMove` at a positive
crossing, and
{forward_lean (ns := TauCeti.BorderedHeegaardRegionSystem.IsFingerPath)}`leftFingerMove` otherwise
({forward}`TauCeti.BorderedHeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`).

*Domains.* Since reversing the $`\beta`-circles changes neither the domains between generators, nor
their border classes, nor the periodic and provincial periodic domains, the transport of domains of
the finger move of the reversed diagram
({name}`TauCeti.BorderedHeegaardRegionSystem.fingerMoveDomain` for
{name}`TauCeti.BorderedHeegaardRegionSystem.reverseBeta` of $`H` and for $`P`), has all the
properties of the transport of
{forward_lean (ns := TauCeti.BorderedHeegaardRegionSystem.IsFingerPath)}`fingerMove`:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`), and
  transported domains keep their border classes
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.borderClass_leftFingerMove_fingerMoveDomain`);
* the periodic and the provincial periodic domains of the two diagrams correspond under transport
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv`,
  {forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMoveProvincialPeriodicDomainsEquiv`);
* admissibility and provincial admissibility pass to the new diagram
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.Admissible.leftFingerMove`,
  {forward}`TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.leftFingerMove`).

## Main definitions

* {forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`: the finger move across a
  $`\beta`-arc having the region of the finger to its left.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMoveGenerator`: an old generator in the
  new diagram.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv` and
  {forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMoveProvincialPeriodicDomainsEquiv`: the
  identifications of the periodic and of the provincial periodic domains.

## Main results

* {forward}`TauCeti.BorderedHeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`: at every
  crossing a corner finger move,
  {forward_lean (ns := TauCeti.BorderedHeegaardRegionSystem.IsFingerPath)}`fingerMove` or
  {forward_lean (ns := TauCeti.BorderedHeegaardRegionSystem.IsFingerPath)}`leftFingerMove`, applies.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`: domains
  between old generators.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_leftFingerMove_iff` and
  {forward}`TauCeti.BorderedHeegaardRegionSystem.mem_provincialPeriodicDomains_leftFingerMove_iff`:
  periodic and provincial periodic domains.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.Admissible.leftFingerMove` and
  {forward}`TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.leftFingerMove`:
  admissibility and provincial admissibility are preserved.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §4.4:
  admissibility and provincial admissibility of bordered Heegaard diagrams, achieved by isotopies
  of the $`\alpha`-curves.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5 (winding a curve to make a diagram
  admissible).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

/-! # Corners -/

/-- A crossing is positive in the reversed diagram exactly when it has the second of the two local
orientations allowed by {name}`TauCeti.HeegaardRegionSystem.IsCrossingCompatible` in the original
diagram. -/
theorem isPositiveCrossing_reverseBeta_iff {p : Point} :
    H.reverseBeta.IsPositiveCrossing p ↔
      H.alphaLeft (H.alphaNext.symm (.inl p)) = H.betaRight (H.betaNext.symm p) ∧
        H.alphaRight (H.alphaNext.symm (.inl p)) = H.betaRight p ∧
          H.alphaLeft (.inl p) = H.betaLeft (H.betaNext.symm p) ∧
            H.alphaRight (.inl p) = H.betaLeft p := by
  simp [isPositiveCrossing_iff]

/-- Every crossing is positive either in the diagram or in the diagram with the orientations of the
$`\beta`-circles reversed. -/
theorem isPositiveCrossing_or_reverseBeta (p : Point) :
    H.IsPositiveCrossing p ∨ H.reverseBeta.IsPositiveCrossing p := by
  rw [isPositiveCrossing_reverseBeta_iff, isPositiveCrossing_iff]
  exact HeegaardRegionSystem.isCrossingCompatible_iff.1 (H.crossingCompatible p)

/-- The regions beside the boundary intervals after a finger move do not see the orientations of
the $`\beta`-circles. -/
@[simp]
theorem fingerMoveBorderRegion_reverseBeta (P : FingerPath Point Arc n) :
    H.reverseBeta.fingerMoveBorderRegion P = H.fingerMoveBorderRegion P := by
  ext i
  rw [fingerMoveBorderRegion_apply, fingerMoveBorderRegion_apply, reverseBeta_borderRegion]

variable [DecidableEq Point] [DecidableEq Arc]

/-- At every crossing {lean}`p` a corner finger move of the $`\alpha`-segment starting at {lean}`p`
applies: across the $`\beta`-arc starting at {lean}`p` when the crossing is positive
({name}`TauCeti.BorderedHeegaardRegionSystem.fingerMove`), and otherwise across the $`\beta`-arc
ending at {lean}`p`, which then has the region of the finger to its left
({forward}`TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`). -/
theorem isFingerPath_corner_or_reverseBeta (p : Point) :
    H.IsFingerPath (.corner p) ∨ H.reverseBeta.IsFingerPath (.corner p) :=
  (H.isPositiveCrossing_or_reverseBeta p).imp H.isFingerPath_corner
    H.reverseBeta.isFingerPath_corner

/-! # The construction -/

variable {P : FingerPath Point Arc n} (hP : H.reverseBeta.IsFingerPath P)

variable {H} in
/-- The region of the finger of a finger path of the reversed diagram, to the left of the
$`\alpha`-segment starting at {lean}`P.alphaStart`, is the region to the left of the $`\beta`-arc
ending at {lean}`P.betaStart`. -/
theorem IsFingerPath.alphaLeft_alphaStart_eq_betaLeft_betaNext_symm_betaStart
    (hP : H.reverseBeta.IsFingerPath P) :
    H.alphaLeft P.alphaStart = H.betaLeft (H.betaNext.symm P.betaStart) := by
  simpa using hP.alphaLeft_alphaStart_eq_betaRight_betaStart

/-- *The finger move across a $`\beta`-arc having the region of the finger to its left.* Push a
finger of the $`\alpha`-segment starting at {lean}`P.alphaStart` through the region $`R` to its left
and across the $`\beta`-arc ending at {lean}`P.betaStart`, which has $`R` to its left. This is the
finger move of the diagram with reversed $`\beta`-circles, in which that arc starts at
{lean}`P.betaStart` and has $`R` to its right, with the $`\beta`-circles reversed back. The finger
crosses the $`\beta`-arc in the new points {lean}`Sum.inr 0` and then {lean}`Sum.inr 1` along the
$`\alpha`-curve, and {lean}`Sum.inr 1` and then {lean}`Sum.inr 0` along the $`\beta`-circle. It cuts
$`R` into the piece {lean}`Sum.inr 0` recorded by {lean}`P` and the rest, and its tip is the bigon
{lean}`Sum.inr 1`. -/
def leftFingerMove :
    BorderedHeegaardRegionSystem g n Arc AlphaCircle (Point ⊕ Fin 2) (Region ⊕ Fin 2) :=
  (H.reverseBeta.fingerMove hP).reverseBeta

theorem leftFingerMove_def : H.leftFingerMove hP = (H.reverseBeta.fingerMove hP).reverseBeta :=
  (rfl)

/-- Reversing the $`\beta`-circles of the new diagram gives the finger move of the reversed diagram.
-/
@[simp]
theorem reverseBeta_leftFingerMove :
    (H.leftFingerMove hP).reverseBeta = H.reverseBeta.fingerMove hP :=
  reverseBeta_reverseBeta _

/-! # The curves and regions of the new diagram -/

/-- The new points lie on the $`\alpha`-curve of the start of the $`\alpha`-segment of the finger.
-/
@[simp]
theorem leftFingerMove_alpha :
    (H.leftFingerMove hP).alpha = Sum.elim H.alpha fun _ => H.alphaCurve P.alphaStart := by
  rw [leftFingerMove_def, reverseBeta_alpha, fingerMove_alpha, reverseBeta_alpha,
    reverseBeta_alphaCurve]

/-- The new points lie on the $`\beta`-circle of {lean}`P.betaStart`, the end of the $`\beta`-arc of
the finger. -/
@[simp]
theorem leftFingerMove_beta :
    (H.leftFingerMove hP).beta = Sum.elim H.beta fun _ => H.beta P.betaStart := by
  rw [leftFingerMove_def, reverseBeta_beta, fingerMove_beta, reverseBeta_beta]

/-- The ends of the arcs on the boundary are unchanged. -/
@[simp]
theorem leftFingerMove_arcEnd : (H.leftFingerMove hP).arcEnd = H.arcEnd := by
  rw [leftFingerMove_def, reverseBeta_arcEnd, fingerMove_arcEnd, reverseBeta_arcEnd]

/-- The matching of the boundary points is unchanged. -/
@[simp]
theorem leftFingerMove_matching : (H.leftFingerMove hP).matching = H.matching := by
  rw [leftFingerMove_def, reverseBeta_matching, fingerMove_matching, reverseBeta_matching]

/-- The successor along the $`\alpha`-curves after a finger move does not see the orientations of
the $`\beta`-circles. -/
@[simp]
theorem fingerMoveAlphaNext_reverseBeta (P : FingerPath Point Arc n) :
    H.reverseBeta.fingerMoveAlphaNext P = H.fingerMoveAlphaNext P := by
  rw [fingerMoveAlphaNext_def, fingerMoveAlphaNext_def, reverseBeta_alphaNext]

/-- Along the $`\alpha`-curves the left finger move splices in the new points as the finger move
does: {lean}`Sum.inr 0` and then {lean}`Sum.inr 1` follow the start of the $`\alpha`-segment of the
finger. -/
@[simp]
theorem leftFingerMove_alphaNext :
    (H.leftFingerMove hP).alphaNext = H.fingerMoveAlphaNext P := by
  rw [leftFingerMove_def, reverseBeta_alphaNext, fingerMove_alphaNext,
    fingerMoveAlphaNext_reverseBeta]

/-- The regions to the left of the $`\alpha`-segments are those of the finger move of the reversed
diagram. -/
@[simp]
theorem leftFingerMove_alphaLeft :
    (H.leftFingerMove hP).alphaLeft = H.reverseBeta.fingerMoveAlphaLeft P := by
  rw [leftFingerMove_def, reverseBeta_alphaLeft, fingerMove_alphaLeft]

/-- The regions to the right of the $`\alpha`-segments are those of the finger move of the reversed
diagram. -/
@[simp]
theorem leftFingerMove_alphaRight :
    (H.leftFingerMove hP).alphaRight = H.reverseBeta.fingerMoveAlphaRight P := by
  rw [leftFingerMove_def, reverseBeta_alphaRight, fingerMove_alphaRight]

/-- The successor along the $`\beta`-circles after the move is the predecessor in the finger move of
the reversed diagram. -/
theorem leftFingerMove_betaNext :
    (H.leftFingerMove hP).betaNext = (H.reverseBeta.fingerMoveBetaNext P).symm := by
  rw [leftFingerMove_def, reverseBeta_betaNext, fingerMove_betaNext]

/-- The region to the left of the $`\beta`-arc starting at {lean}`q` is the region to the right of
the arc of the finger move of the reversed diagram ending at {lean}`q`. -/
@[simp]
theorem leftFingerMove_betaLeft (q : Point ⊕ Fin 2) :
    (H.leftFingerMove hP).betaLeft q =
      H.reverseBeta.fingerMoveBetaRight P ((H.reverseBeta.fingerMoveBetaNext P).symm q) := by
  rw [leftFingerMove_def, reverseBeta_betaLeft, fingerMove_betaRight, fingerMove_betaNext]

/-- The region to the right of the $`\beta`-arc starting at {lean}`q` is the region to the left of
the arc of the finger move of the reversed diagram ending at {lean}`q`. -/
@[simp]
theorem leftFingerMove_betaRight (q : Point ⊕ Fin 2) :
    (H.leftFingerMove hP).betaRight q =
      H.reverseBeta.fingerMoveBetaLeft P ((H.reverseBeta.fingerMoveBetaNext P).symm q) := by
  rw [leftFingerMove_def, reverseBeta_betaRight, fingerMove_betaLeft, fingerMove_betaNext]

/-- The regions beside the boundary intervals are those of the finger move: the cut-off piece for
the intervals recorded by {lean}`P`, and the old regions for the others. -/
@[simp]
theorem leftFingerMove_borderRegion :
    (H.leftFingerMove hP).borderRegion = H.fingerMoveBorderRegion P := by
  rw [leftFingerMove_def, reverseBeta_borderRegion, fingerMove_borderRegion,
    fingerMoveBorderRegion_reverseBeta]

/-- The $`\beta`-arc of the finger, from {lean}`H.betaNext.symm P.betaStart` to {lean}`P.betaStart`,
first meets the new point {lean}`Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inl_betaNext_symm_betaStart :
    (H.leftFingerMove hP).betaNext (.inl (H.betaNext.symm P.betaStart)) = .inr 1 := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_betaNext_betaStart P

/-- Along the $`\beta`-circle the new point {lean}`Sum.inr 0` follows {lean}`Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_one : (H.leftFingerMove hP).betaNext (.inr 1) = .inr 0 := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_one]

/-- After {lean}`Sum.inr 0` the $`\beta`-arc of the finger reaches {lean}`P.betaStart`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_zero :
    (H.leftFingerMove hP).betaNext (.inr 0) = .inl P.betaStart := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_zero]

/-- Away from the $`\beta`-arc of the finger, the successor along the $`\beta`-circles is unchanged.
-/
@[simp]
theorem leftFingerMove_betaNext_inl_of_ne {q : Point} (hq : q ≠ H.betaNext.symm P.betaStart) :
    (H.leftFingerMove hP).betaNext (.inl q) = .inl (H.betaNext q) := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_of_ne (P := P) (by simpa using hq)

/-! # Generators -/

/-- A generator of the original diagram is a generator of the diagram after the move, using neither
of the new points. -/
def leftFingerMoveGenerator (x : H.Generator) : (H.leftFingerMove hP).Generator :=
  (H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv
    (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv x))

/-- The point of {lean}`H.leftFingerMoveGenerator hP x` on the $`\beta`-circle {lean}`j` is that of
{lean}`x`. -/
@[simp]
theorem leftFingerMoveGenerator_point (x : H.Generator) (j : Fin g) :
    (H.leftFingerMoveGenerator hP x).point j = .inl (x.point j) := by
  simp [leftFingerMoveGenerator]

theorem leftFingerMoveGenerator_injective : Function.Injective (H.leftFingerMoveGenerator hP) :=
  ((H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv.injective.comp
    (H.reverseBeta.fingerMoveGenerator_injective hP)).comp H.reverseBetaGeneratorEquiv.injective

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem leftFingerMoveGenerator_inj {x y : H.Generator} :
    H.leftFingerMoveGenerator hP x = H.leftFingerMoveGenerator hP y ↔ x = y :=
  (H.leftFingerMoveGenerator_injective hP).eq_iff

/-- An old generator occupies the same $`\alpha`-arcs in the new diagram. -/
@[simp]
theorem occupied_leftFingerMoveGenerator (x : H.Generator) :
    (H.leftFingerMove hP).occupied (H.leftFingerMoveGenerator hP x) = H.occupied x :=
  ((H.reverseBeta.fingerMove hP).occupied_reverseBetaGeneratorEquiv _).trans <|
    (H.reverseBeta.occupied_fingerMoveGenerator hP _).trans (H.occupied_reverseBetaGeneratorEquiv x)

/-- The $`0`-chain of an old generator in the new diagram is its old $`0`-chain, vanishing at the
new points. -/
@[simp]
theorem generatorChain_leftFingerMoveGenerator (x : H.Generator) :
    (H.leftFingerMove hP).generatorChain (H.leftFingerMoveGenerator hP x) =
      Sum.elim (H.generatorChain x) 0 :=
  ((H.reverseBeta.fingerMove hP).generatorChain_reverseBetaGeneratorEquiv _).trans <|
    (H.reverseBeta.generatorChain_fingerMoveGenerator hP _).trans <| by
      rw [generatorChain_reverseBetaGeneratorEquiv]

/-! # Domains and periodic domains -/

variable {hP} {x y : H.Generator} in
/-- A transported domain connects the old generators {lean}`x` and {lean}`y` in the new diagram
exactly when it connects them in the old one. -/
theorem isDomainBetween_leftFingerMove_fingerMoveDomain_iff {D : Region → ℤ} :
    (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) (H.reverseBeta.fingerMoveDomain P D) ↔
      H.IsDomainBetween x y D :=
  (isDomainBetween_reverseBeta _).trans <|
    (H.reverseBeta.isDomainBetween_fingerMove_fingerMoveDomain_iff).trans <|
      isDomainBetween_reverseBeta _

variable {hP} {x y : H.Generator} in
/-- A domain of the new diagram connects two old generators exactly when it is the transport of its
restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_leftFingerMove_iff {D : Region ⊕ Fin 2 → ℤ} :
    (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) D ↔
      D = H.reverseBeta.fingerMoveDomain P (D ∘ Sum.inl) ∧ H.IsDomainBetween x y (D ∘ Sum.inl) :=
  (isDomainBetween_reverseBeta _).trans <|
    (H.reverseBeta.isDomainBetween_fingerMove_iff).trans <| and_congr_right' <|
      isDomainBetween_reverseBeta _

/-- *The border class is unchanged by the move*: a transported domain has the old multiplicities
beside the intervals of the boundary. -/
@[simp]
theorem borderClass_leftFingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.leftFingerMove hP).borderClass (H.reverseBeta.fingerMoveDomain P D) = H.borderClass D := by
  rw [leftFingerMove_def, borderClass_reverseBeta, borderClass_fingerMove_fingerMoveDomain,
    borderClass_reverseBeta]

/-- The new diagram has the periodic domains of the finger move of the reversed diagram. -/
@[simp]
theorem periodicDomains_leftFingerMove :
    (H.leftFingerMove hP).periodicDomains = (H.reverseBeta.fingerMove hP).periodicDomains :=
  periodicDomains_reverseBeta _

/-- The new diagram has the provincial periodic domains of the finger move of the reversed
diagram. -/
@[simp]
theorem provincialPeriodicDomains_leftFingerMove :
    (H.leftFingerMove hP).provincialPeriodicDomains =
      (H.reverseBeta.fingerMove hP).provincialPeriodicDomains :=
  provincialPeriodicDomains_reverseBeta _

variable {hP} in
/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem fingerMoveDomain_mem_periodicDomains_leftFingerMove_iff {Q : Region → ℤ} :
    H.reverseBeta.fingerMoveDomain P Q ∈ (H.leftFingerMove hP).periodicDomains ↔
      Q ∈ H.periodicDomains := by
  rw [periodicDomains_leftFingerMove,
    H.reverseBeta.fingerMoveDomain_mem_periodicDomains_fingerMove_iff, periodicDomains_reverseBeta]

variable {hP} in
/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_leftFingerMove_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.leftFingerMove hP).periodicDomains ↔
      Q = H.reverseBeta.fingerMoveDomain P (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.periodicDomains := by
  rw [periodicDomains_leftFingerMove, H.reverseBeta.mem_periodicDomains_fingerMove_iff,
    periodicDomains_reverseBeta]

variable {hP} in
/-- A transported domain is a provincial periodic domain in the new diagram exactly when it is one
in the old diagram. -/
theorem fingerMoveDomain_mem_provincialPeriodicDomains_leftFingerMove_iff {Q : Region → ℤ} :
    H.reverseBeta.fingerMoveDomain P Q ∈ (H.leftFingerMove hP).provincialPeriodicDomains ↔
      Q ∈ H.provincialPeriodicDomains := by
  rw [provincialPeriodicDomains_leftFingerMove,
    H.reverseBeta.fingerMoveDomain_mem_provincialPeriodicDomains_fingerMove_iff,
    provincialPeriodicDomains_reverseBeta]

variable {hP} in
/-- A domain of the new diagram is a provincial periodic domain exactly when it is the transport of
its restriction to the old regions and that restriction is a provincial periodic domain. -/
theorem mem_provincialPeriodicDomains_leftFingerMove_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.leftFingerMove hP).provincialPeriodicDomains ↔
      Q = H.reverseBeta.fingerMoveDomain P (Q ∘ Sum.inl) ∧
        Q ∘ Sum.inl ∈ H.provincialPeriodicDomains := by
  rw [provincialPeriodicDomains_leftFingerMove,
    H.reverseBeta.mem_provincialPeriodicDomains_fingerMove_iff,
    provincialPeriodicDomains_reverseBeta]

/-- *The periodic domains are unchanged by the move*: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
def leftFingerMovePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.leftFingerMove hP).periodicDomains :=
  (AddEquiv.addSubgroupCongr H.periodicDomains_reverseBeta.symm).trans <|
    (H.reverseBeta.fingerMovePeriodicDomainsEquiv hP).trans <|
      AddEquiv.addSubgroupCongr (H.periodicDomains_leftFingerMove hP).symm

@[simp]
theorem coe_leftFingerMovePeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (H.leftFingerMovePeriodicDomainsEquiv hP Q : Region ⊕ Fin 2 → ℤ) =
      H.reverseBeta.fingerMoveDomain P Q := by
  simp [leftFingerMovePeriodicDomainsEquiv]

@[simp]
theorem coe_leftFingerMovePeriodicDomainsEquiv_symm_apply
    (Q : (H.leftFingerMove hP).periodicDomains) :
    ((H.leftFingerMovePeriodicDomainsEquiv hP).symm Q : Region → ℤ) =
      (Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl := by
  simp [leftFingerMovePeriodicDomainsEquiv]

/-- *The provincial periodic domains are unchanged by the move*: transporting domains identifies
the provincial periodic domains of the original diagram with those of the new one. -/
def leftFingerMoveProvincialPeriodicDomainsEquiv :
    H.provincialPeriodicDomains ≃+ (H.leftFingerMove hP).provincialPeriodicDomains :=
  (AddEquiv.addSubgroupCongr H.provincialPeriodicDomains_reverseBeta.symm).trans <|
    (H.reverseBeta.fingerMoveProvincialPeriodicDomainsEquiv hP).trans <|
      AddEquiv.addSubgroupCongr (H.provincialPeriodicDomains_leftFingerMove hP).symm

@[simp]
theorem coe_leftFingerMoveProvincialPeriodicDomainsEquiv_apply (Q : H.provincialPeriodicDomains) :
    (H.leftFingerMoveProvincialPeriodicDomainsEquiv hP Q : Region ⊕ Fin 2 → ℤ) =
      H.reverseBeta.fingerMoveDomain P Q := by
  simp [leftFingerMoveProvincialPeriodicDomainsEquiv]

@[simp]
theorem coe_leftFingerMoveProvincialPeriodicDomainsEquiv_symm_apply
    (Q : (H.leftFingerMove hP).provincialPeriodicDomains) :
    ((H.leftFingerMoveProvincialPeriodicDomainsEquiv hP).symm Q : Region → ℤ) =
      (Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl := by
  simp [leftFingerMoveProvincialPeriodicDomainsEquiv]

/-- The move preserves admissibility: a nonnegative periodic domain of the new diagram restricts to
a nonnegative periodic domain of the old one. -/
theorem Admissible.leftFingerMove (h : H.Admissible) : (H.leftFingerMove hP).Admissible :=
  (admissible_reverseBeta _).2 <|
    Admissible.fingerMove (H := H.reverseBeta) hP ((admissible_reverseBeta H).2 h)

/-- The move preserves provincial admissibility: a nonnegative provincial periodic domain of the
new diagram restricts to a nonnegative provincial periodic domain of the old one. -/
theorem ProvinciallyAdmissible.leftFingerMove (h : H.ProvinciallyAdmissible) :
    (H.leftFingerMove hP).ProvinciallyAdmissible :=
  (provinciallyAdmissible_reverseBeta _).2 <|
    ProvinciallyAdmissible.fingerMove (H := H.reverseBeta) hP
      ((provinciallyAdmissible_reverseBeta H).2 h)

end BorderedHeegaardRegionSystem

end TauCeti
