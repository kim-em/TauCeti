/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Summand
public import TauCeti.LowDimTopology.Heegaard.Reverse.Summand
import scripts.DocRoles

set_option doc.verso true

/-!
# Finger moves across a $`\beta`-arc having the finger on its left

The finger move {name}`TauCeti.HeegaardRegionSystem.fingerMove` pushes a finger of an $`\alpha`-arc
through the region $`R` to its left and across a $`\beta`-arc having $`R` to its _right_. Winding an
$`\alpha`-curve along a curve on the surface, as in the construction of admissible diagrams, pushes
such a finger across the $`\beta`-arcs of consecutive regions, and these arcs may have the region of
the finger on either side, depending on the orientations of their $`\beta`-curves. This file
constructs the move across a $`\beta`-arc having $`R` to its _left_
({forward}`TauCeti.HeegaardRegionSystem.leftFingerMove`).

*Construction.* Reversing the orientations of the $`\beta`-curves
({name}`TauCeti.HeegaardRegionSystem.reverseBeta`) exchanges the two sides of every $`\beta`-arc. So
the move is the finger move of the reversed diagram, with the orientations of the $`\beta`-curves
reversed back afterwards. Its data are a finger path $`P` of the reversed diagram
($`\operatorname{IsFingerPath}(\operatorname{reverseBeta}(H), P)`). Read in the original diagram,
the finger crosses the $`\beta`-arc ending at $`\operatorname{betaStart}(P)`, which starts at
$`\operatorname{betaNext}(H)^{-1}(\operatorname{betaStart}(P))`, and the condition that the region
of the finger lies to its left is the first condition of a finger path in the reversed diagram,
$`\operatorname{alphaLeft}(\operatorname{reverseBeta}(H), \operatorname{alphaStart}(P)) = \operatorname{betaRight}(\operatorname{reverseBeta}(H), \operatorname{betaStart}(P))`,
which reads
$`\operatorname{alphaLeft}(H, \operatorname{alphaStart}(P)) = \operatorname{betaLeft}(H, \operatorname{betaNext}(H)^{-1}(\operatorname{betaStart}(P)))`.
The $`\beta`-sides recorded by the cut sets of $`P` are those of the reversed arcs: the left (right)
side of the reversed arc starting at $`q` is the right (left) side of the original arc ending at
$`q`.

*The new diagram.* As for
{forward_lean (ns := TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt)}`fingerMove`, the finger
crosses the $`\beta`-arc in the new points {lean}`Sum.inr 0` and then {lean}`Sum.inr 1` along the
$`\alpha`-curve, the cut-off piece of $`R` is the new region {lean}`Sum.inr 0` and the tip of the
finger is the bigon {lean}`Sum.inr 1`. Along the $`\beta`-curve, however, the new points follow each
other in the _opposite_ order: the $`\beta`-arc from
$`\operatorname{betaNext}(H)^{-1}(\operatorname{betaStart}(P))` to $`\operatorname{betaStart}(P)` is
cut into arcs through {lean}`Sum.inr 1` and then {lean}`Sum.inr 0`
({forward}`TauCeti.HeegaardRegionSystem.leftFingerMove_betaNext_inl_betaNext_symm_betaStart`,
{forward}`TauCeti.HeegaardRegionSystem.leftFingerMove_betaNext_inr_one`,
{forward}`TauCeti.HeegaardRegionSystem.leftFingerMove_betaNext_inr_zero`).

*Domains.* Since reversing the $`\beta`-curves changes neither the domains between generators, nor
the periodic domains, nor the Maslov indices, the transport of domains of the finger move of the
reversed diagram, $`\operatorname{fingerMoveDomain}(\operatorname{reverseBeta}(H), P)`, has all the
properties of the transport of
{forward_lean (ns := TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt)}`fingerMove`: a domain of the
new diagram connects two old generators exactly when it is the transport of its restriction to the
old regions and that restriction connects them
({forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`); the periodic domains
of the two diagrams correspond
({forward}`TauCeti.HeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv`); transported domains
keep their Maslov indices
({forward}`TauCeti.HeegaardRegionSystem.maslovIndex_leftFingerMove_fingerMoveDomain`); weak
admissibility, and weak and strong admissibility at an old generator, pass to the new diagram; and
the relative grading of old generators is unchanged
({forward}`TauCeti.HeegaardRegionSystem.coe_relativeGrading_leftFingerMove`,
{forward}`TauCeti.HeegaardRegionSystem.relativeGrading_leftFingerMove`, from
{name}`TauCeti.HeegaardRegionSystem.coe_relativeGrading_fingerMove` for the reversed diagram and
{name}`TauCeti.HeegaardRegionSystem.relativeGrading_reverseBeta`). Along the $`\alpha`-curves and
for the Euler characteristics of the new regions, the two moves agree:
{name}`TauCeti.HeegaardRegionSystem.fingerMoveAlphaNext` and
{name}`TauCeti.HeegaardRegionSystem.fingerMoveEuler` do not see the orientations of the
$`\beta`-curves ({forward}`TauCeti.HeegaardRegionSystem.fingerMoveAlphaNext_reverseBeta`,
{forward}`TauCeti.HeegaardRegionSystem.fingerMoveEuler_reverseBeta`).

*Corners.* Every crossing is positive in the diagram or in the reversed diagram
({forward}`TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`), so at every crossing
$`p` the corner on the left of the outgoing $`\alpha`-arc has a finger move through it along
{forward_lean}`TauCeti.HeegaardRegionSystem.FingerPath.corner p`. At a positive crossing this corner
lies between the outgoing $`\alpha`-arc and the outgoing $`\beta`-arc, and the move is
{forward_lean (ns := TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt)}`fingerMove`. At a crossing
positive in the reversed diagram it lies between the outgoing $`\alpha`-arc and the $`\beta`-arc
ending at $`p`, and the move is
{forward_lean (ns := TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt)}`leftFingerMove`, with the
finger path given by {name}`TauCeti.HeegaardRegionSystem.isFingerPath_corner` of the reversed
diagram ({forward}`TauCeti.HeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`).

*$`\varepsilon`-classes.* Reversing the $`\beta`-curves identifies the groups in which the classes
$`\varepsilon(x, y)` live and carries $`\varepsilon(x, y)` to $`\varepsilon(x, y)`
({name}`TauCeti.HeegaardRegionSystem.reverseBetaCurveHomologyEquiv`). Composing these
identifications with the subdivision of chains along the finger move of the reversed diagram
({name}`TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology`) gives an injective homomorphism of
curve homology groups ({forward}`TauCeti.HeegaardRegionSystem.leftFingerMoveCurveHomology`) carrying
$`\varepsilon(x, y)` to the class of the same old generators in the new diagram
({forward}`TauCeti.HeegaardRegionSystem.epsilon_leftFingerMoveGenerator`). So the move preserves and
reflects lying in the same $`\varepsilon`-class
({forward}`TauCeti.HeegaardRegionSystem.epsilonClass_leftFingerMoveGenerator_eq_iff`), and embeds
the $`\varepsilon`-classes of the old diagram into those of the new one, compatibly with their
differences ({forward}`TauCeti.HeegaardRegionSystem.leftFingerMoveEpsilonClassEmbedding`).

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.leftFingerMove`: the finger move across a $`\beta`-arc
  having the region of the finger to its left.
* {forward}`TauCeti.HeegaardRegionSystem.leftFingerMoveGenerator`: an old generator in the new
  diagram.
* {forward}`TauCeti.HeegaardRegionSystem.leftFingerMovePeriodicDomainsEquiv`: the periodic domains
  of the two diagrams are identified by transport.
* {forward}`TauCeti.HeegaardRegionSystem.leftFingerMoveCurveHomology`: the homomorphism of curve
  homology groups.
* {forward}`TauCeti.HeegaardRegionSystem.leftFingerMoveEpsilonClassEmbedding`: the embedding of
  $`\varepsilon`-classes.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_reverseBeta`: every crossing is
  positive in the diagram or in the reversed diagram.
* {forward}`TauCeti.HeegaardRegionSystem.isFingerPath_corner_or_reverseBeta`: at every crossing a
  corner finger move,
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt)}`fingerMove` or
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt)}`leftFingerMove`, applies.
* {forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`: domains between old
  generators.
* {forward}`TauCeti.HeegaardRegionSystem.mem_periodicDomains_leftFingerMove_iff`: periodic domains.
* {forward}`TauCeti.HeegaardRegionSystem.maslovIndex_leftFingerMove_fingerMoveDomain`,
  {forward}`TauCeti.HeegaardRegionSystem.periodicMaslovIndices_leftFingerMove`: Maslov indices are
  unchanged.
* {forward}`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.leftFingerMove`,
  {forward}`TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.leftFingerMove` and
  {forward}`TauCeti.HeegaardRegionSystem.StronglyAdmissible.leftFingerMove`: admissibility is
  preserved.
* {forward}`TauCeti.HeegaardRegionSystem.coe_relativeGrading_leftFingerMove` and
  {forward}`TauCeti.HeegaardRegionSystem.relativeGrading_leftFingerMove`: the relative grading of
  old generators is unchanged.
* {forward}`TauCeti.HeegaardRegionSystem.epsilon_leftFingerMoveGenerator` and
  {forward}`TauCeti.HeegaardRegionSystem.epsilonClass_leftFingerMoveGenerator_eq_iff`: the move
  transports the classes $`\varepsilon(x, y)`, and preserves and reflects lying in the same
  $`\varepsilon`-class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes $`\varepsilon(x, y)`)
  and §5 (winding a curve to make a diagram admissible).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- A crossing is positive in the reversed diagram exactly when it has the second of the two local
orientations allowed by {name}`TauCeti.HeegaardRegionSystem.IsCrossingCompatible` in the original
diagram. -/
theorem isPositiveCrossing_reverseBeta_iff {p : Point} :
    H.reverseBeta.IsPositiveCrossing p ↔
      H.alphaLeft (H.alphaNext.symm p) = H.betaRight (H.betaNext.symm p) ∧
        H.alphaRight (H.alphaNext.symm p) = H.betaRight p ∧
          H.alphaLeft p = H.betaLeft (H.betaNext.symm p) ∧ H.alphaRight p = H.betaLeft p := by
  simp [isPositiveCrossing_iff]

/-- Every crossing is positive either in the diagram or in the diagram with the orientations of the
$`\beta`-curves reversed. -/
theorem isPositiveCrossing_or_reverseBeta (p : Point) :
    H.IsPositiveCrossing p ∨ H.reverseBeta.IsPositiveCrossing p := by
  rw [isPositiveCrossing_reverseBeta_iff, isPositiveCrossing_iff]
  exact isCrossingCompatible_iff.1 (H.crossingCompatible p)

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.reverseBeta.IsFingerPath P)

/-- At every crossing {lean}`p` a corner finger move of the $`\alpha`-arc starting at {lean}`p`
applies: across the $`\beta`-arc starting at {lean}`p` when the crossing is positive
({name}`TauCeti.HeegaardRegionSystem.fingerMove`), and otherwise across the $`\beta`-arc ending at
{lean}`p`, which then has the region of the finger to its left
({forward}`TauCeti.HeegaardRegionSystem.leftFingerMove`). -/
theorem isFingerPath_corner_or_reverseBeta (p : Point) :
    H.IsFingerPath (.corner p) ∨ H.reverseBeta.IsFingerPath (.corner p) :=
  (H.isPositiveCrossing_or_reverseBeta p).imp H.isFingerPath_corner
    H.reverseBeta.isFingerPath_corner

variable {H} in
/-- The region of the finger of a finger path of the reversed diagram, to the left of the
$`\alpha`-arc starting at {lean}`P.alphaStart`, is the region to the left of the $`\beta`-arc ending
at {lean}`P.betaStart`. -/
theorem IsFingerPath.alphaLeft_alphaStart_eq_betaLeft_betaNext_symm_betaStart
    (hP : H.reverseBeta.IsFingerPath P) :
    H.alphaLeft P.alphaStart = H.betaLeft (H.betaNext.symm P.betaStart) := by
  simpa using hP.alphaLeft_alphaStart_eq_betaRight_betaStart

/-- *The finger move across a $`\beta`-arc having the region of the finger to its left.* Push a
finger of the $`\alpha`-arc starting at {lean}`P.alphaStart` through the region $`R` to its left and
across the $`\beta`-arc ending at {lean}`P.betaStart`, which has $`R` to its left. This is the
finger move of the diagram with reversed $`\beta`-curves, in which that arc starts at
{lean}`P.betaStart` and has $`R` to its right, with the $`\beta`-curves reversed back. The finger
crosses the $`\beta`-arc in the new points {lean}`Sum.inr 0` and then {lean}`Sum.inr 1` along the
$`\alpha`-curve, and {lean}`Sum.inr 1` and then {lean}`Sum.inr 0` along the $`\beta`-curve. It cuts
$`R` into the piece {lean}`Sum.inr 0` recorded by {lean}`P` and the rest, and its tip is the bigon
{lean}`Sum.inr 1`. -/
def leftFingerMove : HeegaardRegionSystem n (Point ⊕ Fin 2) (Region ⊕ Fin 2) Basepoint :=
  (H.reverseBeta.fingerMove hP).reverseBeta

theorem leftFingerMove_def : H.leftFingerMove hP = (H.reverseBeta.fingerMove hP).reverseBeta :=
  (rfl)

/-- Reversing the $`\beta`-curves of the new diagram gives the finger move of the reversed diagram.
-/
@[simp]
theorem reverseBeta_leftFingerMove :
    (H.leftFingerMove hP).reverseBeta = H.reverseBeta.fingerMove hP :=
  reverseBeta_reverseBeta _

/-! ### The curves and regions of the new diagram -/

/-- The new points lie on the $`\alpha`-curve of the start of the $`\alpha`-arc of the finger. -/
@[simp]
theorem leftFingerMove_alpha :
    (H.leftFingerMove hP).alpha = Sum.elim H.alpha fun _ => H.alpha P.alphaStart := by
  rw [leftFingerMove_def, reverseBeta_alpha, fingerMove_alpha, reverseBeta_alpha]

/-- The new points lie on the $`\beta`-curve of {lean}`P.betaStart`, the end of the $`\beta`-arc of
the finger. -/
@[simp]
theorem leftFingerMove_beta :
    (H.leftFingerMove hP).beta = Sum.elim H.beta fun _ => H.beta P.betaStart := by
  rw [leftFingerMove_def, reverseBeta_beta, fingerMove_beta, reverseBeta_beta]

/-- The regions to the left of the $`\alpha`-arcs are those of the finger move of the reversed
diagram. -/
@[simp]
theorem leftFingerMove_alphaLeft :
    (H.leftFingerMove hP).alphaLeft = H.reverseBeta.fingerMoveAlphaLeft P := by
  rw [leftFingerMove_def, reverseBeta_alphaLeft, fingerMove_alphaLeft]

/-- The regions to the right of the $`\alpha`-arcs are those of the finger move of the reversed
diagram. -/
@[simp]
theorem leftFingerMove_alphaRight :
    (H.leftFingerMove hP).alphaRight = H.reverseBeta.fingerMoveAlphaRight P := by
  rw [leftFingerMove_def, reverseBeta_alphaRight, fingerMove_alphaRight]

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

/-- The basepoints lie in the old regions containing them. -/
@[simp]
theorem leftFingerMove_basepoint : (H.leftFingerMove hP).basepoint = Sum.inl ∘ H.basepoint := by
  rw [leftFingerMove_def, reverseBeta_basepoint, fingerMove_basepoint, reverseBeta_basepoint]

/-! ### The order of the new points along the curves -/

/-- The successor along the $`\alpha`-curves after a finger move does not see the orientations of
the $`\beta`-curves. -/
@[simp]
theorem fingerMoveAlphaNext_reverseBeta (P : FingerPath Point) :
    H.reverseBeta.fingerMoveAlphaNext P = H.fingerMoveAlphaNext P := by
  rw [fingerMoveAlphaNext_def, fingerMoveAlphaNext_def, reverseBeta_alphaNext]

/-- Along the $`\alpha`-curves the left finger move splices in the new points as the finger move
does: {lean}`Sum.inr 0` and then {lean}`Sum.inr 1` follow the start of the $`\alpha`-arc of the
finger. -/
@[simp]
theorem leftFingerMove_alphaNext :
    (H.leftFingerMove hP).alphaNext = H.fingerMoveAlphaNext P := by
  rw [leftFingerMove_def, reverseBeta_alphaNext, fingerMove_alphaNext,
    fingerMoveAlphaNext_reverseBeta]

/-- The successor along the $`\beta`-curves after the move is the predecessor in the finger move of
the reversed diagram. -/
theorem leftFingerMove_betaNext :
    (H.leftFingerMove hP).betaNext = (H.reverseBeta.fingerMoveBetaNext P).symm := by
  rw [leftFingerMove_def, reverseBeta_betaNext, fingerMove_betaNext]

/-- The $`\beta`-arc of the finger, from {lean}`H.betaNext.symm P.betaStart` to {lean}`P.betaStart`,
first meets the new point {lean}`Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inl_betaNext_symm_betaStart :
    (H.leftFingerMove hP).betaNext (Sum.inl (H.betaNext.symm P.betaStart)) = Sum.inr 1 := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_betaNext_betaStart P

/-- Along the $`\beta`-curve the new point {lean}`Sum.inr 0` follows {lean}`Sum.inr 1`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_one :
    (H.leftFingerMove hP).betaNext (Sum.inr 1) = Sum.inr 0 := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_one]

/-- After {lean}`Sum.inr 0` the $`\beta`-arc of the finger reaches {lean}`P.betaStart`. -/
@[simp]
theorem leftFingerMove_betaNext_inr_zero :
    (H.leftFingerMove hP).betaNext (Sum.inr 0) = Sum.inl P.betaStart := by
  rw [leftFingerMove_betaNext, fingerMoveBetaNext_symm_inr_zero]

/-- Away from the $`\beta`-arc of the finger, the successor along the $`\beta`-curves is unchanged.
-/
@[simp]
theorem leftFingerMove_betaNext_inl_of_ne {q : Point} (hq : q ≠ H.betaNext.symm P.betaStart) :
    (H.leftFingerMove hP).betaNext (Sum.inl q) = Sum.inl (H.betaNext q) := by
  rw [leftFingerMove_betaNext]
  simpa using H.reverseBeta.fingerMoveBetaNext_symm_inl_of_ne (P := P) (by simpa using hq)

/-! ### Generators -/

/-- A generator of the original diagram is a generator of the diagram after the move, using neither
of the new points. -/
def leftFingerMoveGenerator (x : H.Generator) : (H.leftFingerMove hP).Generator :=
  (H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv
    (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv x))

@[simp]
theorem leftFingerMoveGenerator_fst (x : H.Generator) :
    (H.leftFingerMoveGenerator hP x).1 = x.1 := by
  simp [leftFingerMoveGenerator]

/-- The intersection point of {lean}`H.leftFingerMoveGenerator hP x` on the $`\alpha`-curve
{lean}`i` is that of {lean}`x`. -/
@[simp]
theorem leftFingerMoveGenerator_val (x : H.Generator) (i : Fin n) :
    ((H.leftFingerMoveGenerator hP x).2 i : Point ⊕ Fin 2) = Sum.inl (x.2 i : Point) := by
  simp [leftFingerMoveGenerator]

theorem leftFingerMoveGenerator_injective : Function.Injective (H.leftFingerMoveGenerator hP) :=
  ((H.reverseBeta.fingerMove hP).reverseBetaGeneratorEquiv.injective.comp
    (H.reverseBeta.fingerMoveGenerator_injective hP)).comp H.reverseBetaGeneratorEquiv.injective

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem leftFingerMoveGenerator_inj {x y : H.Generator} :
    H.leftFingerMoveGenerator hP x = H.leftFingerMoveGenerator hP y ↔ x = y :=
  (H.leftFingerMoveGenerator_injective hP).eq_iff

/-- The $`0`-chain of an old generator in the new diagram is its old $`0`-chain, vanishing at the
new points. -/
@[simp]
theorem generatorChain_leftFingerMoveGenerator (x : H.Generator) :
    (H.leftFingerMove hP).generatorChain (H.leftFingerMoveGenerator hP x) =
      Sum.elim (H.generatorChain x) 0 :=
  ((H.reverseBeta.fingerMove hP).generatorChain_reverseBetaGeneratorEquiv _).trans <|
    (H.reverseBeta.generatorChain_fingerMoveGenerator hP _).trans <| by
      rw [generatorChain_reverseBetaGeneratorEquiv]

/-! ### Domains and periodic domains -/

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

variable {hP} in
/-- The $`\alpha`- and $`\beta`-parts of the boundary of a domain of the new diagram are cycles
exactly when the domain is the transport of its restriction to the old regions and the parts of that
restriction are cycles in the old diagram. -/
theorem arcBoundary_leftFingerMove_eq_zero_iff {Q : Region ⊕ Fin 2 → ℤ} :
    ((H.leftFingerMove hP).alphaArcBoundary ((H.leftFingerMove hP).alphaBoundary Q) = 0 ∧
        (H.leftFingerMove hP).betaArcBoundary ((H.leftFingerMove hP).betaBoundary Q) = 0) ↔
      Q = H.reverseBeta.fingerMoveDomain P (Q ∘ Sum.inl) ∧
        H.alphaArcBoundary (H.alphaBoundary (Q ∘ Sum.inl)) = 0 ∧
          H.betaArcBoundary (H.betaBoundary (Q ∘ Sum.inl)) = 0 := by
  rw [leftFingerMove_def, alphaBoundary_reverseBeta, alphaArcBoundary_reverseBeta,
    betaArcBoundary_reverseBeta_betaBoundary, H.reverseBeta.arcBoundary_fingerMove_eq_zero_iff,
    alphaBoundary_reverseBeta, alphaArcBoundary_reverseBeta,
    betaArcBoundary_reverseBeta_betaBoundary]

/-- The new diagram has the periodic domains of the finger move of the reversed diagram. -/
@[simp]
theorem periodicDomains_leftFingerMove :
    (H.leftFingerMove hP).periodicDomains = (H.reverseBeta.fingerMove hP).periodicDomains :=
  periodicDomains_reverseBeta _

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

/-- The move preserves weak admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem WeaklyAdmissible.leftFingerMove (h : H.WeaklyAdmissible) :
    (H.leftFingerMove hP).WeaklyAdmissible :=
  (weaklyAdmissible_reverseBeta _).2 <|
    WeaklyAdmissible.fingerMove (H := H.reverseBeta) hP ((weaklyAdmissible_reverseBeta H).2 h)

/-! ### The classes $`\varepsilon(x, y)` -/

/-- *Curve homology under the move.* The new diagram is the finger move of the diagram with the
$`\beta`-curves reversed, with the $`\beta`-curves reversed back, so the groups in which the classes
$`\varepsilon` live are related by reversing the $`\beta`-curves
({name}`TauCeti.HeegaardRegionSystem.reverseBetaCurveHomologyEquiv`), the subdivision of chains
along the finger move ({name}`TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology`), and reversing
the $`\beta`-curves back. -/
noncomputable def leftFingerMoveCurveHomology :
    H.CurveHomology →+ (H.leftFingerMove hP).CurveHomology :=
  ((H.reverseBeta.fingerMove hP).reverseBetaCurveHomologyEquiv.toAddMonoidHom.comp
      (H.reverseBeta.fingerMoveCurveHomology hP)).comp
    H.reverseBetaCurveHomologyEquiv.toAddMonoidHom

/-- The homomorphism sends the class of a cycle to the class of its reading in the new diagram:
reversed along the $`\beta`-curves, subdivided along the finger, and reversed back. -/
@[simp]
theorem leftFingerMoveCurveHomology_mk (e : H.arcCycles) :
    H.leftFingerMoveCurveHomology hP (CurveHomology.mk H e) =
      CurveHomology.mk (H.leftFingerMove hP)
        ⟨(H.reverseBeta.fingerMove hP).reverseBetaChain (P.subdivideChain (H.reverseBetaChain e)),
          by
            rw [leftFingerMove_def, reverseBetaChain_mem_arcCycles_reverseBeta_iff,
              subdivideChain_mem_arcCycles_fingerMove_iff,
              reverseBetaChain_mem_arcCycles_reverseBeta_iff]
            exact e.property⟩ :=
  -- By definition, the new diagram is the finger move of the reversed diagram with the `β`-curves
  -- reversed back.
  (congrArg (H.reverseBeta.fingerMove hP).reverseBetaCurveHomologyEquiv
      ((congrArg (H.reverseBeta.fingerMoveCurveHomology hP)
          (H.reverseBetaCurveHomologyEquiv_mk e)).trans
        (H.reverseBeta.fingerMoveCurveHomology_mk hP _))).trans
    ((H.reverseBeta.fingerMove hP).reverseBetaCurveHomologyEquiv_mk _)

/-- *The homomorphism of curve homology groups is injective*, as a composite of two
identifications and the injective subdivision along the finger move of the reversed diagram. -/
theorem leftFingerMoveCurveHomology_injective :
    Function.Injective (H.leftFingerMoveCurveHomology hP) :=
  (AddEquiv.injective _).comp
    ((H.reverseBeta.fingerMoveCurveHomology_injective hP).comp (AddEquiv.injective _))

/-- *The move transports the classes $`\varepsilon`*: the class $`\varepsilon(x, y)` of two old
generators in the new diagram is the image of their class in the old diagram. -/
@[simp]
theorem epsilon_leftFingerMoveGenerator (x y : H.Generator) :
    (H.leftFingerMove hP).epsilon (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) =
      H.leftFingerMoveCurveHomology hP (H.epsilon x y) :=
  -- The new diagram and its old generators are, by definition, those of the finger move of the
  -- reversed diagram, read with the `β`-curves reversed back.
  ((H.reverseBeta.fingerMove hP).epsilon_reverseBetaGeneratorEquiv _ _).trans <|
    by rw [epsilon_fingerMoveGenerator, epsilon_reverseBetaGeneratorEquiv]; rfl

/-- The finger move across a $`\beta`-arc having the finger on its left does not change the
$`\varepsilon`-classes of the old generators: two of them lie in the same class of the new diagram
exactly when they lie in the same class of the old one. -/
@[simp]
theorem epsilonClass_leftFingerMoveGenerator_eq_iff {x y : H.Generator} :
    (H.leftFingerMove hP).epsilonClass (H.leftFingerMoveGenerator hP x) =
        (H.leftFingerMove hP).epsilonClass (H.leftFingerMoveGenerator hP y) ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq (H.leftFingerMoveCurveHomology_injective hP)
    (H.epsilon_leftFingerMoveGenerator hP)

/-- The embedding of the $`\varepsilon`-classes of a diagram into those of the diagram after a
finger move across a $`\beta`-arc having the finger on its left. -/
def leftFingerMoveEpsilonClassEmbedding : H.EpsilonClass ↪ (H.leftFingerMove hP).EpsilonClass :=
  EpsilonClass.embedding (H.leftFingerMoveGenerator hP) fun _ _ =>
    H.epsilonClass_leftFingerMoveGenerator_eq_iff hP

/-- The embedding sends the class of {lean}`x` to the class of {lean}`x` in the new diagram. -/
@[simp]
theorem leftFingerMoveEpsilonClassEmbedding_epsilonClass (x : H.Generator) :
    H.leftFingerMoveEpsilonClassEmbedding hP (H.epsilonClass x) =
      (H.leftFingerMove hP).epsilonClass (H.leftFingerMoveGenerator hP x) :=
  EpsilonClass.embedding_epsilonClass _ _ x

/-- *The move transports the differences of $`\varepsilon`-classes*: the difference of the images of
two $`\varepsilon`-classes is the image of their difference in curve homology. -/
@[simp]
theorem EpsilonClass.epsilon_leftFingerMoveEpsilonClassEmbedding (d e : H.EpsilonClass) :
    EpsilonClass.epsilon (H.leftFingerMove hP) (H.leftFingerMoveEpsilonClassEmbedding hP d)
        (H.leftFingerMoveEpsilonClassEmbedding hP e) =
      H.leftFingerMoveCurveHomology hP (EpsilonClass.epsilon H d e) :=
  EpsilonClass.epsilon_embedding _ (H.epsilon_leftFingerMoveGenerator hP) d e

/-! ### Maslov indices and admissibility at a generator -/

variable [DecidableEq Region]

omit [DecidableEq Point] in
/-- The Euler characteristics after a finger move only depend on the region of the finger, which
does not see the orientations of the $`\beta`-curves. -/
@[simp]
theorem fingerMoveEuler_reverseBeta (P : FingerPath Point) :
    H.reverseBeta.fingerMoveEuler P = H.fingerMoveEuler P := by
  funext χ e r
  rcases r with r | k
  · simp
  · fin_cases k <;> simp

variable [Fintype Point] [Fintype Region]

/-- *The Maslov index is unchanged by the move*: a transported domain between old generators has
the Maslov index of the original domain, for the Euler characteristics of the new regions given by
{name}`TauCeti.HeegaardRegionSystem.fingerMoveEuler`. -/
theorem maslovIndex_leftFingerMove_fingerMoveDomain (χ : Region → ℤ) (e : ℤ) (x y : H.Generator)
    (D : Region → ℤ) :
    (H.leftFingerMove hP).maslovIndex (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y)
        (H.reverseBeta.fingerMoveDomain P D) = H.maslovIndex χ x y D := by
  -- Reverse the `β`-curves back, apply the finger move of the reversed diagram, and reverse them.
  rw [← fingerMoveEuler_reverseBeta]
  exact
    (DFunLike.congr_fun ((H.reverseBeta.fingerMove hP).maslovIndex_reverseBeta _ _ _) _).trans <|
      (H.reverseBeta.maslovIndex_fingerMove_fingerMoveDomain hP χ e _ _ D).trans <|
        DFunLike.congr_fun (H.maslovIndex_reverseBeta χ x y) D

/-- The periodic Maslov indices at an old generator are unchanged by the move. -/
theorem periodicMaslovIndices_leftFingerMove (χ : Region → ℤ) (e : ℤ) (x : H.Generator) :
    (H.leftFingerMove hP).periodicMaslovIndices (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) = H.periodicMaslovIndices χ x := by
  rw [← fingerMoveEuler_reverseBeta]
  exact ((H.reverseBeta.fingerMove hP).periodicMaslovIndices_reverseBeta _ _).trans <|
    (H.reverseBeta.periodicMaslovIndices_fingerMove hP χ e _).trans <|
      H.periodicMaslovIndices_reverseBeta χ x

variable {χ : Region → ℤ} {e : ℤ} {x : H.Generator}

/-- The move preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.leftFingerMove (h : H.WeaklyAdmissibleAt χ x) :
    (H.leftFingerMove hP).WeaklyAdmissibleAt (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) := by
  rw [← fingerMoveEuler_reverseBeta]
  exact (weaklyAdmissibleAt_reverseBeta (H.reverseBeta.fingerMove hP)).2 <|
    WeaklyAdmissibleAt.fingerMove (H := H.reverseBeta) hP ((weaklyAdmissibleAt_reverseBeta H).2 h)

/-- The move preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.leftFingerMove (h : H.StronglyAdmissible χ x) :
    (H.leftFingerMove hP).StronglyAdmissible (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) := by
  rw [← fingerMoveEuler_reverseBeta]
  exact (stronglyAdmissible_reverseBeta (H.reverseBeta.fingerMove hP)).2 <|
    StronglyAdmissible.fingerMove (H := H.reverseBeta) hP ((stronglyAdmissible_reverseBeta H).2 h)

/-! ### The relative grading -/

variable [Fintype Basepoint]

/-- Under the normalization of
{name}`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a
finger move across a $`\beta`-arc having the finger on its left does not change the relative grading
of two old generators, modulo the periodic Maslov indices at the source. -/
theorem coe_relativeGrading_leftFingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.leftFingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) :
          ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y := by
  -- Reverse the `β`-curves back, apply the finger move of the reversed diagram, and reverse them.
  have hself' (x' : H.reverseBeta.Generator) (E : Region → ℤ)
      (hE : H.reverseBeta.IsDomainBetween x' x' E) :
      H.reverseBeta.maslovIndex χ x' x' E - 2 * ∑ z, (E (H.reverseBeta.basepoint z) : ℚ) ∈
        H.reverseBeta.periodicMaslovIndices χ x' := by
    obtain ⟨x₁, rfl⟩ := H.reverseBetaGeneratorEquiv.surjective x'
    rw [maslovIndex_reverseBeta, periodicMaslovIndices_reverseBeta, reverseBeta_basepoint]
    exact hself x₁ E (H.isDomainBetween_reverseBeta.mp hE)
  have h := H.reverseBeta.coe_relativeGrading_fingerMove hP (e := e) hself'
    (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y)
  rw [fingerMoveEuler_reverseBeta, relativeGrading_reverseBeta,
    periodicMaslovIndices_reverseBeta] at h
  -- By definition, `H.leftFingerMove hP` is `(H.reverseBeta.fingerMove hP).reverseBeta`
  -- (`leftFingerMove_def`) and `H.leftFingerMoveGenerator hP x` is the image under
  -- `reverseBetaGeneratorEquiv` of the finger-move generator of the reversed diagram, so the new
  -- grading is that of the finger move of the reversed diagram.
  have hrev : (H.leftFingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
        (H.reverseBeta.fingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
          (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv x))
          (H.reverseBeta.fingerMoveGenerator hP (H.reverseBetaGeneratorEquiv y)) :=
    (H.reverseBeta.fingerMove hP).relativeGrading_reverseBeta _ _ _
  rwa [hrev]

/-- Under the normalization of
{name}`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a finger
move across a $`\beta`-arc having the finger on its left does not change the relative grading of two
old generators. -/
theorem relativeGrading_leftFingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    {x : H.Generator} (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0)
    (y : H.Generator) :
    (H.leftFingerMove hP).relativeGrading (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
        H.relativeGrading χ x y :=
  coe_injective_of_forall_maslovIndex_eq_zero hper
    (H.coe_relativeGrading_leftFingerMove hP (e := e) hself x y)

end HeegaardRegionSystem

end TauCeti
