/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import scripts.DocRoles

set_option doc.verso true

/-!
# Twist maps of an open strip

Fix a period $`\mathcal{l} > 0` and a nonempty open interval $`J` of heights, with endpoints
$`-\infty \le a < b \le \infty`. A _twist lift on the open strip_ $`\mathbb{R} \times J` is a
homeomorphism $`F = (F_1, F_2)` of the strip that commutes with the deck translation
$`(x, y) \mapsto (x + \mathcal{l}, y)`, twists positively ($`y \mapsto F_1(x, y)` is strictly
increasing for every $`x`), and preserves the two ends of the strip uniformly in $`x`:
$`F_2(x, y) \to a` as $`y \to a` and $`F_2(x, y) \to b` as $`y \to b`. These replace the boundary
lines of a twist lift of a closed strip. A _monotone twist map_ is moreover a $`C^1` diffeomorphism
of the strip with $`\partial F_1/\partial y > 0` everywhere (Katok–Hasselblatt, *Introduction to the
Modern Theory of Dynamical Systems*, Section 9.3; Herman, *Sur les courbes invariantes par les
difféomorphismes de l'anneau*, Chapitre I, 1.2, for the derivative form: a diffeomorphism turning
the vertical).

## Main definitions

* {forward_lean}`TauCeti.IsOpenStripTwistLift ℓ J F`: $`F` is a positive twist lift with period
  $`\mathcal{l}` on the open strip $`\mathbb{R} \times J`.
* {forward_lean}`TauCeti.IsMonotoneTwistMap ℓ J F`: $`F` is a monotone twist map of the open strip
  $`\mathbb{R} \times J`.

## Main results

* {forward}`TauCeti.IsOpenStripTwistLift.congr`, {forward}`TauCeti.IsMonotoneTwistMap.congr`: both
  predicates only see the values of $`F` on the strip, so they pass to every open partial
  homeomorphism that agrees with $`F` on its source ({name}`OpenPartialHomeomorph.EqOnSource`,
  written $`F \approx G`).

## Implementation notes

As for
{name (scope := "TauCeti.Geometry.Symplectic.Annulus.PoincareBirkhoffLift")}`TauCeti.IsPoincareBirkhoffLift`,
a homeomorphism of the strip is an {lean}`OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)` whose source and
target are the strip $`\operatorname{univ} \times J`, so that its derivative is Mathlib's
{name}`fderiv` on the plane. Since the endpoints of $`J` may be infinite, the convergence at the
ends is stated through the heights in $`J` themselves: $`F_2(x, y) \to a` as $`y \to a`, uniformly
in $`x`, says that for every height $`c \in J` there is a height $`d \in J` with $`F_2(x, y) < c`
whenever $`y < d`, for all $`x`; for $`J` an open interval this is convergence to the lower end,
finite or not. The upper end is symmetric.

## References

* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_,
  Cambridge University Press, 1995, Section 9.3.
* M. R. Herman, _Sur les courbes invariantes par les difféomorphismes de l'anneau, Vol. 1_,
  Astérisque 103–104, 1983, Chapitre I, 1.2.
-/

public section

open Set

namespace TauCeti

/-- A _positive twist lift_ with period $`\mathcal{l} > 0` on the open strip $`\mathbb{R} \times J`,
for {lean}`J` a nonempty open interval: a homeomorphism {lean}`F` of the strip (an open partial
homeomorphism of the plane with source and target {lean}`univ ×ˢ J`) commuting with the deck
translation $`(x, y) \mapsto (x + \mathcal{l}, y)`, with $`y \mapsto F_1(x, y)` strictly increasing
for every $`x`, which preserves both ends of the strip uniformly in $`x`: $`F_2(x, y)` tends to the
lower end of {lean}`J` as $`y` does, and to the upper end as $`y` does (Katok–Hasselblatt, Section
9.3). -/
structure IsOpenStripTwistLift (ℓ : ℝ) (J : Set ℝ) (F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    Prop where
  /-- The period is positive. -/
  period_pos : 0 < ℓ
  /-- The interval of heights is nonempty. -/
  nonempty : J.Nonempty
  /-- The interval of heights is open. -/
  isOpen : IsOpen J
  /-- The set of heights is an interval. -/
  ordConnected : J.OrdConnected
  /-- {lean}`F` is defined on the whole strip $`\mathbb{R} \times J`. -/
  source_eq : F.source = univ ×ˢ J
  /-- {lean}`F` maps the strip $`\mathbb{R} \times J` onto itself. -/
  target_eq : F.target = univ ×ˢ J
  /-- {lean}`F` commutes with the deck translation $`(x, y) \mapsto (x + \mathcal{l}, y)`. -/
  apply_add_period : ∀ x, ∀ y ∈ J, F (x + ℓ, y) = F (x, y) + (ℓ, 0)
  /-- Positive twist: the first coordinate of {lean}`F` is strictly increasing on every vertical. -/
  strictMonoOn_fst : ∀ x, StrictMonoOn (fun y => (F (x, y)).1) J
  /-- {lean}`F` preserves the lower end of the strip, uniformly in $`x`. -/
  lower_end : ∀ c ∈ J, ∃ d ∈ J, ∀ x, ∀ y ∈ J, y < d → (F (x, y)).2 < c
  /-- {lean}`F` preserves the upper end of the strip, uniformly in $`x`. -/
  upper_end : ∀ c ∈ J, ∃ d ∈ J, ∀ x, ∀ y ∈ J, d < y → c < (F (x, y)).2

/-- A _monotone twist map_ with period {lean}`ℓ` of the open strip $`\mathbb{R} \times J`: a
positive twist lift on the open strip which is a $`C^1` diffeomorphism of the strip with
$`\partial F_1/\partial y > 0` everywhere, so that it turns every vertical to the right
(Katok–Hasselblatt, Section 9.3; Herman, Chapitre I, 1.2). -/
structure IsMonotoneTwistMap (ℓ : ℝ) (J : Set ℝ) (F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    Prop extends IsOpenStripTwistLift ℓ J F where
  /-- {lean}`F` is $`C^1` on the strip. -/
  contDiffOn : ContDiffOn ℝ 1 F (univ ×ˢ J)
  /-- The inverse of {lean}`F` is $`C^1` on the strip. -/
  contDiffOn_symm : ContDiffOn ℝ 1 F.symm (univ ×ˢ J)
  /-- The derivative $`\partial F_1/\partial y` is positive on the strip. -/
  fderiv_fst_pos : ∀ p ∈ univ ×ˢ J, 0 < (fderiv ℝ F p (0, 1)).1

/-- The strip $`\mathbb{R} \times J` of a twist lift on the open strip is open. -/
theorem IsOpenStripTwistLift.isOpen_strip {ℓ : ℝ} {J : Set ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsOpenStripTwistLift ℓ J F) :
    IsOpen (univ ×ˢ J : Set (ℝ × ℝ)) :=
  isOpen_univ.prod hF.isOpen

/-- A twist lift on the open strip maps the strip $`\mathbb{R} \times J` into itself. -/
theorem IsOpenStripTwistLift.mapsTo {ℓ : ℝ} {J : Set ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsOpenStripTwistLift ℓ J F) :
    MapsTo F (univ ×ˢ J) (univ ×ˢ J) :=
  by simpa only [hF.source_eq, hF.target_eq] using F.mapsTo

/-- The inverse of a twist lift on the open strip maps the strip $`\mathbb{R} \times J` into itself.
-/
theorem IsOpenStripTwistLift.mapsTo_symm {ℓ : ℝ} {J : Set ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsOpenStripTwistLift ℓ J F) :
    MapsTo F.symm (univ ×ˢ J) (univ ×ˢ J) :=
  by simpa only [hF.source_eq, hF.target_eq] using F.mapsTo_symm

section Congr

variable {ℓ : ℝ} {J : Set ℝ} {F G : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

namespace IsOpenStripTwistLift

/-- *Twist lifts of the open strip only see the strip.* An open partial homeomorphism that agrees
with a twist lift {lean}`F` of the open strip $`\mathbb{R} \times J` on its source, the strip, is
again a twist lift of the open strip. -/
theorem congr (hF : IsOpenStripTwistLift ℓ J F) (h : F ≈ G) : IsOpenStripTwistLift ℓ J G := by
  have he : ∀ x, ∀ y ∈ J, G (x, y) = F (x, y) := fun x y hy =>
    (h.eqOn (by simpa [hF.source_eq] using hy)).symm
  refine
    { period_pos := hF.period_pos
      nonempty := hF.nonempty
      isOpen := hF.isOpen
      ordConnected := hF.ordConnected
      source_eq := h.source_eq ▸ hF.source_eq
      target_eq := h.target_eq ▸ hF.target_eq
      apply_add_period := fun x y hy => by
        rw [he _ _ hy, he _ _ hy, hF.apply_add_period x y hy]
      strictMonoOn_fst := fun x => (hF.strictMonoOn_fst x).congr fun y hy => by rw [he x y hy]
      lower_end := fun c hc => ?_
      upper_end := fun c hc => ?_ }
  · obtain ⟨d, hd, hlt⟩ := hF.lower_end c hc
    exact ⟨d, hd, fun x y hy hyd => he x y hy ▸ hlt x y hy hyd⟩
  · obtain ⟨d, hd, hlt⟩ := hF.upper_end c hc
    exact ⟨d, hd, fun x y hy hyd => he x y hy ▸ hlt x y hy hyd⟩

end IsOpenStripTwistLift

namespace IsMonotoneTwistMap

/-- *Monotone twist maps only see the strip.* An open partial homeomorphism that agrees with a
monotone twist map {lean}`F` of the open strip $`\mathbb{R} \times J` on its source, the strip, is
again a monotone twist map of the open strip. -/
theorem congr (hF : IsMonotoneTwistMap ℓ J F) (h : F ≈ G) : IsMonotoneTwistMap ℓ J G where
  toIsOpenStripTwistLift := hF.toIsOpenStripTwistLift.congr h
  contDiffOn := hF.contDiffOn.congr fun p hp => (h.eqOn (hF.source_eq ▸ hp)).symm
  contDiffOn_symm := hF.contDiffOn_symm.congr fun p hp =>
    (h.symm'.eqOn (by simpa [hF.target_eq] using hp)).symm
  fderiv_fst_pos p hp := by
    have hev : G =ᶠ[nhds p] F := by
      filter_upwards [hF.isOpen_strip.mem_nhds hp] with q hq
      exact (h.eqOn (hF.source_eq ▸ hq)).symm
    rw [hev.fderiv_eq]
    exact hF.fderiv_fst_pos p hp

end IsMonotoneTwistMap

end Congr

end TauCeti
