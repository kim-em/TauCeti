/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ClosedCylinder
public import TauCeti.Dynamics.Billiard.ConvexTable.InvariantMeasure
public import TauCeti.Dynamics.NonwanderingSet
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard ball map of a convex table has no wandering points

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, of class $`C^k`. Every state of the
phase cylinder $`\operatorname{AddCircle}(\ell) \times (0, \pi)` is non-wandering for the billiard
ball map $`T` ({forward}`TauCeti.ConvexTable.nonwanderingSet_billiardHomeomorph`), and every point
of the closed cylinder $`\operatorname{AddCircle}(\ell) \times [0, \pi]` is non-wandering for its
extension $`T'` ({forward}`TauCeti.ConvexTable.nonwanderingSet_closedBilliardHomeomorph`).

The map $`T` preserves the phase measure $`\sin\delta \, d\delta \, ds` read on the phase cylinder
({name}`TauCeti.ConvexTable.measurePreserving_billiardHomeomorph`), for every table of class $`C^1`.
This measure is finite and charges every nonempty open set
({name}`TauCeti.instIsOpenPosMeasurePhaseMeasureOn`), so every state is non-wandering by Poincaré
recurrence ({name}`MeasureTheory.MeasurePreserving.nonwanderingSet_eq_univ`). The phase cylinder is
dense in the closed cylinder and $`T'` restricts to $`T` there
({name}`TauCeti.ConvexTable.semiconj_cylinderInclusion`), so the non-wandering set of $`T'` is
closed and contains a dense set; the points of the two boundary circles are moreover fixed by $`T'`.
Herman (_Sur les courbes invariantes par les difféomorphismes de l'anneau_, Chapitre I, 3.4.4) draws
the same conclusion from Poincaré recurrence for an invariant probability measure of full support.
-/

public section

open Function Set

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- *Every state of a convex billiard is non-wandering.* For every table of class $`C^1`, the
non-wandering set of the billiard ball map of the phase cylinder
$`\operatorname{AddCircle}(\ell) \times (0, \pi)` is the whole cylinder. -/
theorem nonwanderingSet_billiardHomeomorph : nonwanderingSet T.billiardHomeomorph = univ :=
  T.measurePreserving_billiardHomeomorph.nonwanderingSet_eq_univ

/-- *Every point of the closed cylinder is non-wandering.* For every table of class $`C^1`, the
non-wandering set of the billiard ball map extended to the closed cylinder
$`\operatorname{AddCircle}(\ell) \times [0, \pi]` is the whole closed cylinder. -/
theorem nonwanderingSet_closedBilliardHomeomorph :
    nonwanderingSet T.closedBilliardHomeomorph = univ :=
  T.semiconj_cylinderInclusion.nonwanderingSet_eq_univ continuous_cylinderInclusion
    (denseRange_cylinderInclusion Real.pi_pos.ne) T.nonwanderingSet_billiardHomeomorph

end ConvexTable

end TauCeti
