/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Circle
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed
import scripts.DocRoles

set_option doc.verso true

/-!
# Suspension and loops of pointed simplicial sets

The simplicial suspension of a pointed simplicial set is its smash product with the simplicial
circle on the left.  Its right adjoint is the pointed mapping simplicial set out of that circle.
This file names these two functors and their adjunction, fixing the left-coordinate convention
used by spectra and reduced cohomology.

## Main definitions

* {forward (full := TauCeti.PointedSSet.suspension)}`PointedSSet.suspension`: the functor
  $`X \mapsto S^1 \land X`.
* {forward (full := TauCeti.PointedSSet.loops)}`PointedSSet.loops`: the functor
  $`Y \mapsto \operatorname{Map}_*(S^1, Y)`.
* {forward (full := TauCeti.PointedSSet.suspensionLoopAdjunction)}`PointedSSet.suspensionLoopAdjunction`:
  the adjunction $`S^1 \land - \dashv \operatorname{Map}_*(S^1, -)`.

## References

* M. Hovey, B. Shipley and J. Smith, _Symmetric spectra_, J. Amer. Math. Soc. 13 (2000),
  Section 1.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.PointedSSet

/-- Simplicial suspension, with the circle as the left smash factor. -/
noncomputable abbrev suspension : PointedSSet.{0} ⥤ PointedSSet.{0} :=
  tensorLeft circle

/-- The pointed simplicial loop-space functor $`\operatorname{Map}_*(S^1, -)`. -/
noncomputable abbrev loops : PointedSSet.{0} ⥤ PointedSSet.{0} :=
  PointedSSet.ihom circle

/-- Smash with the simplicial circle is left adjoint to the pointed mapping simplicial set out
of the circle. -/
noncomputable abbrev suspensionLoopAdjunction : suspension ⊣ loops :=
  ihom.adjunction circle

end TauCeti.PointedSSet
