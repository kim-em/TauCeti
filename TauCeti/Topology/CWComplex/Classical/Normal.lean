/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.CWComplex.Abstract.Normal
import TauCeti.Topology.CWComplex.Classical.RelativeCWComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Classical CW complexes are normal

Every classical relative CW complex $`C` in a Hausdorff space over a normal base $`D` is normal
({forward}`TauCeti.normalSpace_of_relCWComplex`), via {name}`TauCeti.toRelativeCWComplex` applied to
$`C` and {name}`TopCat.RelativeCWComplex.normalSpace`; in particular every classical CW complex in a
Hausdorff space is normal ({forward}`TauCeti.instNormalSpaceCWComplex`,
{forward}`TauCeti.instNormalSpaceOfCWComplexUniv`).

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Appendix, Proposition A.3.
-/

public section

open Set Topology

universe u

namespace TauCeti

/-- *A classical relative CW complex in a Hausdorff space over a normal base is normal.* -/
theorem normalSpace_of_relCWComplex {X : Type u} [TopologicalSpace X] {C D : Set X}
    [RelCWComplex C D] [T2Space X] [NormalSpace D] : NormalSpace C :=
  (toRelativeCWComplex C).normalSpace

/-- *Every classical CW complex in a Hausdorff space is a normal space.* -/
instance instNormalSpaceCWComplex {X : Type u} [TopologicalSpace X] {C : Set X}
    [CWComplex C] [T2Space X] : NormalSpace C :=
  normalSpace_of_relCWComplex (D := ∅)

/-- *Every Hausdorff space carrying a classical CW structure on {name}`Set.univ` is a normal space.*
-/
instance instNormalSpaceOfCWComplexUniv {X : Type u} [TopologicalSpace X]
    [CWComplex (univ : Set X)] [T2Space X] : NormalSpace X :=
  (Homeomorph.Set.univ X).normalSpace

end TauCeti
