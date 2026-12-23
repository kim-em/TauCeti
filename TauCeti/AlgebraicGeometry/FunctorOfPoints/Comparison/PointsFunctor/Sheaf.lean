/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The LRS points functor is a Zariski sheaf

The points functor $`A \mapsto (\operatorname{Spec} A \longrightarrow X)` of an LRS-scheme $`X` over
$`\operatorname{Spec} R` is a sheaf for the algebraic Zariski topology on
$`\operatorname{CommAlgCat}(R)^{\mathrm{op}}`. It is the restriction along
{name (full := AlgebraicGeometry.algSpec)}`algSpec` of the functor represented by $`X`, which is a
sheaf because Mathlib's Zariski topology on schemes over $`\operatorname{Spec} R` is subcanonical,
and restriction along the continuous functor {name (full := AlgebraicGeometry.algSpec)}`algSpec`
preserves sheaves.

## Main declarations

* {forward}`TauCeti.CommAlgCat.isSheaf_pointsFunctor_obj_zariskiTopology`:
  $`\operatorname{pointsFunctor}(X)` is a sheaf for $`\operatorname{zariskiTopology}(R)`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- *LRS points functors are Zariski sheaves.* For an LRS-scheme {lean}`X` over
$`\operatorname{Spec} R`, the presheaf $`A \mapsto (\operatorname{Spec} A \longrightarrow X)` is a
sheaf for the algebraic Zariski topology. -/
theorem isSheaf_pointsFunctor_obj_zariskiTopology (X : Over (Spec (CommRingCat.of R))) :
    Presheaf.IsSheaf (zariskiTopology R) ((pointsFunctor R).obj X) :=
  Functor.op_comp_isSheaf (algSpec (CommRingCat.of R)) (zariskiTopology R)
    (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
    ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj X)

end TauCeti.CommAlgCat
