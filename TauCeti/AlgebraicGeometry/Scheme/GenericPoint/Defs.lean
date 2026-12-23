/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# The generic point and its stalk morphism

* {forward}`AlgebraicGeometry.Scheme.fromSpecFunctionField` is the canonical map
  from the spectrum of the generic stalk to an irreducible scheme.

* {forward}`TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem`: the generic point of an irreducible
  scheme lies in every nonempty open subset;
* {forward}`TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top`: the preimage under
  $`\operatorname{Spec} \mathcal{O}_{X,x} \longrightarrow X` of an open containing $`x` is
  everything.
* {forward (full := AlgebraicGeometry.Scheme.fromSpecFunctionField_app)}`Scheme.fromSpecFunctionField_app`
  computes the germ map on nonempty opens, and
  {forward (full := AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage)}`Scheme.fromSpecFunctionField_preimage`
  identifies their preimage with the whole spectrum.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- The generic point of an irreducible scheme lies in every nonempty open subset. -/
theorem genericPoint_mem (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

/-- The preimage under $`\operatorname{Spec} \mathcal{O}_{X,x} \longrightarrow X` of an open
containing {lean}`x` is all of $`\operatorname{Spec} \mathcal{O}_{X,x}`: every point of
$`\operatorname{Spec} \mathcal{O}_{X,x}` specializes to the closed point, which lies over {lean}`x`.
-/
theorem fromSpecStalk_preimage_eq_top {X : Scheme.{u}} {x : X} {U : X.Opens} (hx : x ∈ U) :
    X.fromSpecStalk x ⁻¹ᵁ U = ⊤ :=
  top_le_iff.mp fun y _ ↦ (IsLocalRing.specializes_closedPoint y).mem_open
    (X.fromSpecStalk x ⁻¹ᵁ U).isOpen
    ((Scheme.Hom.mem_preimage _).mpr (by rwa [Scheme.fromSpecStalk_closedPoint]))

end TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry.Scheme (genericPoint_mem fromSpecStalk_preimage_eq_top)

universe u

/-- The canonical morphism $`\operatorname{Spec} K(X) \longrightarrow X` from the spectrum of the
function field of an irreducible scheme, that is, the morphism from the spectrum of the stalk at the
generic point. -/
noncomputable def fromSpecFunctionField (X : Scheme.{u}) [IrreducibleSpace X] :
    Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

/-- The canonical generic point map is the stalk morphism at the generic point. -/
theorem fromSpecFunctionField_def (X : Scheme.{u}) [IrreducibleSpace X] :
    fromSpecFunctionField X = X.fromSpecStalk (genericPoint X) := (rfl)

variable (X : Scheme.{u}) [IrreducibleSpace X]

/-- On a nonempty open subset, the morphism $`\operatorname{Spec} K(X) \longrightarrow X` acts on
sections by the germ map to the function field. -/
theorem fromSpecFunctionField_app (U : X.Opens) [Nonempty U] :
    (fromSpecFunctionField X).app U =
      X.germToFunctionField U ≫ (Scheme.ΓSpecIso X.functionField).inv ≫
        (Spec X.functionField).presheaf.map (homOfLE le_top).op := by
  rw [fromSpecFunctionField_def]
  exact Scheme.fromSpecStalk_app (genericPoint_mem U)

/-- The morphism $`\operatorname{Spec} K(X) \longrightarrow X` pulls every nonempty open subset back
to the whole of $`\operatorname{Spec} K(X)`, its source having a single point, which maps to the
generic point. -/
@[simp]
theorem fromSpecFunctionField_preimage (U : X.Opens) [Nonempty U] :
    (fromSpecFunctionField X) ⁻¹ᵁ U = ⊤ := by
  rw [fromSpecFunctionField_def]
  exact fromSpecStalk_preimage_eq_top (genericPoint_mem U)

end AlgebraicGeometry.Scheme
