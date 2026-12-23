/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic Zariski topology is subcanonical

Let $`A` be a commutative $`R`-algebra and $`(f_i)` a family generating the unit ideal of $`A`.
Algebra maps $`B \longrightarrow A[1/f_i]` that agree on the overlaps $`A[1/(f_i f_j)]` glue to a
unique algebra map $`B \longrightarrow A`
({name}`TauCeti.CommAlgCat.existsUnique_comp_principalLocalizationMap_eq`). Through the Zariski
sheaf criterion for finite generating families, this says that every representable presheaf on the
affine site $`\operatorname{CommAlgCat}(R)^{\mathrm{op}}` is a Zariski sheaf.

## Main declarations

* {forward}`TauCeti.CommAlgCat.zariskiTopology_subcanonical`: the algebraic Zariski topology is
  subcanonical.
* {forward}`TauCeti.CommAlgCat.isSheaf_yoneda_obj_zariskiTopology`: the functor of points $`h_B` of
  an $`R`-algebra $`B` is a Zariski sheaf.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R]

variable (R) in
/-- The functor of points $`h_B` of an {lean}`R`-algebra {lean}`B` is a sheaf for the algebraic
Zariski topology. -/
theorem isSheaf_yoneda_obj_zariskiTopology (B : (CommAlgCat.{u} R)ᵒᵖ) :
    Presieve.IsSheaf (zariskiTopology R) (yoneda.obj B) := by
  rw [isSheaf_zariskiTopology_iff]
  intro A n f hf x hx
  obtain ⟨t, ht, hu⟩ := existsUnique_comp_principalLocalizationMap_eq hf (fun i ↦ (x i).unop)
    (fun i j ↦ congr($(hx i j).unop))
  refine ⟨t.op, fun i ↦ Quiver.Hom.unop_inj (ht i), fun t' ht' ↦ ?_⟩
  exact Quiver.Hom.unop_inj (hu t'.unop fun i ↦ congr($(ht' i).unop))

variable (R) in
/-- The algebraic Zariski topology on {lean}`(CommAlgCat R)ᵒᵖ` is subcanonical: every representable
presheaf is a Zariski sheaf. -/
instance zariskiTopology_subcanonical : (zariskiTopology R).Subcanonical :=
  .of_isSheaf_yoneda_obj _ (isSheaf_yoneda_obj_zariskiTopology R)

end TauCeti.CommAlgCat
