/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.SingleObj
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.CategoryTheory.Preadditive.SingleObj
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The radical of a one-object category

For a ring $`B`, the arrows of the one-object preadditive category {name}`CategoryTheory.SingleObj`
$`B` are the elements of $`B`, and its radical is the Jacobson radical of $`B`
({forward}`TauCeti.mem_jacobsonRadical_singleObj_iff`). This is the comparison through which
statements about the radical of a preadditive category specialize to rings. For the category
$`\operatorname{SingleObj}(A^{\mathrm{mop}})`, whose modules are the left $`A`-modules, the radical
therefore corresponds to {name}`Ring.jacobson` $`A` under the identification of left ideals of $`A`
with left morphism ideals ({forward}`TauCeti.LeftMorphismIdeal.singleObjOrderIso_jacobson`), by
left-right symmetry of the Jacobson radical.
-/

public section

open CategoryTheory

namespace TauCeti

/-- *The radical of a one-object category is the Jacobson radical of the ring*: an arrow of
{lean}`SingleObj B` is radical exactly when, as an element of {lean}`B`, it lies in
{lean}`Ring.jacobson B`. -/
theorem mem_jacobsonRadical_singleObj_iff {B : Type*} [Ring B] {X Y : SingleObj B} (f : X ⟶ Y) :
    f ∈ jacobsonRadical X Y ↔ (f : B) ∈ Ring.jacobson B := by
  obtain rfl : X = SingleObj.star B := Quiver.SingleObj.ext
  obtain rfl : Y = SingleObj.star B := Quiver.SingleObj.ext
  refine (mem_jacobsonRadical_self_iff_mem_jacobson (f := End.of f)).trans ?_
  rw [← (SingleObj.toEndRingEquiv B).apply_mem_jacobson_iff (x := f),
    SingleObj.toEndRingEquiv_apply]

/-- The radical of {lean}`SingleObj Aᵐᵒᵖ` corresponds to the Jacobson radical of {lean}`A` under the
identification of left ideals of {lean}`A` with left morphism ideals of {lean}`SingleObj Aᵐᵒᵖ`. -/
theorem LeftMorphismIdeal.singleObjOrderIso_jacobson (A : Type*) [Ring A] :
    singleObjOrderIso A (Ring.jacobson A) = (jacobsonRadicalIdeal (SingleObj Aᵐᵒᵖ) :) := by
  ext X Y f
  rw [mem_singleObjOrderIso_hom, MorphismIdeal.toLeftMorphismIdeal_hom, jacobsonRadicalIdeal_hom,
    mem_jacobsonRadical_singleObj_iff, Ring.mem_jacobson_mulOpposite_iff]

end TauCeti
