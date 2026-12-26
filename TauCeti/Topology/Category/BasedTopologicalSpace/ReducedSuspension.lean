/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.Constructions.ReducedSuspension
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced suspension functor on based spaces

The reduced suspension $`\Sigma X = (X \times I) / (X \times \partial I \cup \{x_0\} \times I)` of a
based space, based at the image of the collapsed locus, is a functor
{forward}`TauCeti.BasedTopologicalSpace.reducedSuspension` from based spaces to based spaces. It
sends a based map $`f` to $`\Sigma f : [x, s] \mapsto [f(x), s]`.

The functor carries pointed-homotopic maps to pointed-homotopic maps, so it descends to the
pointed homotopy category; see the module
{module -checked}`TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ReducedSuspension`.

## Main declarations

* {forward}`TauCeti.BasedTopologicalSpace.reducedSuspension`: the reduced suspension functor.
* {forward}`TauCeti.BasedTopologicalSpace.reducedSuspension_map_apply_mk`: $`\Sigma f` sends
  $`[x, s]` to $`[f(x), s]`.
* {forward}`TauCeti.BasedTopologicalSpace.reducedSuspensionReverse`: the based reversal
  $`[x, s] \mapsto [x, 1 - s]`, which commutes with suspended maps.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Chapter 0 (the reduced
  suspension) and Section 4.3.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

/-- The *reduced suspension functor* on based spaces: a based space $`(X, x_0)` goes to its reduced
suspension $`\Sigma X`, based at the image of the collapsed locus, and a based map $`f` goes to
$`\Sigma f : [x, s] \mapsto [f(x), s]`. -/
@[expose, implicit_reducible]
def reducedSuspension : BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u} where
  obj X := ⟨ReducedSuspension X.carrier X.basepoint, ReducedSuspension.basepoint⟩
  map f := ⟨ReducedSuspension.map f.toContinuousMap f.map_basepoint,
    ReducedSuspension.map_basepoint _ _⟩
  map_id X := Hom.ext <| by
    simp only [id_eq_hom_id, Hom.toContinuousMap_id]
    exact ReducedSuspension.map_id
  map_comp f g := Hom.ext <| by
    simp only [comp_eq_hom_comp, Hom.toContinuousMap_comp]
    exact ReducedSuspension.map_comp _ _ _ _

variable {X Y : BasedTopologicalSpace.{u}}

@[simp]
theorem reducedSuspension_obj_basepoint (X : BasedTopologicalSpace.{u}) :
    (reducedSuspension.obj X).basepoint =
      (ReducedSuspension.basepoint : ReducedSuspension X.carrier X.basepoint) :=
  (rfl)

@[simp]
theorem reducedSuspension_map_toContinuousMap (f : X ⟶ Y) :
    (reducedSuspension.map f).toContinuousMap =
      ReducedSuspension.map f.toContinuousMap f.map_basepoint :=
  (rfl)

/-- The suspension of a based map {lean}`f` sends $`[x, s]` to $`[f(x), s]`. -/
@[simp]
theorem reducedSuspension_map_apply_mk (f : X ⟶ Y) (p : X.carrier × unitInterval) :
    DFunLike.coe (F := Hom (reducedSuspension.obj X) (reducedSuspension.obj Y))
        (reducedSuspension.map f) (ReducedSuspension.mk p) =
      ReducedSuspension.mk (DFunLike.coe (F := Hom X Y) f p.1, p.2) :=
  ReducedSuspension.map_mk _ _ p

variable (X) in
/-- The *reversal* $`[x, s] \mapsto [x, 1 - s]` of the reduced suspension, as a based map. -/
def reducedSuspensionReverse : reducedSuspension.obj X ⟶ reducedSuspension.obj X :=
  ⟨ReducedSuspension.reverse, ReducedSuspension.reverse_basepoint⟩

@[simp]
theorem reducedSuspensionReverse_toContinuousMap :
    (reducedSuspensionReverse X).toContinuousMap = ReducedSuspension.reverse :=
  (rfl)

@[simp]
theorem reducedSuspensionReverse_apply_mk (p : X.carrier × unitInterval) :
    DFunLike.coe (F := Hom (reducedSuspension.obj X) (reducedSuspension.obj X))
        (reducedSuspensionReverse X) (ReducedSuspension.mk p) =
      ReducedSuspension.mk (p.1, unitInterval.symm p.2) :=
  ReducedSuspension.reverse_mk p

/-- The reversal is an involution, pointwise. -/
@[simp]
theorem reducedSuspensionReverse_reducedSuspensionReverse
    (z : (reducedSuspension.obj X).carrier) :
    DFunLike.coe (F := Hom (reducedSuspension.obj X) (reducedSuspension.obj X))
        (reducedSuspensionReverse X)
        (DFunLike.coe (F := Hom (reducedSuspension.obj X) (reducedSuspension.obj X))
          (reducedSuspensionReverse X) z) = z :=
  ReducedSuspension.reverse_reverse z

/-- The reversal is an involution. -/
@[reassoc]
theorem reducedSuspensionReverse_comp_reducedSuspensionReverse :
    reducedSuspensionReverse X ≫ reducedSuspensionReverse X = 𝟙 _ :=
  Hom.ext <| by
    simp only [comp_eq_hom_comp, Hom.toContinuousMap_comp, id_eq_hom_id, Hom.toContinuousMap_id,
      reducedSuspensionReverse_toContinuousMap]
    exact ContinuousMap.ext ReducedSuspension.reverse_reverse

/-- Suspended maps commute with the reversal. -/
@[reassoc]
theorem reducedSuspension_map_comp_reducedSuspensionReverse (f : X ⟶ Y) :
    reducedSuspension.map f ≫ reducedSuspensionReverse Y =
      reducedSuspensionReverse X ≫ reducedSuspension.map f :=
  Hom.ext <| by
    simp only [comp_eq_hom_comp, Hom.toContinuousMap_comp, reducedSuspension_map_toContinuousMap,
      reducedSuspensionReverse_toContinuousMap]
    exact (ReducedSuspension.map_comp_reverse _ _).symm

end TauCeti.BasedTopologicalSpace
