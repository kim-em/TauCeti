/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.IteratedLoopSpace.Homeomorph
public import TauCeti.Topology.MappingSpace.Based
public import TauCeti.Topology.Sphere.StandardCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Based maps out of the circle are loops

Parametrizing the circle $`S^1 \subseteq \mathbb{R}^2` by the standard loop
$`t \mapsto (\cos 2\pi t, \sin 2\pi t)` ({name}`TauCeti.circleLoop`), which is a quotient map
$`I^1 \to S^1` collapsing the end points to $`(1, 0)`, the space $`\operatorname{Map}_*(S^1, Y)` of
maps from the circle sending $`(1, 0)` to the basepoint of $`Y` is homeomorphic to the loop space
$`\Omega Y`, naturally in $`Y`.

## Main declarations

* {forward}`TauCeti.BasedTopologicalSpace.basedMapCircleHomeomorph`:
  $`\operatorname{Map}_*(S^1, Y) \simeq_{t} \Omega Y`.
* {forward}`TauCeti.BasedTopologicalSpace.iteratedLoopSpaceHomeomorph_basedMapCircleHomeomorph`: the
  value of the loop of a based map $`\varphi` at $`t` is $`\varphi(\operatorname{circleLoop}(t))`.
* {forward}`TauCeti.BasedTopologicalSpace.basedMapCircleHomeomorph_const`,
  {forward}`TauCeti.BasedTopologicalSpace.basedMapCircleHomeomorph_symm_refl`: compatibility with
  constant based maps and {name}`Path.refl`.
* {forward}`TauCeti.BasedTopologicalSpace.basedMapCircleHomeomorph_map`: naturality in $`Y`.
-/

public section

noncomputable section

namespace TauCeti

namespace BasedTopologicalSpace

universe u

/-- Based maps from the circle to a based space {lean}`Y` are the loops $`\Omega Y`, through the
standard parametrization {name}`circleLoop` of the circle. -/
def basedMapCircleHomeomorph (Y : BasedTopologicalSpace.{u}) :
    BasedMap Sphere1 Y.carrier Sphere1.east Y.basepoint ≃ₜ (Y.iteratedLoopSpace 1).carrier :=
  (BasedMap.homeomorphGenLoop circleLoop Sphere1.east circleLoop_eq_east_iff
    circleLoop_surjective fun _ _ h => eq_or_of_circleLoop_eq h).trans
      (iteratedLoopSpaceHomeomorph 1 Y).symm

/-- A based map {lean}`φ` from the circle, read as a loop, is the generalized loop
$`t \mapsto \varphi(\operatorname{circleLoop}(t))`: the value of the loop at {lean}`t` is the value
of {lean}`φ` at the point $`(\cos 2\pi t, \sin 2\pi t)`. -/
theorem iteratedLoopSpaceHomeomorph_basedMapCircleHomeomorph (Y : BasedTopologicalSpace.{u})
    (φ : BasedMap Sphere1 Y.carrier Sphere1.east Y.basepoint) (t : Fin 1 → unitInterval) :
    iteratedLoopSpaceHomeomorph 1 Y (basedMapCircleHomeomorph Y φ) t = φ.val (circleLoop t) := by
  rw [basedMapCircleHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact BasedMap.homeomorphGenLoop_apply _ _ _ _ _ _ _

/-- {name}`basedMapCircleHomeomorph` sends the constant based map from {name}`Sphere1` to the
basepoint of $`\Omega Y`. -/
@[simp]
theorem basedMapCircleHomeomorph_const (Y : BasedTopologicalSpace.{u}) :
    basedMapCircleHomeomorph Y ⟨ContinuousMap.const Sphere1 Y.basepoint, rfl⟩ =
      (Y.iteratedLoopSpace 1).basepoint := by
  apply (iteratedLoopSpaceHomeomorph 1 Y).injective
  ext t
  rw [iteratedLoopSpaceHomeomorph_basedMapCircleHomeomorph,
    iteratedLoopSpaceHomeomorph_basepoint, ContinuousMap.const_apply, GenLoop.const_apply]

-- `Ω^[1] Y` is `Y.loopSpace` (`iteratedLoopSpace_succ`, `iteratedLoopSpace_zero`), whose carrier
-- is `Path Y.basepoint Y.basepoint` with basepoint `Path.refl Y.basepoint` (`loopSpace_basepoint`).
/-- The inverse of {name}`basedMapCircleHomeomorph` sends {lean}`Path.refl Y.basepoint` to the
constant based map from {name}`Sphere1`. -/
@[simp]
theorem basedMapCircleHomeomorph_symm_refl (Y : BasedTopologicalSpace.{u}) :
    (basedMapCircleHomeomorph Y).symm (Path.refl Y.basepoint) =
      ⟨ContinuousMap.const Sphere1 Y.basepoint, rfl⟩ := by
  have hbp : (Y.iteratedLoopSpace 1).basepoint = Path.refl Y.basepoint := rfl
  exact (basedMapCircleHomeomorph Y).symm_apply_eq.2
    (hbp.symm.trans (basedMapCircleHomeomorph_const Y).symm)

variable {X Y : BasedTopologicalSpace.{u}}

/-- Naturality of {name}`basedMapCircleHomeomorph` in the based space. -/
theorem basedMapCircleHomeomorph_map (f : Hom X Y)
    (φ : BasedMap Sphere1 X.carrier Sphere1.east X.basepoint) :
    basedMapCircleHomeomorph Y (BasedMap.map f.toContinuousMap f.map_basepoint φ) =
      f.iteratedLoopSpace 1 (basedMapCircleHomeomorph X φ) := by
  apply (iteratedLoopSpaceHomeomorph 1 Y).injective
  rw [iteratedLoopSpaceHomeomorph_map, basedMapCircleHomeomorph, basedMapCircleHomeomorph,
    Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]
  exact BasedMap.homeomorphGenLoop_map _ _ _ _ _ _ _ _

end BasedTopologicalSpace

end TauCeti
