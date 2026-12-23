/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# The functor of points of a scheme on rings

For a scheme $`X`, the functor of points on rings sends a ring $`A` to the set of morphisms
$`\operatorname{Spec} A \longrightarrow X`. A morphism
$`s : X \longrightarrow \operatorname{Spec} R` gives each point
$`x : \operatorname{Spec} A \longrightarrow X` a structure map $`R \longrightarrow A`, the ring map
whose spectrum is $`x \gg s`; these form a map to the functor $`\operatorname{Hom}(R, -)`
corepresented by $`R`.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.ringPoints X`: the functor of points of $`X` on rings.
* {forward_lean}`AlgebraicGeometry.Scheme.Hom.ringPointsToBase s`: the structure maps
  $`X(A) \longrightarrow \operatorname{Hom}(R, A)` given by a morphism
  $`s : X \longrightarrow \operatorname{Spec} R`.

## References

* grh-lean, https://github.com/lsernau/grh-lean (revision [72fead1][grhlean-72fead1]), file
  [src/Lib/Cohomology/Etale/Basic.lean][Basic] (declaration New.Variety.pointsToBase); Apache 2.0,
  Copyright 2026 Anthropic, PBC.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- The functor of points of a scheme {lean}`X` on rings: a ring $`A` goes to the morphisms
$`\operatorname{Spec} A \longrightarrow X`, and a ring map $`f : A \longrightarrow B` acts by
precomposition with {forward_lean}`Spec.map f`. -/
@[expose] noncomputable def ringPoints (X : Scheme.{u}) : CommRingCat.{u} ⥤ Type u :=
  Scheme.Spec.rightOp ⋙ yoneda.obj X

@[simp]
lemma ringPoints_obj (X : Scheme.{u}) (A : CommRingCat.{u}) :
    X.ringPoints.obj A = (Spec A ⟶ X) :=
  (rfl)

@[simp]
lemma ringPoints_map_apply (X : Scheme.{u}) {A B : CommRingCat.{u}} (f : A ⟶ B)
    (x : X.ringPoints.obj A) : X.ringPoints.map f x = Spec.map f ≫ x :=
  rfl

namespace Hom

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (s : X ⟶ Spec R)

/-- The structure maps of the points of {lean}`X` over {lean}`R`: a point
$`x : \operatorname{Spec} A \longrightarrow X` goes to the ring map $`R \longrightarrow A` whose
spectrum is $`x \gg s`. -/
noncomputable def ringPointsToBase : X.ringPoints ⟶ uliftCoyoneda.{0}.obj (op R) where
  app A := ↾fun x : Spec A ⟶ X ↦ ULift.up (Spec.preimage (x ≫ s))
  naturality A B f := by
    ext (x : Spec A ⟶ X)
    -- `Spec.preimage ((Spec.map f ≫ x) ≫ s) = Spec.preimage (x ≫ s) ≫ f`. `simp` does not close
    -- this, as the composite `Spec.map f ≫ x` is stated in `X.ringPoints.obj B`.
    exact congrArg ULift.up <| (congrArg Spec.preimage (Category.assoc (Spec.map f) x s)).trans <|
      (Spec.preimage_comp _ _).trans (congrArg (Spec.preimage (x ≫ s) ≫ ·) (Spec.preimage_map f))

/-- The structure map of a point {lean}`x` is the ring map whose spectrum is $`x \gg s`. -/
@[simp]
lemma ringPointsToBase_app_down {A : CommRingCat.{u}} (x : Spec A ⟶ X) :
    (s.ringPointsToBase.app A x).down = Spec.preimage (x ≫ s) :=
  (rfl)

/-- The spectrum of the structure map of a point {lean}`x` is $`x \gg s`. -/
lemma specMap_ringPointsToBase_app_down {A : CommRingCat.{u}} (x : Spec A ⟶ X) :
    Spec.map (s.ringPointsToBase.app A x).down = x ≫ s :=
  Spec.map_preimage _

end Hom

end AlgebraicGeometry.Scheme
