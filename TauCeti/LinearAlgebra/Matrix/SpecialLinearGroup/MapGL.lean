/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of special linear matrices into the general linear group

For an $`R`-algebra $`S`, the image in $`\operatorname{GL}(n, S)` of
$`g \in \operatorname{SL}(n, R)` is also the image of its base change
$`\operatorname{map}(\operatorname{algebraMap}(R, S), g) \in \operatorname{SL}(n, S)`
({forward}`Matrix.SpecialLinearGroup.mapGL_map_algebraMap`).
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Algebra R S]

/-- The base change of $`g \in \operatorname{SL}(n, R)` to $`\operatorname{SL}(n, S)` has the image
of {lean}`g` in $`\operatorname{GL}(n, S)`. -/
theorem mapGL_map_algebraMap (g : SpecialLinearGroup n R) :
    mapGL S (map (algebraMap R S) g) = mapGL S g := by
  ext i j
  simp [mapGL_coe_matrix]

end Matrix.SpecialLinearGroup
