/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# {forward_lean}`CStarMatrix n n R` is Azumaya

Transferring Mathlib's {name}`IsAzumaya.matrix` along {name}`CStarMatrix.ofMatrixRingEquiv`:

* {forward}`CStarMatrix.isAzumaya`: for nonempty $`n`, {forward_lean}`CStarMatrix n n R` is an
  Azumaya $`R`-algebra;
* {forward}`CStarMatrix.mulLeftRight_bijective`:
  $`x \otimes y^{\mathrm{op}} \mapsto (z \mapsto x z y)` is a bijection
  $`M_n(R) \otimes M_n(R)^{mop} \to \operatorname{End}_R(M_n(R))`, also for empty $`n`.
-/

public section

namespace CStarMatrix

variable (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n]

/-- For nonempty {lean}`n`, {lean}`CStarMatrix n n R` is an Azumaya {lean}`R`-algebra. -/
theorem isAzumaya [Nonempty n] : IsAzumaya R (CStarMatrix n n R) :=
  have := IsAzumaya.matrix R n
  -- `CStarMatrix.instAlgebra` is the `Matrix` algebra structure, so `ofMatrix` commutes with
  -- `algebraMap` by definition.
  .of_AlgEquiv R _ _ (AlgEquiv.ofCommutes (e := ofMatrixRingEquiv) fun _ ↦ rfl)

/-- $`x \otimes y^{\mathrm{op}} \mapsto (z \mapsto x z y)` is a bijection
$`M_n(R) \otimes M_n(R)^{mop} \to \operatorname{End}_R(M_n(R))`. -/
theorem mulLeftRight_bijective :
    Function.Bijective (AlgHom.mulLeftRight R (CStarMatrix n n R)) := by
  cases isEmpty_or_nonempty n
  · -- `M_0 = 0`, so this is a map between zero spaces.
    have : Subsingleton (CStarMatrix n n R) := ofMatrix.symm.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have := isAzumaya R n
    exact IsAzumaya.AlgHom.mulLeftRight_bij R _

end CStarMatrix
