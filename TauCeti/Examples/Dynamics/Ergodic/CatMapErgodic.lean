/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism.RootOfUnity
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the cat map is ergodic

The toral endomorphism of the cat map {lean}`!![2, 1; 1, 1]` is ergodic for Haar measure on
{lean}`UnitAddTorus (Fin 2)` ({forward}`TauCeti.ergodic_toralEndomorphism_catMap`): its determinant
is $`1`, and {forward_lean (ns := TauCeti)}`Matrix.det (1 - catMap ^ n) < 0` for every $`n \ne 0`
({name}`TauCeti.det_one_sub_catMap_pow_neg`), so no eigenvalue is a root of unity
({name}`TauCeti.ergodic_toralEndomorphism_iff_det_one_sub_pow_ne_zero`).
-/

public section

open MeasureTheory

namespace TauCeti

/-- *The cat map is ergodic.* The toral endomorphism of {lean}`!![2, 1; 1, 1]` is ergodic for Haar
measure on {lean}`UnitAddTorus (Fin 2)`. -/
theorem ergodic_toralEndomorphism_catMap : Ergodic (toralEndomorphism catMap) volume :=
  ergodic_toralEndomorphism_iff_det_one_sub_pow_ne_zero.2
    ⟨by simp [det_catMap], fun _ hp ↦ (det_one_sub_catMap_pow_neg hp.ne').ne⟩

end TauCeti
