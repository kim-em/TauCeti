/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SelfAdjoint
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Borel structure and volume on self-adjoint matrix subspaces

{module}`TauCeti.Analysis.Matrix.SelfAdjoint` equips the real submodule
{name}`selfAdjoint.submodule` of self-adjoint matrices in
$`\operatorname{Matrix}(\operatorname{Fin}(p), \operatorname{Fin}(p), 𝕜)` with the ambient Frobenius
norm and real inner product. This file adds its Borel measurable structure, so that the subspace
carries {name (full := MeasureTheory.MeasureSpace.volume)}`volume` from
{name}`measureSpaceOfInnerProductSpace`, and shows that {name}`Matrix.UnitaryGroup.selfAdjointConj`
preserves {name (full := MeasureTheory.MeasureSpace.volume)}`volume`.

## Main declarations

* {forward}`TauCeti.selfAdjointMatrixBorelSpace`.
* {forward}`Matrix.UnitaryGroup.measurePreserving_selfAdjointConj_volume`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti
section instances
variable (p : ℕ) (𝕜 : Type*) [RCLike 𝕜]

attribute [local instance] selfAdjointMatrixNormedAddCommGroup selfAdjointMatrixInnerProductSpace

/-- Borel measurable structure on the self-adjoint matrix subspace over {lean}`𝕜`. -/
theorem selfAdjointMatrixBorelSpace [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    BorelSpace (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) := Subtype.borelSpace _

namespace SelfAdjointMatrix
attribute [scoped instance] selfAdjointMatrixBorelSpace
end SelfAdjointMatrix
end instances
end TauCeti

open scoped TauCeti.SelfAdjointMatrix

namespace Matrix.UnitaryGroup

/-- Unitary conjugation preserves Frobenius {name}`volume` on the self-adjoint matrix subspace. -/
theorem measurePreserving_selfAdjointConj_volume {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {p : ℕ} (U : Matrix.unitaryGroup (Fin p) 𝕜) :
    MeasurePreserving (selfAdjointConj U) volume volume := (selfAdjointConj U).measurePreserving

end Matrix.UnitaryGroup
