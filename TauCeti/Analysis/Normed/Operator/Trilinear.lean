/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Norms on spaces of continuous trilinear maps

Instance search does not find the operator norm on an iterated operator space $`E \to F \to G \to H`
(continuous $`\Bbbk`-linear maps at each stage), for instance on the space $`V \to V \to V \to V`
(continuous $`\mathbb{R}`-linear maps at each stage) of second derivatives of an operator-valued
map: the norm on the codomain $`F \to G \to H` (continuous $`\Bbbk`-linear maps at each stage) only
arises as a nested instance problem during unification, which fails at this depth. This file
provides shortcuts for the norms and scalar operations on these spaces and on the spaces
$`F \to G \to H` (continuous $`\Bbbk`-linear maps at each stage) of continuous bilinear maps.

The shortcuts are local instances, so they are not registered globally. Files stating bounds on
continuous trilinear maps make them local instances with {lit}`attribute [local instance]`.

## Main declarations

* {forward}`TauCeti.instNormedAddCommGroupTrilinOp`, {forward}`TauCeti.instNormedSpaceTrilinOp`: the
  operator norm and scalar operations on $`E \to F \to G \to H` (continuous $`\Bbbk`-linear maps at
  each stage).
* {forward}`TauCeti.instNormedAddCommGroupBilinOp`, {forward}`TauCeti.instNormedSpaceBilinOp`: the
  same on $`F \to G \to H` (continuous $`\Bbbk`-linear maps at each stage), from which the former
  are built.
-/

public section

noncomputable section

namespace TauCeti

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- A shortcut for the operator norm on the space {lean}`F →L[𝕜] G →L[𝕜] H` of continuous bilinear
maps. -/
local instance instNormedAddCommGroupBilinOp : NormedAddCommGroup (F →L[𝕜] G →L[𝕜] H) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A shortcut for scalar operations on the space {lean}`F →L[𝕜] G →L[𝕜] H` of continuous bilinear
maps. -/
local instance instNormedSpaceBilinOp : NormedSpace 𝕜 (F →L[𝕜] G →L[𝕜] H) :=
  ContinuousLinearMap.toNormedSpace

/-- A shortcut for the operator norm on the space {lean}`E →L[𝕜] F →L[𝕜] G →L[𝕜] H` of continuous
trilinear maps, which instance search otherwise fails to reach. -/
local instance instNormedAddCommGroupTrilinOp :
    NormedAddCommGroup (E →L[𝕜] F →L[𝕜] G →L[𝕜] H) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A shortcut for scalar operations on the space {lean}`E →L[𝕜] F →L[𝕜] G →L[𝕜] H` of continuous
trilinear maps. -/
local instance instNormedSpaceTrilinOp : NormedSpace 𝕜 (E →L[𝕜] F →L[𝕜] G →L[𝕜] H) :=
  ContinuousLinearMap.toNormedSpace

end TauCeti
