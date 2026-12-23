/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector functionals on operator spaces

For vectors $`\xi : E` and $`\xi' : E'` in inner product spaces, the *vector functional*
$`a \mapsto \langle \xi', a(\xi) \rangle` is a continuous linear functional on the bounded operators
(continuous $`\Bbbk`-linear maps from $`E` to $`E'`). Its values are the matrix coefficients of an
operator.

## Main declarations

* {forward}`TauCeti.vectorFunctional` at $`\xi` and $`\xi'`: the functional
  $`a \mapsto \langle \xi', a(\xi) \rangle` on (continuous $`\Bbbk`-linear maps from
  $`E` to $`E'`), with {forward}`TauCeti.vectorFunctional_apply`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E E' : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [InnerProductSpace 𝕜 E']

/-- The *vector functional* $`a \mapsto \langle \xi', a(\xi) \rangle` on the bounded operators
{lean}`E →L[𝕜] E'`. -/
def vectorFunctional (ξ : E) (ξ' : E') : (E →L[𝕜] E') →L[𝕜] 𝕜 :=
  (innerSL 𝕜 ξ').comp (ContinuousLinearMap.apply 𝕜 E' ξ)

@[simp]
theorem vectorFunctional_apply (ξ : E) (ξ' : E') (a : E →L[𝕜] E') :
    vectorFunctional ξ ξ' a = ⟪ξ', a ξ⟫_𝕜 :=
  (rfl)

end TauCeti
