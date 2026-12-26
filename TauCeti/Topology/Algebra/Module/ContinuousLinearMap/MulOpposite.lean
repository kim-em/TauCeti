/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous linear maps on opposite modules

Precomposing a continuous linear map $`M`, from $`A` to $`E` and $`𝕜`-linear, with
{name}`MulOpposite.unop` gives a continuous linear map $`\operatorname{compUnop}(M)` from
$`A^{\mathrm{mop}}` to $`E`, $`\Bbbk`-linear,. This transports left or right actions across
{name}`MulOpposite` without repeating the continuity or linearity bundling.

## Main definitions

* {forward}`ContinuousLinearMap.compUnop`: precomposition of a continuous linear map with
  {name}`MulOpposite.unop`.

## Main results

* {forward}`ContinuousLinearMap.compUnop_eq_comp`: unfolding lemma for
  {forward (full := ContinuousLinearMap.compUnop)}`compUnop`.
* {forward}`ContinuousLinearMap.compUnop_apply`: {forward}`ContinuousLinearMap.compUnop` of $`M`
  applied to $`a` equals $`M` applied to {name}`MulOpposite.unop` of $`a`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 A E : Type*} [Semiring 𝕜]
  [AddCommMonoid A] [Module 𝕜 A] [TopologicalSpace A]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Precomposition of a continuous linear map {lean}`M : A →L[𝕜] E` with {name}`MulOpposite.unop`.
-/
def compUnop (M : A →L[𝕜] E) : Aᵐᵒᵖ →L[𝕜] E :=
  M.comp (MulOpposite.opContinuousLinearEquiv 𝕜 (M := A)).symm.toContinuousLinearMap

/-- Unfolding lemma for {name}`ContinuousLinearMap.compUnop`. -/
theorem compUnop_eq_comp (M : A →L[𝕜] E) :
    M.compUnop =
      M.comp (MulOpposite.opContinuousLinearEquiv 𝕜 (M := A)).symm.toContinuousLinearMap := by
  unfold compUnop
  rfl

/-- Applying {lean}`M.compUnop` to $`a : A^{mop}` evaluates {lean}`M` at {lean}`a.unop`. -/
@[simp]
theorem compUnop_apply (M : A →L[𝕜] E) (a : Aᵐᵒᵖ) : M.compUnop a = M a.unop := by
  unfold compUnop
  rfl

end ContinuousLinearMap
