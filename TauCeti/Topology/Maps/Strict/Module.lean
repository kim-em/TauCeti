/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Strict.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The first isomorphism theorem for strict linear maps

A strict continuous linear map $`f : M \to N` induces the isomorphism of topological modules
{name}`ContinuousLinearEquiv.quotKerEquivRange` from $`M / \ker f` to $`\operatorname{range} f`.
This file gives its values,
in the form of {name}`LinearMap.quotKerEquivRange_apply_mk` and
{name}`LinearMap.quotKerEquivRange_symm_apply_image` for the underlying linear equivalence.

## Main results

* {forward}`ContinuousLinearEquiv.quotKerEquivRange_apply_mk`: the class of $`x` is sent to $`f(x)`.
* {forward}`ContinuousLinearEquiv.quotKerEquivRange_symm_apply_image`: $`f(x)` is sent back to the
  class of $`x`.
-/

public section

open Topology

namespace ContinuousLinearEquiv

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [TopologicalSpace M] [TopologicalSpace N] {f : M →ₗ[R] N} (hf : IsStrictMap f)

/-- The isomorphism {lean}`(M ⧸ LinearMap.ker f) ≃L[R] LinearMap.range f` of a strict linear map
{lean}`f` sends the class of {lean}`x` to {lean}`f x`. -/
@[simp]
theorem quotKerEquivRange_apply_mk (x : M) :
    (quotKerEquivRange hf (Submodule.Quotient.mk x) : N) = f x :=
  (rfl)

/-- The inverse of the isomorphism {lean}`(M ⧸ LinearMap.ker f) ≃L[R] LinearMap.range f` of a strict
linear map {lean}`f` sends {lean}`f x` to the class of {lean}`x`. -/
@[simp]
theorem quotKerEquivRange_symm_apply_image (x : M) (h : f x ∈ LinearMap.range f) :
    (quotKerEquivRange hf).symm ⟨f x, h⟩ = (LinearMap.ker f).mkQ x :=
  (quotKerEquivRange hf).symm_apply_apply ((LinearMap.ker f).mkQ x)

end ContinuousLinearEquiv
