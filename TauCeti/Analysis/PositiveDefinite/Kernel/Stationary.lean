/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stationary kernels

A _stationary kernel_ on a type with subtraction is a kernel of the form
$`(x, y) \mapsto C_0 (x - y)` ({forward}`TauCeti.stationaryKernel`), where $`C_0` is the covariance
function. On an additive group it is invariant under the simultaneous translation of both points.

## Main declarations

* {forward}`TauCeti.stationaryKernel`: the kernel $`(x, y) \mapsto C_0 (x - y)`, with
  {forward (full := TauCeti.stationaryKernel_apply)}`stationaryKernel_apply` and the translation
  invariance {forward (full := TauCeti.stationaryKernel_add_add)}`stationaryKernel_add_add`.
-/

public section

namespace TauCeti

variable {G 𝕜 : Type*}

/-- The *stationary kernel* $`(x, y) \mapsto C_0 (x - y)` of a function {lean}`C₀` on a type with
subtraction; {lean}`C₀` is its covariance function. -/
def stationaryKernel [Sub G] (C₀ : G → 𝕜) (x y : G) : 𝕜 :=
  C₀ (x - y)

/-- The stationary kernel of {lean}`C₀` at $`(x, y)` is {lean}`C₀ (x - y)`. -/
@[simp]
theorem stationaryKernel_apply [Sub G] (C₀ : G → 𝕜) (x y : G) :
    stationaryKernel C₀ x y = C₀ (x - y) :=
  (rfl)

/-- A stationary kernel is invariant under the translation of both points by the same {lean}`t`. -/
theorem stationaryKernel_add_add [AddGroup G] (C₀ : G → 𝕜) (x y t : G) :
    stationaryKernel C₀ (x + t) (y + t) = stationaryKernel C₀ x y := by
  rw [stationaryKernel_apply, stationaryKernel_apply, add_sub_add_right_eq_sub]

end TauCeti
