/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# The time derivative and the wave operator

For a function $`u : \mathbb{R} \to E \to F` of time $`t \in \mathbb{R}` and position $`x \in E`,
this file defines the time derivative $`\partial_t u(t, x)` and the wave operator
$`Pu = \partial_t^2 u - \Delta u`, with Mathlib's derivative {name}`deriv` in $`t` and Mathlib's
Laplacian $`\Delta` in $`x`. Both are pointwise: they need no regularity of $`u`, and where a
derivative does not exist, Mathlib's convention gives the value $`0`.

## Main definitions

* {forward}`TauCeti.timeDeriv` $`u, t, x`: the time derivative $`\partial_t u(t, x)`, the derivative
  of $`s \mapsto u s x` at $`t`.
* {forward}`TauCeti.waveOp` $`u, t, x`: the wave operator
  $`Pu(t, x) = \partial_t^2 u(t, x) - \Delta u(t, x)` on a finite-dimensional real inner product
  space $`E`.

## Main statements

* {forward}`TauCeti.timeDeriv_def`, {forward}`TauCeti.waveOp_def`: the unfolding lemmas.
-/

public section

noncomputable section

open scoped Laplacian

namespace TauCeti

section TimeDeriv

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative $`\partial_t u(t, x)` of a function {lean}`u` of
$`(t, x) \in \mathbb{R} \times E`: the derivative of $`s \mapsto u s x` at {lean}`t`. -/
def timeDeriv (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (fun s ↦ u s x) t

/-- The time derivative unfolds to the derivative of the time section. -/
theorem timeDeriv_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t :=
  (rfl)

end TimeDeriv

section WaveOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The wave operator $`Pu = \partial_t^2 u - \Delta u` of a function {lean}`u` of
$`(t, x) \in \mathbb{R} \times E`: the second derivative of $`s \mapsto u s x` at {lean}`t` minus
the Laplacian of {lean}`u t` at {lean}`x`. -/
def waveOp (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (deriv fun s ↦ u s x) t - Δ (u t) x

/-- The wave operator unfolds to $`\partial_t^2 u - \Delta u`. -/
theorem waveOp_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = deriv (deriv fun s ↦ u s x) t - Δ (u t) x :=
  (rfl)

end WaveOp

end TauCeti
