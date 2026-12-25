/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace ideal of a matrix representation

For a ring homomorphism $`\rho` from $`\Lambda` to $`\operatorname{Matrix}(\sigma, \sigma, L)` and
an additive subgroup $`\mathcal{J}` of $`L`, the trace ideal {forward}`TauCeti.traceIdeal` of
$`\rho` and $`\mathcal{J}` is the two-sided ideal of the $`w \in \Lambda` such that
$`tr(\rho, w \cdot s) \in \mathcal{J}` for every $`s \in \Lambda`. It contains the kernel of
$`\rho`, and it is the ideal $`\mathfrak{a}` to which Ribet's method
({name (scope := "TauCeti.LinearAlgebra.Matrix.Charpoly.Ribet")}`AlgHom.exists_ribet_polynomial`) is
applied when the traces of a family of representations are controlled by $`\mathcal{J}`.

## Main definitions

* {forward}`TauCeti.traceIdeal`: the two-sided ideal of the $`w \in \Lambda` with
  $`tr(\rho, w \cdot s) \in \mathcal{J}` for all $`s`.

## Main results

* {forward}`TauCeti.mem_traceIdeal`: the membership criterion.
* {forward}`TauCeti.trace_mem_of_mem_traceIdeal`: an element of the trace ideal has its trace in
  $`\mathcal{J}`.
* {forward}`TauCeti.mem_traceIdeal_of_map_eq_zero`: the kernel of $`\rho` lies in the trace ideal.

## Provenance

{forward}`TauCeti.traceIdeal` follows the definition traceIdeal of the namespace New.Selmer (file
src/New/Congruences/FirstOrder/RibetMethod.lean) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

variable {Λ σ L F : Type*} [Ring Λ] [CommRing L] [Fintype σ] [DecidableEq σ]
  [FunLike F Λ (Matrix σ σ L)] [RingHomClass F Λ (Matrix σ σ L)]

/-- The trace ideal of {lean}`𝒥` along {lean}`ρ`: the two-sided ideal of the $`w \in \Lambda` such
that the trace of $`\rho(w \cdot s)` lies in {lean}`𝒥` for every $`s \in \Lambda`. It is a two-sided
ideal because the trace is cyclic. -/
def traceIdeal (ρ : F) (𝒥 : AddSubgroup L) : TwoSidedIdeal Λ :=
  .mk' {w | ∀ s, (ρ (w * s)).trace ∈ 𝒥} (by simp)
    (fun hw hw' s ↦ by simpa [add_mul] using add_mem (hw s) (hw' s))
    (fun hw s ↦ by simpa using neg_mem (hw s))
    (fun {w w'} hw' s ↦ by simpa [mul_assoc, trace_mul_comm (ρ w)] using hw' (s * w))
    (fun {w w'} hw s ↦ by simpa [mul_assoc] using hw (w' * s))

@[simp]
theorem mem_traceIdeal {ρ : F} {𝒥 : AddSubgroup L} {w : Λ} :
    w ∈ traceIdeal ρ 𝒥 ↔ ∀ s, (ρ (w * s)).trace ∈ 𝒥 :=
  TwoSidedIdeal.mem_mk' ..

/-- An element of the trace ideal of {lean}`𝒥` has its trace in {lean}`𝒥`. -/
theorem trace_mem_of_mem_traceIdeal {ρ : F} {𝒥 : AddSubgroup L} {w : Λ}
    (hw : w ∈ traceIdeal ρ 𝒥) : (ρ w).trace ∈ 𝒥 := by
  simpa using mem_traceIdeal.1 hw 1

/-- The kernel of {lean}`ρ` lies in every trace ideal along {lean}`ρ`. -/
theorem mem_traceIdeal_of_map_eq_zero {ρ : F} (𝒥 : AddSubgroup L) {w : Λ} (hw : ρ w = 0) :
    w ∈ traceIdeal ρ 𝒥 := by
  simp [hw]

end TauCeti
