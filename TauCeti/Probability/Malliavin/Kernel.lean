/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Append
import scripts.DocRoles

set_option doc.verso true

/-!
# The measure space of kernels of multiple Wiener–Itô integrals

For a σ-finite measure space $`(T, \mu)`, the kernels of order $`q` of multiple Wiener–Itô integrals
on $`H = L^2(T, \mu)` are the elements of $`L^2(\mu^q)`, where $`\mu^q` =
{forward_lean}`TauCeti.kernelMeasure μ q` is the product measure on {forward_lean}`Fin q → T`.

Concatenation of tuples
{forward_lean}`fun ((s, u) : (Fin m → T) × (Fin k → T)) ↦ Fin.append s u` identifies
$`\mu^m \otimes \mu^k` with $`\mu^N` for $`N = m + k`
({forward}`TauCeti.measurePreserving_append_kernelMeasure`), so that integrals over $`T^N` can be
computed by Fubini's theorem over the first $`m` and the last $`k` variables.

## Main definitions

* {forward_lean}`TauCeti.kernelMeasure μ q`: the product measure $`\mu^q` on
  {forward_lean}`Fin q → T`.

## Main results

* {forward}`TauCeti.measurePreserving_append_kernelMeasure`: concatenation of tuples carries
  $`\mu^m \otimes \mu^k` to $`\mu^N` for $`N = m + k`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {T : Type*} [MeasurableSpace T]

variable (μ : Measure T)

/-- The product measure $`\mu^q` on {lean}`Fin q → T`, on which the kernels of order {lean}`q` live.
-/
noncomputable def kernelMeasure (q : ℕ) : Measure (Fin q → T) :=
  Measure.pi fun _ ↦ μ

theorem kernelMeasure_def (q : ℕ) : kernelMeasure μ q = Measure.pi fun _ ↦ μ := (rfl)

instance [SigmaFinite μ] (q : ℕ) : SigmaFinite (kernelMeasure μ q) := by
  rw [kernelMeasure_def]
  infer_instance

/-- For $`N = m + k`, concatenation of tuples
{lean}`fun ((s, u) : (Fin m → T) × (Fin k → T)) ↦ Fin.append s u` carries
$`\mu^m \otimes \mu^k` to $`\mu^N`. -/
theorem measurePreserving_append_kernelMeasure [SigmaFinite μ] {m k N : ℕ} (h : N = m + k) :
    MeasurePreserving (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2 ∘ Fin.cast h)
      ((kernelMeasure μ m).prod (kernelMeasure μ k)) (kernelMeasure μ N) := by
  subst h
  simpa [kernelMeasure_def] using measurePreserving_finAppend fun _ : Fin (m + k) ↦ μ

end TauCeti
