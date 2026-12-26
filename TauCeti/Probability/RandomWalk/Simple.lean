/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Simple random walks

{forward (full := TauCeti.Probability.IsSimpleRandomWalk)}`IsSimpleRandomWalk` requires mutual
independence and the fair-sign law
{forward_lean (ns := TauCeti.Probability.IsSimpleRandomWalk)}`signLaw` for integer steps.
{forward (full := TauCeti.Probability.IsSimpleRandomWalk.hasLaw_steps_fin)}`IsSimpleRandomWalk.hasLaw_steps_fin`
gives the joint law of the first $`n` steps using Mathlib's
{name (full := ProbabilityTheory.iIndepFun.hasLaw_pi)}`iIndepFun.hasLaw_pi`.
{forward (full := TauCeti.Probability.IsSimpleRandomWalk.neg)}`IsSimpleRandomWalk.neg` and
{forward (full := TauCeti.Probability.IsSimpleRandomWalk.precomp)}`IsSimpleRandomWalk.precomp` say
that negated steps and steps taken along an injective reindexing again drive a simple random walk.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The integer steps {lean}`ξ` drive a simple random walk under {lean}`P` if they are mutually
independent and each has law {name}`signLaw`. -/
structure IsSimpleRandomWalk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → ℤ) : Prop where
  hasLaw : ∀ i, HasLaw (ξ i) signLaw P
  indep : iIndepFun ξ P

/-- Under {lean}`P`, the first {lean}`n` steps of a simple random walk form an almost everywhere
measurable vector with law {lean}`Measure.pi (fun _ : Fin n ↦ signLaw)`. -/
theorem IsSimpleRandomWalk.hasLaw_steps_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℤ} (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ ξ i ω) (Measure.pi (fun _ : Fin n ↦ signLaw)) P := by
  have hindep : iIndepFun (fun (i : Fin n) ↦ ξ i) P :=
    h.indep.precomp Fin.val_injective
  exact hindep.hasLaw_pi (fun i ↦ h.hasLaw i)

namespace IsSimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The negated steps of a simple random walk drive a simple random walk. -/
theorem neg (h : IsSimpleRandomWalk P ξ) : IsSimpleRandomWalk P (-ξ) := by
  have hξ : -ξ = fun i ↦ (fun x : ℤ ↦ -x) ∘ ξ i := by
    ext i ω
    simp only [Pi.neg_apply, Function.comp_apply]
  rw [hξ]
  exact ⟨fun i ↦ HasLaw.comp ⟨measurable_neg.aemeasurable, signLaw_map_neg⟩ (h.hasLaw i),
    h.indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg⟩

/-- The steps of a simple random walk taken along an injective reindexing drive a simple random
walk. -/
theorem precomp (h : IsSimpleRandomWalk P ξ) {f : ℕ → ℕ} (hf : f.Injective) :
    IsSimpleRandomWalk P fun i ↦ ξ (f i) where
  hasLaw i := h.hasLaw (f i)
  indep := h.indep.precomp hf

end IsSimpleRandomWalk

end TauCeti.Probability
