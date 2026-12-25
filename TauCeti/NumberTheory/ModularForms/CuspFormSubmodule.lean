/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction and trace preserve the cusp forms

For subgroups $`\Gamma' \le \Gamma` of $`\operatorname{GL}_2(\mathbb{R})` of determinant one, the
cusp-form submodule of Mathlib's {name}`ModularForm.cuspFormSubmodule` is preserved by both maps
between $`M_k(\Gamma)` and $`M_k(\Gamma')`: restricting a cusp form to $`\Gamma'` keeps it cuspidal
({forward}`ModularForm.restrict_mem_cuspFormSubmodule`), and so does tracing a cusp form from
$`\Gamma'` up to $`\Gamma` ({forward}`ModularForm.traceₗ_mem_cuspFormSubmodule`), because the trace
of a cusp form is Mathlib's {name}`CuspForm.trace`.

## Main results

* {forward}`ModularForm.restrict_mem_cuspFormSubmodule`: restriction preserves cusp forms.
* {forward}`ModularForm.traceₗ_mem_cuspFormSubmodule`: the trace preserves cusp forms.
-/

public section

open UpperHalfPlane

namespace ModularForm

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-- Restricting a cusp form for {lean}`Γ` to a subgroup {lean}`Γ'` gives a cusp form for {lean}`Γ'`.
-/
theorem restrict_mem_cuspFormSubmodule [Γ.HasDetOne] [Γ'.HasDetOne] (h : Γ' ≤ Γ)
    {f : ModularForm Γ k} (hf : f ∈ cuspFormSubmodule Γ k) :
    restrict h f ∈ cuspFormSubmodule Γ' k := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨CuspForm.restrict h g, ext fun z ↦ ?_⟩
  rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_restrict, coe_restrict,
    CuspForm.toModularFormₗ_apply]

/-- The trace of a cusp form is a cusp form. -/
theorem traceₗ_mem_cuspFormSubmodule [Γ.HasDetOne] [Γ'.HasDetOne] [Γ'.IsFiniteRelIndex Γ]
    {f : ModularForm Γ' k} (hf : f ∈ cuspFormSubmodule Γ' k) :
    traceₗ Γ f ∈ cuspFormSubmodule Γ k := by
  obtain ⟨g, rfl⟩ := hf
  have hg : ⇑(CuspForm.toModularFormₗ g) = ⇑g := funext (CuspForm.toModularFormₗ_apply g)
  refine ⟨CuspForm.trace Γ g, ext fun z ↦ ?_⟩
  simp only [CuspForm.toModularFormₗ_apply, CuspForm.coe_trace, traceₗ_apply, coe_trace,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using QuotientGroup.induction_on' with
  | H h => rw [SlashInvariantForm.quotientFunc_mk, SlashInvariantForm.quotientFunc_mk, hg]

end ModularForm
