/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.Normed.Ring.WithAbs
import TauCeti.Analysis.Normed.Field.Dense
import scripts.DocRoles

set_option doc.verso true

/-!
# Intermediate fields of {name}`PadicAlgCl` $`p` and their norms

An intermediate field $`L` between $`\mathbb{Q}_p` and its algebraic closure {name}`PadicAlgCl` $`p`
carries two norms: the restriction of the spectral norm of {name}`PadicAlgCl` $`p`, and the norm
$`\operatorname{algebraicExtensionNormedField}(\mathbb{Q}_p, L)` that $`L` has as an algebraic
extension of $`\mathbb{Q}_p`. Both extend the norm of $`\mathbb{Q}_p`, so uniqueness of such
extensions makes them equal.

The intermediate fields finite over $`\mathbb{Q}_p` are countably many.

## Main results

* {forward}`IntermediateField.norm_coe_padicAlgCl`: the two norms on an intermediate field agree.
* {forward}`TauCeti.PadicAlgCl.countable_setOf_finiteDimensional`: {name}`PadicAlgCl` $`p` has
  countably many intermediate fields finite over $`\mathbb{Q}_p`.
-/

public section

namespace IntermediateField

open TauCeti

/-- The norm induced by the embedding into the p-adic algebraic closure agrees with the
local-field spectral norm on an intermediate field. -/
theorem norm_coe_padicAlgCl {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : L) :
    letI := algebraicExtensionNormedField ℚ_[p] L
    ‖(x : PadicAlgCl p)‖ = ‖x‖ := by
  let v := (NormedField.toAbsoluteValue (PadicAlgCl p)).under L
  refine algebraicExtensionNormedField_norm_unique ℚ_[p] (f := v) ?_ x
  intro y
  simp only [v, AbsoluteValue.under_apply, NormedField.toAbsoluteValue_apply,
    ← IsScalarTower.algebraMap_apply, PadicAlgCl.norm_extends]
  rw [← coe_nnNorm, ← Padic.normalizedAbsoluteValue_eq_nnnorm p y]
  norm_cast

end IntermediateField

namespace TauCeti.PadicAlgCl

/-- {lean}`PadicAlgCl p` has countably many intermediate fields finite over $`\mathbb{Q}_p`.

Ports the corresponding lemma of TauCetiProject/TauCeti#43004 by chrisflav. -/
theorem countable_setOf_finiteDimensional (p : ℕ) [Fact p.Prime] :
    {E : IntermediateField ℚ_[p] (PadicAlgCl p) | FiniteDimensional ℚ_[p] E}.Countable :=
  (IntermediateField.countable_setOf_finiteDimensional_and_isSeparable_of_denseRange
    (Ω := PadicAlgCl p) (Padic.denseRange_ratCast p)).mono fun E h ↦ by
    rw [Set.mem_ofPred_eq] at h ⊢
    exact ⟨h, inferInstance⟩

end TauCeti.PadicAlgCl
