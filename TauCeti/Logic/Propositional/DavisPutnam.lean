/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NAry
public import TauCeti.Logic.Propositional.Resolution.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Davis–Putnam variable elimination

Eliminating the variable $`v` from a formula $`F` in conjunctive normal form replaces the clauses of
$`F` in which $`v` occurs by all their resolvents on $`v`. Precisely,
$`\operatorname{eliminate}(F, v)` consists of

* the clauses of $`F` in which $`v` does not occur, and
* the resolvents $`\operatorname{resolve}(C, D, (v, \mathrm{true}))` of a clause $`C \in F`
  containing {forward_lean}`(v, true)` but not {forward_lean}`(v, false)` with a clause $`D \in F`
  containing {forward_lean}`(v, false)` but not {forward_lean}`(v, true)`.

Tautological clauses, which contain both literals of $`v`, are dropped, and no resolvent mentions
$`v`. The models of $`\operatorname{eliminate}(F, v)` are exactly the assignments that become models
of $`F` after their value at $`v` is changed suitably, so the elimination is equisatisfiable with
$`F`. Its variables are variables of $`F` other than $`v`, so it has fewer variables than $`F`
whenever $`v` occurs in $`F`. Each of its clauses is derivable from $`F` by resolution. Iterating
the elimination over the variables of a finite formula is the classical route to the refutational
completeness of resolution: an unsatisfiable formula is reduced to one without variables that
contains the empty clause.

## Main definitions

* {forward}`TauCeti.Propositional.CNF.eliminate` of $`F` and $`v`: the elimination of the variable
  $`v` from $`F`.

## Main results

* {forward}`TauCeti.Propositional.models_eliminate_iff`: $`\tau` is a model of
  $`\operatorname{eliminate}(F, v)` if and only if
  {forward_lean (ns := TauCeti.Propositional)}`Function.update τ v b` is a model of $`F` for some
  {forward_lean (ns := TauCeti.Propositional)}`(b : Bool)`.
* {forward}`TauCeti.Propositional.satisfiable_eliminate_iff`: $`F` and
  $`\operatorname{eliminate}(F, v)` are equisatisfiable.
* {forward}`TauCeti.Propositional.CNF.vars_eliminate_subset`: the variables of
  $`\operatorname{eliminate}(F, v)` are variables of $`F` other than $`v`.
* {forward}`TauCeti.Propositional.CNF.derivable_of_mem_eliminate`: every clause of
  $`\operatorname{eliminate}(F, v)` is derivable from $`F` by resolution.

## References

* M. Davis and H. Putnam, _A computing procedure for quantification theory_, J. ACM *7* (1960),
  201–215.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {F : CNF V} {v : V} {τ : V → Bool} {C D E : Clause V}

namespace CNF

/-- The *Davis–Putnam elimination* of the variable {lean}`v` from {lean}`F`: the clauses of
{lean}`F` in which {lean}`v` does not occur, together with the resolvents on {lean}`(v, true)` of
every clause of {lean}`F` containing {lean}`(v, true)` but not {lean}`(v, false)` with every clause
of {lean}`F` containing {lean}`(v, false)` but not {lean}`(v, true)`. -/
def eliminate (F : CNF V) (v : V) : CNF V :=
  F.filter (v ∉ ·.vars) ∪
    Finset.image₂ (resolve · · (v, true)) (F.filter fun C ↦ (v, true) ∈ C ∧ (v, false) ∉ C)
      (F.filter fun D ↦ (v, false) ∈ D ∧ (v, true) ∉ D)

@[simp]
theorem mem_eliminate :
    D ∈ F.eliminate v ↔ D ∈ F ∧ v ∉ D.vars ∨
      ∃ C ∈ F, (v, true) ∈ C ∧ (v, false) ∉ C ∧
        ∃ E ∈ F, (v, false) ∈ E ∧ (v, true) ∉ E ∧ resolve C E (v, true) = D := by
  simp only [eliminate, Finset.mem_union, Finset.mem_filter, Finset.mem_image₂, and_assoc]

/-- The clauses of {lean}`F` in which {lean}`v` does not occur are clauses of {lean}`F.eliminate v`.
-/
theorem mem_eliminate_of_notMem_vars (hD : D ∈ F) (hv : v ∉ D.vars) : D ∈ F.eliminate v :=
  mem_eliminate.2 (.inl ⟨hD, hv⟩)

/-- The resolvent on {lean}`(v, true)` of a clause of {lean}`F` containing {lean}`(v, true)` but not
{lean}`(v, false)` and a clause of {lean}`F` containing {lean}`(v, false)` but not {lean}`(v, true)`
is a clause of {lean}`F.eliminate v`. -/
theorem resolve_mem_eliminate (hC : C ∈ F) (hCt : (v, true) ∈ C) (hCf : (v, false) ∉ C)
    (hE : E ∈ F) (hEf : (v, false) ∈ E) (hEt : (v, true) ∉ E) :
    resolve C E (v, true) ∈ F.eliminate v :=
  mem_eliminate.2 (.inr ⟨C, hC, hCt, hCf, E, hE, hEf, hEt, rfl⟩)

/-- Every clause of {lean}`F.eliminate v` is derivable from {lean}`F` by resolution. -/
theorem derivable_of_mem_eliminate (hD : D ∈ F.eliminate v) :
    Derivable (F : Set (Clause V)) D := by
  obtain ⟨hD, -⟩ | ⟨C, hC, hCt, -, E, hE, hEf, -, rfl⟩ := mem_eliminate.1 hD
  · exact .of_mem hD
  · exact (Derivable.of_mem hC).resolve (.of_mem hE) hCt (by simpa using hEf)

/-- The variable {lean}`v` occurs in no clause of {lean}`F.eliminate v`. -/
theorem notMem_vars_of_mem_eliminate (hD : D ∈ F.eliminate v) : v ∉ D.vars := by
  obtain ⟨-, hv⟩ | ⟨C, -, -, hCf, E, -, -, hEt, rfl⟩ := mem_eliminate.1 hD
  · exact hv
  · exact fst_notMem_vars_resolve hCf hEt

/-- The variables of {lean}`F.eliminate v` are variables of {lean}`F` other than {lean}`v`. -/
theorem vars_eliminate_subset : (F.eliminate v).vars ⊆ F.vars.erase v := by
  intro w hw
  obtain ⟨D, hD, hwD⟩ := mem_vars.1 hw
  exact Finset.mem_erase.2 ⟨fun h ↦ notMem_vars_of_mem_eliminate hD (h ▸ hwD),
    (derivable_of_mem_eliminate hD).vars_subset hwD⟩

/-- The variable {lean}`v` does not occur in {lean}`F.eliminate v`. -/
theorem notMem_vars_eliminate : v ∉ (F.eliminate v).vars :=
  fun h ↦ Finset.notMem_erase v F.vars (vars_eliminate_subset h)

/-- Eliminating a variable of {lean}`F` decreases the number of variables. -/
theorem card_vars_eliminate_lt (hv : v ∈ F.vars) : (F.eliminate v).vars.card < F.vars.card :=
  (Finset.card_le_card vars_eliminate_subset).trans_lt (Finset.card_erase_lt_of_mem hv)

end CNF

/-- The models of {lean}`F.eliminate v` are the assignments that become models of {lean}`F` once
their value at {lean}`v` is suitably changed. -/
theorem models_eliminate_iff :
    Models τ (F.eliminate v) ↔ ∃ b, Models (Function.update τ v b) F := by
  refine ⟨fun h ↦ ?_, fun ⟨b, h⟩ ↦ models_iff.2 fun D hD ↦ ?_⟩
  · -- Clauses of `F` without `v` are clauses of the elimination, so they hold under any update.
    have hfree : ∀ b, ∀ C ∈ F, v ∉ C.vars → Satisfies (Function.update τ v b) C := fun b C hC hv ↦
      (satisfies_update_iff_of_notMem_vars hv).2 (h.satisfies (CNF.mem_eliminate_of_notMem_vars
        hC hv))
    by_cases hpos : ∀ C ∈ F, (v, true) ∈ C → (v, false) ∉ C → Satisfies τ (C.erase (v, true))
    · -- Every clause with the positive literal alone is satisfied without it: set `v` false.
      refine ⟨false, models_iff.2 fun C hC ↦ ?_⟩
      by_cases hf : (v, false) ∈ C
      · exact satisfies_of_mem hf (by simp)
      by_cases ht : (v, true) ∈ C
      · exact satisfies_update_of_satisfies_erase (hpos C hC ht hf) hf
      · exact hfree false C hC (by simp [Clause.mem_vars, hf, ht])
    · -- Some clause `C₀` needs `(v, true)`; its resolvents force the negative clauses without
      -- `(v, false)`, so set `v` true.
      push Not at hpos
      obtain ⟨C₀, hC₀, ht₀, hf₀, hτ₀⟩ := hpos
      refine ⟨true, models_iff.2 fun C hC ↦ ?_⟩
      by_cases ht : (v, true) ∈ C
      · exact satisfies_of_mem ht (by simp)
      by_cases hf : (v, false) ∈ C
      · have hR := h.satisfies (CNF.resolve_mem_eliminate hC₀ ht₀ hf₀ hC hf ht)
        rw [resolve_def, satisfies_union, Literal.negate_mk, Bool.not_true] at hR
        exact satisfies_update_of_satisfies_erase (hR.resolve_left hτ₀) ht
      · exact hfree true C hC (by simp [Clause.mem_vars, hf, ht])
  · -- Every clause of the elimination is entailed by `F` and does not mention `v`.
    exact (satisfies_update_iff_of_notMem_vars (b := b)
      (CNF.notMem_vars_of_mem_eliminate hD)).1
      ((CNF.derivable_of_mem_eliminate hD).entails.satisfies h)

/-- Davis–Putnam elimination preserves satisfiability. -/
@[simp]
theorem satisfiable_eliminate_iff :
    Satisfiable (F.eliminate v : Set (Clause V)) ↔ Satisfiable (F : Set (Clause V)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨τ, hτ⟩ := satisfiable_iff.1 h
    obtain ⟨b, hb⟩ := models_eliminate_iff.1 hτ
    exact hb.satisfiable
  · obtain ⟨τ, hτ⟩ := satisfiable_iff.1 h
    exact (models_eliminate_iff (τ := τ).2 ⟨τ v, by rwa [Function.update_eq_self]⟩).satisfiable

end TauCeti.Propositional
