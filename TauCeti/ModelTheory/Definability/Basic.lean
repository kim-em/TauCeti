/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Definability
import scripts.DocRoles

set_option doc.verso true

/-!
# Quantifying a single variable in definable sets

Mathlib's {name}`Set.Definable.exists_of_finite` and {name}`Set.Definable.forall_of_finite` quantify
a definable set of tuples {forward_lean}`Sum.elim v u` over the whole block $`u` of extra variables.
This file records the forms used when a definable set is built up by hand, one quantifier at a time:
a predicate $`p(v, x)` of a tuple $`v` and one more element $`x` is definable as a set of tuples
indexed by {forward_lean}`α ⊕ Unit`, and then the sets $`\{v \mid \exists x,\ p(v, x)\}` and
$`\{v \mid \forall x,\ p(v, x)\}` are definable. A definable predicate of this form also stays
definable when its extra variable is fixed to a parameter $`a \in A`. Implication and equivalence of
definable predicates are definable as well, as the corresponding Boolean combinations of sets.

## Main declarations

* {forward}`Set.Definable.ofPred_exists`, {forward}`Set.Definable.ofPred_forall`: existential and
  universal quantification of one variable.
* {forward}`Set.Definable.ofPred_const`: fixing one variable to a parameter.
* {forward}`Set.Definable.ofPred_imp`, {forward}`Set.Definable.ofPred_iff`: implication and
  equivalence of definable predicates.
-/

public section

namespace Set

open FirstOrder Language

variable {M : Type*} {L : FirstOrder.Language} [L.Structure M] {A : Set M} {α : Type*}

/-- The set where one definable predicate implies another is definable. -/
theorem Definable.ofPred_imp {p q : (α → M) → Prop} (hp : A.Definable L {v | p v})
    (hq : A.Definable L {v | q v}) : A.Definable L {v | p v → q v} := by
  convert hp.compl.union hq using 1
  ext v
  simp [imp_iff_not_or]

/-- The set where two definable predicates are equivalent is definable. -/
theorem Definable.ofPred_iff {p q : (α → M) → Prop} (hp : A.Definable L {v | p v})
    (hq : A.Definable L {v | q v}) : A.Definable L {v | p v ↔ q v} := by
  convert (hp.ofPred_imp hq).inter (hq.ofPred_imp hp) using 1
  ext v
  simp [iff_def]

variable {p : (α → M) → M → Prop}

/-- Existential quantification of one variable preserves definability: if $`p(v, x)` is definable as
a set of tuples indexed by {lean}`α ⊕ Unit`, with $`x` the last entry, then {lean}`{v | ∃ x, p v x}`
is definable. -/
theorem Definable.ofPred_exists
    (h : A.Definable L {w : α ⊕ Unit → M | p (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    A.Definable L {v | ∃ x, p v x} := by
  convert h.exists_of_finite using 1
  ext v
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩, fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩⟩

/-- Universal quantification of one variable preserves definability: if $`p(v, x)` is definable as a
set of tuples indexed by {lean}`α ⊕ Unit`, with $`x` the last entry, then {lean}`{v | ∀ x, p v x}`
is definable. -/
theorem Definable.ofPred_forall
    (h : A.Definable L {w : α ⊕ Unit → M | p (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    A.Definable L {v | ∀ x, p v x} := by
  convert h.forall_of_finite using 1
  ext v
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun h u ↦ h (u ()), fun h x ↦ h fun _ ↦ x⟩

/-- Fixing one variable to a parameter preserves definability: if $`p(v, x)` is definable as a set
of tuples indexed by {lean}`α ⊕ Unit`, with $`x` the last entry, then {lean}`{v | p v a}` is
definable for each parameter $`a \in A`. -/
theorem Definable.ofPred_const
    (h : A.Definable L {w : α ⊕ Unit → M | p (w ∘ Sum.inl) (w (Sum.inr ()))}) {a : M}
    (ha : a ∈ A) : A.Definable L {v | p v a} := by
  have h' : A.Definable L {w : α ⊕ Unit → M |
      w (Sum.inr ()) = a ∧ p (w ∘ Sum.inl) (w (Sum.inr ()))} :=
    ((DefinableFun.proj L (A := A) (i := Sum.inr ())).ofPred_eq_const ha).inter h
  simpa using h'.ofPred_exists (p := fun v x ↦ x = a ∧ p v x)

end Set
